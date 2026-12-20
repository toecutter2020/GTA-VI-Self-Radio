//! Item 3: Spotify through the game's own audio (car speakers, distance, ducking, the game's radio volume).
//!
//! The PS5 VI-Patch method (ref/VI-Patch/src/radioinject/ri.c), found again on the Xbox build (2026-12-09):
//! - the wave player's GenerateFrame is slot 0 of its vtable (image+0x65f4e20 -> image+0x34eb0). Each mixer tick it
//!   decodes 256 frames per channel into the mixer's channel buffers: `[[image+0xa923120] + 0x28] + slot * 0x400`
//!   (256 f32), slots = u16 at wave player +0x08 (count u16 at +0x78, 0xffff = unused). It returns 0 when it produced
//!   nothing (early exits at 0x351bc).
//! - wave player +0x34 (u16) = the sound id of the station it plays for (station +0x8; our clone has its own, 0x23 on
//!   2026-12-09: no other station shares it).
//! - mixer tick: u32 at `[image+0xa924088] + 0x1548` (187.5/s = 48000 / 256).
//! Our hook runs the game's GenerateFrame, and for wave players of our station overwrites what it wrote with 256 frames
//! of Spotify from a ring (filled by the capture thread, beat.rs). All wave players of the station in one tick get the
//! same block (built once per tick), except the outgoing one while the carrier's next song starts (MUTE_WP), which gets
//! silence. With nothing queued they get silence, never the carrier's song. Each wave player's
//! copy is raised by its song's headroom (+0xec, see WP_HEADROOM), which the game takes off again later.
//!
//! The carrier: our station needs a real music stream for the game to run wave players for it, so the music guard
//! (silence.rs) lets the clone's stream creates through while the hook is in (it plays a song we overwrite).
//!
//! Spotify's own output: muting it or setting its volume to 0 in the Windows mixer also silences the process-loopback
//! capture (the tap is after the per-app volume; measured 2026-12-09, tools/mute_probe). At 0.0001 (-80 dB) the capture
//! still carries the full signal in float (x 10000 gives the original level, no zeros), so while our station plays we
//! set Spotify's session volume to V_LOW and capture x 1/V_LOW. The original volume is saved to a file next to the DLL
//! until restored (see saved_line for its format). It is put back when the station stops playing, when the game window
//! is closed (close.rs: in this process, on its own thread, before the runtime ends the process), and at the next game
//! start if the file is still there. There is no helper process: a game that ends any other way (a crash, a kill, the
//! title ending itself) leaves the file, and Spotify lowered, to the next start or to whoever reads the file.
use crate::game::*;
use crate::log;
use std::cell::UnsafeCell;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicU8, AtomicUsize, Ordering};
use std::time::{Duration, Instant};
use windows::core::Interface;
use windows::Win32::Media::Audio::*;
use windows::Win32::System::Com::{CoCreateInstance, CLSCTX_ALL};
use windows_sys::Win32::System::Memory::{VirtualProtect, PAGE_READWRITE};

pub const VT_WAVE_PLAYER: usize = 0x65f4e20;
pub const FN_GENERATE: usize = 0x34eb0;
pub const G_OUT: usize = 0xa923120;      // [g] + 0x28 = mixer channel buffers
pub const G_AUDIO: usize = 0xa924088;    // [g] + 0x1548 = mixer tick
pub(crate) const OUT_BUFS: usize = 0x28;
pub(crate) const AUDIO_TICK: usize = 0x1548;
pub(crate) const WP_SLOTS: usize = 0x08;
pub(crate) const WP_SOUND_ID: usize = 0x34;
pub(crate) const WP_CHANNELS: usize = 0x78;
pub(crate) const ST_SOUND_ID: usize = 0x08;
const AS_EFFECT: usize = 0x2c;           // station asset: stereo submix effect, 0xffffffff = none (139 of 141 stations)
pub(crate) const FRAMES: usize = 256;
/// Wave player +0xec (f32): the wave's headroom in dB, from its AWC channel header (s16 in 1/100 dB). The game plays a
/// wave at -headroom, after the wave player (measured 2026-12-10: radio songs reach the speakers at -8.22 dB - headroom
/// at 1 kHz, 9 identified songs within +-0.1 dB; the wave player's own output is the file's decode at 0.0 dB). Its music
/// is mastered so that file loudness - headroom = -14 LUFS (median of 1052 songs, 637 within +-0.25 dB). Our audio
/// inherits the carrier song's headroom, so each block we write is raised by it: Spotify, normalized to -14 LUFS, then
/// plays as loud as the game's own songs, whatever song carries it.
pub(crate) const WP_HEADROOM: usize = 0xec;
const HEADROOM_MAX: f32 = 24.0;          // dB; anything else read there = not a headroom, leave the block as it is

const SR: f64 = 48000.0;
const NFR: usize = 1 << 16;              // ring frames (1.37 s), stereo f32
const PREROLL: u32 = 2880;               // start (again) once 60 ms are queued
const HIGH: u32 = 14400;                 // more than 300 ms queued: drop back to PREROLL (only after a stall)
pub const V_LOW: f32 = 0.0001;           // Spotify's session volume while it plays through the game (-80 dB)
const HOLD: Duration = Duration::from_millis(700); // after lowering a playing Spotify: Windows ramps it, don't feed meanwhile
const HOLD_PAUSED: Duration = Duration::from_millis(150); // lowered while paused: nothing to ramp
/// A compensated packet louder than this (+18 dB over full scale) = Spotify's volume is not where we think: Windows still
/// ramping it, or someone raised it in the volume mixer (its lowest step, 1%, is already +40 dB). Not lower: a song can
/// peak well over full scale (normalization off, the equalizer up), and since the 7.1 capture (#11/#19) such peaks come
/// at their real level; at the old 2.0 they tripped the hold again and again, the music cutting out (#32).
const PEAK_MAX: f32 = 8.0;
const OUT_LATENCY: f64 = 0.03;           // the game's mix -> speakers (guess), for the dance clock

/// The hook is in (vtable slot points at us).
static INSTALLED: AtomicBool = AtomicBool::new(false);
static IMAGE: AtomicUsize = AtomicUsize::new(0);
static SLOT: AtomicUsize = AtomicUsize::new(0);
/// Our station (the clone); its wave players get our audio (0 = none). Its sound id (+0x8) is read live: the game
/// gives the station one the first time it plays (0xffff until then, the value unused wave players carry too, so a
/// copy taken at start-up matched thousands of other wave players and never ours; 2026-12-10).
static CLONE: AtomicUsize = AtomicUsize::new(0);
static LOCAL_SELECTED: AtomicUsize = AtomicUsize::new(0);
static LOCAL_RESET: AtomicBool = AtomicBool::new(false);
/// The capture thread writes into the ring (our station is on, Spotify is lowered).
static FEED: AtomicBool = AtomicBool::new(false);
/// Capture gain: 1/V_LOW while Spotify is lowered, else 1 (f32 bits). Every sample is multiplied by it, times
/// beat::session_gain (capture_gain).
static COMP: AtomicU32 = AtomicU32::new(0x3f80_0000);
/// No feeding before this QPC time (f64 bits): the volume ramp after lowering.
static HOLD_UNTIL: AtomicU64 = AtomicU64::new(0);
/// Output gain (f32 bits), vi_inject_gain.
static GAIN: AtomicU32 = AtomicU32::new(0x3f80_0000);
/// A local file's loudness gain as applied now (dB, f32 bits), ramping to loud::target_db().
static NORM_DB: AtomicU32 = AtomicU32::new(0);
/// Headroom of the carrier song last written over (f32 bits, NaN = none yet), for the log.
static CARRIER_DB: AtomicU32 = AtomicU32::new(0x7fc0_0000);
static INFLIGHT: AtomicU32 = AtomicU32::new(0);
/// Issue #11's diagnostics (diag.rs): 1 = Spotify was just lowered, 2 = its volume was just put back. Link thread only.
static VOL_EVENT: AtomicU8 = AtomicU8::new(0);
/// +1 at each of those changes, for beat.rs's level either side of it (a re-lowering keeps the same capture gain).
static VOL_GEN: AtomicU32 = AtomicU32::new(0);

/// Interleaved stereo f32 bits. Relaxed atomics (plain moves on x86): if the capture ever laps a stalled reader,
/// that block is torn audio, never a data race.
static RING: [AtomicU32; NFR * 2] = [const { AtomicU32::new(0) }; NFR * 2];
static W: AtomicU32 = AtomicU32::new(0);     // frames written (capture thread)
static R: AtomicU32 = AtomicU32::new(0);     // frames played (mixer)
static PRIMED: AtomicBool = AtomicBool::new(false);
static QUEUED: AtomicU32 = AtomicU32::new(0); // frames queued at the last block
static QAVG: AtomicU32 = AtomicU32::new(0);   // its average (f32 bits; ~1 s), for the dance delay

struct Blocks(UnsafeCell<[[f32; FRAMES * 3]; 2]>); // per tick parity: L, R, mono
unsafe impl Sync for Blocks {}
static BLK: Blocks = Blocks(UnsafeCell::new([[0.0; FRAMES * 3]; 2]));
static SILENT: [f32; FRAMES * 3] = [0.0; FRAMES * 3];
static CLOCK: AtomicU32 = AtomicU32::new(u32::MAX); // tick being built / built
static READY: AtomicU32 = AtomicU32::new(u32::MAX); // tick whose block is complete

pub static CALLS: AtomicU64 = AtomicU64::new(0);
pub static HITS: AtomicU64 = AtomicU64::new(0);
pub static BLOCKS: AtomicU64 = AtomicU64::new(0);
pub static UNDERRUNS: AtomicU64 = AtomicU64::new(0);
pub static SKIPS: AtomicU64 = AtomicU64::new(0);
pub static SPINS_LOST: AtomicU64 = AtomicU64::new(0);
pub static GATED: AtomicU64 = AtomicU64::new(0);

/// Diagnostics for "louder for half a second, mid-song" (2026-12-12): more than one wave player of our station in one
/// mixer tick. Each gets the same block, so the copies add up (in step: +6 dB for two at one level); vi_radio.log had
/// 0.05-0.43 s of such ticks every minute or two. Logged per episode (a run of such ticks, see take_overlap): its length,
/// the players' song headroom (different = the carrier's song changing, the same = another radio of the station) and
/// the game's own peak in each before our block went in. Counted per tick by the tick's builder (close_tick).
/// The cause (VODKA session 2026-12-13, 10 of 11 episodes, the user heard one as it was logged): the carrier's next song
/// starts 0.09-0.18 s before the last one stops, and both got our audio. Since then the outgoing one gets silence (MUTE).
pub static OVERLAP_TICKS: AtomicU64 = AtomicU64::new(0);
/// The outgoing wave player of a carrier song change: it gets silence instead of our block until it stops. Set by the
/// tick's builder (close_tick) from the tick before: exactly two wave players of ours with different songs (headroom),
/// one of them the one that played alone before. Two of the same song (another radio of the station) both keep ours.
static MUTE_WP: AtomicUsize = AtomicUsize::new(0);
/// The wave player of the last tick that had exactly one of ours (0 after a tick with none of ours in between).
static SOLO_WP: AtomicUsize = AtomicUsize::new(0);
/// Blocks of silence given to an outgoing wave player (MUTE_WP), for the stats line.
pub static MUTED: AtomicU64 = AtomicU64::new(0);
static TICK_N: AtomicU32 = AtomicU32::new(0);   // our wave players in the tick being counted
static TICK_AT: AtomicU32 = AtomicU32::new(0);  // that tick
static TICK_WP: [AtomicUsize; 2] = [const { AtomicUsize::new(0) }; 2]; // its first two: wave player,
static TICK_H: [AtomicU32; 2] = [const { AtomicU32::new(0) }; 2];      // headroom (f32 bits),
static TICK_PK: [AtomicU32; 2] = [const { AtomicU32::new(0) }; 2];     // the game's own peak (f32 bits)
struct Episode { len: u32, max_n: u32, muted: u32, wp: [usize; 2], h: [u32; 2], pk: [f32; 2] }
struct EpCell(UnsafeCell<Episode>); // the builders' only (one per tick, ordered by CLOCK)
unsafe impl Sync for EpCell {}
static EPISODE: EpCell = EpCell(UnsafeCell::new(Episode { len: 0, max_n: 0, muted: 0, wp: [0; 2], h: [0; 2], pk: [0.0; 2] }));
static EP_LOCK: AtomicBool = AtomicBool::new(false); // close_tick: EPISODE and TICK_AT/TICK_N's reset
/// Ticks seen out of order: a builder that found EP_LOCK taken, or a wave player registering after a newer tick's builder
/// closed its tick (including a tick change during registration). Not expected: if it isn't 0, the counts can be off.
pub static OUT_OF_ORDER: AtomicU64 = AtomicU64::new(0);
/// The last finished episode, for the link thread: a seqlock (DONE_SEQ odd while finish() writes, +2 per episode).
static DONE_SEQ: AtomicU32 = AtomicU32::new(0);
static DONE_LEN: AtomicU32 = AtomicU32::new(0);
static DONE_N: AtomicU32 = AtomicU32::new(0);
static DONE_H: AtomicU64 = AtomicU64::new(0);   // h0 << 32 | h1
static DONE_PK: AtomicU64 = AtomicU64::new(0);  // pk0 << 32 | pk1
static DONE_HOW: AtomicU32 = AtomicU32::new(0); // after it: 0 none of ours, 1/2 the first/second played on, 3 another, 4 the same twice
static DONE_MUTED: AtomicU32 = AtomicU32::new(0); // its ticks with the outgoing one silenced (MUTE_WP)
static TAKEN: AtomicU32 = AtomicU32::new(0);    // link thread: the last DONE_SEQ logged

#[inline] fn f(bits: &AtomicU32) -> f32 { f32::from_bits(bits.load(Ordering::Relaxed)) }

/// The tick's builder, before its block: count the tick before (TICK_*) into the episode, and finish the episode when
/// that tick had one wave player of ours or less, or nothing of ours ran since. EP_LOCK: a builder still in here when
/// the next tick's starts (not expected: the mixer finishes a tick first) makes that one skip, its count goes on.
unsafe fn close_tick(tick: u32) {
    if EP_LOCK.swap(true, Ordering::Acquire) { OUT_OF_ORDER.fetch_add(1, Ordering::Relaxed); return; }
    close_locked(tick);
    EP_LOCK.store(false, Ordering::Release);
}
unsafe fn close_locked(tick: u32) {
    let at = TICK_AT.swap(tick, Ordering::Relaxed);
    let n = TICK_N.swap(0, Ordering::Relaxed);
    let gap = tick.wrapping_sub(at) > 1;
    let ep = &mut *EPISODE.0.get();
    let wp = [TICK_WP[0].load(Ordering::Relaxed), TICK_WP[1].load(Ordering::Relaxed)];
    let h = [TICK_H[0].load(Ordering::Relaxed), TICK_H[1].load(Ordering::Relaxed)];
    // the closed tick's outgoing wave player, if any; then the one for this tick (from the closed tick: it is the one
    // just before this one unless nothing of ours ran in between)
    let was = MUTE_WP.load(Ordering::Relaxed);
    MUTE_WP.store(outgoing(n, wp, h, SOLO_WP.load(Ordering::Relaxed), gap), Ordering::Relaxed);
    if gap { SOLO_WP.store(0, Ordering::Relaxed); } else if n == 1 { SOLO_WP.store(wp[0], Ordering::Relaxed); }
    if n >= 2 {
        OVERLAP_TICKS.fetch_add(1, Ordering::Relaxed);
        let pk = [f(&TICK_PK[0]), f(&TICK_PK[1])];
        if ep.len == 0 {
            *ep = Episode { len: 0, max_n: n, muted: 0, wp, h, pk };
        } else {
            ep.max_n = ep.max_n.max(n);
            for i in 0..2 { for j in 0..2 { if wp[i] == ep.wp[j] { ep.pk[j] = ep.pk[j].max(pk[i]); } } }
        }
        if was != 0 && (wp[0] == was || wp[1] == was) { ep.muted += 1; }
        ep.len += 1;
        if gap { finish(ep, 0); }
    } else if ep.len > 0 {
        // the tick after the episode (what came later, a gap, does not change who played on in it)
        let how = if n == 0 { 0 } else if wp[0] == ep.wp[0] { 1 } else if wp[0] == ep.wp[1] { 2 } else { 3 };
        finish(ep, how);
    }
}
/// Publish the episode: DONE_SEQ is odd while the fields are being written (a seqlock; take_overlap reads again).
fn finish(ep: &mut Episode, how: u32) {
    DONE_SEQ.fetch_add(1, Ordering::Relaxed);
    std::sync::atomic::fence(Ordering::Release);
    DONE_LEN.store(ep.len, Ordering::Relaxed);
    DONE_N.store(ep.max_n, Ordering::Relaxed);
    DONE_H.store((ep.h[0] as u64) << 32 | ep.h[1] as u64, Ordering::Relaxed);
    DONE_PK.store((ep.pk[0].to_bits() as u64) << 32 | ep.pk[1].to_bits() as u64, Ordering::Relaxed);
    DONE_HOW.store(if ep.wp[0] == ep.wp[1] { 4 } else { how }, Ordering::Relaxed);
    DONE_MUTED.store(ep.muted, Ordering::Relaxed);
    DONE_SEQ.fetch_add(1, Ordering::Release);
    ep.len = 0;
}

/// The wave player that gets silence in the next tick, from the tick before it (`gap`: nothing of ours ran in between):
/// with exactly two of ours (`wp`, their headroom `hb` as f32 bits), of different songs, the one that had been playing
/// alone (`solo`) is the carrier's outgoing song. Anything else (the same song twice = another radio of the station, a
/// headroom that is not one, more than two, or neither of them the one from before) keeps our audio in all of them.
fn outgoing(n: u32, wp: [usize; 2], hb: [u32; 2], solo: usize, gap: bool) -> usize {
    let real = |b: u32| { let h = f32::from_bits(b); h.is_finite() && h.abs() <= HEADROOM_MAX };
    if gap || n != 2 || solo == 0 || wp[0] == wp[1] || hb[0] == hb[1] || !real(hb[0]) || !real(hb[1]) { return 0; }
    if wp[0] == solo { wp[0] } else if wp[1] == solo { wp[1] } else { 0 }
}

/// Link thread: the overlap episode finished since the last call, as a log line.
pub fn take_overlap() -> Option<String> {
    let last = TAKEN.load(Ordering::Relaxed);
    let (mut seq, mut len, mut n, mut h, mut pk, mut how, mut muted) = (0, 0, 0, 0, 0, 0, 0);
    let mut read = false;
    for _ in 0..100 {
        seq = DONE_SEQ.load(Ordering::Acquire);
        if seq == last { return None; }
        if seq & 1 != 0 { std::hint::spin_loop(); continue; }
        len = DONE_LEN.load(Ordering::Relaxed);
        n = DONE_N.load(Ordering::Relaxed);
        h = DONE_H.load(Ordering::Relaxed);
        pk = DONE_PK.load(Ordering::Relaxed);
        how = DONE_HOW.load(Ordering::Relaxed);
        muted = DONE_MUTED.load(Ordering::Relaxed);
        std::sync::atomic::fence(Ordering::Acquire);
        if DONE_SEQ.load(Ordering::Relaxed) == seq { read = true; break; }
    }
    if !read { return None; } // being written all along: the next call
    TAKEN.store(seq, Ordering::Relaxed);
    let db = |b: u64| f32::from_bits(b as u32);
    let (h0, h1, p0, p1) = (db(h >> 32), db(h), db(pk >> 32), db(pk));
    let what = if h0.to_bits() == h1.to_bits() { "the same song" } else { "different songs" };
    let after = match how {
        1 => "the first played on", 2 => "the second played on", 3 => "another one played on",
        4 => "one wave player twice in a tick", _ => "none of ours after it",
    };
    let more = (seq.wrapping_sub(last) / 2).saturating_sub(1); // two steps per episode
    Some(format!("{n} wave players of the station for {len} ticks ({:.2} s): {what}, headroom {h0:+.2} / {h1:+.2} dB, the game's own peak {p0:.3} / {p1:.3}; {after}{}{}",
        len as f64 * FRAMES as f64 / SR,
        if muted > 0 { format!("; the outgoing one got silence in {muted} of them") } else { String::new() },
        if more > 0 { format!(" ({more} more not shown)") } else { String::new() }))
}

pub fn installed() -> bool { INSTALLED.load(Ordering::SeqCst) }
pub fn feeding() -> bool { FEED.load(Ordering::Relaxed) }
/// Spotify was just lowered (Some(true)) or put back (Some(false)) since the last call; for diag.rs.
pub fn take_volume_event() -> Option<bool> {
    match VOL_EVENT.swap(0, Ordering::Relaxed) { 1 => Some(true), 2 => Some(false), _ => None }
}
/// Counts Spotify's volume changes (lowered, put back); for beat.rs.
pub fn volume_gen() -> u32 { VOL_GEN.load(Ordering::Relaxed) }

/// Multiply captured samples by this: 1/V_LOW while Spotify is lowered, times what the capture's own audio session
/// volume takes off (the game's volume in Windows' mixer, beat::session_gain).
pub fn capture_gain() -> f32 { f(&COMP) * crate::beat::session_gain() }

/// Our station's sound id as the game has it now (0xffff = none yet; 0x10000 = hook not in).
pub fn sound_id() -> u32 {
    let clone = CLONE.load(Ordering::Relaxed);
    if clone == 0 { 0x10000 } else { unsafe { core::ptr::read_unaligned((clone + ST_SOUND_ID) as *const u16) as u32 } }
}

/// Headroom (dB) of the carrier song our audio last went out on; NaN before the first block.
pub fn carrier_db() -> f32 { f(&CARRIER_DB) }

/// Extra delay of what the player hears vs the capture clock while our audio goes through the game (s).
pub fn delay_s() -> f64 {
    if !FEED.load(Ordering::Relaxed) || !PRIMED.load(Ordering::Relaxed) { return 0.0; }
    f(&QAVG) as f64 / SR + OUT_LATENCY
}

/// Capture thread: one packet, interleaved stereo f32 as captured (None = silent packet of `frames`).
pub fn push(data: Option<&[f32]>, frames: usize, now: f64) {
    if !FEED.load(Ordering::Relaxed) || frames == 0 { return; }
    if now < f64::from_bits(HOLD_UNTIL.load(Ordering::Relaxed)) { return; }
    let comp = capture_gain();
    if let Some(d) = data {
        if too_loud(d, comp) {
            // the volume is ramping (or someone raised Spotify): this would be painfully loud; hold a bit
            GATED.fetch_add(1, Ordering::Relaxed);
            HOLD_UNTIL.store((now + 0.3).to_bits(), Ordering::Relaxed);
            return;
        }
    }
    crate::loud::measure(data, frames, comp);
    let mut w = W.load(Ordering::Relaxed);
    for i in 0..frames {
        let at = (w as usize & (NFR - 1)) * 2;
        let (l, r) = match data { Some(d) => (d[2 * i] * comp, d[2 * i + 1] * comp), None => (0.0, 0.0) };
        RING[at].store(l.to_bits(), Ordering::Relaxed);
        RING[at + 1].store(r.to_bits(), Ordering::Relaxed);
        w = w.wrapping_add(1);
    }
    W.store(w, Ordering::Release);
}

/// A captured packet that, given `comp`, would be far too loud to be a song (PEAK_MAX).
fn too_loud(d: &[f32], comp: f32) -> bool { d.iter().fold(0f32, |m, x| m.max(x.abs())) * comp > PEAK_MAX }

/// Build the 256-frame block for one tick from the ring (or silence).
unsafe fn build(blk: &mut [f32; FRAMES * 3]) {
    let w = W.load(Ordering::Acquire);
    let reset = LOCAL_RESET.load(Ordering::Acquire);
    let mut r = R.load(Ordering::Relaxed);
    let mut avail = w.wrapping_sub(r);
    let mut ok = false;
    if reset || !FEED.load(Ordering::Relaxed) || avail > NFR as u32 {
        r = w; PRIMED.store(false, Ordering::Relaxed);
    } else {
        if avail > HIGH { r = w.wrapping_sub(PREROLL); avail = PREROLL; SKIPS.fetch_add(1, Ordering::Relaxed); }
        if !PRIMED.load(Ordering::Relaxed) && avail >= PREROLL { PRIMED.store(true, Ordering::Relaxed); }
        if PRIMED.load(Ordering::Relaxed) {
            if avail >= FRAMES as u32 { ok = true; } else { PRIMED.store(false, Ordering::Relaxed); UNDERRUNS.fetch_add(1, Ordering::Relaxed); }
        }
    }
    let want = crate::loud::target_db();
    if ok {
        // a local file's loudness gain (loud.rs): ramped, across the block sample by sample
        let cur = f(&NORM_DB);
        let step = crate::loud::RAMP_DB_PER_S * FRAMES as f32 / SR as f32;
        let next = if want > cur { (cur + step).min(want) } else { (cur - step).max(want) };
        NORM_DB.store(next.to_bits(), Ordering::Relaxed);
        let g = f(&GAIN);
        let g0 = g * 10f32.powf(cur / 20.0);
        let dg = (g * 10f32.powf(next / 20.0) - g0) / FRAMES as f32;
        for k in 0..FRAMES {
            let gk = g0 + dg * k as f32;
            let at = ((r as usize + k) & (NFR - 1)) * 2;
            let (l, rr) = (f32::from_bits(RING[at].load(Ordering::Relaxed)) * gk, f32::from_bits(RING[at + 1].load(Ordering::Relaxed)) * gk);
            blk[k] = l; blk[FRAMES + k] = rr; blk[2 * FRAMES + k] = (l + rr) * 0.5;
        }
        r = r.wrapping_add(FRAMES as u32);
        BLOCKS.fetch_add(1, Ordering::Relaxed);
    } else {
        blk.fill(0.0);
        NORM_DB.store(want.to_bits(), Ordering::Relaxed); // nothing playing: no ramp to hear
    }
    R.store(r, Ordering::Relaxed);
    if reset { LOCAL_RESET.store(false, Ordering::Release); }
    let q = w.wrapping_sub(r).min(NFR as u32);
    QUEUED.store(q, Ordering::Relaxed);
    let a = f(&QAVG);
    QAVG.store((a + (q as f32 - a) * 0.005).to_bits(), Ordering::Relaxed);
}

unsafe fn replace(wp: usize) {
    let sid = core::ptr::read_unaligned((wp + WP_SOUND_ID) as *const u16);
    if sid == 0xffff { return; }
    let clones = [CLONE.load(Ordering::Acquire), crate::setup::EXTRA[0].load(Ordering::Acquire), crate::setup::EXTRA[1].load(Ordering::Acquire)];
    let Some(clone) = clones.into_iter().find(|&c| c != 0 && core::ptr::read_unaligned((c + ST_SOUND_ID) as *const u16) == sid) else { return; };
    let image = IMAGE.load(Ordering::Relaxed);
    let g = rq(image + G_OUT); if g == 0 { return; }
    let ob = rq(g + OUT_BUFS); if ob == 0 { return; }
    if clone != LOCAL_SELECTED.load(Ordering::Acquire) {
        let ch = (core::ptr::read_unaligned((wp + WP_CHANNELS) as *const u16) as usize).min(8);
        for i in 0..ch {
            let slot = core::ptr::read_unaligned((wp + WP_SLOTS + 2*i) as *const u16);
            if slot != 0xffff { core::ptr::write_bytes((ob + slot as usize * 0x400) as *mut f32, 0, FRAMES); }
        }
        return;
    }
    let a = rq(image + G_AUDIO); if a == 0 { return; }
    let tick = rd(a + AUDIO_TICK);
    HITS.fetch_add(1, Ordering::Relaxed);
    let cell = BLK.0.get();
    let par = (tick & 1) as usize;
    let old = CLOCK.load(Ordering::Acquire);
    let mut lost = false;
    if old != tick && CLOCK.compare_exchange(old, tick, Ordering::AcqRel, Ordering::Relaxed).is_ok() {
        close_tick(tick);
        build(&mut (*cell)[par]);
        READY.store(tick, Ordering::Release);
    } else {
        // another wave player of the station builds this tick's block: wait for it (microseconds); if that takes too
        // long this wave player gets silence (the shared block is the builder's: never written here)
        let mut n = 0;
        while READY.load(Ordering::Acquire) != tick {
            n += 1;
            if n > 20000 { SPINS_LOST.fetch_add(1, Ordering::Relaxed); lost = true; break; }
            std::hint::spin_loop();
        }
    }
    // the carrier's outgoing song (MUTE_WP, set by this tick's builder before READY): silence, so our audio is not
    // heard twice while the next song starts
    let muted = !lost && wp == MUTE_WP.load(Ordering::Relaxed);
    if muted { MUTED.fetch_add(1, Ordering::Relaxed); }
    let blk: &[f32; FRAMES * 3] = if lost || muted { &SILENT } else { &(*cell)[par] };
    // the game will play this wave player at -headroom: raise our block by it (per wave player: two of the station's
    // can overlap at a song change, each with its own song's headroom)
    let h = core::ptr::read_unaligned((wp + WP_HEADROOM) as *const f32);
    let hg = if h.is_finite() && h.abs() <= HEADROOM_MAX {
        if !muted { CARRIER_DB.store(h.to_bits(), Ordering::Relaxed); }
        10f32.powf(h / 20.0)
    } else { 1.0 };
    let ch = (core::ptr::read_unaligned((wp + WP_CHANNELS) as *const u16) as usize).min(8);
    // diagnostics (OVERLAP_TICKS): this wave player in this tick, and the game's own peak in its first channel
    let mut pk = 0f32;
    if let Some(slot) = (0..ch).map(|i| core::ptr::read_unaligned((wp + WP_SLOTS + 2 * i) as *const u16)).find(|&s| s != 0xffff) {
        let src = (ob + slot as usize * 0x400) as *const f32;
        for k in 0..FRAMES { pk = pk.max((*src.add(k)).abs()); }
    }
    // not a wave player that gave up waiting (lost): its builder may not have closed the tick before yet; nor one whose
    // tick a newer tick's builder already closed (counted, see OUT_OF_ORDER)
    let late = !lost && TICK_AT.load(Ordering::Relaxed) != tick;
    if late { OUT_OF_ORDER.fetch_add(1, Ordering::Relaxed); }
    let i = if lost || late { usize::MAX } else { TICK_N.fetch_add(1, Ordering::Relaxed) as usize };
    if i < 2 {
        TICK_WP[i].store(wp, Ordering::Relaxed);
        TICK_H[i].store(h.to_bits(), Ordering::Relaxed);
        TICK_PK[i].store(pk.to_bits(), Ordering::Relaxed);
    }
    // A newer builder can close the tick between the check above and these stores. We cannot retract the
    // registration after its reset, but must flag the session even when the builders never held EP_LOCK together.
    // CLOCK also catches an older builder resuming close_tick after a newer builder already finished it.
    if !lost && !late && (TICK_AT.load(Ordering::Relaxed) != tick || CLOCK.load(Ordering::Relaxed) != tick) {
        OUT_OF_ORDER.fetch_add(1, Ordering::Relaxed);
    }
    for i in 0..ch {
        let slot = core::ptr::read_unaligned((wp + WP_SLOTS + 2 * i) as *const u16);
        if slot == 0xffff { continue; }
        let src = if ch == 1 { &blk[2 * FRAMES..3 * FRAMES] } else { &blk[(i & 1) * FRAMES..(i & 1) * FRAMES + FRAMES] };
        let dst = (ob + slot as usize * 0x400) as *mut f32;
        for (k, v) in src.iter().enumerate() { *dst.add(k) = v * hg; }
    }
}

/// Slot 0 of the wave player vtable. rax of the game's function is passed through as it is.
unsafe extern "system" fn generate_hook(wp: usize) -> usize {
    INFLIGHT.fetch_add(1, Ordering::SeqCst);
    let orig: unsafe extern "system" fn(usize) -> usize = std::mem::transmute(IMAGE.load(Ordering::Relaxed) + FN_GENERATE);
    let r = orig(wp);
    CALLS.fetch_add(1, Ordering::Relaxed);
    if r & 0xff != 0 {
        replace(wp);
        #[cfg(feature = "dev")] crate::rec::on_block(IMAGE.load(Ordering::Relaxed), wp);
    }
    INFLIGHT.fetch_sub(1, Ordering::SeqCst);
    r
}

unsafe fn write_slot(slot: usize, v: usize) -> bool {
    let mut old = 0u32;
    if VirtualProtect(slot as *const _, 8, PAGE_READWRITE, &mut old) == 0 { return false; }
    core::ptr::write_volatile(slot as *mut usize, v);
    let mut tmp = 0u32;
    VirtualProtect(slot as *const _, 8, old, &mut tmp);
    true
}

pub unsafe fn install(image: usize, clone: usize) -> Result<(), String> {
    if INSTALLED.load(Ordering::SeqCst) { return Ok(()); }
    if clone == 0 { return Err("no clone".into()); }
    let slot = image + VT_WAVE_PLAYER;
    let cur = rq(slot);
    if cur != image + FN_GENERATE {
        return Err(format!("wave player vtable slot 0 reads image+{:#x} (want image+{FN_GENERATE:#x}): other game build or another hook; not installed",
            cur.wrapping_sub(image)));
    }
    let sid = rd(clone + ST_SOUND_ID) & 0xffff;
    // the clone's asset must name no submix effect (VI-Patch: the known effect plays the left channel on both sides);
    // setup.rs zeroes the asset's +0x18..+0x40, and 0 is not "none"
    let asset = rq(clone + ST_ASSET);
    if asset != 0 && rd(asset + AS_EFFECT) != 0xffff_ffff {
        log(&format!("inject: clone asset effect {:#x} -> none", rd(asset + AS_EFFECT)));
        core::ptr::write_unaligned((asset + AS_EFFECT) as *mut u32, 0xffff_ffff);
    }
    IMAGE.store(image, Ordering::SeqCst);
    SLOT.store(slot, Ordering::SeqCst);
    CLONE.store(clone, Ordering::SeqCst);
    if !write_slot(slot, generate_hook as *const () as usize) { return Err("VirtualProtect on the vtable failed".into()); }
    INSTALLED.store(true, Ordering::SeqCst);
    // the carrier: let our station's music stream be created (we overwrite everything it plays)
    crate::silence::set_pass(true);
    let when = if sid == 0xffff { " (none yet: the game gives one when the station first plays)" } else { "" };
    log(&format!("inject: wave player hook in (vtable image+{VT_WAVE_PLAYER:#x}), station sound id {sid:#x}{when}, guard passes the clone's streams"));
    Ok(())
}

/// DLL detach: guard blocks again, vtable slot back, wait for calls still in our code.
pub unsafe fn teardown() {
    if !INSTALLED.swap(false, Ordering::SeqCst) { return; }
    FEED.store(false, Ordering::SeqCst);
    crate::silence::set_pass(false);
    let image = IMAGE.load(Ordering::SeqCst);
    write_slot(SLOT.load(Ordering::SeqCst), image + FN_GENERATE);
    CLONE.store(0, Ordering::SeqCst);
    let t0 = Instant::now();
    while INFLIGHT.load(Ordering::SeqCst) != 0 && t0.elapsed() < Duration::from_millis(500) { std::thread::sleep(Duration::from_millis(1)); }
    std::thread::sleep(Duration::from_millis(20)); // a call that read the slot just before the write
    log(&format!("inject: hook removed (calls {}, hits {}, blocks {}, underruns {}, skips {})", CALLS.load(Ordering::Relaxed),
        HITS.load(Ordering::Relaxed), BLOCKS.load(Ordering::Relaxed), UNDERRUNS.load(Ordering::Relaxed), SKIPS.load(Ordering::Relaxed)));
}

/// vi_radio.toml volume_db (link.rs): the output gain, in dB. Only what the game plays (build) changes; the capture, its
/// loudness measurements and the peak gate stay before it.
pub fn set_volume_db(db: f32) { GAIN.store(10f32.powf(db / 20.0).to_bits(), Ordering::SeqCst); }

/// inject.py call vi_inject_gain <hex>: output gain in 1/1000 (0x3e8 = 1.0).
#[no_mangle]
pub unsafe extern "system" fn vi_inject_gain(p: *const u64) -> u32 {
    if p.is_null() { return 1; }
    let g = (*p as f32 / 1000.0).clamp(0.0, 8.0);
    GAIN.store(g.to_bits(), Ordering::SeqCst);
    log(&format!("inject: gain {g:.3}"));
    0
}

pub fn stats() -> String {
    format!("calls {} hits {} blocks {} underruns {} skips {} lost {} gated {} queued {:.0} ms local-file gain {:+.1} dB overlap {} ticks ({} out of order) muted {}",
        CALLS.load(Ordering::Relaxed), HITS.load(Ordering::Relaxed), BLOCKS.load(Ordering::Relaxed), UNDERRUNS.load(Ordering::Relaxed),
        SKIPS.load(Ordering::Relaxed), SPINS_LOST.load(Ordering::Relaxed), GATED.load(Ordering::Relaxed),
        QUEUED.load(Ordering::Relaxed) as f64 * 1000.0 / SR, f(&NORM_DB), OVERLAP_TICKS.load(Ordering::Relaxed),
        OUT_OF_ORDER.load(Ordering::Relaxed), MUTED.load(Ordering::Relaxed))
}

// ---- Spotify's own output (runs on the link thread; COM initialized there) ----

fn vol_file() -> std::path::PathBuf { crate::our_dir().join("vi_radio_spotify_volume.txt") }

pub(crate) fn spotify_pids() -> Vec<u32> {
    use windows_sys::Win32::Foundation::CloseHandle;
    use windows_sys::Win32::System::Diagnostics::ToolHelp::*;
    let mut out = Vec::new();
    unsafe {
        let snap = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0);
        if snap as isize == -1 { return out; }
        let mut e: PROCESSENTRY32W = std::mem::zeroed();
        e.dwSize = std::mem::size_of::<PROCESSENTRY32W>() as u32;
        let mut ok = Process32FirstW(snap, &mut e) != 0;
        while ok {
            let n = e.szExeFile.iter().position(|&c| c == 0).unwrap_or(e.szExeFile.len());
            if String::from_utf16_lossy(&e.szExeFile[..n]).eq_ignore_ascii_case("Spotify.exe") { out.push(e.th32ProcessID); }
            ok = Process32NextW(snap, &mut e) != 0;
        }
        CloseHandle(snap);
    }
    out
}

/// Every audio session of a Spotify process on every active output device.
pub(crate) unsafe fn spotify_sessions() -> Vec<ISimpleAudioVolume> {
    let pids = spotify_pids();
    let mut out = Vec::new();
    if pids.is_empty() { return out; }
    let Ok(en) = CoCreateInstance::<_, IMMDeviceEnumerator>(&MMDeviceEnumerator, None, CLSCTX_ALL) else { return out };
    let Ok(col) = en.EnumAudioEndpoints(eRender, DEVICE_STATE_ACTIVE) else { return out };
    for i in 0..col.GetCount().unwrap_or(0) {
        let Ok(dev) = col.Item(i) else { continue };
        let Ok(mgr) = dev.Activate::<IAudioSessionManager2>(CLSCTX_ALL, None) else { continue };
        let Ok(se) = mgr.GetSessionEnumerator() else { continue };
        for j in 0..se.GetCount().unwrap_or(0) {
            let Ok(c) = se.GetSession(j) else { continue };
            let Ok(c2) = c.cast::<IAudioSessionControl2>() else { continue };
            if !pids.contains(&c2.GetProcessId().unwrap_or(0)) { continue; }
            if let Ok(v) = c.cast::<ISimpleAudioVolume>() { out.push(v); }
        }
    }
    out
}

/// Spotify's volume while it plays through the game. Owned by the link thread.
pub struct SpotifyVolume {
    /// the volume (and Spotify's own mute) to put back, saved when we first lowered it; None = we have not lowered it
    saved: Option<(f32, bool)>,
    restore_due: Option<Instant>,
    last_check: Option<Instant>,
    /// Spotify goes on playing on the PC when the game exits (link.rs: it was playing before the station took it and
    /// pause_on_start = false), else it is paused when the game window closes (close.rs); `written`: what the volume
    /// file says now.
    hand_back: bool,
    written: bool,
}

impl SpotifyVolume {
    /// Start of the link thread: a volume left low by a crash is put back.
    pub fn new() -> Self {
        let mut s = SpotifyVolume { saved: None, restore_due: None, last_check: None, hand_back: false, written: false };
        let lock = FileLock::take();
        // no lock: another game process is at the file right now; it stays its job
        if let (Some(_), Ok(t)) = (&lock, std::fs::read_to_string(vol_file())) {
            let (v, m) = parse_saved(&t);
            s.saved = Some((v, m));
            log(&format!("inject: Spotify volume was left lowered (the game ended without putting it back); putting back {v:.2}"));
            // take the file over (our pid): it stays until the volume is back
            let _ = std::fs::write(vol_file(), saved_line(v, m, false));
        }
        drop(lock);
        if s.saved.is_some() { s.restore_now(); }
        s
    }

    /// Called every link tick: `on` = our station plays and the hook is in; `grace` = the player just left it and
    /// Spotify keeps playing (link.rs GRACE): stay lowered and keep the ring filled, so coming back is instant;
    /// `playing` = Spotify was playing at the last look (decides how long the volume ramp is waited out);
    /// `hand_back` = if the game exits now, Spotify goes on playing on the PC (else it is paused first, close.rs).
    pub fn tick(&mut self, on: bool, grace: bool, playing: bool, hand_back: bool) {
        self.hand_back = hand_back;
        let closing = crate::close::closing();
        if let Some((v, m)) = self.saved {
            // not while the game closes: close.rs may just have put the volume back and removed the file
            if self.written != hand_back && !closing {
                if let Some(_lock) = FileLock::take() {
                    if std::fs::write(vol_file(), saved_line(v, m, hand_back)).is_ok() { self.written = hand_back; }
                }
            }
        }
        if on {
            self.restore_due = None;
            // (re)lower every 2 s at most: Spotify makes its session when it starts playing, and a user may raise it
            if self.last_check.map(|t| t.elapsed() < Duration::from_secs(2)).unwrap_or(false) && FEED.load(Ordering::Relaxed) { return; }
            self.last_check = Some(Instant::now());
            unsafe { self.lower(playing); }
        } else if grace && self.saved.is_some() {
            self.restore_due = None; // no wave player of ours runs, the ring just keeps the latest audio
            // still lowered every 2 s at most, as while ours plays: with continuous_playback this lasts as long as the
            // player is away, and a new Spotify session (another device) or a raised mixer slider would be heard
            if self.last_check.map_or(true, |t| t.elapsed() >= Duration::from_secs(2)) {
                self.last_check = Some(Instant::now());
                unsafe { self.lower(playing); }
            }
        } else {
            if FEED.swap(false, Ordering::SeqCst) { log("inject: feeding off"); }
            if self.saved.is_some() {
                // after the link paused Spotify, so its full-volume tail is not heard (while the game closes, close.rs
                // has done it by then: this only finds it done and forgets the saved volume)
                let due = *self.restore_due.get_or_insert_with(|| Instant::now() + Duration::from_millis(600));
                if Instant::now() >= due { self.restore_now(); }
            }
        }
    }

    unsafe fn lower(&mut self, playing: bool) {
        // one volume change at a time, and none down once the game is closing (close.rs puts it back on its own thread)
        let _ops = vol_ops();
        // LOWERING before the closing() check, and close.rs's hold() notes the close before it reads LOWERING: either
        // this sees the close and lowers nothing, or the close is held until close.rs's thread (waiting for VOL_OPS)
        // has put back what this lowers
        LOWERING.store(true, Ordering::SeqCst);
        struct Lowering;
        impl Drop for Lowering { fn drop(&mut self) { LOWERING.store(false, Ordering::SeqCst); } }
        let _lowering = Lowering;
        if crate::close::closing() { return; }
        let sess = spotify_sessions();
        if sess.is_empty() { return; }
        let mut changed = false;
        for v in &sess {
            let Ok(cur) = v.GetMasterVolume() else { continue };
            // muted (in the volume mixer) silences the capture too: unmute while we play, mute again after
            let Ok(muted) = v.GetMute().map(|b| b.as_bool()) else { continue };
            if cur > V_LOW * 1.5 || muted {
                if self.saved.is_none() {
                    // never lower without the recovery file: no lock now, try again at the next tick
                    let Some(_lock) = FileLock::take() else { return };
                    let keep = cur;
                    // no file = nothing could put the volume back after the game exits: then do not lower at all
                    if let Err(e) = std::fs::write(vol_file(), saved_line(keep, muted, self.hand_back)) {
                        if !WRITE_WARNED.swap(true, Ordering::Relaxed) { log(&format!("inject: cannot write the volume file ({e}); Spotify is not lowered")); }
                        return;
                    }
                    self.written = self.hand_back;
                    self.saved = Some((keep, muted));
                } else if let Some((v, m)) = self.saved.filter(|_| !vol_file().exists()) {
                    // the file is gone but the volume is up again (close.rs put it back at a close the game got
                    // through, before this thread could): the same rule, never lowered without the file
                    let Some(_lock) = FileLock::take() else { return };
                    if std::fs::write(vol_file(), saved_line(v, m, self.hand_back)).is_err() { return; }
                    self.written = self.hand_back;
                }
            }
            if cur > V_LOW * 1.5 || muted {
                if v.SetMasterVolume(V_LOW, std::ptr::null()).is_err() { continue; }
                changed = true;
            }
            if muted && v.SetMute(false, std::ptr::null()).is_ok() { changed = true; }
        }
        if changed {
            let hold = if playing { HOLD } else { HOLD_PAUSED };
            HOLD_UNTIL.store((crate::beat::now_s() + hold.as_secs_f64()).to_bits(), Ordering::SeqCst);
            log(&format!("inject: Spotify lowered to {V_LOW} (was {:.2}); its audio goes through the game", self.saved.map_or(1.0, |s| s.0)));
            VOL_EVENT.store(1, Ordering::Relaxed);
            VOL_GEN.fetch_add(1, Ordering::Relaxed);
        }
        COMP.store((1.0 / V_LOW).to_bits(), Ordering::SeqCst);
        if !FEED.swap(true, Ordering::SeqCst) { log("inject: feeding on"); }
    }

    fn restore_now(&mut self) {
        let _ops = vol_ops();
        FEED.store(false, Ordering::SeqCst);
        COMP.store(1f32.to_bits(), Ordering::SeqCst);
        let (v, muted) = self.saved.unwrap_or((1.0, false));
        let sess = unsafe { spotify_sessions() };
        let lock = FileLock::take();
        // Spotify closed (or no session yet): Windows keeps the low volume for it. Or a call failed, or no lock. Either
        // way: keep the file and try again in 5 s
        if lock.is_none() || sess.is_empty() || !unsafe { put_back(&sess, v, muted) } {
            self.restore_due = Some(Instant::now() + Duration::from_secs(5));
            return;
        }
        self.saved = None;
        let _ = std::fs::remove_file(vol_file());
        drop(lock);
        self.restore_due = None;
        log(&format!("inject: Spotify volume back to {v:.2}{} ({} sessions)", if muted { ", muted" } else { "" }, sess.len()));
        VOL_EVENT.store(2, Ordering::Relaxed);
        VOL_GEN.fetch_add(1, Ordering::Relaxed);
    }

    /// Link thread exit (unload): put the volume back now.
    pub fn shutdown(&mut self) {
        FEED.store(false, Ordering::SeqCst);
        if self.saved.is_some() { self.restore_now(); }
    }
}

impl Drop for SpotifyVolume {
    /// A panic in the link thread (lib.rs log_panics) unwinds past link.rs's shutdown(): put the volume back here, or
    /// Spotify stays at -80 dB until the game window closes (close.rs) or the next game start. COM is still up on the
    /// thread then.
    /// A failed put-back (Spotify between sessions, an audio device change, the file lock busy) is normally tried
    /// again by the next link tick; none comes now, so it is tried here a few more times first.
    fn drop(&mut self) {
        if !std::thread::panicking() { return; }
        self.shutdown();
        for _ in 0..4 {
            if self.saved.is_none() { return; }
            std::thread::sleep(Duration::from_secs(1));
            self.restore_now();
        }
        if self.saved.is_some() { log("inject: Spotify volume not put back; closing the game window or the next game start does it (vi_radio_spotify_volume.txt has it)"); }
    }
}

/// A named mutex (`Local\vi_radio_volume_file`) shared by every game process with this DLL, held around each read,
/// write and delete of the volume file (and the restore that goes with a delete), so no one sees a half-written file
/// or restores between another's check and write. Anything outside the game that handles the file (a launch script)
/// can take it too. None after 3 s or on an error: the caller skips the file step and tries again later (a timeout is
/// no ownership).
struct FileLock(windows_sys::Win32::Foundation::HANDLE);
impl FileLock {
    fn take() -> Option<FileLock> {
        use windows_sys::Win32::Foundation::{CloseHandle, WAIT_ABANDONED, WAIT_OBJECT_0};
        use windows_sys::Win32::System::Threading::{CreateMutexW, WaitForSingleObject};
        let name: Vec<u16> = "Local\\vi_radio_volume_file".encode_utf16().chain(Some(0)).collect();
        unsafe {
            let h = CreateMutexW(std::ptr::null(), 0, name.as_ptr());
            if h.is_null() { return None; }
            match WaitForSingleObject(h, 3000) {
                WAIT_OBJECT_0 | WAIT_ABANDONED => Some(FileLock(h)),
                _ => { CloseHandle(h); None }
            }
        }
    }
}
impl Drop for FileLock {
    fn drop(&mut self) {
        unsafe { windows_sys::Win32::System::Threading::ReleaseMutex(self.0); windows_sys::Win32::Foundation::CloseHandle(self.0); }
    }
}

/// The volume file, vi_radio_spotify_volume.txt next to the DLL: one line, no line end,
/// "<volume>[ muted] pid=<game pid>[ handback]", fields separated by one space.
/// - It is there only while Spotify is lowered by us: written (the whole file, over any old one) just before Spotify's
///   audio sessions are first set to V_LOW, deleted right after they are put back. A file with no game running means
///   the game ended without putting the volume back.
/// - `<volume>`: what Spotify's session volume was (ISimpleAudioVolume master volume, 0 to 1), as Rust prints an f32:
///   the shortest decimal that reads back the same ("1", "0.42", "0.00016"), no exponent in this range. A reader takes
///   anything that is not a number from 0 to 1 as 1 (parse_saved).
/// - `muted`: Spotify was muted in the volume mixer before we unmuted it (the mute silences the capture): mute it again.
/// - `pid`: the game process that owns the file (decimal). A game leaves a file alone that another pid owns while it
///   closes; at its start it takes any file over (rewrites it with its own pid) and puts the volume back.
/// - `handback`: Spotify was playing before the station took it and pause_on_start = false: leave it playing. Without
///   it, Spotify is still playing for the station: pause it, or it is heard on the PC at its full volume.
/// To put the volume back (put_back): on every audio session of a Spotify.exe process, on every active output device,
/// set the mute if `muted`, and set the master volume to `<volume>` only where it is still at most V_LOW * 1.5 (a
/// session the user raised meanwhile is left alone); then delete the file. With no such session (Spotify closed)
/// nothing can be set: Windows keeps the low volume for Spotify's next session, so the file stays until then.
/// Files without a pid (older builds) are read too.
fn saved_line(v: f32, muted: bool, hand_back: bool) -> String {
    format!("{v}{} pid={}{}", if muted { " muted" } else { "" }, std::process::id(), if hand_back { " handback" } else { "" })
}
fn saved_hand_back(t: &str) -> bool { t.split_whitespace().any(|x| x == "handback") }
fn saved_owner(t: &str) -> Option<u32> {
    t.split_whitespace().find_map(|x| x.strip_prefix("pid=")).and_then(|x| x.parse().ok())
}
fn parse_saved(t: &str) -> (f32, bool) {
    let mut it = t.split_whitespace();
    let v = it.next().and_then(|x| x.parse::<f32>().ok()).filter(|v| *v >= 0.0 && *v <= 1.0).unwrap_or(1.0);
    (v, it.next() == Some("muted"))
}

#[cfg(test)]
mod tests {
    use super::{parse_saved, saved_hand_back, saved_owner};

    #[test]
    fn overlap_episodes_are_logged() {
        use super::*;
        let reg = |wp: usize, h: f32, pk: f32| {
            let i = TICK_N.fetch_add(1, Ordering::Relaxed) as usize;
            if i < 2 { TICK_WP[i].store(wp, Ordering::Relaxed); TICK_H[i].store(h.to_bits(), Ordering::Relaxed); TICK_PK[i].store(pk.to_bits(), Ordering::Relaxed); }
        };
        unsafe {
            close_tick(100); reg(1, 2.67, 0.5);                    // one wave player
            close_tick(101); reg(1, 2.67, 0.01); reg(2, 2.16, 0.6); // the carrier's next song starts
            close_tick(102); reg(1, 2.67, 0.0); reg(2, 2.16, 0.7);
            close_tick(103); reg(2, 2.16, 0.7);                    // the new song alone
            close_tick(104); reg(2, 2.16, 0.7);
            let s = take_overlap().unwrap();
            assert!(s.starts_with("2 wave players of the station for 2 ticks (0.01 s): different songs, headroom +2.67 / +2.16 dB, the game's own peak 0.010 / 0.700; the second played on"), "{s}");
            // the outgoing song (1) got silence from the episode's second tick on (the first is only known after it)
            assert!(s.ends_with("; the outgoing one got silence in 1 of them"), "{s}");
            assert_eq!(MUTE_WP.load(Ordering::Relaxed), 0, "the new song alone: nobody silenced");
            assert_eq!(SOLO_WP.load(Ordering::Relaxed), 2);
            assert!(take_overlap().is_none());
            // the same song twice (another radio), then nothing of ours for a while
            close_tick(105); reg(2, 2.16, 0.7); reg(3, 2.16, 0.2);
            close_tick(106);
            close_tick(300);
            let s = take_overlap().unwrap();
            assert!(s.contains("for 1 ticks") && s.contains("the same song") && s.ends_with("none of ours after it"), "{s}");
            assert_eq!(SOLO_WP.load(Ordering::Relaxed), 0, "nothing of ours in between: no wave player from before");
            // the new song alone for one tick, then nothing of ours for a while: it still played on
            close_tick(400); reg(4, 1.0, 0.1); reg(5, -1.0, 0.3);
            close_tick(401); reg(5, -1.0, 0.3);
            close_tick(600);
            let s = take_overlap().unwrap();
            assert!(s.ends_with("the second played on"), "{s}");
            assert!(take_overlap().is_none());
        }
    }

    #[test]
    fn peak_gate_lets_loud_songs_through_and_holds_a_wrong_volume() {
        use super::{too_loud, V_LOW};
        let comp = 1.0 / V_LOW;
        // what the capture sees of a song peaking at `peak` (full scale = 1) while Spotify's session is at `vol`
        let packet = |peak: f32, vol: f32| vec![0.1 * vol, -peak * vol, 0.3 * vol, 0.2 * vol];
        assert!(!too_loud(&packet(1.0, V_LOW), comp), "a song at full scale");
        assert!(!too_loud(&packet(3.0, V_LOW), comp), "normalization off, equalizer up (#32): +9.5 dB peaks");
        assert!(!too_loud(&packet(7.9, V_LOW), comp), "up to +18 dB");
        assert!(too_loud(&packet(0.5, 0.01), comp), "Spotify raised to 1% in the mixer: +40 dB, even a quiet song");
        assert!(too_loud(&packet(1.0, 0.002), comp), "Windows still ramping down from full volume");
        assert!(too_loud(&packet(0.3, 1.0), comp), "Spotify back at full volume under the x10000 gain");
        assert!(!too_loud(&[0.0; 8], comp), "silence");
    }

    #[test]
    fn only_the_carriers_outgoing_song_is_silenced() {
        use super::outgoing;
        let (a, b) = (2.67f32.to_bits(), 2.16f32.to_bits());
        assert_eq!(outgoing(2, [1, 2], [a, b], 1, false), 1, "the next song started: the one from before goes quiet");
        assert_eq!(outgoing(2, [2, 1], [b, a], 1, false), 1, "whatever order they ran in");
        assert_eq!(outgoing(2, [1, 2], [a, a], 1, false), 0, "the same song: another radio of the station keeps ours");
        assert_eq!(outgoing(2, [1, 2], [a, b], 3, false), 0, "neither was playing before (tuned in to two at once)");
        assert_eq!(outgoing(2, [1, 2], [a, b], 0, false), 0, "nothing known from before");
        assert_eq!(outgoing(2, [1, 2], [a, b], 1, true), 0, "nothing of ours in between: not the tick before");
        assert_eq!(outgoing(3, [1, 2], [a, b], 1, false), 0, "three of ours: keep all");
        assert_eq!(outgoing(1, [1, 0], [a, 0], 1, false), 0, "one alone");
        assert_eq!(outgoing(2, [1, 1], [a, b], 1, false), 0, "one wave player twice");
        assert_eq!(outgoing(2, [1, 2], [f32::NAN.to_bits(), b], 1, false), 0, "not a headroom");
        assert_eq!(outgoing(2, [1, 2], [a, 99f32.to_bits()], 1, false), 0, "not a headroom");
    }

    #[test]
    fn saved_volume_legacy_and_muted() {
        assert_eq!(parse_saved("0.42\r\n"), (0.42, false));
        assert_eq!(parse_saved("0.00016"), (0.00016, false));
        assert_eq!(parse_saved("0 muted"), (0.0, true));
        assert_eq!(parse_saved("0.0001 muted"), (0.0001, true));
        assert_eq!(parse_saved("0.42 muted"), (0.42, true));
        for invalid in ["NaN", "inf", "-0.1", "1.1", ""] {
            assert_eq!(parse_saved(invalid), (1.0, false));
        }
        assert_eq!(parse_saved("0.42 pid=1234"), (0.42, false));
        assert_eq!(parse_saved("0 muted pid=1234\r\n"), (0.0, true));
        assert_eq!(saved_owner("0 muted pid=1234\r\n"), Some(1234));
        assert_eq!(saved_owner("0.42 pid=77"), Some(77));
        assert_eq!(saved_owner("0.42 muted"), None);
        assert_eq!(saved_owner("0.42 pid=x"), None);
        assert_eq!(parse_saved("0.42 muted pid=77 handback"), (0.42, true));
        assert_eq!(saved_owner("0.42 muted pid=77 handback"), Some(77));
        assert!(saved_hand_back("0.42 pid=77 handback\r\n"));
        assert!(!saved_hand_back("0.42 muted pid=77"));
        assert!(!saved_hand_back("0.42"));
    }
}

/// Put Spotify's sessions back: volume `v` on those still at our low level, and the mute it had. False if a call
/// failed (then the caller keeps the volume file and tries again).
unsafe fn put_back(sess: &[ISimpleAudioVolume], v: f32, muted: bool) -> bool {
    let mut ok = true;
    for s in sess {
        if muted && s.SetMute(true, std::ptr::null()).is_err() { ok = false; continue; }
        match s.GetMasterVolume() {
            Ok(cur) => { if cur <= V_LOW * 1.5 && s.SetMasterVolume(v, std::ptr::null()).is_err() { ok = false; } }
            Err(_) => { ok = false; }
        }
    }
    ok
}

// ---- the game is closing (close.rs): Spotify's volume back before the process ends ----
//
// A game exit runs none of our code: the runtime ends the process (TerminateProcess; an ExitProcess would end our
// threads first), and Windows keeps the per-app volume, so Spotify would stay at -80 dB until the next game start.
// close.rs notices the game window being closed, before the runtime does, and calls restore_on_close on its own thread.
// What that cannot cover is left to the volume file (saved_line).

static WRITE_WARNED: AtomicBool = AtomicBool::new(false);

/// Lowering, each put-back and the restore at a close, one at a time (the link thread and close.rs's thread).
static VOL_OPS: std::sync::Mutex<()> = std::sync::Mutex::new(());
fn vol_ops() -> std::sync::MutexGuard<'static, ()> { VOL_OPS.lock().unwrap_or_else(|p| p.into_inner()) }

/// Spotify is lowered by us as far as the volume file says (close.rs's hold: is there anything to wait for).
pub(crate) fn lowered() -> bool { vol_file().exists() }
/// SpotifyVolume::lower is running (it may be about to write the volume file and lower Spotify).
static LOWERING: AtomicBool = AtomicBool::new(false);
pub(crate) fn lowering() -> bool { LOWERING.load(Ordering::SeqCst) }

/// How long a closing game waits for Spotify's pause before it puts the volume back anyway (it takes a few milliseconds):
/// a Spotify left at -80 dB is worse than one heard for a moment. First: the close is held back meanwhile (close.rs).
/// Second: it is not (the window went without a message), and the process may have under 0.1 s left.
const PAUSE_HELD: Duration = Duration::from_millis(500);
const PAUSE_UNHELD: Duration = Duration::from_millis(40);
/// Spotify is still heard for about 0.35 s after it was paused (measured on its audio session, 2026-12-19).
const PAUSE_TAIL: Duration = Duration::from_millis(450);

/// close.rs's thread (COM is up on it), the game window is being closed: if the volume file is there and ours, Spotify
/// is lowered: put it back now. Spotify still playing for the station (no "handback" in the file) is paused first and,
/// with the close held back (`held`), its last sound waited for, or it would be heard on the PC at its full volume.
/// True = that pause did not get through in time. The link thread finds the volume back (SpotifyVolume::tick) and forgets
/// the saved one; while close::closing() it lowers nothing.
pub(crate) fn restore_on_close(held: bool) -> bool {
    let _ops = vol_ops();
    let Some(lock) = FileLock::take() else { return false };
    let Ok(t) = std::fs::read_to_string(vol_file()) else { return false }; // not lowered: nothing to do
    if saved_owner(&t).is_some_and(|o| o != std::process::id()) { return false; } // another game's, see saved_line
    let t0 = Instant::now();
    let hand_back = saved_hand_back(&t);
    let pause = if hand_back { Some(false) } else { pause_playing_spotify(if held { PAUSE_HELD } else { PAUSE_UNHELD }) };
    // also when it was not playing: the link thread, which sees closing() too, may have paused it just before
    if held && !hand_back && pause.is_some() { std::thread::sleep(PAUSE_TAIL); }
    FEED.store(false, Ordering::SeqCst);
    COMP.store(1f32.to_bits(), Ordering::SeqCst);
    let (v, muted) = parse_saved(&t);
    let sess = unsafe { spotify_sessions() };
    let ok = !sess.is_empty() && unsafe { put_back(&sess, v, muted) };
    if ok { let _ = std::fs::remove_file(vol_file()); }
    drop(lock);
    let ms = t0.elapsed().as_millis();
    if ok {
        log(&format!("close: the game window is closing with Spotify lowered; volume back to {v:.2}{} ({} sessions, {ms} ms)",
            if muted { ", muted" } else { "" }, sess.len()));
    } else {
        log(&format!("close: the game window is closing with Spotify lowered, and its volume could not be put back ({}); \
                      vi_radio_spotify_volume.txt stays for the next game start",
            if sess.is_empty() { "Spotify has no audio session" } else { "a call failed" }));
    }
    pause.is_none()
}

/// The game is closing (close.rs's thread): pause Spotify if it is playing (the media session, as link.rs does), waiting
/// `limit` at most in all. Some(true) = paused, Some(false) = it was not playing (or refused), None = no answer in time,
/// or a call failed.
pub(crate) fn pause_playing_spotify(limit: Duration) -> Option<bool> {
    use windows::Media::Control::{GlobalSystemMediaTransportControlsSessionManager as Manager,
                                  GlobalSystemMediaTransportControlsSessionPlaybackStatus as Status};
    let t0 = Instant::now();
    // the operation's status: 0 = still running (Started)
    let done = |status: &dyn Fn() -> windows::core::Result<i32>| -> bool {
        while status().map_or(false, |s| s == 0) {
            if t0.elapsed() > limit { return false; }
            std::thread::sleep(Duration::from_millis(1));
        }
        true
    };
    let r = (|| -> windows::core::Result<Option<bool>> {
        let op = Manager::RequestAsync()?;
        if !done(&|| op.Status().map(|s| s.0)) { return Ok(None); }
        let sessions = op.GetResults()?.GetSessions()?;
        for i in 0..sessions.Size()? {
            let s = sessions.GetAt(i)?;
            if !s.SourceAppUserModelId().map(|id| id.to_string().to_lowercase().contains("spotify")).unwrap_or(false) { continue; }
            if s.GetPlaybackInfo()?.PlaybackStatus()? != Status::Playing { return Ok(Some(false)); }
            let op = s.TryPauseAsync()?;
            if !done(&|| op.Status().map(|s| s.0)) { return Ok(None); }
            return op.GetResults().map(Some);
        }
        Ok(Some(false))
    })();
    match r {
        Ok(Some(paused)) => {
            if paused { log(&format!("close: Spotify was still playing for the station; paused ({} ms)", t0.elapsed().as_millis())); }
            Some(paused)
        }
        Ok(None) => { log(&format!("close: Spotify did not answer within {} ms; not paused", limit.as_millis())); None }
        Err(e) => { log(&format!("close: pausing Spotify failed: {e}")); None }
    }
}

// Single producer: local_player. The game mixer remains the sole reader.
pub(crate) fn local_enable(on: bool) { FEED.store(on, Ordering::SeqCst); }
pub(crate) fn local_space() -> usize {
    let queued = W.load(Ordering::Acquire).wrapping_sub(R.load(Ordering::Acquire));
    5760u32.saturating_sub(queued) as usize
}
pub(crate) fn local_push(data: &[f32]) {
    if !feeding() { return; }
    let mut w = W.load(Ordering::Relaxed);
    for pair in data.chunks_exact(2).take(local_space()) {
        let at = (w as usize & (NFR - 1)) * 2;
        RING[at].store(pair[0].to_bits(), Ordering::Relaxed);
        RING[at+1].store(pair[1].to_bits(), Ordering::Relaxed);
        w = w.wrapping_add(1);
    }
    W.store(w, Ordering::Release);
}

pub(crate) fn local_select(clone: usize) {
    FEED.store(false, Ordering::SeqCst);
    LOCAL_RESET.store(true, Ordering::Release);
    LOCAL_SELECTED.store(clone, Ordering::Release);
}
pub(crate) fn local_ready() -> bool { !LOCAL_RESET.load(Ordering::Acquire) }
