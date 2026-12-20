//! Step 4: song title and artist on the radio wheel for our station, and the station's own name.
//!
//! The wheel's script asks two natives for the playing song's text keys. Their helpers (title image+0x4c0bbd0, artist
//! image+0x4c0bd00, both `(16-byte entity handle*) -> u32 key`) resolve the entity's station, its current track and the
//! track's text ID, and return joaat("<id>s") / joaat("<id>a"), or 0 with no track. Our station has no track, so they
//! return 0 for it. Two detours:
//! - the helpers: when the player's car radio is tuned to our clone (emitter+0x1c0, as the helpers read it), answer
//!   our own keys, whatever the game's answer (item 3 gives the clone a carrier song with a name of its own);
//! - the text lookup (image+0x37580d0 `(ctx, key, flag, out) -> text object`): for our keys, our text objects
//!   {the game's text vtable, char* to our buffer}; `out` (a text-block reference) is left as it is. Every text object
//!   the lookup returned in a dev session (296 keys, 2026-12-14) had the one vtable at image+0x6501a20; its first
//!   entry is checked before use. Our station name's key (setup::NAME_KEY, the text key in our wheel row) is answered
//!   too: the wheel and the tune-in banner both fetch the station name through this lookup (textlog, 2026-12-13).
//! The wheel fetches a song's text only when the key changes (a fixed key showed the first song forever, 2026-12-08),
//! so each song gets its own key: base + (generation % 64). tools/radio_link.py bumps the u32 generation at data+0x40
//! after writing new text; the lookup accepts all 64 keys of each range (old keys the UI still holds resolve too).
//! Every detour is a plain `jmp` into a Rust function (no stub frames), and the original runs through a trampoline of
//! its own displaced prologue, so stack walks and exceptions see only real frames. Another mod may hook the text lookup
//! first (VISE's core does, issues #8/#10): ours then goes in front of its hook (hook::detour). If a hook cannot go in
//! at all, the station still plays (lib.rs starts the link anyway), only without the song's name.
use crate::game::*;
use crate::{hook, log};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;
use windows_sys::Win32::System::Memory::{VirtualAlloc, MEM_COMMIT, MEM_RESERVE, PAGE_READWRITE};

pub const FN_TITLE_KEY: usize = 0x4c0bbd0;
pub const FN_ARTIST_KEY: usize = 0x4c0bd00;
/// The helpers' key functions, `(u32* out, stream)`: the key of the stream's song into *out (0 with no song). Each is
/// called only by its helper, after the helper found the radio's station and picked a stream from that station's own
/// list. Hooked so a radio in the world tuned to our station (a held one, the house radio) shows our song too: the
/// helpers' own hook knows only the player's car radio (ours_tuned).
pub const FN_TITLE_STREAM_KEY: usize = 0x4c0bc70;
pub const FN_ARTIST_STREAM_KEY: usize = 0x4c0bda0;
pub(crate) const PRO_STREAM_KEY: [u8; 6] = [0x56, 0x57, 0x48, 0x83, 0xec, 0x38]; // push rsi; push rdi; sub rsp, 0x38
pub const FN_TEXT_RESOLVE: usize = 0x37580d0;
pub(crate) const PRO_KEY: [u8; 5] = [0x56, 0x48, 0x83, 0xec, 0x50];             // push rsi; sub rsp, 0x50
pub(crate) const PRO_RESOLVE: [u8; 6] = [0x41, 0x57, 0x41, 0x56, 0x41, 0x55];   // push r15; push r14; push r13
pub const BUF_MAX: usize = 0x200;
/// The game's text object vtable, and where its first entry points (both image offsets): the build check for it.
const VT_TEXT: usize = 0x6501a20;
const VT_TEXT_FIRST: usize = 0x3756740;
const GEN_OFF: usize = 0x40;     // u32 song generation in the data page, bumped by radio_link
const NKEYS: u32 = 64;

pub fn joaat(s: &str) -> u32 {
    let mut h: u32 = 0;
    for c in s.bytes() { h = h.wrapping_add(c.to_ascii_lowercase() as u32); h = h.wrapping_add(h << 10); h ^= h >> 6; }
    h = h.wrapping_add(h << 3); h ^= h >> 11; h.wrapping_add(h << 15)
}

static TITLE_KEY: AtomicUsize = AtomicUsize::new(0);
static ARTIST_KEY: AtomicUsize = AtomicUsize::new(0);
static TITLE_OBJ: AtomicUsize = AtomicUsize::new(0);
static ARTIST_OBJ: AtomicUsize = AtomicUsize::new(0);
static NAME_OBJ: AtomicUsize = AtomicUsize::new(0);
static EXTRA_NAME_OBJ: [AtomicUsize; crate::setup::MAX_EXTRA] = [const { AtomicUsize::new(0) }; crate::setup::MAX_EXTRA];
/// The template station's name key (its wheel row's text key; set by setup::install_row): see resolve_hook.
pub static MODEL_NAME_KEY: AtomicU32 = AtomicU32::new(0);
pub static TITLE_BUF: AtomicUsize = AtomicUsize::new(0);
pub static ARTIST_BUF: AtomicUsize = AtomicUsize::new(0);
static ORIG_TITLE: AtomicUsize = AtomicUsize::new(0);
static ORIG_ARTIST: AtomicUsize = AtomicUsize::new(0);
static ORIG_TITLE_STREAM: AtomicUsize = AtomicUsize::new(0);
static ORIG_ARTIST_STREAM: AtomicUsize = AtomicUsize::new(0);
/// Our station's stream list was found moved (ours_stream, in a hook): logged by report(), from the link thread.
static LIST_MOVED: AtomicBool = AtomicBool::new(false);
static LIST_MOVED_SAID: AtomicBool = AtomicBool::new(false);
/// The station the last song-name query was about, from the title key function (run only by the title helper, which the
/// game runs for the radio whose wheel is open, or whose song shows): `count << 2 | in_car << 1 | ours`, ours = 1 for our
/// station's stream, in_car = 1 when the player's radio was on (in a car, where the lookups run for every station the
/// wheel passes and the car's radio says which station it is on; noted here, as it happens, so a delayed link tick after
/// the player got out can't count it). link.rs takes it each tick: a radio in the world whose wheel shows our station
/// (the house radio the player tunes, #18) counts as the player's own radio, as the car radio does.
pub static WHEEL: AtomicU64 = AtomicU64::new(0);
static ORIG_RESOLVE: AtomicUsize = AtomicUsize::new(0);
static PATCHES: Mutex<Vec<(usize, Vec<u8>, Vec<u8>)>> = Mutex::new(Vec::new());
static GEN: AtomicUsize = AtomicUsize::new(0);
static NAME_IN: AtomicBool = AtomicBool::new(false);

unsafe fn gen() -> u32 { let g = GEN.load(Ordering::Relaxed); if g == 0 { 0 } else { std::ptr::read_volatile(g as *const u32) % NKEYS } }

/// Wheel queries answered with our keys while the emitter was tuned to our station but not yet "playing" (state != 2,
/// a retune): before 2026-12-10 those frames showed the carrier song's own name. Logged by link.rs.
pub static EARLY: AtomicU32 = AtomicU32::new(0);
pub static EARLY_STATE: AtomicU32 = AtomicU32::new(0);

/// Our station is the one the player's car radio is tuned to (driver or passenger), playing or not. The helpers read
/// the station the same way (emitter+0x1c0, no state check: 0x4c0bc3a), so this agrees with them on every frame.
/// player_station() also wants state 2, which a retune leaves for a frame or two: then the carrier's name got through.
unsafe fn ours_tuned() -> bool {
    let image = crate::image_base(); if image == 0 { return false; }
    let r = radio_object(image); if r == 0 { return false; }
    let clone = crate::setup::CLONE.load(Ordering::Relaxed);
    if clone == 0 { return false; }
    let em = player_emitter(image, r);
    if em == 0 { return crate::setup::is_custom(current_station(r)); }
    let ours = crate::setup::is_custom(rq(em + EM_STATION));
    if ours {
        let s = rd(em + EM_STATE);
        if s != 2 { EARLY.fetch_add(1, Ordering::Relaxed); EARLY_STATE.store(s, Ordering::Relaxed); }
    }
    ours
}

// Our keys whenever the player's radio is on our station: with item 3 the station has a carrier song of its own (its
// key is not 0), and that song's name must not show.
unsafe extern "system" fn title_key_hook(handle: usize) -> u32 {
    let f: unsafe extern "system" fn(usize) -> u32 = std::mem::transmute(ORIG_TITLE.load(Ordering::Relaxed));
    let k = f(handle);
    if ours_tuned() { (TITLE_KEY.load(Ordering::Relaxed) as u32).wrapping_add(gen()) } else { k }
}
unsafe extern "system" fn artist_key_hook(handle: usize) -> u32 {
    let f: unsafe extern "system" fn(usize) -> u32 = std::mem::transmute(ORIG_ARTIST.load(Ordering::Relaxed));
    let k = f(handle);
    if ours_tuned() { (ARTIST_KEY.load(Ordering::Relaxed) as u32).wrapping_add(gen()) } else { k }
}
/// Is `stream` one of `st`'s music streams? A station's list: count u32 at +0x14, array of stream pointers at [+0x18],
/// inline at +0x20 (room for 32) as setup makes the clone, unless the game moved it. Pointers are compared, never
/// followed. None: the list is not inline (not walked: a moved array can be freed under us).
pub(crate) unsafe fn inline_list_has(st: usize, stream: usize) -> Option<bool> {
    let n = rd(st + 0x14) as usize;
    if n == 0 { return Some(false); }
    if rq(st + 0x18) != st + 0x20 || n > 32 { return None; }
    Some((0..n).any(|i| rq(st + 0x20 + i * 8) == stream))
}

/// The helpers' station test for any radio: the stream they picked is one of our clone's. Streams belong to one
/// station, so VCRR's (the template's) never match, whatever song it plays.
unsafe fn ours_stream(stream: usize) -> bool {
    let clone = crate::setup::CLONE.load(Ordering::Relaxed);
    if clone == 0 || stream == 0 { return false; }
    match inline_list_has(clone, stream) {
        Some(b) => b,
        None => { LIST_MOVED.store(true, Ordering::Relaxed); false }
    }
}

/// What the hooks saw that goes to the log, logged here on the link thread (link.rs, every 50 ms): a hook runs on a game
/// thread, which a write to the log file would hold up, and could still be in it when the DLL unloads.
pub fn report() {
    if LIST_MOVED.load(Ordering::Relaxed) && !LIST_MOVED_SAID.swap(true, Ordering::Relaxed) {
        log("songs: our station's stream list is not where setup put it; song names on radios in the world fall back to the game's");
    }
}

// The key functions: our keys for our station's streams on any radio, the game's otherwise.
unsafe extern "system" fn title_stream_key_hook(out: *mut u32, stream: usize) {
    let f: unsafe extern "system" fn(*mut u32, usize) = std::mem::transmute(ORIG_TITLE_STREAM.load(Ordering::Relaxed));
    f(out, stream);
    let ours = ours_stream(stream);
    if stream != 0 {
        let image = crate::image_base();
        let r = if image != 0 { radio_object(image) } else { 0 };
        let car = r != 0 && radio_on(r);
        WHEEL.store((((WHEEL.load(Ordering::Relaxed) >> 2) + 1) << 2) | (car as u64) << 1 | ours as u64, Ordering::Relaxed);
    }
    if ours && !out.is_null() { *out = (TITLE_KEY.load(Ordering::Relaxed) as u32).wrapping_add(gen()); }
}
unsafe extern "system" fn artist_stream_key_hook(out: *mut u32, stream: usize) {
    let f: unsafe extern "system" fn(*mut u32, usize) = std::mem::transmute(ORIG_ARTIST_STREAM.load(Ordering::Relaxed));
    f(out, stream);
    let ours = ours_stream(stream);
    if ours && !out.is_null() { *out = (ARTIST_KEY.load(Ordering::Relaxed) as u32).wrapping_add(gen()); }
}

unsafe extern "system" fn resolve_hook(ctx: usize, key: u32, flag: usize, out: usize) -> usize {
    if key == crate::setup::NAME_KEY || crate::setup::EXTRA_NAME_KEYS.contains(&key) {
        let o = if key == crate::setup::NAME_KEY { NAME_OBJ.load(Ordering::Acquire) }
            else { crate::setup::EXTRA_NAME_KEYS.iter().position(|&k| k == key)
                .map_or(0, |i| EXTRA_NAME_OBJ[i].load(Ordering::Acquire)) };
        #[cfg(feature = "dev")] crate::textlog::record(key, o); // research builds: who asks for our name, and when
        if o != 0 {
            // `out`: the asking label's reference to the text block its key was found in. The wheel's label hands its
            // string out only while that block is valid and loaded (image+0x15047c0 -> 0xc3f740), else an empty
            // string, and our text is in no block. The wheel's label comes with no usable block (seen live: ctx and
            // out 0x45a00000000), so the game's lookup searches the loaded ones. So the template station's name (on
            // the wheel, its block loaded) is looked up the game's way into `out` (the game sets the reference and its
            // counts), then ours goes back. Only the reference is taken: the template's text is not used.
            let m = MODEL_NAME_KEY.load(Ordering::Relaxed);
            if out != 0 && m != 0 {
                #[cfg(feature = "dev")] let before = (*(ctx as *const u64), *(out as *const u64));
                let f: unsafe extern "system" fn(usize, u32, usize, usize) -> usize = std::mem::transmute(ORIG_RESOLVE.load(Ordering::Relaxed));
                let mut _r = f(ctx, m, flag, out);
                if _r == 0 {
                    // ctx named one block, without the template's name (the lookup searches only that one, and leaves
                    // `out` released): search them all, the way the wheel's own label goes. A handle whose low word is
                    // 0 is never valid (image+0x53e9ea0), so the lookup takes the game's default: every loaded block.
                    let mut any: u64 = 0;
                    _r = f(&mut any as *mut u64 as usize, m, flag, out);
                }
                #[cfg(feature = "dev")] {
                    static N: AtomicUsize = AtomicUsize::new(0);
                    if N.fetch_add(1, Ordering::Relaxed) < 12 {
                        crate::textlog::note(format!("name block: ctx {:#x} out {:#x} -> out {:#x} (template key {m:#x} found: {})",
                            before.0, before.1, *(out as *const u64), _r != 0));
                    }
                }
            }
            return o;
        }
    }
    if key.wrapping_sub(TITLE_KEY.load(Ordering::Relaxed) as u32) < NKEYS { return TITLE_OBJ.load(Ordering::Relaxed); }
    if key.wrapping_sub(ARTIST_KEY.load(Ordering::Relaxed) as u32) < NKEYS { return ARTIST_OBJ.load(Ordering::Relaxed); }
    let f: unsafe extern "system" fn(usize, u32, usize, usize) -> usize = std::mem::transmute(ORIG_RESOLVE.load(Ordering::Relaxed));
    let r = f(ctx, key, flag, out);
    #[cfg(feature = "dev")] crate::textlog::record(key, r); // research builds: which keys, which text, who asked
    r
}

/// Write `text` into a song buffer (UTF-8, cut to fit, NUL-terminated).
pub unsafe fn write_buf(buf: usize, text: &str) {
    if buf == 0 { return; }
    let mut n = text.len().min(BUF_MAX - 1);
    while !text.is_char_boundary(n) { n -= 1; }
    std::ptr::copy_nonoverlapping(text.as_ptr(), buf as *mut u8, n);
    std::ptr::write_bytes((buf + n) as *mut u8, 0, BUF_MAX - n);
}

/// New song: both texts, then a new generation (fresh keys, so the wheel re-reads them). Called by link.rs.
pub unsafe fn set_song(title: &str, artist: &str) {
    write_buf(TITLE_BUF.load(Ordering::SeqCst), title);
    write_buf(ARTIST_BUF.load(Ordering::SeqCst), artist);
    let g = GEN.load(Ordering::SeqCst);
    if g != 0 { std::ptr::write_volatile(g as *mut u32, std::ptr::read_volatile(g as *const u32).wrapping_add(1)); }
}

/// The hooks and our text objects. `name_buf`: our station name's buffer (the clone page's label). The name works as
/// soon as the text lookup's hook is in, also when the title/artist hooks then fail (Err: no song names).
pub unsafe fn install(image: usize, name_buf: usize) -> Result<(usize, usize, usize), String> {
    if TITLE_BUF.load(Ordering::SeqCst) != 0 { return Ok((TITLE_BUF.load(Ordering::SeqCst), ARTIST_BUF.load(Ordering::SeqCst), GEN.load(Ordering::SeqCst))); }
    if !PATCHES.lock().map(|p| p.is_empty()).unwrap_or(false) { return Err("a failed install left hooks in; not again".into()); }
    let vt = image + VT_TEXT;
    if rq(vt) != image + VT_TEXT_FIRST { return Err(format!("the text vtable at image+{VT_TEXT:#x} is not the expected one (first entry {:#x})", rq(vt))); }
    // data: three text objects {vtable, char*} (+0, +0x10, +0x20), the song generation (+0x40, zeroed by VirtualAlloc),
    // two song buffers
    let data = VirtualAlloc(std::ptr::null(), 0x1000, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE) as usize;
    if data == 0 { return Err("VirtualAlloc failed".into()); }
    let (tobj, aobj, nobj, tbuf, abuf) = (data, data + 0x10, data + 0x20, data + 0x100, data + 0x100 + BUF_MAX);
    std::ptr::write_unaligned(tobj as *mut usize, vt); std::ptr::write_unaligned((tobj + 8) as *mut usize, tbuf);
    std::ptr::write_unaligned(aobj as *mut usize, vt); std::ptr::write_unaligned((aobj + 8) as *mut usize, abuf);
    std::ptr::write_unaligned(nobj as *mut usize, vt); std::ptr::write_unaligned((nobj + 8) as *mut usize, name_buf);
    write_buf(tbuf, "Self Radio"); write_buf(abuf, "");
    TITLE_KEY.store(joaat("vi_radio_song_title") as usize, Ordering::SeqCst);
    ARTIST_KEY.store(joaat("vi_radio_song_artist") as usize, Ordering::SeqCst);
    TITLE_OBJ.store(tobj, Ordering::SeqCst); ARTIST_OBJ.store(aobj, Ordering::SeqCst); GEN.store(data + GEN_OFF, Ordering::SeqCst);
    NAME_OBJ.store(nobj, Ordering::SeqCst);
    // Dedicated immutable text objects and buffers in unused space in the
    // existing allocation. The song buffers end at +0x500.
    for (i, dir) in crate::setup::dirs().iter().skip(1).enumerate() {
        let name = dir.file_name().unwrap_or_default().to_string_lossy();
        let obj = data + 0x50 + i * 0x10;
        let buf = data + 0x500 + i * BUF_MAX;
        std::ptr::write_unaligned(obj as *mut usize, vt);
        std::ptr::write_unaligned((obj + 8) as *mut usize, buf);
        write_buf(buf, &name);
        EXTRA_NAME_OBJ[i].store(obj, Ordering::Release);
    }
    // code: trampolines + thunks within rel32 reach of the image
    let page = hook::near_page(image).ok_or("no free page near the image")?;
    let mut at = page;
    // the text lookup first: our keys must resolve before the helpers (or our wheel row) can hand them out
    hook::detour(&mut at, image + FN_TEXT_RESOLVE, &PRO_RESOLVE, resolve_hook as *const () as usize, false, &ORIG_RESOLVE, &PATCHES)?;
    NAME_IN.store(true, Ordering::SeqCst);
    log(&format!("songs: text lookup hooked; our station name (key {:#010x}) reads {name_buf:#x}", crate::setup::NAME_KEY));
    hook::detour(&mut at, image + FN_TITLE_KEY, &PRO_KEY, title_key_hook as *const () as usize, false, &ORIG_TITLE, &PATCHES)?;
    hook::detour(&mut at, image + FN_ARTIST_KEY, &PRO_KEY, artist_key_hook as *const () as usize, false, &ORIG_ARTIST, &PATCHES)?;
    // radios in the world: optional (without them the car radio still shows our song)
    let world = hook::detour(&mut at, image + FN_TITLE_STREAM_KEY, &PRO_STREAM_KEY, title_stream_key_hook as *const () as usize,
                             false, &ORIG_TITLE_STREAM, &PATCHES)
        .and_then(|_| hook::detour(&mut at, image + FN_ARTIST_STREAM_KEY, &PRO_STREAM_KEY, artist_stream_key_hook as *const () as usize,
                                   false, &ORIG_ARTIST_STREAM, &PATCHES));
    if let Err(e) = world { log(&format!("songs: radios in the world keep the game's song names ({e})")); }
    // only now: a failed install must not count as done (the check at the top)
    TITLE_BUF.store(tbuf, Ordering::SeqCst); ARTIST_BUF.store(abuf, Ordering::SeqCst);
    log(&format!("songs: hooks in (title keys {:#010x}+0..{NKEYS}, artist keys {:#010x}+0..{NKEYS}); buffers title {tbuf:#x} artist {abuf:#x}, generation {:#x}",
        TITLE_KEY.load(Ordering::SeqCst), ARTIST_KEY.load(Ordering::SeqCst), data + GEN_OFF));
    Ok((tbuf, abuf, data + GEN_OFF))
}

/// Our station name resolves (the text lookup's hook is in).
pub fn name_in() -> bool { NAME_IN.load(Ordering::SeqCst) }

/// Restore the patched prologues and give in-flight calls time to leave our code.
pub unsafe fn teardown() {
    let n = hook::undo_detours(&PATCHES);
    NAME_IN.store(false, Ordering::SeqCst);
    log(&format!("songs: {n} hooks removed"));
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Our station name's key is joaat of its name, and none of the song key ranges can hand it out.
    #[test]
    fn our_keys_stay_apart() {
        let name = crate::setup::NAME_KEY;
        assert_eq!(joaat("vi_radio_station_name"), name);
        assert_eq!(joaat("vip_radio_custom"), crate::setup::RC_HASH);
        for base in [joaat("vi_radio_song_title"), joaat("vi_radio_song_artist")] {
            assert!(name.wrapping_sub(base) >= NKEYS, "{base:#x}");
        }
    }
}

#[cfg(test)]
mod stream_list_tests {
    use super::*;

    /// A station's stream list as setup leaves the clone: count at +0x14, array pointer at +0x18 -> inline at +0x20.
    fn station(streams: &[usize], inline: bool) -> Vec<u64> {
        let mut st = vec![0u64; 0x200 / 8];
        let base = st.as_ptr() as usize;
        st[0x10 / 8] = (streams.len() as u64) << 32; // the u32 count at +0x14 (the high half of the qword at +0x10)
        st[0x18 / 8] = if inline { (base + 0x20) as u64 } else { 0x1234_5678 };
        for (i, s) in streams.iter().enumerate() { st[0x20 / 8 + i] = *s as u64; }
        st
    }

    #[test]
    fn inline_list_is_walked_and_a_moved_one_is_not() {
        unsafe {
            let st = station(&[0x1000, 0x2000, 0x3000], true);
            let a = st.as_ptr() as usize;
            assert_eq!(rd(a + 0x14), 3);
            assert_eq!(inline_list_has(a, 0x2000), Some(true));
            assert_eq!(inline_list_has(a, 0x4000), Some(false));
            let empty = station(&[], true);
            assert_eq!(inline_list_has(empty.as_ptr() as usize, 0x2000), Some(false));
            let moved = station(&[0x1000], false);
            assert_eq!(inline_list_has(moved.as_ptr() as usize, 0x1000), None);
            let many: Vec<usize> = (1..=33).map(|i| i * 0x100).collect();
            let mut big = station(&many[..32], true);
            big[0x10 / 8] = 33u64 << 32; // a count past the inline room
            assert_eq!(inline_list_has(big.as_ptr() as usize, 0x100), None);
        }
    }
}
