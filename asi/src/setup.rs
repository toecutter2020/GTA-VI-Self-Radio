//! Step 2: the v1 recipe in-process. Clone an idle wheel station (VCRR by default) into our own page as the "Spotify"
//! station, and give it a wheel row of its own. What the clone's music streams do is silence.rs's and inject.rs's
//! business.
//! The row: the wheel's UI table (radio object +8, rows {u32 hash, u32 text key, u64 icon key, u32, u32}, u16 count at
//! +0x10) is full (count = capacity) and holds no spare row; its two off-wheel rows belong to unlockable stations. The
//! table has one reader (watched 2026-12-14, wheel and save load): the wheel's script native image+0x4bf49f0 ->
//! 0x4c07e20 -> the scan image+0x2462970 `(rows, u16 count, hash, out)`, which copies the row with that hash into `out`
//! or, with none, only sets the text key to a default. We replace that scan (hook::replace) with the same scan plus our
//! row, kept in a page of ours: {our hash, our name key, our icon key}. Nothing of the game's table is written. Without
//! the row (unloaded) the clone shows no name and no icon on the wheel, nothing worse (tested 2026-12-14).
use crate::game::*;
use crate::{hook, log};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Mutex;
use windows_sys::Win32::System::Memory::{VirtualAlloc, MEM_COMMIT, MEM_RESERVE, PAGE_READWRITE};

pub const RC_HASH: u32 = 0xF60CF1EA;   // joaat("vip_radio_custom")
pub const TEMPLATE: u32 = 0xa7e557a1;  // VCRR
pub const NAME_KEY: u32 = 0xdfa218bd;  // joaat("vi_radio_station_name"): our row's text key, answered by songs.rs
pub const ST_SIZE: usize = 0x670; pub const AS_OFF: usize = 0x700; pub const AS_MAX: usize = 0x400; pub const ST_SLOT: usize = 0x61c;
pub const O_TAB: usize = 0x8; pub const O_TAB_CNT: usize = 0x10;
pub const NAME_MAX: usize = 0x100; pub const NAME_OFF: usize = 0xe00; // label buffer inside the clone page (radio_link.py writes it too)
/// The UI table's row scan: its size and the SHA-256 of all its bytes (hook::replace checks every one).
pub const FN_ROW_SCAN: usize = 0x2462970;
const ROW_SCAN_LEN: usize = 57;
const ROW_SCAN_SHA256: [u8; 32] = [
    0x81, 0x87, 0xfc, 0xb2, 0x7a, 0xb6, 0x36, 0x5e, 0xae, 0xa9, 0x49, 0xd1, 0x4f, 0xff, 0x4b, 0x4c,
    0xb2, 0x1c, 0xac, 0x55, 0x91, 0xd4, 0xe3, 0x3e, 0xa7, 0x4e, 0x57, 0x93, 0x1b, 0xc3, 0xbb, 0x34];
/// The text key the scan gives a hash with no row.
const NO_TEXT: u32 = 0xa4cb4487;
const ROW_SIZE: usize = 0x18;

pub const MAX_EXTRA: usize = 5;
pub const EXTRA_NAME_KEYS: [u32; MAX_EXTRA] = [0x8bce7131,0x8bce7132,0x8bce7133,0x8bce7134,0x8bce7135];
pub const EXTRA_HASH: [u32; MAX_EXTRA] = [0x8bce7121,0x8bce7122,0x8bce7123,0x8bce7124,0x8bce7125];
pub static EXTRA: [AtomicUsize; MAX_EXTRA] = [const { AtomicUsize::new(0) }; MAX_EXTRA];
static DIRS: std::sync::OnceLock<Vec<std::path::PathBuf>> = std::sync::OnceLock::new();
pub fn dirs() -> &'static [std::path::PathBuf] {
    DIRS.get_or_init(|| {
        let root = crate::our_dir().join("User Music");
        let _ = std::fs::create_dir_all(&root);
        let mut extra: Vec<_> = std::fs::read_dir(&root).into_iter().flatten().filter_map(Result::ok)
            .filter(|e| e.file_type().map_or(false, |t| t.is_dir()))
            .map(|e| e.path()).filter(|p| std::fs::read_dir(p).into_iter().flatten().filter_map(Result::ok)
                .any(|e| e.path().is_file() && e.path().extension().and_then(|x| x.to_str()).map_or(false, |x| x.eq_ignore_ascii_case("mp3")))).collect();
        extra.sort_by_key(|p| p.file_name().unwrap_or_default().to_string_lossy().to_lowercase());
        if extra.len() > MAX_EXTRA { log("custom station limit reached; extra folders ignored"); }
        extra.truncate(MAX_EXTRA);
        let mut all = vec![root]; all.extend(extra); all
    })
}
pub fn clones() -> impl Iterator<Item=usize> {
    std::iter::once(CLONE.load(Ordering::Acquire)).chain(EXTRA.iter().map(|c| c.load(Ordering::Acquire)))
}
pub static CLONE: AtomicUsize = AtomicUsize::new(0);
/// The template station (VCRR) the clone was made from.
pub static TEMPLATE_AT: AtomicUsize = AtomicUsize::new(0);
/// Our row (in a page of ours, never freed: the wheel copies from it, it never keeps the address, but nothing dangles
/// either way).
static ROW: AtomicUsize = AtomicUsize::new(0);
static ROW_IN: AtomicBool = AtomicBool::new(false);
static PATCHES: Mutex<Vec<(usize, Vec<u8>, Vec<u8>)>> = Mutex::new(Vec::new());

#[inline] unsafe fn wq(a: usize, v: usize) { core::ptr::write_unaligned(a as *mut usize, v) }
#[inline] unsafe fn wd(a: usize, v: u32) { core::ptr::write_unaligned(a as *mut u32, v) }

fn find_in_list(r: usize, hash: u32) -> Option<(usize, usize)> {
    let n = station_count(r) as usize;
    (0..n).map(|i| (i, station_at(r, i))).find(|&(_, s)| s != 0 && station_hash(s) == hash)
}

// ---- read-only readiness checks (loaded by larp at process start from Larp\mods\: wait until these hold) ----

/// The station list is filled and holds our clone, or the template in the layout add_station expects.
pub unsafe fn template_ready(r: usize) -> bool {
    let count = station_count(r) as usize; let wheel = wheel_count(r) as usize;
    if !(100..255).contains(&count) || !(20..=24).contains(&wheel) { return false; }
    if find_in_list(r, RC_HASH).is_some() { return true; }
    match find_in_list(r, TEMPLATE) {
        Some((_, tpl)) => rq(tpl) == tpl && rq(tpl + 0x18) == tpl + 0x20 && rq(tpl + 0x190) == tpl + 0x198
            && rq(tpl + 0x268) == tpl + 0x270 && rq(tpl + ST_ASSET) != 0,
        None => false,
    }
}

/// The wheel's UI table is there, with the template's row (install_row copies its last two fields).
pub unsafe fn ui_ready(r: usize) -> bool {
    let tab = rq(r + O_TAB); let n = (rd(r + O_TAB_CNT) & 0xffff) as usize;
    tab != 0 && (0..n).any(|i| rd(tab + i * ROW_SIZE) == TEMPLATE)
}

/// Clone the template into a fresh page and insert it at the end of the wheel. Returns the clone address.
pub unsafe fn add_station(r: usize) -> Result<usize, String> {
    add_one(r, RC_HASH, &CLONE)
}
pub unsafe fn add_extras(r: usize) {
 let mut added = 1;
 for i in 0..dirs().len().saturating_sub(1) {
     if find_in_list(r, EXTRA_HASH[i]).is_some() { log("extra station hash already present; stopping registration"); break; }
     match add_one(r, EXTRA_HASH[i], &EXTRA[i]) { Ok(_) => added += 1, Err(e) => { log(&format!("extra station {i}: {e}")); break; } }
 }
 let wheel = wheel_count(r) as usize;
 if wheel >= added {
     let l = r + O_LIST;
     let start = wheel - added;
     if clones().take(added).enumerate().all(|(i,c)| c != 0 && rq(l+8*(start+i)) == c) {
         for i in 0..added/2 { let a=l+8*(start+i); let b=l+8*(wheel-1-i); let x=rq(a); wq(a,rq(b)); wq(b,x); }
         set_changed(r);
     }
 }
}

unsafe fn add_one(r: usize, hash: u32, target: &AtomicUsize) -> Result<usize,String> {
    if let Some((_, t)) = find_in_list(r, TEMPLATE) { TEMPLATE_AT.store(t, Ordering::SeqCst); }
    if let Some((i, s)) = find_in_list(r, hash) { target.store(s, Ordering::SeqCst); log(&format!("custom station already in the list at {i} ({s:#x})")); return Ok(s); }
    let (ti, tpl) = find_in_list(r, TEMPLATE).ok_or("template station (VCRR) not in the list")?;
    let ok = rq(tpl) == tpl && rq(tpl + 0x18) == tpl + 0x20 && rq(tpl + 0x190) == tpl + 0x198 && rq(tpl + 0x268) == tpl + 0x270;
    if !ok { return Err("template self pointers do not match the known layout".into()); }
    let count = station_count(r) as usize; let wheel = wheel_count(r) as usize;
    if !(100..255).contains(&count) || !(20..=29).contains(&wheel) { return Err(format!("unexpected count {count} / wheel {wheel}")); }
    let asset = rq(tpl + ST_ASSET);
    let page = VirtualAlloc(std::ptr::null(), 0x1000, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE) as usize;
    if page == 0 { return Err("VirtualAlloc failed".into()); }
    let st = std::slice::from_raw_parts_mut(page as *mut u8, ST_SIZE);
    st.copy_from_slice(std::slice::from_raw_parts(tpl as *const u8, ST_SIZE));
    let a = std::slice::from_raw_parts_mut((page + AS_OFF) as *mut u8, AS_MAX);
    a.copy_from_slice(std::slice::from_raw_parts(asset as *const u8, AS_MAX));
    let mut alen = AS_MAX;
    for k in 12..AS_MAX - 5 { if a[k] == 0x10 && a[k + 2] == 0xa0 && a[k + 3] == 0xaa && a[k + 4] == 0xaa { alen = k; break; } }
    for x in &mut a[alen..] { *x = 0; }
    // self pointers, asset pointer
    for (off, d) in [(0usize, 0usize), (0x18, 0x20), (0x190, 0x198), (0x268, 0x270)] { wq(page + off, page + d); }
    wq(page + ST_ASSET, page + AS_OFF);
    // The clone inherits VCRR's audio id. Leave it unassigned so the game gives our station a distinct id when first
    // selected; otherwise inject.rs's sound-id match replaces VCRR's own wave players too.
    core::ptr::write_unaligned((page + crate::inject::ST_SOUND_ID) as *mut u16, u16::MAX);
    // add3 resets: empty stream list, PS5 T3 resets shifted -8 from +0x330, no physical slot
    wd(page + 0x14, 0); st[0x20..0x120].fill(0);
    wq(page + 0x330, 0xffffffff); wd(page + 0x338, 0); wq(page + 0x340, 0x7f); wq(page + 0x348, 0x7f);
    st[0x350..0x360].fill(0); st[0x368..0x3a0].fill(0); wq(page + 0x3a0, 0xbff0000000000000);
    st[0x3e7..0x60a].fill(0); wd(page + ST_SLOT, 0xffffffff);
    // asset: our hash, no tracks, no refs
    wd(page + AS_OFF + 8, hash);
    if alen > 0x48 { wd(page + AS_OFF + 0x3c, 0); a[0x40..alen].fill(0); }
    wd(page + AS_OFF + 0x38, 0); wd(page + AS_OFF + 0x14, 0xffffffff); a[0x18..0x40].fill(0);
    wd(page + AS_OFF + 0x2c, 0xffffffff); // no stereo submix effect (0 is not "none"; matters once the station plays, item 3)
    log(&format!("clone page {page:#x} from template wheel[{ti}] {tpl:#x} (asset {alen:#x} bytes)"));
    if hash != RC_HASH { crate::silence::guard_extra(hash, page)?; }
    target.store(page, Ordering::SeqCst);   // before the insert: the hook must already know it
    // list insert: list[count] = list[wheel]; count+1; list[wheel] = clone; wheel+1; changed
    let l = r + O_LIST;
    wq(l + 8 * count, rq(l + 8 * wheel)); wd(r + O_COUNT, (count + 1) as u32);
    wq(l + 8 * wheel, page); wd(r + O_WHEEL, (wheel + 1) as u32); wd(r + O_CHANGE, 1);
    log(&format!("custom station inserted at wheel slot {wheel}; count {count}->{}", count + 1));
    Ok(page)
}

#[inline] unsafe fn copy_row(e: usize, out: usize) { wd(out, rd(e)); wd(out + 4, rd(e + 4)); wq(out + 8, rq(e + 8)); wd(out + 0x10, rd(e + 0x10)); }

/// The game's row scan, as the game does it, with our row after the game's rows. Runs on the game's script thread,
/// under its native's lock: no locks, no allocation, no logging here.
unsafe extern "system" fn row_scan(rows: usize, count: u16, hash: u32, out: usize) {
    let mut e = rows;
    for _ in 0..count {
        if rd(e) == hash { copy_row(e, out); return; }
        e += ROW_SIZE;
    }
    let ours = ROW.load(Ordering::Acquire);
    if hash == RC_HASH && ours != 0 {
        #[cfg(feature = "dev")] ROW_ASKS.fetch_add(1, Ordering::Relaxed);
        copy_row(ours, out); return;
    }
    if ours != 0 {
        if let Some(i) = EXTRA_HASH.iter().position(|&h| h == hash) {
            copy_row(ours, out); wd(out, hash); wd(out + 4, EXTRA_NAME_KEYS[i]); return;
        }
    }
    wd(out + 4, NO_TEXT);
}

/// Research builds: how often the wheel asked for our row (logged by dev_tick when it changes).
#[cfg(feature = "dev")] static ROW_ASKS: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
#[cfg(feature = "dev")] static ROW_ASKS_LOGGED: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
#[cfg(feature = "dev")]
pub fn dev_tick() {
    let n = ROW_ASKS.load(Ordering::Relaxed);
    if n != ROW_ASKS_LOGGED.swap(n, Ordering::Relaxed) { log(&format!("UI row: the wheel asked for our row {n} times so far")); }
}

/// Our row is answered (install_row has run).
pub fn row_in() -> bool { ROW_IN.load(Ordering::SeqCst) }

/// Our wheel row: {RC_HASH, NAME_KEY, icon::OWN_KEY, the template row's last two fields}, answered by our scan.
/// Ok(true): in. Err: not yet (lib.rs retries). Ok(false): never (logged).
pub unsafe fn install_row(image: usize, r: usize) -> Result<bool, String> {
    if row_in() { return Ok(true); }
    let tab = rq(r + O_TAB); let n = (rd(r + O_TAB_CNT) & 0xffff) as usize;
    if tab == 0 || n == 0 { return Err("the wheel's UI table is not there".into()); }
    let rows = || (0..n).map(|i| tab + i * ROW_SIZE);
    // a build before 0.3.3 gave our hash to a game row (Thrillbilly's) in this process: its own values are gone
    if let Some(e) = rows().find(|&e| rd(e) == RC_HASH) {
        log(&format!("UI row: the game's table already has a row with our hash ({e:#x}, text key {:#x}): an older build changed it in this game session; restart the game", rd(e + 4)));
        return Ok(false);
    }
    let tpl = rows().find(|&e| rd(e) == TEMPLATE).ok_or("the template's row (VCRR) is not in the UI table")?;
    let mut row = ROW.load(Ordering::SeqCst);
    if row == 0 {
        row = VirtualAlloc(std::ptr::null(), 0x1000, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE) as usize;
        if row == 0 { log("UI row: VirtualAlloc failed"); return Ok(false); }
        wd(row, RC_HASH); wd(row + 4, NAME_KEY); wq(row + 8, crate::icon::OWN_KEY as usize);
        wd(row + 0x10, rd(tpl + 0x10)); wd(row + 0x14, rd(tpl + 0x14));
        // complete before the scan can hand it out
        ROW.store(row, Ordering::Release);
    }
    // our name's text block: the template's name's (songs.rs resolve_hook)
    crate::songs::MODEL_NAME_KEY.store(rd(tpl + 4), Ordering::SeqCst);
    let Some(mut at) = hook::near_page(image) else { log("UI row: no free page near the image"); return Ok(false) };
    if let Err(e) = hook::replace(&mut at, image + FN_ROW_SCAN, ROW_SCAN_LEN, &ROW_SCAN_SHA256, row_scan as *const () as usize, &PATCHES) {
        log(&format!("UI row: {e}; no row of ours (no station name or icon on the wheel)"));
        return Ok(false);
    }
    ROW_IN.store(true, Ordering::SeqCst);
    set_changed(r);
    log(&format!("UI row: ours at {row:#x} (hash {RC_HASH:#x}, text key {NAME_KEY:#x}, icon key {:#x}, last fields {:#x} {:#x} as VCRR's) through the row scan; the game's {n} rows untouched; name block from VCRR's name key {:#x}",
        crate::icon::OWN_KEY, rd(row + 0x10), rd(row + 0x14), rd(tpl + 4)));
    Ok(true)
}

/// The game's scan back (live unloads only: see DllMain). The clone then has no row: no name, no icon.
pub unsafe fn teardown_row() {
    if !row_in() { return; }
    let n = hook::undo_detours(&PATCHES);
    ROW_IN.store(false, Ordering::SeqCst);
    log(&format!("UI row: the game's scan back ({n} patch)"));
}

/// Our station's name into the clone page's label buffer (songs.rs's name object points at it; tools/radio_link.py
/// writes it too).
pub unsafe fn write_name(buf: usize, text: &str) {
    let b = text.as_bytes(); let n = b.len().min(NAME_MAX - 1);
    std::ptr::copy_nonoverlapping(b.as_ptr(), buf as *mut u8, n); std::ptr::write_bytes((buf + n) as *mut u8, 0, NAME_MAX - n);
}

#[cfg(test)]
mod tests {
    use super::*;

    type Scan = unsafe extern "system" fn(usize, u16, u32, usize);

    fn rows() -> [u8; 3 * ROW_SIZE] {
        let mut rows = [0u8; 3 * ROW_SIZE];
        for i in 0..3 {
            let e = rows.as_mut_ptr() as usize + i * ROW_SIZE;
            unsafe { wd(e, 0x1000 + i as u32); wd(e + 4, 0x2000 + i as u32); wq(e + 8, 0x3000_0000_0000 + i); wd(e + 0x10, 0x40 + i as u32); wd(e + 0x14, 0xeeee); }
        }
        rows
    }
    fn run(f: Scan, tab: usize, count: u16, hash: u32) -> [u8; 0x18] { let mut out = [0x5au8; 0x18]; unsafe { f(tab, count, hash, out.as_mut_ptr() as usize) }; out }

    /// Our scan: a hit copies the row's first 0x14 bytes; a miss sets only the text key; the count is the low 16 bits of
    /// rdx; our row comes after the table's, for our hash only, and only while it is set.
    #[test]
    fn our_row_scan() {
        unsafe {
            let rows = rows(); let tab = rows.as_ptr() as usize;
            let hit = run(row_scan, tab, 3, 0x1001);
            assert_eq!(&hit[..0x14], &rows[ROW_SIZE..ROW_SIZE + 0x14]);
            assert_eq!(&hit[0x14..], &[0x5a; 4]);
            let miss = run(row_scan, tab, 2, 0x1002); // past the count
            assert_eq!(rd(miss.as_ptr() as usize + 4), NO_TEXT);
            assert_eq!(miss[..4], [0x5a; 4]); assert_eq!(miss[8..], [0x5a; 0x10]);
            let mut out = [0x5au8; 0x18];
            let wide: unsafe extern "system" fn(usize, u64, u32, usize) = std::mem::transmute(row_scan as *const ());
            wide(tab, 0xdead_beef_0000_0001, 0x1002, out.as_mut_ptr() as usize); // count 1 in dx: a miss
            assert_eq!(rd(out.as_ptr() as usize + 4), NO_TEXT);
            let mut mine = [0u8; ROW_SIZE];
            let m = mine.as_mut_ptr() as usize;
            wd(m, RC_HASH); wd(m + 4, NAME_KEY); wq(m + 8, 0x77); wd(m + 0x10, 0x99);
            ROW.store(m, Ordering::SeqCst);
            let got = run(row_scan, tab, 3, RC_HASH);
            let other = run(row_scan, tab, 3, 0x9999);
            ROW.store(0, Ordering::SeqCst);
            assert_eq!(&got[..0x14], &mine[..0x14]);
            assert_eq!(rd(other.as_ptr() as usize + 4), NO_TEXT);
            assert_eq!(rd(run(row_scan, tab, 3, RC_HASH).as_ptr() as usize + 4), NO_TEXT, "no row of ours: a miss");
        }
    }

    /// Against the game's own scan, from a game file (the exe or a runtime's image file, mapped read-only as an image
    /// resource; its bytes are copied to an executable page and run on test rows):
    /// VI_EXE="D:\GTA VI Xbox\game_scarlett_master.exe" cargo test --release --lib row_scan_is_the_games -- --ignored --nocapture
    #[test]
    #[ignore]
    fn row_scan_is_the_games() {
        use sha2::{Digest, Sha256};
        use windows_sys::Win32::System::LibraryLoader::{LoadLibraryExW, LOAD_LIBRARY_AS_DATAFILE, LOAD_LIBRARY_AS_IMAGE_RESOURCE};
        let Ok(p) = std::env::var("VI_EXE") else { println!("VI_EXE not set"); return };
        let w: Vec<u16> = p.encode_utf16().chain(Some(0)).collect();
        unsafe {
            let h = LoadLibraryExW(w.as_ptr(), std::ptr::null_mut(), LOAD_LIBRARY_AS_IMAGE_RESOURCE | LOAD_LIBRARY_AS_DATAFILE);
            assert!(!h.is_null(), "{p}: not mapped");
            let src = (h as usize & !3) + FN_ROW_SCAN;
            let body = std::slice::from_raw_parts(src as *const u8, ROW_SCAN_LEN).to_vec();
            assert_eq!(Sha256::digest(&body)[..], ROW_SCAN_SHA256[..], "{p}: not this build's scan");
            let code = VirtualAlloc(std::ptr::null(), 0x1000, MEM_COMMIT | MEM_RESERVE, windows_sys::Win32::System::Memory::PAGE_EXECUTE_READWRITE) as usize;
            assert_ne!(code, 0);
            std::ptr::copy_nonoverlapping(body.as_ptr(), code as *mut u8, body.len());
            let game: Scan = std::mem::transmute(code);
            let rows = rows(); let tab = rows.as_ptr() as usize;
            for (count, hash) in [(3u16, 0x1002u32), (3, 0x1000), (3, 0x9999), (0, 0x1000), (2, 0x1002), (3, RC_HASH)] {
                assert_eq!(run(game, tab, count, hash), run(row_scan, tab, count, hash), "count {count} hash {hash:#x}");
            }
            let wide_game: unsafe extern "system" fn(usize, u64, u32, usize) = std::mem::transmute(code);
            let wide_ours: unsafe extern "system" fn(usize, u64, u32, usize) = std::mem::transmute(row_scan as *const ());
            let (mut a, mut b) = ([0x5au8; 0x18], [0x5au8; 0x18]);
            wide_game(tab, 0xdead_beef_0000_0002, 0x1001, a.as_mut_ptr() as usize);
            wide_ours(tab, 0xdead_beef_0000_0002, 0x1001, b.as_mut_ptr() as usize);
            assert_eq!(a, b);
            println!("{p}: the game's scan and ours agree");
        }
    }
}

pub fn is_custom(st: usize) -> bool {
    st != 0 && (st == CLONE.load(Ordering::Acquire) || EXTRA.iter().any(|c| c.load(Ordering::Acquire) == st))
}
