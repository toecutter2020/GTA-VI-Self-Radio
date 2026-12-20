//! vi_radio: in-process GTA VI (Xbox build 1.0.2.1 on a PC runtime) Spotify radio station: station clone + wheel row +
//! name + music detour (setup.rs), custom wheel icon or album cover (icon.rs, art.rs), song text (songs.rs), Spotify link
//! (link.rs), in-car dancing (dance.rs), Spotify's audio through the game (inject.rs).
//! A plain DLL: vi_radio.asi for any .asi loader (larp's Larp\mods\, VISE's plugins\, ViceASI), vi_radio.dll in
//! Larp\mods\ as before, or into a running game by tools/inject.py load. It finds the game by its code, not by what the
//! runtime calls it, and at start-up waits (reads only) until the game has everything it patches.
#![allow(clippy::missing_safety_doc)]
use std::fmt::Write as _;
use std::io::Write as _;
use std::sync::atomic::{AtomicBool, Ordering};
use windows_sys::Win32::Foundation::{CloseHandle, FreeLibrary, GetLastError, BOOL, ERROR_ALREADY_EXISTS, HANDLE, HMODULE, HINSTANCE, TRUE};
use windows_sys::Win32::System::LibraryLoader::{GetModuleFileNameW, GetModuleHandleExW, GetModuleHandleW, GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS};
use windows_sys::Win32::System::ProcessStatus::{EnumProcessModules, GetModuleFileNameExW, GetModuleInformation, MODULEINFO};
use windows_sys::Win32::System::SystemServices::{DLL_PROCESS_ATTACH, DLL_PROCESS_DETACH};
use windows_sys::Win32::System::Threading::{CreateMutexW, CreateThread, GetCurrentProcess};

mod game;
mod hook;
mod setup;
pub mod probe;
pub mod icon;
// research tools (exports for tools/inject.py `call`), built with `--features dev` only
#[cfg(feature = "dev")] pub mod watch;
#[cfg(feature = "dev")] pub mod textlog;
#[cfg(feature = "dev")] pub mod natlog;
#[cfg(feature = "dev")] pub mod rec;
pub mod songs;
pub mod silence;
pub mod link;
mod local_player;
pub mod artists;
pub mod dance;
pub mod beat;
pub mod inject;
pub mod loud;
pub mod diag;
pub mod files;
pub mod art;
pub mod update;
pub mod close;
pub mod pad;
mod hidpad;

/// The game build every address in this DLL is for: the Xbox Series master build 1.0.2.1 (larp maps it as
/// larp-image-b99f876b74d4a77f.dll; other runtimes as <runtime>-image-<hash>.dll). Its PE header says this; it is only
/// logged (a runtime may edit the header). The build is told by its code: signature().
const GAME_TIMESTAMP: u32 = 0x6af7_83d4;
/// The game image was found by its code (signature()): exports that touch game memory refuse to run before that.
static BUILD_OK: AtomicBool = AtomicBool::new(false);
pub fn build_ok() -> bool { BUILD_OK.load(Ordering::SeqCst) }

/// main_thread is running (set in DllMain, cleared when it returns)
pub(crate) static RUNNING: AtomicBool = AtomicBool::new(false);
/// unload requested (vi_link_stop): main_thread stops waiting/retrying and returns
pub(crate) static QUIT: AtomicBool = AtomicBool::new(false);

/// Sleep `secs` in 100 ms steps; false = unload requested.
fn nap(secs: u64) -> bool {
    for _ in 0..secs * 10 { if QUIT.load(Ordering::SeqCst) { return false; } std::thread::sleep(std::time::Duration::from_millis(100)); }
    !QUIT.load(Ordering::SeqCst)
}
static IMAGE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static mut OUR_MODULE: HMODULE = std::ptr::null_mut();
/// This copy owns the game patches (named mutex per process: a second vi_radio.dll, e.g. inject.py load next to the
/// Larp\mods copy, stays idle and must not tear anything down on unload)
static ACTIVE: AtomicBool = AtomicBool::new(false);
static mut INSTANCE: HANDLE = std::ptr::null_mut();

/// Log file next to the DLL: vi_radio.log (append).
pub fn log(msg: &str) {
    let path = our_dir().join("vi_radio.log");
    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(path) {
        let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);
        let _ = writeln!(f, "{:>6} {}", t % 100000, msg);
    }
}

pub fn our_dir() -> std::path::PathBuf {
    let p = our_path();
    p.parent().map(|d| d.to_path_buf()).unwrap_or_else(|| std::path::PathBuf::from("."))
}

/// Full path of this DLL.
pub fn our_path() -> std::path::PathBuf {
    let mut buf = [0u16; 1024];
    let n = unsafe { GetModuleFileNameW(OUR_MODULE, buf.as_mut_ptr(), buf.len() as u32) } as usize;
    std::path::PathBuf::from(String::from_utf16_lossy(&buf[..n]))
}

/// The process we are loaded into is rundll32 (the updater's box helper, which only needs the vi_box export and must not
/// start anything). Any other host is a game runtime (larp.exe, or whatever loads .asi files).
fn host_is_rundll32() -> bool {
    let mut buf = [0u16; 1024];
    let n = unsafe { GetModuleFileNameW(std::ptr::null_mut(), buf.as_mut_ptr(), buf.len() as u32) } as usize;
    String::from_utf16_lossy(&buf[..n]).to_lowercase().ends_with("\\rundll32.exe")
}

/// Code bytes of build 1.0.2.1 where this DLL hooks it (function entries and call instructions): (hits, sites) in the
/// module at `base`. Runtimes patch other places in the image (larp: tex_lock and 13 loads); an earlier copy of this
/// DLL leaves its music guard in, and another mod may hook a few of these, so most of them is enough (is_game).
unsafe fn signature(base: usize, size: usize) -> (usize, usize) {
    let mut sites: Vec<(usize, Vec<u8>)> = vec![
        (silence::FN_CREATE_STREAM, silence::PROLOGUE.to_vec()),
        (songs::FN_TEXT_RESOLVE, songs::PRO_RESOLVE.to_vec()),
        (songs::FN_TITLE_KEY, songs::PRO_KEY.to_vec()),
        (songs::FN_ARTIST_KEY, songs::PRO_KEY.to_vec()),
        (songs::FN_TITLE_STREAM_KEY, songs::PRO_STREAM_KEY.to_vec()),
        (songs::FN_ARTIST_STREAM_KEY, songs::PRO_STREAM_KEY.to_vec()),
    ];
    for s in dance::SITES { sites.push((s, hook::rel32_call(base + s, base + dance::FN_STREAM_FOR).to_vec())); }
    for s in dance::DIRECT { sites.push((s, hook::rel32_call(base + s, base + dance::FN_STATION_STREAM).to_vec())); }
    let hits = sites.iter().filter(|(rva, want)| {
        rva + want.len() <= size && probe::readable(base + rva, want.len())
            && std::slice::from_raw_parts((base + rva) as *const u8, want.len()) == want.as_slice()
    }).count();
    (hits, sites.len())
}
fn is_game((hits, sites): (usize, usize)) -> bool { hits * 4 >= sites * 3 }

/// The module list: the game image (found by its code), or else whether a module of 16 MB or more named like a
/// runtime's game image (`*-image-*`) is there with other code (another game build, or not filled in yet).
enum Scan { Game { base: usize, size: usize, name: String, sig: (usize, usize) }, Other { name: String, sig: (usize, usize) }, Nothing }

unsafe fn scan_modules() -> Scan {
    let proc = GetCurrentProcess();
    let mut mods = [std::ptr::null_mut::<core::ffi::c_void>(); 1024];
    let mut needed = 0u32;
    if EnumProcessModules(proc, mods.as_mut_ptr() as *mut HMODULE, (mods.len() * 8) as u32, &mut needed) == 0 { return Scan::Nothing; }
    let n = (needed as usize / 8).min(mods.len());
    let mut other = Scan::Nothing;
    for &m in &mods[..n] {
        // a reference of our own while it is looked at: the module cannot be unloaded under the reads (gone: skipped)
        let mut held: HMODULE = std::ptr::null_mut();
        if GetModuleHandleExW(GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS, m as *const u16, &mut held) == 0 || held != m as HMODULE {
            if !held.is_null() { FreeLibrary(held); }
            continue;
        }
        let r = look_at(proc, held);
        FreeLibrary(held);
        match r {
            Some(Scan::Game { base, size, name, sig }) => return Scan::Game { base, size, name, sig },
            Some(o) => other = o,
            None => {}
        }
    }
    other
}

/// One module, held by the caller: the game, a runtime image module with other code, or None.
unsafe fn look_at(proc: HANDLE, m: HMODULE) -> Option<Scan> {
    let mut info = MODULEINFO { lpBaseOfDll: std::ptr::null_mut(), SizeOfImage: 0, EntryPoint: std::ptr::null_mut() };
    if GetModuleInformation(proc, m, &mut info, std::mem::size_of::<MODULEINFO>() as u32) == 0 { return None; }
    let (base, size) = (info.lpBaseOfDll as usize, info.SizeOfImage as usize);
    if size < 0x100_0000 { return None; } // the game is ~185 MB; a runtime's small Xbox system DLLs are under 1 MB
    let mut buf = [0u16; 512];
    let len = GetModuleFileNameExW(proc, m, buf.as_mut_ptr(), buf.len() as u32) as usize;
    let path = String::from_utf16_lossy(&buf[..len]);
    let name = path.rsplit(['\\', '/']).next().unwrap_or(&path).to_string();
    let sig = signature(base, size);
    if is_game(sig) { return Some(Scan::Game { base, size, name, sig }); }
    if name.to_lowercase().contains("-image-") { Some(Scan::Other { name, sig }) } else { None }
}

static FOUND: std::sync::Mutex<Option<(usize, usize)>> = std::sync::Mutex::new(None);

/// The game image (base, size), once found by its code; it stays mapped for the life of the process.
pub fn find_image() -> Option<(usize, usize)> {
    let found = FOUND.lock().ok().and_then(|f| *f);
    if found.is_some() { return found; }
    match unsafe { scan_modules() } {
        Scan::Game { base, size, .. } => { if let Ok(mut f) = FOUND.lock() { *f = Some((base, size)); } Some((base, size)) }
        _ => None,
    }
}

/// The image's PE header TimeDateStamp (0 if the header is not there).
unsafe fn pe_timestamp(base: usize) -> u32 {
    if !probe::readable(base, 0x40) || core::ptr::read_unaligned(base as *const u16) != 0x5a4d { return 0; }
    let e = core::ptr::read_unaligned((base + 0x3c) as *const u32) as usize;
    if e > 0x1000 || !probe::readable(base + e, 0x18) || core::ptr::read_unaligned((base + e) as *const u32) != 0x4550 { return 0; }
    core::ptr::read_unaligned((base + e + 8) as *const u32)
}

pub fn image_base() -> usize { IMAGE.load(Ordering::SeqCst) }
/// Wait (reads only) until the game has what the install steps use: the station list, the wheel's UI table and the
/// icon slot table. Loaded from Larp\mods\ the DLL starts with the process, long before
/// those exist; loaded into a running game they are all there at once. Returns the (current) radio object.
unsafe fn wait_ready(image: usize) -> Option<usize> {
    let t0 = std::time::Instant::now();
    let mut last = String::new();
    loop {
        let r = game::radio_object(image);
        let missing: Vec<&str> = if r == 0 { vec!["radio object"] } else {
            [("stations", setup::template_ready(r)), ("wheel UI table", setup::ui_ready(r)), ("icon slots", icon::ready(image))]
                .iter().filter(|p| !p.1).map(|p| p.0).collect()
        };
        if missing.is_empty() {
            let waited = t0.elapsed().as_secs();
            if waited >= 2 {
                log(&format!("ready after {waited} s; settling 5 s"));
                if !nap(5) { return None; }
            }
            let r = game::radio_object(image);
            return if r != 0 { Some(r) } else { None };
        }
        let m = missing.join(", ");
        if m != last { log(&format!("ready: waiting for {m} ({} s)", t0.elapsed().as_secs())); last = m; }
        if !nap(2) { return None; }
    }
}

/// Run `f` until it succeeds, at most `tries` times `secs` apart; logs each new failure. None = gave up.
fn retry<T>(what: &str, tries: u32, secs: u64, mut f: impl FnMut() -> Result<T, String>) -> Option<T> {
    let mut last = String::new();
    for i in 0..tries {
        match f() {
            Ok(v) => { if i > 0 { log(&format!("{what}: ok on try {}", i + 1)); } return Some(v); }
            Err(e) => { if e != last { log(&format!("{what}: {e} (try {}/{tries})", i + 1)); last = e; } }
        }
        if i + 1 < tries && !nap(secs) { log(&format!("{what}: unload requested, stopping")); return None; }
    }
    log(&format!("{what}: gave up after {tries} tries"));
    None
}

/// A bug of ours that panics is logged, and ends only the thread it happened on: the background threads (std threads:
/// link, files, update, close) and the start-up thread (main_thread catches it) stop, the game goes on; the beat capture
/// restarts a few times first (beat.rs run), and the link thread puts Spotify's volume back (inject.rs). Release builds
/// unwind for this (Cargo.toml); with panic = "abort" up to v0.3.1 any such slip ended the whole game, without a larp
/// crash report (v0.3.1: the beat thread, after a long session). A panic inside a game hook still ends the game: it
/// cannot unwind into the game's code.
fn log_panics() {
    let print = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        let name = std::thread::current().name().unwrap_or("start-up").to_string();
        log(&format!("BUG (please report it with this log): the {name} thread panicked: {info}"));
        print(info);
    }));
}

unsafe extern "system" fn main_thread(_: *mut core::ffi::c_void) -> u32 {
    log_panics();
    match std::panic::catch_unwind(|| start_up()) {
        Ok(rc) => rc,
        Err(_) => { RUNNING.store(false, Ordering::SeqCst); 1 } // logged by the hook; what is in stays in
    }
}

fn start_up() -> u32 { unsafe {
    log(&format!("vi_radio loaded from {}", our_dir().display()));
    // one active copy per game process
    let name: Vec<u16> = format!("Local\\vi_radio_{}", std::process::id()).encode_utf16().chain(Some(0)).collect();
    let h = CreateMutexW(std::ptr::null(), 0, name.as_ptr());
    if h.is_null() || GetLastError() == ERROR_ALREADY_EXISTS {
        log("another vi_radio.dll is already active in this game; this copy stays idle");
        if !h.is_null() { CloseHandle(h); }
        RUNNING.store(false, Ordering::SeqCst);
        return 1;
    }
    INSTANCE = h; ACTIVE.store(true, Ordering::SeqCst);
    // the game image, by its code. A process with none (a launcher that also loads .asi files) never gets past this and
    // is not counted as a start by the updater. A runtime's image module with other code for a minute: another build.
    let mut booted = false;
    let mut other_since: Option<std::time::Instant> = None;
    let mut waited_logged = false;
    let t0 = std::time::Instant::now();
    let (base, _size) = loop {
        let scan = scan_modules();
        if !booted && !matches!(scan, Scan::Nothing) {
            booted = true;
            // a just-updated version that keeps failing: the previous one is back from the next start (update.rs)
            
            // the update check (vi_radio.toml auto_update / auto_update_rc) on its own thread: nothing waits for it
            
        }
        match scan {
            Scan::Game { base, size, name, sig } => {
                log(&format!("game image {name} at {base:#x} size {size:#x}: code of build 1.0.2.1 ({}/{} sites)", sig.0, sig.1));
                if let Ok(mut f) = FOUND.lock() { *f = Some((base, size)); }
                break (base, size);
            }
            Scan::Other { name, sig } => {
                let since = *other_since.get_or_insert_with(std::time::Instant::now);
                if since.elapsed().as_secs() >= 60 {
                    log(&format!("unsupported game build: {name} has other code ({}/{} sites of the Xbox build 1.0.2.1); \
                                  nothing patched, the radio stays as it is", sig.0, sig.1));
                    
                    RUNNING.store(false, Ordering::SeqCst);
                    return 1;
                }
            }
            Scan::Nothing => other_since = None,
        }
        if !waited_logged && t0.elapsed().as_secs() >= 60 { log("waiting for the game image (none loaded yet)"); waited_logged = true; }
        if !nap(1) { RUNNING.store(false, Ordering::SeqCst); return 1; }
    };
    let ts = pe_timestamp(base);
    log(&format!("image header timestamp {ts:#x}{}", if ts == GAME_TIMESTAMP { "" } else { " (not 1.0.2.1's; edited by the runtime?)" }));
    BUILD_OK.store(true, Ordering::SeqCst);
    let Some(r) = wait_ready(base) else { log("start-up stopped (unload requested or radio object gone)"); RUNNING.store(false, Ordering::SeqCst); return 1; };
    
    let mut s = String::new();
    let _ = write!(s, "radio object {:#x}: stations {} wheel {} current {:#x} radio_on {}", r, game::station_count(r),
                   game::wheel_count(r), game::current_station(r), game::radio_on(r));
    log(&s);
    for i in 0..game::wheel_count(r) as usize {
        let st = game::station_at(r, i);
        let h = if st != 0 { game::station_hash(st) } else { 0 };
        log(&format!("  wheel[{i}] station {st:#x} hash {h:#010x}"));
    }
    IMAGE.store(base, Ordering::SeqCst);
    // step 2: the v1 recipe in-process
    let Some(clone) = retry("add_station", 30, 2, || setup::add_station(r)) else { RUNNING.store(false, Ordering::SeqCst); return 1; };
    // the music guard first: self-contained, survives unloads (see silence.rs); covers the old 0x219a62 call-site hook too
    if let Err(e) = silence::install(base, clone) { log(&format!("silence: {e}")); }
    // the station name, then the text lookup's hook that answers it (and the song names, step 4), then our wheel row
    // that hands its key out
    setup::write_name(clone + setup::NAME_OFF, "Self Radio");
    let (tbuf, abuf, sgen) = match songs::install(base, clone + setup::NAME_OFF) {
        Ok(x) => x,
        Err(e) => {
            log(&format!("songs: {e}; no song names on the wheel{}, the station plays without them",
                         if songs::name_in() { "" } else { " and no station name" }));
            (0, 0, 0)
        }
    };
    let row = retry("row", 30, 2, || setup::install_row(base, r)) == Some(true);
    // in-car dancing on our station (fake stream for the dance call sites, see dance.rs)
    if let Err(e) = dance::install(base, clone) { log(&format!("dance: {e}")); }
    // item 3: Spotify's audio through the game's wave players (inject.rs; the link lowers Spotify's own output)
    if let Err(e) = inject::install(base, clone) { log(&format!("inject: {e}")); }
    // item 5: the dance follows the Spotify song's tempo (beat.rs captures Spotify's audio, and feeds inject's ring)
    
    // step 3: the wheel icon (embedded PNG, optionally overridden by icon_rgba.bin next to the DLL); 1/2/8 = not there yet.
    // Our slot and texture follow in the loop at the end (icon::keep), once the game's own icons are loaded.
    // (without our row the wheel never asks for our icon: nothing to install)
    if row {
        retry("icon", 24, 5, || match icon::vi_icon_install(std::ptr::null()) {
            0 => Ok(()),
            rc @ (1 | 2 | 8) => Err(format!("install returned {rc}")),
            rc => { log(&format!("icon install failed: {rc} (not retried)")); Ok(()) }
        });
    } else { log("icon: not installed (no wheel row of ours)"); }
    // state for the tools (same keys as tools/custom.bak.json)
    let state = format!("{{\"pid\": {}, \"image\": {}, \"R\": {}, \"clone\": {}, \"label\": {}, \"title\": {}, \"artist\": {}, \"gen\": {}, \"link\": \"dll\"}}
",
                        std::process::id(), base, r, clone, clone + setup::NAME_OFF, tbuf, abuf, sgen);
    let _ = std::fs::write(our_dir().join("vi_radio_state.json"), state);
    log(&format!("step 2 done: clone {clone:#x}, state file written"));
    // step 5: the Spotify link (play/pause by station, song text, dance gate), in-process. Also without the song text:
    // before v0.3.2-rc.4 a failed songs::install (another mod's hook in the way, issues #8/#10) left the station silent
    
    // Spotify's volume back when the game window is closed (close.rs)
    
    // self-update from GitHub releases (installed copies only, see update.rs)
    
    // from here on: our icon slot (made once the game's station icons are loaded) and the covers in it, until an unload
    // asks us to stop (vi_link_stop -> QUIT)
    if row { unsafe { setup::add_extras(r); } }
    if inject::installed() { silence::pass_extras(true); }
    local_player::run(base);
    silence::pass_extras(false);
    while !QUIT.load(Ordering::SeqCst) {
        icon::keep(base); // 10 times a second: a new cover goes up within 0.1 s of being read
        #[cfg(feature = "dev")] textlog::drain(false);
        #[cfg(feature = "dev")] setup::dev_tick();
        std::thread::sleep(std::time::Duration::from_millis(100));
    }
    #[cfg(feature = "dev")] textlog::drain(true);
    RUNNING.store(false, Ordering::SeqCst);
    0
} }

#[no_mangle]
pub unsafe extern "system" fn DllMain(hinst: HINSTANCE, reason: u32, reserved: *mut core::ffi::c_void) -> BOOL {
    if reason == DLL_PROCESS_ATTACH {
        OUR_MODULE = hinst as HMODULE;
        if host_is_rundll32() { return TRUE; } // ACTIVE stays false: detach touches nothing
        if !RUNNING.swap(true, Ordering::SeqCst) {
            let _ = CreateThread(std::ptr::null(), 0, Some(main_thread), std::ptr::null(), 0, std::ptr::null_mut());
        }
    } else if reason == DLL_PROCESS_DETACH {
        // an idle second copy owns nothing: leave the active copy's patches alone
        if !ACTIVE.load(Ordering::SeqCst) { return TRUE; }
        // FreeLibrary (reserved null): our row out first, so the wheel stops asking for our name and icon before their
        // hooks go. At process exit (non-null) every other thread is already gone, maybe holding a lock the row and icon
        // removals take, and nothing they undo outlives the process (our code and data stay mapped till the end)
        let unload = reserved.is_null();
        if unload { setup::teardown_row(); }
        if !INSTANCE.is_null() { CloseHandle(INSTANCE); INSTANCE = std::ptr::null_mut(); }
        link::on_detach();
        #[cfg(feature = "dev")] { watch::vi_watch_clear(std::ptr::null()); natlog::vi_natlog_off(std::ptr::null()); }
        songs::teardown();
        dance::teardown(IMAGE.load(Ordering::SeqCst));
        inject::teardown(); // before silence: it sets the guard back to blocking
        silence::teardown();
        #[cfg(feature = "dev")] textlog::vi_textlog_off(std::ptr::null());
        if unload { icon::vi_icon_remove(std::ptr::null()); }
        // the clone page stays (never freed, so nothing dangles); the clone stays on the wheel with no row: no name, no icon
    }
    TRUE
}

// keep GetModuleHandleW referenced for later steps (hook installation) without a warning
#[allow(dead_code)]
fn _unused() { let _ = unsafe { GetModuleHandleW(std::ptr::null()) }; }

/// Signature check on image files (mapped read-only as image resources, nothing runs):
/// VI_IMAGES="<file>;<file>" cargo test --lib live_signature -- --ignored --nocapture
#[cfg(test)]
mod live_signature {
    #[test]
    #[ignore]
    fn image_files() {
        use windows_sys::Win32::Foundation::FreeLibrary;
        use windows_sys::Win32::System::LibraryLoader::{LoadLibraryExW, LOAD_LIBRARY_AS_IMAGE_RESOURCE, LOAD_LIBRARY_AS_DATAFILE};
        for p in std::env::var("VI_IMAGES").unwrap_or_default().split(';').filter(|p| !p.is_empty()) {
            let w: Vec<u16> = p.encode_utf16().chain(Some(0)).collect();
            let h = unsafe { LoadLibraryExW(w.as_ptr(), std::ptr::null_mut(), LOAD_LIBRARY_AS_IMAGE_RESOURCE | LOAD_LIBRARY_AS_DATAFILE) };
            if h.is_null() { println!("{p}: not mapped"); continue; }
            let base = h as usize & !3;
            let size = unsafe { let e = core::ptr::read_unaligned((base + 0x3c) as *const u32) as usize; core::ptr::read_unaligned((base + e + 0x50) as *const u32) as usize };
            let sig = unsafe { super::signature(base, size) };
            println!("{p}: size {size:#x} timestamp {:#x} signature {}/{} game={}", unsafe { super::pe_timestamp(base) }, sig.0, sig.1, super::is_game(sig));
            unsafe { FreeLibrary(h) };
        }
    }
}
