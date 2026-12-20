//! Our station must never get a music stream of its own while Spotify plays outside the game (since item 3 the guard
//! passes them while inject.rs overwrites everything the station plays: set_pass). station::create_stream
//! (image+0x245e150, `(station, request) -> stream or 0`) has nine call sites: the station's own ensure_streams
//! (image+0x2199c0, four creates), the script-native radio paths (0x2460c80 via 0x451ea1e, 0x2461e60 via 0x4521508,
//! the thunk 0x2460ba0 via 0x451e1de), a per-station loop (0x2460540 via 0x2462924) and 0x8084b9. Every one ignores
//! or checks a null result. For our station the guard returns 0 on every path, including ensure_streams' fourth create
//! (0x219b65): that one queues the station's next item (0x245e480 schedules it at the current stream's end time,
//! stream +0x80) and is what started a VCRR song on every selection; 0x245e480 returns at once on null (test rdx).
//! The old note "4th result goes unchecked, crash" was wrong; blocking it live on 2026-12-08 19:00 ran clean
//! (~30 blocked calls/s, once per frame while the station is selected). D_KEEP can still name one return address to
//! pass through (0 = none).
//!
//! The guard is a self-contained machine-code stub in its own page (no call into this DLL), so it stays in place when
//! the DLL unloads and the next load adopts it. A DLL-side hook left a gap on every reload: with the station selected,
//! ensure_streams retries the music create each frame and got a VCRR song in the ~1 s between unload and load
//! (2026-12-08 18:49). The clone also stays on the wheel after an unload, so it keeps its guard.
use crate::{hook, log};
use std::sync::atomic::{AtomicUsize, Ordering};
use windows_sys::Win32::System::Diagnostics::Debug::FlushInstructionCache;
use windows_sys::Win32::System::Memory::{VirtualQuery, MEMORY_BASIC_INFORMATION, MEM_COMMIT, PAGE_EXECUTE_READWRITE};
use windows_sys::Win32::System::Threading::GetCurrentProcess;

pub const FN_CREATE_STREAM: usize = 0x245e150;
pub(crate) const PROLOGUE: [u8; 6] = [0x41, 0x56, 0x56, 0x57, 0x55, 0x53]; // push r14; push rsi; push rdi; push rbp; push rbx
const KEEP_RET: usize = 0;                                       // return address to pass through; 0 = block all
const MAGIC: u64 = u64::from_le_bytes(*b"VIRSIL02");
// guard page layout
const D_MAGIC: usize = 0x00; const D_CLONE: usize = 0x08; const D_KEEP: usize = 0x10; const D_CONT: usize = 0x18;
const D_BLOCKED: usize = 0x20; const D_PASSED: usize = 0x28; const D_LAST: usize = 0x30; const CODE: usize = 0x40;
static GUARD: AtomicUsize = AtomicUsize::new(0);

/// cmp rcx,[clone]; jne tramp; mov rax,[keep]; cmp [rsp],rax; je pass; mov rax,[rsp]; mov [last],rax;
/// lock inc [blocked]; xor eax,eax; ret; pass: lock inc [passed]; tramp: <prologue>; jmp [cont]
/// Never moves rsp before the displaced prologue, so a stack walk at any point sees the caller's frame as a leaf call.
fn build_stub(page: usize) -> Vec<u8> {
    let c = page + CODE;
    let rip = |b: &mut Vec<u8>, op: &[u8], target: usize| {
        b.extend_from_slice(op);
        let next = c + b.len() + 4;
        b.extend_from_slice(&((target as i64 - next as i64) as i32).to_le_bytes());
    };
    let mut b: Vec<u8> = Vec::new();
    let mut jumps = Vec::new();
    for off in (0..crate::setup::MAX_EXTRA).map(|i| 0x200 + 8*i) { rip(&mut b, &[0x48,0x3b,0x0d],page+off); b.extend_from_slice(&[0x74,0]); jumps.push(b.len()-1); }
    rip(&mut b, &[0x48, 0x3b, 0x0d], page + D_CLONE);          // cmp rcx, [rip+clone]
    b.extend_from_slice(&[0x75, 0]); let jne_at = b.len() - 1;  // jne tramp
    let block = b.len(); for j in jumps { b[j]=(block-j-1) as u8; }
    rip(&mut b, &[0x48, 0x8b, 0x05], page + D_KEEP);           // mov rax, [rip+keep]
    b.extend_from_slice(&[0x48, 0x39, 0x04, 0x24]);             // cmp [rsp], rax
    b.extend_from_slice(&[0x74, 0]); let je_at = b.len() - 1;   // je pass
    b.extend_from_slice(&[0x48, 0x8b, 0x04, 0x24]);             // mov rax, [rsp]
    rip(&mut b, &[0x48, 0x89, 0x05], page + D_LAST);           // mov [rip+last], rax
    rip(&mut b, &[0xf0, 0x48, 0xff, 0x05], page + D_BLOCKED);  // lock inc qword [rip+blocked]
    b.extend_from_slice(&[0x31, 0xc0, 0xc3]);                   // xor eax, eax; ret
    let pass = b.len();
    rip(&mut b, &[0xf0, 0x48, 0xff, 0x05], page + D_PASSED);   // lock inc qword [rip+passed]
    let tramp = b.len();
    b.extend_from_slice(&PROLOGUE);
    rip(&mut b, &[0xff, 0x25], page + D_CONT);                 // jmp [rip+cont]
    b[jne_at] = (tramp - (jne_at + 1)) as u8;
    b[je_at] = (pass - (je_at + 1)) as u8;
    b
}

fn keep(image: usize) -> u64 { if KEEP_RET == 0 { 0 } else { (image + KEEP_RET) as u64 } }
unsafe fn q(a: usize) -> u64 { std::ptr::read_volatile(a as *const u64) }

/// Our guard page if `site` already jumps into one (left by an earlier load), else None.
unsafe fn existing_guard(site: usize) -> Option<usize> {
    let cur = std::slice::from_raw_parts(site as *const u8, 6);
    if cur[0] != 0xe9 || cur[5] != 0x90 { return None; }
    let tgt = (site as i64 + 5 + i32::from_le_bytes([cur[1], cur[2], cur[3], cur[4]]) as i64) as usize;
    let page = tgt & !0xfff;
    if tgt != page + CODE { return None; }
    let mut mbi: MEMORY_BASIC_INFORMATION = std::mem::zeroed();
    if VirtualQuery(page as *const _, &mut mbi, std::mem::size_of::<MEMORY_BASIC_INFORMATION>()) == 0 { return None; }
    if mbi.State != MEM_COMMIT || mbi.Protect != PAGE_EXECUTE_READWRITE { return None; }
    if q(page + D_MAGIC) != MAGIC || q(page + D_CONT) != (site + PROLOGUE.len()) as u64 { return None; }
    Some(page)
}

pub unsafe fn install(image: usize, clone: usize) -> Result<(), String> {
    if clone == 0 { return Err("no clone".into()); }
    let site = image + FN_CREATE_STREAM;
    if let Some(page) = existing_guard(site) {
        std::ptr::write_volatile((page + D_CLONE) as *mut u64, clone as u64);
        std::ptr::write_volatile((page + D_KEEP) as *mut u64, keep(image));
        GUARD.store(page, Ordering::SeqCst);
        log(&format!("silence: guard already in place at {page:#x}, adopted (blocked {}, passed {}, last blocked from image+{:#x})",
            q(page + D_BLOCKED), q(page + D_PASSED), (q(page + D_LAST) as usize).wrapping_sub(image)));
        return Ok(());
    }
    let page = hook::near_page(image).ok_or("no free page near the image")?;
    let w = |off: usize, v: u64| std::ptr::write_volatile((page + off) as *mut u64, v);
    w(D_MAGIC, MAGIC); w(D_CLONE, clone as u64); w(D_KEEP, keep(image));
    w(D_CONT, (site + PROLOGUE.len()) as u64); w(D_BLOCKED, 0); w(D_PASSED, 0); w(D_LAST, 0);
    let code = build_stub(page);
    std::ptr::copy_nonoverlapping(code.as_ptr(), (page + CODE) as *mut u8, code.len());
    FlushInstructionCache(GetCurrentProcess(), (page + CODE) as *const _, code.len());
    hook::patch_n(site, &PROLOGUE, &hook::jmp_rel32(site, page + CODE, PROLOGUE.len()))
        .map_err(|cur| format!("create_stream entry has unexpected bytes {cur:02x?} (another patch active?): guard NOT installed"))?;
    GUARD.store(page, Ordering::SeqCst);
    log(&format!("silence: guard installed at {page:#x} ({} bytes of code, clone {clone:#x})", code.len()));
    Ok(())
}

/// Item 3 (inject.rs): while our audio goes through the game, the clone needs a real music stream (the carrier our
/// hook overwrites). pass = true points the guard's compare at a value no station has (1), so every create passes;
/// false = the clone again (block all). The clone is read back from setup::CLONE.
pub fn set_pass(pass: bool) {
    let page = GUARD.load(Ordering::SeqCst);
    if page == 0 { return; }
    let clone = crate::setup::CLONE.load(Ordering::SeqCst);
    if clone == 0 { return; }
    unsafe { std::ptr::write_volatile((page + D_CLONE) as *mut u64, if pass { 1 } else { clone as u64 }); }
    log(&format!("silence: guard {} our station's streams", if pass { "passes" } else { "blocks" }));
}

/// On DLL unload: the guard stays (it holds no reference to this DLL); log its counters.
pub unsafe fn teardown() {
    let page = GUARD.swap(0, Ordering::SeqCst);
    if page != 0 {
        log(&format!("silence: guard stays in place at {page:#x} (blocked {}, passed {})", q(page + D_BLOCKED), q(page + D_PASSED)));
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn print_stub() {
        let b = super::build_stub(0x7ff6_0001_0000);
        println!("STUB {}", b.iter().map(|x| format!("{x:02x}")).collect::<String>());
    }
}

pub unsafe fn guard_extra(hash:u32, clone:usize)->Result<(),String>{ let p=GUARD.load(Ordering::SeqCst); if p==0{return Err("guard unavailable".into());} let i=crate::setup::EXTRA_HASH.iter().position(|&h|h==hash).ok_or("unknown hash")?; std::ptr::write_volatile((p+0x200+8*i) as *mut u64,clone as u64); Ok(()) }

// Only enable extra carriers once the replacement mixer is installed.
pub fn pass_extras(pass: bool) {
    let page = GUARD.load(Ordering::SeqCst);
    if page == 0 { return; }
    for i in 0..crate::setup::MAX_EXTRA {
        let clone = crate::setup::EXTRA[i].load(Ordering::SeqCst);
        unsafe { std::ptr::write_volatile((page + 0x200 + 8*i) as *mut u64, if pass { 1 } else { clone as u64 }); }
    }
}
