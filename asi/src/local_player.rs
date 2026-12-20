//! Offline MP3 playback, using the same Media Foundation API as files.rs.
use std::{path::{Path, PathBuf}, sync::atomic::Ordering, time::{Duration, Instant}};
use windows::{core::HSTRING, Win32::{Media::MediaFoundation::*, System::Com::*}};

fn quit() -> bool { crate::QUIT.load(Ordering::SeqCst) }

unsafe fn decode(path: &Path) -> Result<Vec<f32>, String> {
    let e = |x: windows::core::Error| x.to_string();
    let audio = MF_SOURCE_READER_FIRST_AUDIO_STREAM.0 as u32;
    let reader = MFCreateSourceReaderFromURL(&HSTRING::from(path.to_string_lossy().as_ref()), None).map_err(e)?;
    reader.SetStreamSelection(MF_SOURCE_READER_ALL_STREAMS.0 as u32, false).map_err(e)?;
    reader.SetStreamSelection(audio, true).map_err(e)?;
    let ty = MFCreateMediaType().map_err(e)?;
    ty.SetGUID(&MF_MT_MAJOR_TYPE, &MFMediaType_Audio).map_err(e)?;
    ty.SetGUID(&MF_MT_SUBTYPE, &MFAudioFormat_Float).map_err(e)?;
    reader.SetCurrentMediaType(audio, None, &ty).map_err(e)?;
    let ty = reader.GetCurrentMediaType(audio).map_err(e)?;
    let rate = ty.GetUINT32(&MF_MT_AUDIO_SAMPLES_PER_SECOND).map_err(e)?;
    let ch = ty.GetUINT32(&MF_MT_AUDIO_NUM_CHANNELS).map_err(e)? as usize;
    if !(8000..=48000).contains(&rate) || !(1..=2).contains(&ch) { return Err("unsupported MP3 format".into()); }
    let mut out = Vec::new();
    let mut index = 0u64;
    let mut next = 0u64;
    let mut prev = [0.0f32; 2];
    loop {
        if quit() { return Err("stopped".into()); }
        let (mut flags, mut sample) = (0u32, None::<IMFSample>);
        reader.ReadSample(audio, 0, None, Some(&mut flags), None, Some(&mut sample)).map_err(e)?;
        if flags & (MF_SOURCE_READERF_ERROR.0 as u32 | MF_SOURCE_READERF_CURRENTMEDIATYPECHANGED.0 as u32) != 0 { return Err("decoder format changed or failed".into()); }
        if let Some(s) = sample {
            let b = s.ConvertToContiguousBuffer().map_err(e)?;
            let (mut p, mut len, mut max) = (std::ptr::null_mut::<u8>(), 0u32, 0u32);
            b.Lock(&mut p, Some(&mut max), Some(&mut len)).map_err(e)?;
            let result = (|| -> Result<(), String> {
                if len > max || len as usize % (4 * ch) != 0 || (len > 0 && (p.is_null() || p as usize % 4 != 0)) { return Err("invalid PCM".into()); }
                if len == 0 { return Ok(()); }
                for f in std::slice::from_raw_parts(p as *const f32, len as usize / 4).chunks_exact(ch) {
                    let cur = [f[0], f[ch-1]];
                    if !cur.iter().all(|x| x.is_finite()) { return Err("invalid sample".into()); }
                    if index == 0 { prev = cur; }
                    while next <= index * 48000 {
                        let t = if index == 0 { 0.0 } else { (next - (index-1)*48000) as f32 / 48000.0 };
                        for c in 0..2 { out.push((prev[c] + (cur[c]-prev[c])*t).clamp(-1.0, 1.0)); }
                        next += rate as u64;
                        if out.len() > 48000*2*60*15 { return Err("track exceeds 15 minute prototype limit".into()); }
                    }
                    prev = cur; index += 1;
                }
                Ok(())
            })();
            let unlocked = b.Unlock().map_err(e);
            result?; unlocked?;
        }
        if flags & MF_SOURCE_READERF_ENDOFSTREAM.0 as u32 != 0 { break; }
    }
    if out.is_empty() { return Err("empty track".into()); }
    normalize(&mut out)?;
    Ok(out)
}

// Read once per game launch; invalid or missing settings retain defaults.
struct AudioConfig { target: f64, max_gain: f64, peak: f64 }
fn audio_config() -> &'static AudioConfig {
    static CONFIG: std::sync::OnceLock<AudioConfig> = std::sync::OnceLock::new();
    CONFIG.get_or_init(|| {
        let mut c = AudioConfig { target: -11.0, max_gain: 15.0, peak: -1.0 };
        if let Ok(contents) = std::fs::read_to_string(crate::our_dir().join("SelfRadio.ini")) {
            let mut audio = false;
            for line in contents.trim_start_matches('\u{feff}').lines() {
                let line = line.split([';', '#']).next().unwrap_or("").trim();
                if line.starts_with('[') { audio = line.eq_ignore_ascii_case("[Audio]"); continue; }
                if !audio { continue; }
                let Some((key, value)) = line.split_once('=') else { continue; };
                let Ok(v) = value.trim().parse::<f64>() else { continue; };
                if !v.is_finite() { continue; }
                match key.trim().to_ascii_lowercase().as_str() {
                    "targetlufs" if (-30.0..=-5.0).contains(&v) => c.target = v,
                    "maxgaindb" if (0.0..=24.0).contains(&v) => c.max_gain = v,
                    "peakceilingdb" if (-12.0..=0.0).contains(&v) => c.peak = v,
                    _ => {},
                }
            }
        }
        c
    })
}

// BS.1770-style integrated loudness at 48 kHz, with 400 ms blocks,
// 100 ms hops, absolute and relative gating. No extra dependencies.
fn normalize(pcm: &mut [f32]) -> Result<(), String> {
    let cfg = audio_config();
    const BLOCK: usize = 19200;
    const HOP: usize = 4800;
    // K-weighting: shelf followed by RLB high-pass, stereo independently.
    let mut z = [[[0.0f64; 2]; 2]; 2];
    let coeff = [
        [1.53512485958697, -2.69169618940638, 1.19839281085285, -1.69065929318241, 0.73248077421585],
        [1.0, -2.0, 1.0, -1.99004745483398, 0.99007225036621],
    ];
    let mut ring = [0.0f64; 4];
    let mut energy = 0.0f64;
    let mut blocks = Vec::new();
    let mut peak = 0.0f64;
    let mut total = 0.0f64;
    let mut count = 0usize;
    for (i, frame) in pcm.chunks_exact(2).enumerate() {
        if i % 48000 == 0 && quit() { return Err("stopped".into()); }
        let mut power = 0.0;
        for c in 0..2 {
            let mut x = frame[c] as f64;
            peak = peak.max(x.abs());
            for k in 0..2 {
                let b = coeff[k];
                let y = b[0]*x + z[c][k][0];
                z[c][k][0] = b[1]*x - b[3]*y + z[c][k][1];
                z[c][k][1] = b[2]*x - b[4]*y;
                x = y;
            }
            power += x*x;
        }
        energy += power;
        total += power;
        count += 1;
        if count % HOP == 0 {
            ring[(count/HOP-1)%4] = energy;
            energy = 0.0;
            if count >= BLOCK { blocks.push(ring.iter().sum::<f64>() / BLOCK as f64); }
        }
    }
    if count == 0 || peak <= 1e-12 { return Ok(()); }
    if blocks.is_empty() { blocks.push(total / count as f64); }
    let absolute = 10.0f64.powf((-70.0 + 0.691)/10.0);
    let mean = |threshold: f64| -> Option<f64> {
        let (sum, n) = blocks.iter().filter(|&&v| v >= threshold)
            .fold((0.0, 0usize), |(s,n), &v| (s+v,n+1));
        if n == 0 { None } else { Some(sum/n as f64) }
    };
    let Some(first) = mean(absolute) else { return Ok(()); };
    let Some(gated) = mean(absolute.max(first*0.1)) else { return Ok(()); };
    let lufs = -0.691 + 10.0*gated.log10();
    // Constant gain preserves dynamics; configurable boost and sample peak limits.
    let gain = 10.0f64.powf(((cfg.target-lufs).min(cfg.max_gain))/20.0)
        .min(10.0f64.powf(cfg.peak/20.0)/peak);
    for (i, sample) in pcm.iter_mut().enumerate() {
        if i % 96000 == 0 && quit() { return Err("stopped".into()); }
        *sample = (*sample as f64 * gain) as f32;
    }
    Ok(())
}

// RandomState supplies a fresh, OS-seeded hash state for each shuffle.
fn shuffle(list: &mut [PathBuf], previous: Option<&Path>) {
    use std::hash::{BuildHasher, Hasher};
    let seed = std::collections::hash_map::RandomState::new();
    let mut counter = 0u64;
    for i in (1..list.len()).rev() {
        let bound = (i + 1) as u64;
        let threshold = bound.wrapping_neg() % bound;
        let j = loop {
            let mut h = seed.build_hasher();
            h.write_u64(counter);
            counter = counter.wrapping_add(1);
            let x = h.finish();
            if x >= threshold { break (x % bound) as usize; }
        };
        list.swap(i, j);
    }
    if list.len() > 1 && previous.is_some_and(|p| list[0].as_path() == p) {
        list.swap(0, 1);
    }
}

fn advance(list: &mut [PathBuf], idx: usize) -> usize {
    if idx + 1 < list.len() { return idx + 1; }
    let previous = list[idx].clone();
    shuffle(list, Some(&previous));
    0
}

fn tracks(dir: &Path) -> Vec<PathBuf> {
    let mut list: Vec<_> = std::fs::read_dir(dir).into_iter().flatten().filter_map(Result::ok)
        .map(|e| e.path()).filter(|p| p.is_file() && p.extension().and_then(|s| s.to_str()).map_or(false, |s| s.eq_ignore_ascii_case("mp3"))).collect();
    list.sort(); shuffle(&mut list, None); list
}

// Decode one upcoming track on a separate COM-initialized worker.
fn preload(path: PathBuf) -> std::thread::JoinHandle<Result<Vec<f32>, String>> {
    std::thread::spawn(move || unsafe {
        CoInitializeEx(None, COINIT_MULTITHREADED).ok().map_err(|e| e.to_string())?;
        // The playback thread keeps Media Foundation started until this worker joins.
        let result = decode(&path);
        CoUninitialize();
        result
    })
}

pub fn run(base: usize) {
    let _ = audio_config();
    let dir = crate::our_dir().join("User Music");
    let _ = std::fs::create_dir_all(&dir);
    unsafe {
        if let Err(e) = CoInitializeEx(None, COINIT_MULTITHREADED).ok() { crate::log(&format!("local COM: {e}")); return; }
        if let Err(e) = MFStartup(MF_VERSION, MFSTARTUP_LITE) { crate::log(&format!("local MF: {e}")); CoUninitialize(); return; }
    }
    crate::pad::start();
    let dirs = crate::setup::dirs();
    type Pending = Option<(Vec<PathBuf>, usize, std::thread::JoinHandle<Result<Vec<f32>, String>>)>;
    let mut states: Vec<(Vec<PathBuf>, usize, usize, Vec<f32>, Pending)> = dirs.iter().map(|d| (tracks(d), 0, 0, Vec::new(), None)).collect();
    let mut selected = None::<usize>;
    let mut list = Vec::new();
    let (mut idx, mut pos) = (0usize, 0usize);
    let mut pcm = Vec::new();
    let mut pending: Option<(Vec<PathBuf>, usize, std::thread::JoinHandle<Result<Vec<f32>, String>>)> = None;
    let mut retired: Vec<std::thread::JoinHandle<Result<Vec<f32>, String>>> = Vec::new();
    let mut last_scan = Instant::now();
    while !quit() {
        // Reap discarded preloads without blocking playback.
        let mut i = 0;
        while i < retired.len() {
            if std::thread::JoinHandle::is_finished(&retired[i]) {
                let _ = retired.swap_remove(i).join();
            } else { i += 1; }
        }
        unsafe { crate::icon::keep(base); }
        let r = crate::game::radio_object(base);
        let clones: Vec<_> = crate::setup::clones().take(dirs.len()).collect();
        let tuned = if r != 0 && crate::game::radio_on(r) { unsafe { crate::game::player_station(base,r) } } else { 0 };
        let next = clones.iter().position(|&c| c != 0 && c == tuned).filter(|_| crate::inject::installed());
        let skips = crate::pad::take();
        if next != selected {
            crate::inject::local_select(next.map_or(0, |i| clones[i]));
            if let Some(i) = selected {
                states[i] = (std::mem::take(&mut list), idx, pos, std::mem::take(&mut pcm), pending.take());
            }
            if let Some(i) = next {
                let state = std::mem::replace(&mut states[i], (Vec::new(),0,0,Vec::new(),None));
                (list, idx, pos, pcm, pending) = state;
                if let Some(path) = list.get(idx) { unsafe { crate::songs::set_song(&path.file_stem().unwrap_or_default().to_string_lossy(), ""); } }
                crate::log(&format!("local station: {}", dirs[i].display()));
            }
            selected = next;
        }
        let Some(i) = selected else { std::thread::sleep(Duration::from_millis(20)); continue; };
        if !crate::inject::local_ready() { std::thread::sleep(Duration::from_millis(5)); continue; }
        let dir = &dirs[i];
        if list.is_empty() && last_scan.elapsed() >= Duration::from_secs(2) { list = tracks(&dir); last_scan = Instant::now(); }
        if list.is_empty() { unsafe { crate::songs::set_song("Add MP3 files to User Music", ""); } std::thread::sleep(Duration::from_millis(200)); continue; }
        for (t, skip) in skips { if crate::pad::fresh(t) { idx = match skip { crate::pad::Skip::Next => advance(&mut list, idx), crate::pad::Skip::Previous => (idx+list.len()-1)%list.len() }; pcm.clear(); pos=0;
            if let Some((_, _, worker)) = pending.take() { retired.push(worker); }
        } }
        if pcm.is_empty() {
            crate::inject::local_enable(false);
            match unsafe { decode(&list[idx]) } {
                Ok(data) => { pcm=data; pos=0; unsafe { crate::songs::set_song(&list[idx].file_stem().unwrap_or_default().to_string_lossy(), ""); } }
                Err(e) => { crate::log(&format!("local: {}: {e}", list[idx].display())); idx=advance(&mut list, idx); std::thread::sleep(Duration::from_millis(250)); continue; }
            }
            continue;
        }
        if pending.is_none() && retired.is_empty() {
            let mut next_list = list.clone();
            let next_idx = advance(&mut next_list, idx);
            let worker = preload(next_list[next_idx].clone());
            pending = Some((next_list, next_idx, worker));
        }
        crate::inject::local_enable(true);
        let n = crate::inject::local_space().min((pcm.len()-pos)/2);
        if n > 0 { crate::inject::local_push(&pcm[pos..pos+n*2]); pos += n*2; }
        if pos == pcm.len() && crate::inject::local_space() >= 5505 {
            if pending.as_ref().is_some_and(|(_, _, worker)| worker.is_finished()) {
                let (next_list, next_idx, worker) = pending.take().unwrap();
                list = next_list; idx = next_idx; pos = 0;
                match worker.join() {
                    Ok(Ok(data)) => {
                        pcm = data;
                        unsafe { crate::songs::set_song(&list[idx].file_stem().unwrap_or_default().to_string_lossy(), ""); }
                    }
                    Ok(Err(e)) => {
                        crate::log(&format!("local preload: {}: {e}", list[idx].display()));
                        idx = advance(&mut list, idx); pcm.clear();
                    }
                    Err(_) => { pcm.clear(); }
                }
            }
            // If the worker is still decoding, keep polling without restarting it.
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    crate::inject::local_enable(false);
    if let Some((_, _, worker)) = pending.take() { let _ = worker.join(); }
    for (_, _, _, _, p) in states { if let Some((_, _, worker)) = p { let _ = worker.join(); } }
    for worker in retired { let _ = worker.join(); }
    let _ = crate::pad::stop();
    unsafe { let _ = MFShutdown(); CoUninitialize(); }
}
