// Assumed when the system does not tell.
const UNKNOWN: usize = 2 << 30;

// How much physical memory is free, in bytes.
#[cfg(windows)]
pub fn available() -> usize {
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GlobalMemoryStatusEx(status: *mut u64) -> i32;
    }

    // `MEMORYSTATUSEX` is 64 bytes: its own length and the load in the first eight, then the total and the available bytes.
    let mut status = [64u64, 0, 0, 0, 0, 0, 0, 0];
    // SAFETY: the call writes only the 64 bytes that `status` has and says it has.
    let known = unsafe { GlobalMemoryStatusEx(status.as_mut_ptr()) } != 0;
    if known { status[2] as usize } else { UNKNOWN }
}

#[cfg(not(windows))]
pub fn available() -> usize {
    let read = || {
        let text = std::fs::read_to_string("/proc/meminfo").ok()?;
        let line = text
            .lines()
            .find_map(|line| line.strip_prefix("MemAvailable:"))?;
        line.split_whitespace().next()?.parse::<usize>().ok()
    };

    read().map_or(UNKNOWN, |kilobytes| kilobytes.saturating_mul(1024))
}

// The most physical memory this process has held so far, in bytes, if the system tells.
#[cfg(all(windows, target_pointer_width = "64"))]
pub fn peak() -> Option<usize> {
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn K32GetProcessMemoryInfo(process: isize, counters: *mut u64, size: u32) -> i32;
    }

    // `PROCESS_MEMORY_COUNTERS` is 72 bytes on 64 bits: its own length and the page faults in the first eight, then the peak working set.
    let mut counters = [72u64, 0, 0, 0, 0, 0, 0, 0, 0];
    // SAFETY: -1 stands for this process, and the call writes only the 72 bytes that `counters` has and says it has.
    let known = unsafe { K32GetProcessMemoryInfo(-1, counters.as_mut_ptr(), 72) } != 0;
    known.then_some(counters[1] as usize)
}

#[cfg(not(all(windows, target_pointer_width = "64")))]
pub fn peak() -> Option<usize> {
    let text = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = text.lines().find_map(|line| line.strip_prefix("VmHWM:"))?;
    let kilobytes = line.split_whitespace().next()?.parse::<usize>().ok()?;
    Some(kilobytes.saturating_mul(1024))
}

// Bytes as megabytes for a report, or `unknown`.
pub fn megabytes(bytes: Option<usize>) -> String {
    bytes.map_or_else(
        || "unknown".to_string(),
        |bytes| format!("{:.1} MB", bytes as f64 / (1 << 20) as f64),
    )
}
