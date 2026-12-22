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
        let line = text.lines().find_map(|line| line.strip_prefix("MemAvailable:"))?;
        line.split_whitespace().next()?.parse::<usize>().ok()
    };

    read().map_or(UNKNOWN, |kilobytes| kilobytes.saturating_mul(1024))
}
