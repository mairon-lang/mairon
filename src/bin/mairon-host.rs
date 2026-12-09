//! One-shot trusted worker. The issuer starts its approved worker executable
//! with the public artifact hex digest and artifact path, and designates a separate
//! inherited input pipe. Only the public u16 reply is written to stdout.
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
#[path = "worker/faults.rs"]
mod faults;
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
mod supported {
    use std::io::{self, Read, Write};

    #[cfg(target_os = "linux")]
    fn protect_crash_context() -> Option<()> {
        // Set this in the dedicated process only. Keep the setting through
        // exit, including while the host handles errors and releases storage.
        unsafe {
            if libc::prctl(libc::PR_SET_DUMPABLE, 0usize, 0usize, 0usize, 0usize) != 0
                || libc::prctl(libc::PR_GET_DUMPABLE, 0usize, 0usize, 0usize, 0usize) != 0
            {
                return None;
            }
        }
        Some(())
    }

    #[cfg(windows)]
    fn protect_crash_context() -> Option<()> {
        use std::ffi::c_void;
        use windows_sys::Win32::System::Threading::GetCurrentThreadStackLimits;
        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn WerRegisterExcludedMemoryBlock(address: *const c_void, size: u32) -> i32;
        }
        let (mut low, mut high) = (0, 0);
        // SAFETY: the OS writes both limits into local pointer-sized words.
        unsafe { GetCurrentThreadStackLimits(&mut low, &mut high) };
        let local = std::ptr::addr_of!(low) as usize;
        if low == 0 || !(low..high).contains(&local) {
            return None;
        }
        let size = u32::try_from(high - low).ok()?;
        // This is the worker's initial thread. Keep its system stack excluded
        // until process exit. WER may also record registers outside this range.
        (unsafe { WerRegisterExcludedMemoryBlock(low as *const c_void, size) } == 0).then_some(())
    }

    fn decode(text: &str, max_bytes: usize) -> Option<Vec<u8>> {
        if text.len() > max_bytes * 2
            || !text.len().is_multiple_of(2)
            || !text.bytes().all(|b| b.is_ascii_hexdigit())
        {
            return None;
        }
        (0..text.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&text[i..i + 2], 16).ok())
            .collect()
    }

    // Snapshot one regular file. Only these bytes reach digest verification,
    // Council replay and executable mapping, even if the pathname changes.
    fn artifact_snapshot(path: &std::path::Path) -> Option<Vec<u8>> {
        let mut options = std::fs::OpenOptions::new();
        options.read(true);
        #[cfg(target_os = "linux")]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.custom_flags(libc::O_NONBLOCK | libc::O_NOCTTY);
        }
        #[cfg(windows)]
        {
            use std::os::windows::fs::OpenOptionsExt;
            options.share_mode(1);
        }
        let file = options.open(path).ok()?;
        let info = file.metadata().ok()?;
        let limit = mairon_host::MAX_ARTIFACT_BYTES;
        if !info.is_file() || info.len() > limit as u64 {
            return None;
        }
        let mut image = Vec::with_capacity(info.len() as usize);
        file.take(limit as u64 + 1).read_to_end(&mut image).ok()?;
        (image.len() <= limit).then_some(image)
    }
    #[cfg(target_os = "linux")]
    fn input_pipe() -> Option<io::PipeReader> {
        use std::os::fd::{AsFd, AsRawFd};
        let fd = io::stdin().as_fd().try_clone_to_owned().ok()?;
        let mut stat = std::mem::MaybeUninit::uninit();
        // SAFETY: fd is live and stat is writable for the whole call.
        if unsafe { libc::fstat(fd.as_raw_fd(), stat.as_mut_ptr()) } != 0
            || unsafe { stat.assume_init() }.st_mode & libc::S_IFMT != libc::S_IFIFO
        {
            return None;
        }
        Some(fd.into())
    }

    #[cfg(windows)]
    fn input_pipe() -> Option<io::PipeReader> {
        use std::os::windows::io::{AsHandle, AsRawHandle};
        use windows_sys::Win32::System::Pipes::GetNamedPipeInfo;
        let handle = io::stdin().as_handle().try_clone_to_owned().ok()?;
        // SAFETY: the duplicate remains owned through the type check.
        let unused = std::ptr::null_mut();
        if unsafe { GetNamedPipeInfo(handle.as_raw_handle(), unused, unused, unused, unused) } == 0
        {
            return None;
        }
        Some(handle.into())
    }

    // Evidence of baseline process setup only. Any future live-secret path
    // also needs processor and saved-context qualification before acquisition.
    struct ReadDiscardWorker(());

    impl ReadDiscardWorker {
        fn establish() -> Option<Self> {
            protect_crash_context()?;
            crate::faults::install()?;
            Some(Self(()))
        }

        fn read_discard(self, digest: [u8; 32], image: &[u8]) -> Option<u16> {
            mairon_host::ReadDiscardGrant::issue(digest, input_pipe()?)
                .read_discard(image)
                .ok()
        }
    }
    pub(super) fn invoke() -> Option<()> {
        let mut args = std::env::args_os().skip(1);
        let digest = args.next()?;
        let image = args.next()?;
        if args.next().is_some() {
            return None;
        }
        let digest = decode(digest.to_str()?, 32)?.try_into().ok()?;
        let image = artifact_snapshot(image.as_ref())?;
        let result = ReadDiscardWorker::establish()?.read_discard(digest, &image)?;
        let mut reply = io::stdout().lock();
        reply.write_all(&result.to_le_bytes()).ok()?;
        reply.flush().ok()
    }
}

fn main() -> std::process::ExitCode {
    #[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
    if supported::invoke().is_some() {
        return std::process::ExitCode::SUCCESS;
    }
    std::process::ExitCode::FAILURE
}
