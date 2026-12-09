#![cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
//! Trusted host side of one protected input. No environment, pathname, or
//! application-selected provider is consulted. This is separate from Forge:
//! building or verifying an executable must never acquire a user's credential.
mod clear;
#[path = "../../../src/council/credential.rs"]
mod credential;
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
mod entry;
#[path = "../../../src/council/layout.rs"]
mod layout;
#[cfg(test)]
mod transfer_test;
use sha2::{Digest, Sha256};
#[path = "../../../src/council/erase.rs"]
mod erase;
use std::{io, ptr::NonNull};

/// Maximum authenticated artifact snapshot, matching the Inscription file budget.
pub const MAX_ARTIFACT_BYTES: usize = 1 << 20;

pub struct UnseenSource {
    provider: io::PipeReader,
    issuer_process: u32,
    expected_artifact: [u8; 32],
}

impl UnseenSource {
    /// The trusted issuer supplies an already-open protected input pipe and
    /// independently authorized artifact identity. No ambient handle lookup.
    pub fn issue(expected_artifact: [u8; 32], provider: io::PipeReader) -> Self {
        Self {
            provider,
            expected_artifact,
            issuer_process: std::process::id(),
        }
    }

    /// Invoke the exact artifact designated by the trusted issuer. The issuer
    /// obtains expected_artifact through its own protected authorization path.
    /// The provider must write directly into the supplied buffer and expose
    /// only content-independent acquisition status. No public Mairon code
    /// constructs this host-side object.
    #[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
    pub fn invoke(self, artifact: &[u8]) -> io::Result<u16> {
        if artifact.len() > MAX_ARTIFACT_BYTES
            || Sha256::digest(artifact)[..] != self.expected_artifact
        {
            return Err(io::Error::other("credential artifact is not authorized"));
        }
        let (claim, _) = credential::replay_read_discard(artifact).map_err(io::Error::other)?;
        let entry = entry::Entry::prepare(&claim)?;
        let mut word = self.read()?;
        let result = entry.run(&mut word);
        word.finish()?;
        if result != claim.result() {
            return Err(io::Error::other("invalid hosted return"));
        }
        Ok(result)
    }

    /// Consumes the source on every path. The provider fills the protected
    /// region directly, and partial reads are erased on failure.
    fn read(self) -> io::Result<ProtectedWord> {
        if self.issuer_process != std::process::id() {
            return Err(io::Error::other(
                "protected input belongs to another invocation",
            ));
        }
        let mut word = ProtectedWord::allocate()?;
        // Never propagate provider diagnostics: an external provider could
        // include input contents in its error text.
        if !platform::fill(&self.provider, word.slot::<2>()?) {
            word.finish()?;
            return Err(io::Error::other("protected input acquisition failed"));
        }
        Ok(word)
    }
}

/// Opaque to the application. No data accessor, cloning, display, or default.
struct ProtectedWord {
    wipe: clear::CheckedWipe,
    address: Option<NonNull<u8>>,
    size: usize,
}

impl ProtectedWord {
    fn allocate() -> io::Result<Self> {
        let wipe = clear::CheckedWipe::acquire()?;
        let (address, size) = platform::allocate()?;
        Ok(Self {
            address: Some(address),
            size,
            wipe,
        })
    }
    fn base(&self) -> NonNull<u8> {
        self.address.expect("protected mapping already released")
    }
    fn slot<const N: usize>(&mut self) -> io::Result<&mut [u8; N]> {
        if N == 0 || N > self.size {
            return Err(io::Error::other("invalid protected slot extent"));
        }
        // SAFETY: the live private mapping covers N bytes. The borrow of
        // the owner prevents another slot borrow or disposal until it ends.
        Ok(unsafe { &mut *self.base().as_ptr().cast::<[u8; N]>() })
    }
    fn erase(&mut self) {
        // SAFETY: the unique owner holds a nonempty live writable mapping.
        unsafe { self.wipe.run(self.base().as_ptr(), self.size) }
        std::sync::atomic::compiler_fence(std::sync::atomic::Ordering::SeqCst);
    }
    fn finish(mut self) -> io::Result<()> {
        self.cleanup()
    }

    fn cleanup(&mut self) -> io::Result<()> {
        self.cleanup_with(|address, size| {
            // SAFETY: cleanup_with passes the owned mapping once, after erasure.
            unsafe { platform::release(address, size) }
        })
    }

    fn cleanup_with(
        &mut self,
        release: impl FnOnce(NonNull<u8>, usize) -> io::Result<()>,
    ) -> io::Result<()> {
        if let Some(address) = self.address {
            self.erase();
            // After this attempt a failed release leaves a zeroed mapping.
            // Never retry using an address whose ownership may have changed.
            self.address = None;
            release(address, self.size)?;
        }
        Ok(())
    }
}
impl Drop for ProtectedWord {
    fn drop(&mut self) {
        // The unwind path also wipes before release. Ordinary invocations
        // use finish() so they can report disposal failure to the issuer.
        let _ = self.cleanup();
    }
}

#[cfg(target_os = "linux")]
mod platform {
    use super::*;
    pub fn fill(pipe: &io::PipeReader, destination: &mut [u8]) -> bool {
        use std::os::fd::AsRawFd;
        // The kernel writes directly into the locked extent. Short/error
        // reads including interruptions fail and the owner clears the page.
        unsafe {
            libc::read(
                pipe.as_raw_fd(),
                destination.as_mut_ptr().cast(),
                destination.len(),
            ) == destination.len() as isize
        }
    }
    // Both code construction and protected data start in private NX storage.
    pub(super) fn map_writable(size: usize) -> io::Result<NonNull<u8>> {
        let persona = unsafe { libc::personality(0xffffffff) };
        if persona < 0 || persona & libc::READ_IMPLIES_EXEC != 0 {
            return Err(io::Error::other("cannot establish non-executable mapping"));
        }
        let p = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                size,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if p == libc::MAP_FAILED {
            return Err(io::Error::last_os_error());
        }
        NonNull::new(p.cast()).ok_or_else(|| {
            unsafe {
                libc::munmap(p, size);
            }
            io::Error::other("null host mapping")
        })
    }

    pub fn allocate() -> io::Result<(NonNull<u8>, usize)> {
        // SAFETY: query page size and create a private anonymous allocation.
        let n = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        if n < 2 {
            return Err(io::Error::other("invalid host page size"));
        }
        let size = n as usize;
        let address = map_writable(size)?;
        let p = address.as_ptr().cast();
        // SAFETY: all operations address the same new page, before any provider runs.
        if unsafe {
            libc::madvise(p, size, libc::MADV_DONTDUMP) != 0
                || libc::madvise(p, size, libc::MADV_WIPEONFORK) != 0
                || libc::mlock(p, size) != 0
        } {
            let failure = io::Error::last_os_error();
            unsafe {
                libc::munmap(p, size);
            }
            return Err(failure);
        }
        Ok((address, size))
    }
    pub unsafe fn release(p: NonNull<u8>, size: usize) -> io::Result<()> {
        // Unmapping releases the lock, after erasure, without an unlocked interval.
        if unsafe { libc::munmap(p.as_ptr().cast(), size) } != 0 {
            return Err(io::Error::other("protected page release failed"));
        }
        Ok(())
    }
}

#[cfg(windows)]
mod platform {
    use super::*;
    use std::ffi::c_void;
    #[link(name = "kernel32")]
    extern "system" {
        fn VirtualAlloc(
            address: *mut c_void,
            size: usize,
            kind: u32,
            protection: u32,
        ) -> *mut c_void;
        fn VirtualLock(address: *mut c_void, size: usize) -> i32;
        fn VirtualFree(address: *mut c_void, size: usize, kind: u32) -> i32;
        fn WerRegisterExcludedMemoryBlock(address: *const c_void, size: u32) -> i32;
        fn WerUnregisterExcludedMemoryBlock(address: *const c_void) -> i32;
    }
    pub fn fill(pipe: &io::PipeReader, destination: &mut [u8]) -> bool {
        use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};
        use windows_sys::Win32::{
            Foundation::{GetLastError, ERROR_IO_PENDING},
            Storage::FileSystem::ReadFile,
            System::{
                Threading::CreateEventW,
                IO::{GetOverlappedResult, OVERLAPPED},
            },
        };
        // A private event and unique OVERLAPPED keep asynchronous completion
        // bound to this read. No release or erase may race pending kernel IO.
        unsafe {
            let raw = CreateEventW(std::ptr::null(), 1, 0, std::ptr::null());
            if raw.is_null() {
                return false;
            }
            let event = OwnedHandle::from_raw_handle(raw);
            let mut op: OVERLAPPED = std::mem::zeroed();
            op.hEvent = event.as_raw_handle();
            let handle = pipe.as_raw_handle();
            if ReadFile(
                handle,
                destination.as_mut_ptr(),
                destination.len() as u32,
                std::ptr::null_mut(),
                &mut op,
            ) == 0
                && GetLastError() != ERROR_IO_PENDING
            {
                return false;
            }
            let mut count = 0;
            GetOverlappedResult(handle, &op, &mut count, 1) != 0
                && count as usize == destination.len()
        }
    }
    pub fn allocate() -> io::Result<(NonNull<u8>, usize)> {
        // Windows x64 base pages are 4096 bytes. No executable access.
        let size = 4096;
        // SAFETY: request a fresh committed private region.
        let p = unsafe { VirtualAlloc(std::ptr::null_mut(), size, 0x3000, 0x04) };
        let address = NonNull::new(p.cast()).ok_or_else(io::Error::last_os_error)?;
        // SAFETY: neither registration receives uninitialized secret material.
        let result = if unsafe { VirtualLock(p, size) } == 0 {
            Err(io::Error::last_os_error())
        } else if unsafe { WerRegisterExcludedMemoryBlock(p, size as u32) } != 0 {
            Err(io::Error::other("protected page dump exclusion failed"))
        } else {
            Ok(())
        };
        if let Err(e) = result {
            unsafe {
                VirtualFree(p, 0, 0x8000);
            }
            return Err(e);
        }
        Ok((address, size))
    }
    pub unsafe fn release(p: NonNull<u8>, _: usize) -> io::Result<()> {
        // Retain a zeroed mapping if unregistration fails. Its address cannot
        // then be recycled while the stale exclusion is registered.
        unsafe {
            if WerUnregisterExcludedMemoryBlock(p.as_ptr().cast()) != 0
                || VirtualFree(p.as_ptr().cast(), 0, 0x8000) == 0
            {
                return Err(io::Error::other("protected page release failed"));
            }
        }
        Ok(())
    }
}

#[cfg(not(any(windows, target_os = "linux")))]
mod platform {
    use super::*;
    pub fn fill(_: &io::PipeReader, _: &mut [u8]) -> bool {
        false
    }
    pub fn allocate() -> io::Result<(NonNull<u8>, usize)> {
        Err(io::Error::other(
            "protected input unsupported on this target",
        ))
    }
    pub unsafe fn release(_: NonNull<u8>, _: usize) -> io::Result<()> {
        Err(io::Error::other("protected page release unavailable"))
    }
}

#[cfg(all(test, target_arch = "x86_64", any(windows, target_os = "linux")))]
mod tests {
    use super::*;
    fn pipe(bytes: &[u8]) -> io::PipeReader {
        use std::io::Write;
        let (reader, mut writer) = io::pipe().unwrap();
        writer.write_all(bytes).unwrap();
        reader
    }
    #[test]
    fn protected_word_acquires_exactly_two_bytes_and_erases() {
        let mut word = UnseenSource::issue([0; 32], pipe(&[0x34, 0x12]))
            .read()
            .unwrap();
        assert_eq!(*word.slot::<2>().unwrap(), [0x34, 0x12]);
        word.erase();
        // SAFETY: this test still owns the live mapping and checks the whole page.
        let page = unsafe { std::slice::from_raw_parts(word.base().as_ptr(), word.size) };
        assert!(page.iter().all(|b| *b == 0));
    }

    #[test]
    fn failed_release_sees_only_zeroes_and_is_never_retried() {
        let mut word = ProtectedWord::allocate().unwrap();
        let address = word.base();
        let size = word.size;
        // Public fixture marks the entire owned mapping, including its tail.
        unsafe { address.as_ptr().write_bytes(0xa5, size) };
        let failure = word.cleanup_with(|p, len| {
            assert_eq!((p, len), (address, size));
            let erased = unsafe { std::slice::from_raw_parts(p.as_ptr(), len) };
            assert!(erased.iter().all(|&b| b == 0));
            Err(io::Error::other("simulated disposal failure"))
        });
        assert_eq!(
            failure.unwrap_err().to_string(),
            "simulated disposal failure"
        );
        word.cleanup_with(|_, _| panic!("duplicate release"))
            .unwrap();
        drop(word);
        // The simulated OS failure retained this mapping. The test owns it.
        unsafe { platform::release(address, size) }.unwrap();
    }
    #[cfg(target_os = "linux")]
    #[test]
    fn host_mapping_has_required_kernel_flags() {
        let word = UnseenSource::issue([0; 32], pipe(&[0, 0])).read().unwrap();
        let wanted = word.base().as_ptr() as usize;
        let maps = std::fs::read_to_string("/proc/self/smaps").unwrap();
        let mut inside = false;
        for line in maps.lines() {
            let first = line.split_whitespace().next().unwrap_or("");
            if let Some((lo, hi)) = first.split_once('-') {
                if let (Ok(lo), Ok(hi)) =
                    (usize::from_str_radix(lo, 16), usize::from_str_radix(hi, 16))
                {
                    inside = (lo..hi).contains(&wanted);
                }
            }
            if inside && line.starts_with("VmFlags:") {
                let flags: Vec<_> = line.split_whitespace().collect();
                for required in ["lo", "dd", "wf"] {
                    assert!(flags.contains(&required), "{line}");
                }
                assert!(!flags.contains(&"ex"));
                return;
            }
        }
        panic!("missing protected mapping flags");
    }
    #[test]
    fn truncated_or_failed_input_never_returns_a_word() {
        assert!(UnseenSource::issue([0; 32], pipe(&[1])).read().is_err());
        let error = UnseenSource::issue([0; 32], pipe(&[]))
            .read()
            .err()
            .unwrap();
        assert_eq!(error.to_string(), "protected input acquisition failed");
    }
}
