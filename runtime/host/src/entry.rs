//! Invoke only the position-independent leaf returned by Council's closed
//! credential rule. The mapping holds public instructions, never input data.
use crate::credential::Checked;
use std::{io, ptr::NonNull};

pub(super) struct Entry(NonNull<u8>);
impl Entry {
    pub(super) fn prepare(claim: &Checked<'_>) -> io::Result<Self> {
        if claim.windows() != cfg!(windows) {
            return Err(io::Error::other("credential target differs from host"));
        }
        let page = Self(platform::allocate()?);
        // SAFETY: this new private non-executable mapping is writable and at
        // least one OS page. Council only returns a 17-byte immutable slice.
        unsafe {
            std::ptr::copy_nonoverlapping(
                claim.entry().as_ptr(),
                page.0.as_ptr(),
                claim.entry().len(),
            )
        };
        platform::seal(page.0)?;
        // Validate that executable storage contains the same checked bytes.
        if unsafe { std::slice::from_raw_parts(page.0.as_ptr(), claim.entry().len()) }
            != claim.entry()
        {
            return Err(io::Error::other("hosted entry measurement changed"));
        }
        Ok(page)
    }
    pub(super) fn run(&self, word: &mut crate::ProtectedWord) -> u16 {
        // SAFETY: only prepare constructs Entry. The accepted C ABI body
        // overwrites the unique nonempty writable range and returns a u16
        // zero-extended into EAX. No relocations or external calls occur.
        unsafe {
            let entry: unsafe extern "C" fn(*mut u8, usize) -> u32 =
                std::mem::transmute(self.0.as_ptr());
            entry(word.address.as_ptr(), word.size) as u16
        }
    }
}
impl Drop for Entry {
    fn drop(&mut self) {
        unsafe { platform::release(self.0) }
    }
}

#[cfg(target_os = "linux")]
mod platform {
    use super::*;
    pub(super) fn allocate() -> io::Result<NonNull<u8>> {
        // READ_IMPLIES_EXEC could make an initially writable mapping executable.
        let persona = unsafe { libc::personality(0xffffffff) };
        if persona < 0 || persona & 0x0400000 != 0 {
            return Err(io::Error::other(
                "cannot establish non-executable construction mapping",
            ));
        }
        let p = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                4096,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if p == libc::MAP_FAILED {
            return Err(io::Error::last_os_error());
        }
        NonNull::new(p.cast()).ok_or_else(|| io::Error::other("invalid code mapping"))
    }
    pub(super) fn seal(p: NonNull<u8>) -> io::Result<()> {
        if unsafe { libc::mprotect(p.as_ptr().cast(), 4096, libc::PROT_READ | libc::PROT_EXEC) }
            != 0
        {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }
    pub(super) unsafe fn release(p: NonNull<u8>) {
        unsafe {
            libc::munmap(p.as_ptr().cast(), 4096);
        }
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
        fn VirtualProtect(address: *mut c_void, size: usize, protection: u32, old: *mut u32)
            -> i32;
        fn VirtualFree(address: *mut c_void, size: usize, kind: u32) -> i32;
        fn GetCurrentProcess() -> *mut c_void;
        fn FlushInstructionCache(process: *mut c_void, address: *const c_void, size: usize) -> i32;
    }
    pub(super) fn allocate() -> io::Result<NonNull<u8>> {
        NonNull::new(unsafe { VirtualAlloc(std::ptr::null_mut(), 4096, 0x3000, 0x04) }.cast())
            .ok_or_else(io::Error::last_os_error)
    }
    pub(super) fn seal(p: NonNull<u8>) -> io::Result<()> {
        let mut old = 0;
        if unsafe { VirtualProtect(p.as_ptr().cast(), 4096, 0x20, &mut old) } == 0
            || old != 4
            || unsafe { FlushInstructionCache(GetCurrentProcess(), p.as_ptr().cast(), 4096) } == 0
        {
            return Err(io::Error::other("could not seal hosted entry"));
        }
        Ok(())
    }
    pub(super) unsafe fn release(p: NonNull<u8>) {
        unsafe {
            VirtualFree(p.as_ptr().cast(), 0, 0x8000);
        }
    }
}
