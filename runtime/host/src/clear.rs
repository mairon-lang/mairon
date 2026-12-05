// Statically linked machine code in the trusted host executable. Keep a
// separate symbol at the end so validation consumes exactly the linked span.
#[cfg(all(target_arch = "x86_64", windows))]
core::arch::global_asm!(
    ".text",
    ".p2align 4",
    ".globl mairon_host_clear",
    ".globl mairon_host_clear_end",
    "mairon_host_clear:",
    "2:",
    "mov byte ptr [rcx], 0",
    "inc rcx",
    "dec rdx",
    "jnz 2b",
    "ret",
    "mairon_host_clear_end:"
);
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
core::arch::global_asm!(
    ".text",
    ".p2align 4",
    ".hidden mairon_host_clear",
    ".hidden mairon_host_clear_end",
    ".globl mairon_host_clear",
    ".globl mairon_host_clear_end",
    "mairon_host_clear:",
    "2:",
    "mov byte ptr [rdi], 0",
    "inc rdi",
    "dec rsi",
    "jnz 2b",
    "ret",
    "mairon_host_clear_end:"
);

#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
extern "C" {
    fn mairon_host_clear(address: *mut u8, size: usize);
    static mairon_host_clear_end: u8;
}

pub(super) struct CheckedWipe(unsafe extern "C" fn(*mut u8, usize));

impl CheckedWipe {
    #[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
    pub(super) fn acquire() -> std::io::Result<Self> {
        let start = mairon_host_clear as *const u8;
        let end = std::ptr::addr_of!(mairon_host_clear_end);
        if (end as usize).checked_sub(start as usize) != Some(12) {
            return Err(std::io::Error::other("unsupported host cleanup extent"));
        }
        // SAFETY: the trusted loader maps the immutable, readable .text
        // symbols above contiguously. The extent was checked before reading.
        let code = unsafe { std::slice::from_raw_parts(start, 12) };
        if !crate::erase::page_wipe(code, cfg!(windows)) {
            return Err(std::io::Error::other("host cleanup verification failed"));
        }
        Ok(Self(mairon_host_clear))
    }

    #[cfg(not(all(target_arch = "x86_64", any(windows, target_os = "linux"))))]
    pub(super) fn acquire() -> std::io::Result<Self> {
        Err(std::io::Error::other(
            "verified host cleanup unavailable for this target",
        ))
    }

    /// The caller owns a writable contiguous range of exactly size bytes.
    pub(super) unsafe fn run(&self, address: *mut u8, size: usize) {
        assert!(size > 0);
        unsafe { (self.0)(address, size) }
    }
}
