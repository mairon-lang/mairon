use std::{
    cell::Cell,
    time::{Duration, Instant},
};

pub const SOURCE_BYTES: usize = 1024 * 1024;
pub const MODULES: usize = 128;
pub const TOKENS: usize = 65536;
pub const GENERIC_WORK: usize = TOKENS * 8;

pub struct Verification {
    deadline: Instant,
    queries: Cell<usize>,
    bytes: Cell<usize>,
}
impl Default for Verification {
    fn default() -> Self {
        Self {
            deadline: Instant::now() + Duration::from_secs(60),
            queries: Cell::new(0),
            bytes: Cell::new(0),
        }
    }
}
impl Verification {
    pub fn charge(&self, bytes: usize) -> Result<Instant, String> {
        let total = self.bytes.get().saturating_add(bytes);
        if bytes > 256 * 1024
            || total > 8 * 1024 * 1024
            || self.queries.get() >= 512
            || Instant::now() >= self.deadline
        {
            return Err("project verification budget exhausted".into());
        }
        self.bytes.set(total);
        self.queries.set(self.queries.get() + 1);
        Ok(self.deadline.min(Instant::now() + Duration::from_secs(6)))
    }
}

#[cfg(target_os = "linux")]
pub fn contain_compiler() -> Result<(), String> {
    let mut limit = libc::rlimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    // SAFETY: the rlimit storage is valid and both changes can only tighten limits.
    unsafe {
        if libc::getrlimit(libc::RLIMIT_AS, &mut limit) != 0 {
            return Err(std::io::Error::last_os_error().to_string());
        }
        limit.rlim_max = limit.rlim_max.min(4 * 1024 * 1024 * 1024);
        limit.rlim_cur = limit.rlim_cur.min(limit.rlim_max);
        if libc::setrlimit(libc::RLIMIT_AS, &limit) != 0 {
            return Err(std::io::Error::last_os_error().to_string());
        }
    }
    Ok(())
}

#[cfg(windows)]
pub fn contain_compiler() -> Result<(), String> {
    use std::{
        mem::{size_of, zeroed},
        os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle},
        ptr,
    };
    use windows_sys::Win32::System::{JobObjects::*, Threading::GetCurrentProcess};
    // SAFETY: the unnamed job is non-inheritable. Its only handle stays in
    // Forge until OS teardown so killing Forge terminates the worker tree.
    unsafe {
        let raw = CreateJobObjectW(ptr::null(), ptr::null());
        if raw.is_null() {
            return Err(std::io::Error::last_os_error().to_string());
        }
        let job = OwnedHandle::from_raw_handle(raw);
        let mut limits: JOBOBJECT_EXTENDED_LIMIT_INFORMATION = zeroed();
        limits.BasicLimitInformation.LimitFlags =
            JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE | JOB_OBJECT_LIMIT_JOB_MEMORY;
        limits.JobMemoryLimit = 2 * 1024 * 1024 * 1024;
        if SetInformationJobObject(
            job.as_raw_handle(),
            JobObjectExtendedLimitInformation,
            (&limits as *const JOBOBJECT_EXTENDED_LIMIT_INFORMATION).cast(),
            size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>() as u32,
        ) == 0
            || AssignProcessToJobObject(job.as_raw_handle(), GetCurrentProcess()) == 0
        {
            return Err(format!(
                "could not contain compiler: {}",
                std::io::Error::last_os_error()
            ));
        }
        std::mem::forget(job);
    }
    Ok(())
}

pub fn smt(args: std::fmt::Arguments<'_>) -> Result<String, String> {
    use std::fmt::{self, Write};
    struct Limited(String);
    impl Write for Limited {
        fn write_str(&mut self, part: &str) -> fmt::Result {
            if self.0.len().saturating_add(part.len()) > 256 * 1024 {
                return Err(fmt::Error);
            }
            self.0.push_str(part);
            Ok(())
        }
    }
    let mut output = Limited(String::new());
    output
        .write_fmt(args)
        .map_err(|_| "SMT serialization budget exhausted".to_owned())?;
    Ok(output.0)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn aggregate_limits_fail_closed_at_the_boundary() {
        let b = Verification::default();
        for _ in 0..512 {
            assert!(b.charge(1).is_ok());
        }
        assert!(b.charge(1).is_err());
        let b = Verification::default();
        for _ in 0..32 {
            b.charge(256 * 1024).unwrap();
        }
        assert!(b.charge(1).is_err());
        assert!(Verification::default().charge(256 * 1024 + 1).is_err());
    }
}
