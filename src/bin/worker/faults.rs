//! A verified hosted leaf has no recoverable memory-access, integer arithmetic or illegal
//! instruction fault. Terminate this one-shot worker on these fault paths.

#[cfg(target_os = "linux")]
pub(super) fn install() -> Option<()> {
    // Install the dispositions before unblocking pending faults. The
    // dedicated worker does not need to restore the issuer's signal mask.
    unsafe {
        let mut action: libc::sigaction = std::mem::zeroed();
        let mut signals: libc::sigset_t = std::mem::zeroed();
        action.sa_sigaction = libc::SIG_DFL;
        if libc::sigemptyset(&mut action.sa_mask) != 0 || libc::sigemptyset(&mut signals) != 0 {
            return None;
        }
        for signal in [libc::SIGFPE, libc::SIGILL, libc::SIGSEGV, libc::SIGBUS] {
            if libc::sigaction(signal, &action, std::ptr::null_mut()) != 0
                || libc::sigaddset(&mut signals, signal) != 0
            {
                return None;
            }
        }
        (libc::pthread_sigmask(libc::SIG_UNBLOCK, &signals, std::ptr::null_mut()) == 0)
            .then_some(())
    }
}

#[cfg(windows)]
pub(super) fn install() -> Option<()> {
    use windows_sys::Win32::{
        Foundation::{
            EXCEPTION_ACCESS_VIOLATION, EXCEPTION_DATATYPE_MISALIGNMENT,
            EXCEPTION_ILLEGAL_INSTRUCTION, EXCEPTION_INT_DIVIDE_BY_ZERO, EXCEPTION_INT_OVERFLOW,
            EXCEPTION_IN_PAGE_ERROR,
        },
        System::{
            Diagnostics::Debug::{
                AddVectoredExceptionHandler, EXCEPTION_CONTINUE_SEARCH, EXCEPTION_POINTERS,
            },
            Threading::{GetCurrentProcess, TerminateProcess},
        },
    };
    unsafe extern "system" fn dispatch(event: *mut EXCEPTION_POINTERS) -> i32 {
        // Windows supplies the record for this dispatch. Do not copy or
        // dereference its separate register context, allocate, or unwind.
        let code = unsafe { (*(*event).ExceptionRecord).ExceptionCode };
        if matches!(
            code,
            EXCEPTION_ACCESS_VIOLATION
                | EXCEPTION_DATATYPE_MISALIGNMENT
                | EXCEPTION_IN_PAGE_ERROR
                | EXCEPTION_ILLEGAL_INSTRUCTION
                | EXCEPTION_INT_DIVIDE_BY_ZERO
                | EXCEPTION_INT_OVERFLOW
        ) {
            unsafe { TerminateProcess(GetCurrentProcess(), 70) };
            std::process::abort();
        }
        EXCEPTION_CONTINUE_SEARCH
    }
    // The function is in the main executable and stays mapped until exit.
    (!unsafe { AddVectoredExceptionHandler(1, Some(dispatch)) }.is_null()).then_some(())
}

#[cfg(test)]
mod tests {
    #[test]
    fn faults_terminate_worker() {
        const CHILD: &str = "MAIRON_TEST_WORKER_FAULT";
        #[cfg(windows)]
        let cases = [
            windows_sys::Win32::Foundation::EXCEPTION_ACCESS_VIOLATION,
            windows_sys::Win32::Foundation::EXCEPTION_DATATYPE_MISALIGNMENT,
            windows_sys::Win32::Foundation::EXCEPTION_IN_PAGE_ERROR,
            windows_sys::Win32::Foundation::EXCEPTION_ILLEGAL_INSTRUCTION,
            windows_sys::Win32::Foundation::EXCEPTION_INT_DIVIDE_BY_ZERO,
            windows_sys::Win32::Foundation::EXCEPTION_INT_OVERFLOW,
        ];
        #[cfg(target_os = "linux")]
        let cases = [libc::SIGFPE, libc::SIGILL, libc::SIGSEGV, libc::SIGBUS];
        if let Ok(case) = std::env::var(CHILD) {
            let code = case.parse::<i32>().unwrap();
            assert!(cases.contains(&code));
            #[cfg(target_os = "linux")]
            unsafe {
                // Exec can preserve an ignored disposition and blocked mask.
                assert_ne!(libc::signal(code, libc::SIG_IGN), libc::SIG_ERR);
                let mut mask = std::mem::zeroed();
                assert_eq!(libc::sigemptyset(&mut mask), 0);
                assert_eq!(libc::sigaddset(&mut mask, code), 0);
                assert_eq!(
                    libc::pthread_sigmask(libc::SIG_BLOCK, &mask, std::ptr::null_mut()),
                    0
                );
                assert_eq!(
                    libc::prctl(libc::PR_SET_DUMPABLE, 0usize, 0usize, 0usize, 0usize),
                    0
                );
            }
            super::install().unwrap();
            #[cfg(target_os = "linux")]
            unsafe {
                libc::raise(code);
            }
            #[cfg(windows)]
            unsafe {
                windows_sys::Win32::System::Diagnostics::Debug::RaiseException(
                    code as u32,
                    0,
                    0,
                    std::ptr::null(),
                );
            }
            panic!("fault returned to worker");
        }
        for code in cases {
            let child = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "faults::tests::faults_terminate_worker"])
                .env(CHILD, code.to_string())
                .output()
                .unwrap();
            #[cfg(windows)]
            assert_eq!(child.status.code(), Some(70));
            #[cfg(target_os = "linux")]
            {
                use std::os::unix::process::ExitStatusExt;
                assert_eq!(child.status.signal(), Some(code));
            }
        }
    }
}
