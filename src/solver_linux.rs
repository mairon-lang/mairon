//! Install hard limits in the child before exec. The filter only permits the
//! native syscall ABI and permits new threads only within the solver process.
use std::{io, os::unix::process::CommandExt, process::Command};

pub fn contain(cmd: &mut Command) {
    // SAFETY: the child closure only uses stack data and raw syscalls before exec.
    let parent = std::process::id();
    unsafe {
        cmd.pre_exec(move || install(parent));
    }
}

fn install(parent: u32) -> io::Result<()> {
    #[cfg(target_arch = "x86_64")]
    const ARCH: u32 = 0xc000003e;
    #[cfg(target_arch = "aarch64")]
    const ARCH: u32 = 0xc00000b7;
    fn ins(code: u16, jt: u8, jf: u8, k: u32) -> libc::sock_filter {
        libc::sock_filter { code, jt, jf, k }
    }
    const LOAD: u16 = 0x20;
    const EQ: u16 = 0x15;
    const GE: u16 = 0x35;
    const RET: u16 = 6;
    let deny = libc::SECCOMP_RET_ERRNO | libc::EPERM as u32;
    let mut filter = [
        ins(LOAD, 0, 0, 4),
        ins(EQ, 1, 0, ARCH),
        ins(RET, 0, 0, libc::SECCOMP_RET_KILL_PROCESS),
        ins(LOAD, 0, 0, 0),
        ins(GE, 0, 1, 0x40000000),
        ins(RET, 0, 0, deny),
        // seccomp_data.args[0] starts at byte 16. The supported ABIs are
        // little endian. CLONE_THREAD keeps the task in the supervised group.
        ins(EQ, 0, 4, libc::SYS_clone as u32),
        ins(LOAD, 0, 0, 16),
        ins(0x45, 0, 1, libc::CLONE_THREAD as u32), // BPF_JSET
        ins(RET, 0, 0, libc::SECCOMP_RET_ALLOW),
        ins(RET, 0, 0, deny),
        // glibc retries thread creation with clone when clone3 is absent.
        ins(EQ, 0, 1, libc::SYS_clone3 as u32),
        ins(RET, 0, 0, libc::SECCOMP_RET_ERRNO | libc::ENOSYS as u32),
        #[cfg(target_arch = "x86_64")]
        ins(EQ, 0, 1, libc::SYS_fork as u32),
        #[cfg(target_arch = "x86_64")]
        ins(RET, 0, 0, deny),
        #[cfg(target_arch = "x86_64")]
        ins(EQ, 0, 1, libc::SYS_vfork as u32),
        #[cfg(target_arch = "x86_64")]
        ins(RET, 0, 0, deny),
        ins(EQ, 0, 1, libc::SYS_socket as u32),
        ins(RET, 0, 0, deny),
        ins(EQ, 0, 1, libc::SYS_socketpair as u32),
        ins(RET, 0, 0, deny),
        ins(EQ, 0, 1, libc::SYS_connect as u32),
        ins(RET, 0, 0, deny),
        ins(EQ, 0, 1, libc::SYS_ptrace as u32),
        ins(RET, 0, 0, deny),
        ins(EQ, 0, 1, libc::SYS_process_vm_writev as u32),
        ins(RET, 0, 0, deny),
        ins(EQ, 0, 1, libc::SYS_process_vm_readv as u32),
        ins(RET, 0, 0, deny),
        ins(EQ, 0, 1, libc::SYS_pidfd_getfd as u32),
        ins(RET, 0, 0, deny),
        ins(EQ, 0, 1, libc::SYS_io_uring_setup as u32),
        ins(RET, 0, 0, deny),
        ins(RET, 0, 0, libc::SECCOMP_RET_ALLOW),
    ];
    let program = libc::sock_fprog {
        len: filter.len() as u16,
        filter: filter.as_mut_ptr(),
    };
    // SAFETY: every pointer addresses initialized storage live across its syscall.
    unsafe {
        if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL, 0, 0, 0) != 0 {
            return Err(io::Error::last_os_error());
        }
        if libc::getppid() as u32 != parent {
            return Err(io::Error::from_raw_os_error(libc::ECHILD));
        }
        for (resource, limit) in [
            (libc::RLIMIT_AS, 384 * 1024 * 1024),
            (libc::RLIMIT_CPU, 6),
            (libc::RLIMIT_CORE, 0),
        ] {
            let bounds = libc::rlimit {
                rlim_cur: limit,
                rlim_max: limit,
            };
            if libc::setrlimit(resource, &bounds) != 0 {
                return Err(io::Error::last_os_error());
            }
        }
        if libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0
            || libc::prctl(libc::PR_SET_SECCOMP, libc::SECCOMP_MODE_FILTER, &program) != 0
        {
            return Err(io::Error::last_os_error());
        }
    }
    Ok(())
}
