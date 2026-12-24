use crate::{check::native::NumFamily, parser::Refinement};
use std::{
    env,
    io::Write,
    path::PathBuf,
    process::{Command, Stdio},
};

pub fn smt_int(value: i128) -> String {
    if value < 0 {
        format!("(- {})", value.unsigned_abs())
    } else {
        value.to_string()
    }
}

pub fn domain(family: NumFamily, ty: Option<&Refinement<'_>>, var: &str) -> String {
    let mut formula = match family {
        NumFamily::Natural => format!("(and (<= 0 {var})"),
        NumFamily::Integer => String::from("(and true"),
    };
    if let Some(ty) = ty {
        for (op, bound) in &ty.conditions {
            let symbol = match op.text {
                "==" => "=",
                "!=" => "distinct",
                "<" => "<",
                ">" => ">",
                "<=" => "<=",
                ">=" => ">=",
                _ => unreachable!("parser validates comparisons"),
            };
            formula.push_str(&format!(" ({symbol} {var} {})", smt_int(*bound)));
        }
    }
    formula.push(')');
    formula
}

fn executable() -> Result<(PathBuf, std::fs::File), String> {
    use sha2::{Digest, Sha256};
    let path = PathBuf::from(
        option_env!("FORGE_TRUSTED_Z3").ok_or("Forge was built without a trusted Z3 path")?,
    );
    let digest = option_env!("FORGE_TRUSTED_Z3_SHA256")
        .ok_or("Forge was built without a trusted Z3 digest")?;
    if !path.is_absolute() {
        return Err("trusted Z3 must have an absolute path".into());
    }
    if env::var_os("MAIRON_Z3").is_some_and(|override_path| override_path != path.as_os_str()) {
        return Err("untrusted runtime Z3 substitution".into());
    }
    let mut file = crate::staging::locked_file(&path, false)
        .map_err(|e| format!("could not open trusted Z3: {e}"))?;
    let mut hash = Sha256::new();
    std::io::copy(&mut file, &mut hash).map_err(|e| format!("could not hash trusted Z3: {e}"))?;
    if !format!("{:x}", hash.finalize()).eq_ignore_ascii_case(digest) {
        return Err("trusted Z3 integrity check failed".into());
    }
    Ok((path, file))
}

#[cfg(windows)]
fn solver_command(path: PathBuf) -> Command {
    let mut command = Command::new(&path);
    command.args(["-in", "-smt2", "-T:5", "-memory:256"]);
    command.env_clear();
    if let Some(parent) = path.parent() {
        command.current_dir(parent);
    }
    command
}

// The worker owns the only job handle. Terminating it closes the job and
// terminates every member even if Z3 has forked or kept its pipes open.
#[cfg(windows)]
pub fn worker() -> Result<(), String> {
    use std::{
        mem::{size_of, zeroed},
        os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle},
        ptr,
    };
    use windows_sys::Win32::System::{JobObjects::*, Threading::GetCurrentProcess};
    let (path, _authenticated_file) = executable()?;
    // SAFETY: null selects default, non-inheritable security and an unnamed job.
    let raw = unsafe { CreateJobObjectW(ptr::null(), ptr::null()) };
    if raw.is_null() {
        return Err(std::io::Error::last_os_error().to_string());
    }
    // SAFETY: raw is a new, valid handle exclusively owned by this worker.
    let job = unsafe { OwnedHandle::from_raw_handle(raw) };
    // SAFETY: all fields in this Windows configuration structure accept zero.
    let mut limits: JOBOBJECT_EXTENDED_LIMIT_INFORMATION = unsafe { zeroed() };
    limits.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
        | JOB_OBJECT_LIMIT_ACTIVE_PROCESS
        | JOB_OBJECT_LIMIT_JOB_MEMORY;
    limits.BasicLimitInformation.ActiveProcessLimit = 2;
    limits.JobMemoryLimit = 384 * 1024 * 1024;
    // SAFETY: the configuration pointer and length describe the live value;
    // the job is owned and the pseudo-handle refers to this process.
    unsafe {
        if SetInformationJobObject(
            job.as_raw_handle(),
            JobObjectExtendedLimitInformation,
            (&limits as *const JOBOBJECT_EXTENDED_LIMIT_INFORMATION).cast(),
            size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>() as u32,
        ) == 0
            || AssignProcessToJobObject(job.as_raw_handle(), GetCurrentProcess()) == 0
        {
            return Err(format!(
                "could not contain solver: {}",
                std::io::Error::last_os_error()
            ));
        }
    }
    // Keep ownership until process teardown. Dropping the last handle inside
    // the worker would terminate the worker before it returns its exit status.
    std::mem::forget(job);
    let status = solver_command(path)
        .status()
        .map_err(|e| format!("could not start Z3: {e}"))?;
    if !status.success() {
        return Err(format!("Z3 failed ({status})"));
    }
    Ok(())
}

fn contained_command() -> Result<(Command, Option<std::fs::File>), String> {
    #[cfg(windows)]
    {
        let mut cmd = Command::new(std::env::current_exe().map_err(|e| e.to_string())?);
        cmd.arg("--internal-z3-worker");
        Ok((cmd, None))
    }
    #[cfg(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ))]
    {
        use std::os::fd::AsRawFd;
        let (path, file) = executable()?;
        let mut cmd = Command::new(format!("/proc/self/fd/{}", file.as_raw_fd()));
        cmd.args(["-in", "-smt2", "-T:5", "-memory:256"])
            .env_clear();
        if let Some(dir) = path.parent() {
            cmd.current_dir(dir);
        }
        crate::solver_linux::contain(&mut cmd);
        Ok((cmd, Some(file)))
    }
    #[cfg(not(any(
        windows,
        all(
            target_os = "linux",
            any(target_arch = "x86_64", target_arch = "aarch64")
        )
    )))]
    {
        Err("solver containment unavailable on this host".into())
    }
}

fn query(budget: &crate::budget::Verification, script: &str) -> Result<String, String> {
    let deadline = budget.charge(script.len())?;
    let (mut command, _authenticated_file) = contained_command()?;
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("could not start Z3: {e}"))?;
    use std::{
        io::Read,
        thread,
        time::{Duration, Instant},
    };
    fn bounded(stream: impl Read) -> std::io::Result<Vec<u8>> {
        let mut bytes = Vec::new();
        stream.take(8193).read_to_end(&mut bytes)?;
        if bytes.len() > 8192 {
            return Err(std::io::Error::other("solver output limit exceeded"));
        }
        Ok(bytes)
    }

    let mut input = child.stdin.take().expect("piped stdin");
    let stdout = child.stdout.take().expect("piped stdout");
    let stderr = child.stderr.take().expect("piped stderr");
    let bytes = script.as_bytes().to_owned();
    let writer = thread::spawn(move || input.write_all(&bytes));
    let out = thread::spawn(move || bounded(stdout));
    let err = thread::spawn(move || bounded(stderr));
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) if writer.is_finished() && out.is_finished() && err.is_finished() => {
                break status
            }
            Ok(_) if Instant::now() < deadline => thread::sleep(Duration::from_millis(5)),
            result => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(match result {
                    Err(e) => format!("could not supervise Z3: {e}"),
                    _ => "external Z3 deadline exceeded".into(),
                });
            }
        }
    };
    writer
        .join()
        .map_err(|_| "solver input worker failed")?
        .map_err(|e| format!("solver input failed: {e}"))?;
    let stdout = out
        .join()
        .map_err(|_| "solver output worker failed")?
        .map_err(|e| e.to_string())?;
    let stderr = err
        .join()
        .map_err(|_| "solver error worker failed")?
        .map_err(|e| e.to_string())?;
    if !status.success() || !stderr.is_empty() {
        return Err(format!(
            "Z3 failed ({status}): {}",
            String::from_utf8_lossy(&stderr)
        ));
    }
    String::from_utf8(stdout).map_err(|_| "invalid Z3 response encoding".into())
}

pub fn model(
    budget: &crate::budget::Verification,
    assertions: &str,
    names: &[&str],
) -> Result<Option<Vec<i128>>, String> {
    // Z3 4.8.12 (Ubuntu 24.04) only exposes the constant-array extension
    // used by dependency tags outside the restricted array logic.
    let logic = if assertions.contains("(as const (Array Int Bool))") {
        "ALL"
    } else if assertions.contains("(Array Int ") {
        "QF_AUFNIA"
    } else {
        "QF_NIA"
    };
    let mut script = crate::budget::smt(format_args!(
        "(set-logic {logic})\n{assertions}\n(check-sat)\n"
    ))?;
    match query(budget, &script)?.trim() {
        "unsat" => return Ok(None),
        "sat" => (),
        status => return Err(format!("Z3 did not establish the proof: {status}")),
    }
    // Request a model only for satisfiable obligations. Z3 treats get-value
    // after unsat as a protocol error.
    script.push_str(&format!("(get-value ({}))\n", names.join(" ")));
    let response = query(budget, &script)?;
    let tokens = response.replace('(', " ( ").replace(')', " ) ");
    let mut words = tokens.split_whitespace();
    let invalid = || format!("invalid Z3 counterexample: {}", response.trim());
    if words.next() != Some("sat") || words.next() != Some("(") {
        return Err(invalid());
    }
    let mut values = Vec::new();
    for name in names {
        if words.next() != Some("(") || words.next() != Some(*name) {
            return Err(invalid());
        }
        let val = match words.next() {
            Some("(") => {
                if words.next() != Some("-") {
                    return Err(invalid());
                }
                let mag: i128 = words
                    .next()
                    .and_then(|n| n.parse().ok())
                    .ok_or_else(invalid)?;
                if words.next() != Some(")") {
                    return Err(invalid());
                }
                mag.checked_neg().ok_or_else(invalid)?
            }
            Some(tok) => tok.parse().map_err(|_| invalid())?,
            None => return Err(invalid()),
        };
        values.push(val);
        if words.next() != Some(")") {
            return Err(invalid());
        }
    }
    if words.next() != Some(")") || words.next().is_some() {
        return Err(invalid());
    }
    Ok(Some(values))
}
