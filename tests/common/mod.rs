use std::{path::Path, process::Command};

pub fn assert_substitution_rejected(source: &Path, blocked: impl Fn() -> Command) {
    const REJECTION: &str = "untrusted runtime Z3 substitution";
    // The worker can exit before the parent finishes writing its query.
    // Establish why it exits independently of that pipe on Windows.
    #[cfg(windows)]
    {
        let worker = blocked().arg("--internal-z3-worker").output().unwrap();
        let reason = String::from_utf8_lossy(&worker.stderr);
        assert!(
            !worker.status.success() && reason.contains(REJECTION),
            "{reason}"
        );
    }
    let check = blocked().arg("check").arg(source).output().unwrap();
    let reason = String::from_utf8_lossy(&check.stderr);
    assert!(
        !check.status.success(),
        "check accepted a substituted solver"
    );
    assert!(
        reason.contains(REJECTION) || (cfg!(windows) && reason.contains("solver input failed")),
        "unexpected substitution diagnostic: {reason}"
    );
}
