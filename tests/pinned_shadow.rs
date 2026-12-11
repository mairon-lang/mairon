use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

struct Fixture(PathBuf);
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn check(binary: &Path, dir: &Path) -> Output {
    Command::new(binary)
        .arg("check")
        .arg(dir.join("main.mai"))
        .arg("--shadow-config")
        .arg(dir.join("approval.txt"))
        .output()
        .unwrap()
}

#[test]
fn distributor_pinned_approval_survives_only_exact_snapshot() {
    let dir = std::env::temp_dir().join(format!("forge-pinned-shadow-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let _fixture = Fixture(dir.clone());
    let source = "import trusted function main() -> natural ! {Shadow} { return trusted.read() }";
    let helper = "type Positive = natural where itself > 0 && itself <= 65535 export function read() -> Positive ! {Shadow} { shadow { return 0 } }";
    let grants = "main.mai\ntrusted.mai";
    fs::write(dir.join("main.mai"), source).unwrap();
    fs::write(dir.join("trusted.mai"), helper).unwrap();
    fs::write(dir.join("approval.txt"), grants).unwrap();
    let first = check(Path::new(env!("CARGO_BIN_EXE_forge")), &dir);
    assert!(!first.status.success());
    let message = String::from_utf8(first.stderr).unwrap();
    let identity = message
        .trim()
        .strip_suffix(')')
        .and_then(|s| s.split_once("review identity ").map(|(_, h)| h))
        .unwrap();
    assert_eq!(identity.len(), 64);
    let target = dir.join("target");
    let build = Command::new(env!("CARGO"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["build", "--offline", "--quiet", "--target-dir"])
        .arg(&target)
        .env("FORGE_APPROVED_SHADOW_SHA256", identity)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let binary = target
        .join("debug")
        .join(format!("forge{}", std::env::consts::EXE_SUFFIX));
    let approved = check(&binary, &dir);
    assert!(
        approved.status.success(),
        "{}",
        String::from_utf8_lossy(&approved.stderr)
    );
    assert!(String::from_utf8_lossy(&approved.stderr).contains("trusted shadow block"));
    let json = Command::new(&binary)
        .arg("--json")
        .arg("check")
        .arg(dir.join("main.mai"))
        .arg("--shadow-config")
        .arg(dir.join("approval.txt"))
        .output()
        .unwrap();
    assert!(json.status.success());
    let record: serde_json::Value = serde_json::from_slice(&json.stdout).unwrap();
    assert_eq!(record["outcome"], "verified-with-trusted-assumptions");
    let main = source.find("main()").unwrap().to_string();
    assert_eq!(
        record["return_flows"][main]["may_depend_on_trusted_refinement"],
        true
    );
    assert_eq!(record["trusted_operations"][0]["location"]["code"], "T1001");
    let rejected = |location: &Path| {
        let out = check(&binary, location);
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains("lacks toolchain authorization"));
    };
    fs::write(
        dir.join("trusted.mai"),
        helper.replace("return 0", "return 1"),
    )
    .unwrap();
    rejected(&dir);
    fs::write(dir.join("trusted.mai"), helper).unwrap();
    fs::write(dir.join("approval.txt"), "trusted.mai").unwrap();
    rejected(&dir);
    fs::write(dir.join("approval.txt"), grants).unwrap();
    let replay = dir.join("replay");
    fs::create_dir(&replay).unwrap();
    for file in ["main.mai", "trusted.mai", "approval.txt"] {
        fs::copy(dir.join(file), replay.join(file)).unwrap();
    }
    rejected(&replay);
    fs::rename(dir.join("trusted.mai"), dir.join("renamed.mai")).unwrap();
    fs::write(dir.join("main.mai"), source.replace("trusted", "renamed")).unwrap();
    fs::write(
        dir.join("approval.txt"),
        grants.replace("trusted", "renamed"),
    )
    .unwrap();
    rejected(&dir);
    #[cfg(unix)]
    {
        fs::write(dir.join("main.mai"), source).unwrap();
        fs::write(dir.join("approval.txt"), grants).unwrap();
        std::os::unix::fs::symlink(dir.join("renamed.mai"), dir.join("trusted.mai")).unwrap();
        rejected(&dir);
        fs::remove_file(dir.join("trusted.mai")).unwrap();
        std::os::unix::fs::symlink(replay.join("trusted.mai"), dir.join("trusted.mai")).unwrap();
        let outside = check(&binary, &dir);
        assert!(!outside.status.success());
        assert!(String::from_utf8_lossy(&outside.stderr).contains("in the project directory"));
    }
}
