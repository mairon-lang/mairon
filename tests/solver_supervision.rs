#![cfg(any(
    windows,
    all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    )
))]

use sha2::{Digest, Sha256};
use std::{
    fs,
    path::PathBuf,
    process::Command,
    time::{Duration, Instant},
};

struct Fixture(PathBuf);
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn solver_protocol_and_containment_fail_closed() {
    let dir = std::env::temp_dir().join(format!("forge-solver-fixture-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let _fixture = Fixture(dir.clone());
    let fake = dir.join("fixture.exe");
    let source = dir.join("fixture.rs");
    fs::write(
        &source,
        r#"
use std::{fs,io::{self, Read},process::{self,Command},time::Duration};
fn main() {
    if std::env::args().nth(1).as_deref()==Some("child") { return; }
    let mut script=String::new();
    io::stdin().read_to_string(&mut script).unwrap();
    match fs::read_to_string("mode").unwrap().as_str() {
        #[cfg(target_os="linux")]
        "next-query"=>{let exe=std::env::current_exe().unwrap(); fs::rename(&exe,exe.with_extension("original")).unwrap(); fs::write(exe,b"replacement").unwrap();println!("sat");}
        #[cfg(target_os="linux")]
        "parent"=>{fs::write("solver-pid",process::id().to_string()).unwrap();std::thread::sleep(Duration::from_secs(30));}
        "unknown"=>println!("unknown"),
        "mixed"=>println!("unsat\nsat"),
        "stderr"=>{println!("unsat");eprintln!("diagnostic");}
        "model"=>if script.contains("get-value"){println!("sat ((wrong 7))")}else{println!("sat")},
        "exit"=>process::exit(2),
        "overflow"=>println!("{}", "a".repeat(9000)),
        "timeout"=>std::thread::sleep(Duration::from_secs(30)),
        "child"=>match Command::new(std::env::current_exe().unwrap()).arg("child").status(){
            Ok(s) if s.success()=>println!("unsat"),
            _=>{eprintln!("descendant denied");process::exit(1);}
        },
        _=>println!("unsat")
    }
}
"#,
    )
    .unwrap();
    let compiler = env!(
        "FORGE_TRUSTED_RUSTC",
        "tests require the pinned native compiler"
    );
    assert!(Command::new(compiler)
        .arg(&source)
        .arg("-o")
        .arg(&fake)
        .status()
        .unwrap()
        .success());
    let digest = format!("{:x}", Sha256::digest(fs::read(&fake).unwrap()));
    let target = dir.join("target");
    let build = Command::new(env!("CARGO"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["build", "--offline", "--quiet", "--target-dir"])
        .arg(&target)
        .env("FORGE_TRUSTED_Z3", &fake)
        .env("FORGE_TRUSTED_Z3_SHA256", digest)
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
    let input = dir.join("main.mai");
    fs::write(
        &input,
        "type Word = natural where itself <= 65535 function f(x: Word) -> natural { return x }",
    )
    .unwrap();
    let reject = |expected: &str| {
        let out = Command::new(&binary)
            .arg("check")
            .arg(&input)
            .env_remove("MAIRON_Z3")
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && err.contains(expected),
            "{expected}: {err}"
        );
    };
    for (mode, reason) in [
        ("unknown", "did not establish"),
        ("mixed", "did not establish"),
        ("model", "invalid Z3 counterexample"),
        ("exit", "Z3 failed"),
        ("stderr", "diagnostic"),
        ("overflow", "output limit"),
        ("child", "descendant denied"),
        ("timeout", "deadline"),
    ] {
        fs::write(dir.join("mode"), mode).unwrap();
        let start = Instant::now();
        reject(reason);
        assert!(start.elapsed() < Duration::from_secs(25));
    }
    #[cfg(target_os = "linux")]
    {
        fs::write(dir.join("mode"), "parent").unwrap();
        let mut forge = Command::new(&binary)
            .arg("check")
            .arg(&input)
            .env_remove("MAIRON_Z3")
            .spawn()
            .unwrap();
        let marker = dir.join("solver-pid");
        let until = Instant::now() + Duration::from_secs(4);
        while !marker.is_file() && Instant::now() < until {
            std::thread::sleep(Duration::from_millis(10));
        }
        let pid = fs::read_to_string(marker).unwrap();
        forge.kill().unwrap();
        forge.wait().unwrap();
        let until = Instant::now() + Duration::from_secs(2);
        while fs::read_to_string(format!("/proc/{pid}/status"))
            .is_ok_and(|s| !s.contains("State:\tZ"))
        {
            assert!(Instant::now() < until, "solver survived parent termination");
            std::thread::sleep(Duration::from_millis(10));
        }
        fs::write(dir.join("mode"), "next-query").unwrap();
        reject("integrity check failed");
    }
    fs::write(&fake, b"fixture replacement").unwrap();
    reject("integrity check failed");
    fs::remove_file(&fake).unwrap();
    reject("could not open trusted Z3");
    let checked = Command::new(env!("CARGO_BIN_EXE_forge"))
        .args(["--json", "check"])
        .arg(&input)
        .output()
        .unwrap();
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    let certificate = dir.join("record.json");
    fs::write(&certificate, checked.stdout).unwrap();
    let replay = Command::new(&binary)
        .args(["--json", "verify-intervals"])
        .arg(&input)
        .arg(&certificate)
        .output()
        .unwrap();
    assert!(
        replay.status.success(),
        "{}",
        String::from_utf8_lossy(&replay.stderr)
    );
    let record: serde_json::Value = serde_json::from_slice(&replay.stdout).unwrap();
    assert_eq!(record["outcome"], "listed-intervals-verified");
}
