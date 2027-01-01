use std::{
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};

const PORT: &str = "type Port = natural where itself >= 1 && itself <= 65535\n";
const WORD: &str = "type Word = natural where itself <= 65535\n";

fn forge(command: &str, source: &str, expected: Option<&str>) {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let path: PathBuf = std::env::temp_dir().join(format!(
        "mairon-{}-{}.mai",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_forge"))
        .arg(command)
        .arg(&path)
        .output()
        .unwrap();
    fs::remove_file(path).unwrap();
    let diagnostic = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.success(), expected.is_none(), "{diagnostic}");
    if let Some(message) = expected {
        assert!(diagnostic.contains(message), "{diagnostic}");
    } else {
        assert!(!output.stdout.is_empty());
    }
}

#[test]
fn generic_declaration_diagnostics() {
    forge(
        "parse",
        "bundle Box<T>{value:T} function wrap<U>(x:U)->Box<U>{return Box<U>{value:x}}",
        None,
    );
    for (source, reason) in [
        (
            "function f<X,X>(x:X)->X{return x}",
            "duplicate type parameter",
        ),
        ("function f<X>() -> bool{return false}", "cannot infer 'X'"),
        (
            "bundle Box<X>{value:X} function f(x:Box)->bool{return true}",
            "expects 1 type arguments",
        ),
        (
            "either Tree<T>{End More{next:Tree<Tree<T>>}}",
            "infinite layout",
        ),
        (
            "function f<T>(x:T)->T{return x} function main()->bool{return f<bool>(true)}",
            "ordinary call",
        ),
    ] {
        forge("check", source, Some(reason));
    }
}

#[test]
fn refinement_and_assignment_fixtures_parse_and_check() {
    for command in ["parse", "check"] {
        forge(command, include_str!("fixtures/port.mai"), None);
        forge(command, include_str!("fixtures/mutation.mai"), None);
        forge(command, include_str!("fixtures/conditional.mai"), None);
    }
}

#[test]
fn security_examples_parse_and_check() {
    for path in [
        "heartbeat/main.mai",
        "batch-transfer/main.mai",
        "truetype/main.mai",
        "pdf-calculator/main.mai",
        "protected-credential/comparison.mai",
        "protected-credential/hosted.mai",
        "file-lifecycle/main.mai",
    ] {
        for command in ["parse", "check"] {
            let output = Command::new(env!("CARGO_BIN_EXE_forge"))
                .arg(command)
                .arg(PathBuf::from("examples").join(path))
                .output()
                .unwrap();
            assert!(output.status.success(), "{command} {path}: {output:?}");
        }
    }
}

#[test]
fn security_examples_reject_unsafe_changes() {
    let dir = std::env::temp_dir().join(format!("mairon-obligations-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let mut failures = Vec::new();
    for (project, entry, module, from, to, code, category, expected) in [
        (
            "heartbeat",
            "main",
            "main",
            "if claimed > payload.length { return Response.Rejected }",
            "",
            "F1105",
            "bounds",
            "safe access to 'reply'",
        ),
        (
            "heartbeat",
            "main",
            "main",
            "if claimed > payload.length { return Response.Rejected }",
            "bind length: Length to claimed",
            "F1104",
            "refinement",
            "binding 'length' violates",
        ),
        (
            "heartbeat",
            "main",
            "main",
            "payload[i]",
            "payload[i + 1]",
            "F1105",
            "bounds",
            "safe access to 'payload'",
        ),
        (
            "truetype",
            "main",
            "main",
            "if length > font.length - offset { return 256 }",
            "",
            "F1105",
            "bounds",
            "cannot establish aggregate bundle predicate",
        ),
        (
            "truetype",
            "main",
            "main",
            "where itself.offset + itself.length <= 48",
            "",
            "F1102",
            "bounds",
            "outside length 48",
        ),
        (
            "batch-transfer",
            "main",
            "main",
            "while ledger",
            "set ledger.available to 999 while ledger",
            "F1104",
            "refinement",
            "999 violates itself == 1000",
        ),
        (
            "batch-transfer",
            "main",
            "main",
            "count * amount",
            "count * amount * 18446744073709551615",
            "F1102",
            "arithmetic",
            "exceeds supported 64-bit",
        ),
        (
            "pdf-calculator",
            "main",
            "main",
            "if depth >= 2 { return Step<T>.Full }",
            "",
            "F1102",
            "bounds",
            "invalid access to 'next'",
        ),
        (
            "pdf-calculator",
            "main",
            "main",
            "if depth < 2 { return Step<Number>.Short }",
            "",
            "F1102",
            "arithmetic",
            "is below zero",
        ),
        (
            "pdf-calculator",
            "main",
            "main",
            "if right == 0",
            "if right == 1",
            "F1102",
            "arithmetic",
            "divisor is zero",
        ),
        (
            "protected-credential",
            "comparison",
            "comparison",
            "-> Unseen<bool>",
            "-> bool",
            "F1302",
            "confidentiality",
            "secret value cannot become a public value",
        ),
        (
            "protected-credential",
            "comparison",
            "comparison",
            "return result",
            "if result { return Unseen(true) } return Unseen(false)",
            "F1301",
            "confidentiality",
            "secret values cannot control a branch",
        ),
        (
            "protected-credential",
            "hosted",
            "hosted",
            "65535",
            "65534",
            "F0002",
            "source",
            "UnseenSource requires a complete 0..=65535 natural refinement without excluded values",
        ),
        (
            "file-lifecycle",
            "main",
            "file",
            "bind closed to release(owned)",
            "",
            "F0002",
            "source",
            "resource 'owned' leaves scope without a move",
        ),
        (
            "file-lifecycle",
            "main",
            "file",
            "return success",
            "return acquired(show owned)",
            "F1201",
            "ownership",
            "resource 'owned' already moved",
        ),
        (
            "file-lifecycle",
            "main",
            "file",
            "bind closed to release(owned)",
            "bind copy to owned bind closed to release(owned) bind again to release(copy)",
            "F1201",
            "ownership",
            "resource 'owned' already moved",
        ),
        (
            "file-lifecycle",
            "main",
            "file",
            "start owned at",
            "bind owned to",
            "F0002",
            "source",
            "lend requires a mutable local",
        ),
        (
            "file-lifecycle",
            "main",
            "main",
            "! {Disk}",
            "",
            "F1401",
            "effect",
            "calling 'try_open' requires capability 'Disk' in 'probe'",
        ),
    ] {
        let root = PathBuf::from("examples").join(project);
        let name = format!("{module}.mai");
        let source = fs::read_to_string(root.join(&name)).unwrap();
        assert!(source.contains(from), "{project}: {from}");
        fs::write(dir.join(&name), source.replacen(from, to, 1)).unwrap();
        let sibling = match (project, module) {
            ("truetype", _) => Some("decoding.mai"),
            ("file-lifecycle", "main") => Some("file.mai"),
            ("file-lifecycle", _) => Some("main.mai"),
            _ => None,
        };
        if let Some(file) = sibling {
            fs::copy(root.join(file), dir.join(file)).unwrap();
        }
        let output = Command::new(env!("CARGO_BIN_EXE_forge"))
            .args(["--json", "check"])
            .arg(dir.join(format!("{entry}.mai")))
            .output()
            .unwrap();
        fs::remove_file(dir.join(&name)).unwrap();
        if let Some(file) = sibling {
            fs::remove_file(dir.join(file)).unwrap();
        }
        let diagnostic: serde_json::Value = serde_json::from_slice(&output.stderr)
            .unwrap_or_else(|error| panic!("{project}: {from}: {error}: {output:?}"));
        let details = &diagnostic["details"];
        let obligation_matches = match (project, category, code) {
            ("heartbeat", "bounds", _) => {
                details["obligation"] == "index"
                    && details["abstraction"] == "loop-invariant"
                    && details["length"] == "4"
            }
            ("truetype", "bounds", "F1102") => details["length"] == "48",
            ("batch-transfer", "arithmetic", _) => details["counterexample"]["operator"] == "*",
            ("pdf-calculator", "bounds", _) => details["index"] == "2" && details["length"] == "2",
            ("pdf-calculator", "arithmetic", _) if expected == "is below zero" => {
                details["counterexample"]["operator"] == "-"
                    && details["counterexample"]["right"] == 2
            }
            ("pdf-calculator", "arithmetic", _) => {
                details["counterexample"]["operator"] == "%"
                    && details["counterexample"]["right"] == 0
            }
            ("protected-credential", _, "F1302") => {
                details["actual_type"] == "Unseen<bool>" && details["expected_type"] == "bool"
            }
            _ => true,
        };
        if output.status.code() != Some(1)
            || diagnostic["outcome"] != "rejected"
            || diagnostic["code"] != code
            || diagnostic["category"] != category
            || !diagnostic["path"]
                .as_str()
                .is_some_and(|path| std::path::Path::new(path).ends_with(&name))
            || !diagnostic["message"]
                .as_str()
                .is_some_and(|message| message.contains(expected))
            || !obligation_matches
        {
            failures.push(format!(
                "{project}: {from}: {}: {diagnostic}",
                output.status
            ));
        }
    }
    fs::remove_dir(dir).unwrap();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn conditional_scope_and_function_completion() {
    let valid = [
        "function f(flag: bool) -> natural { if flag { return 7 } return 9 }",
        "function f() -> natural { if true { return 7 } }",
        "function f(flag: bool) -> natural { start value at 10 if flag {} else { set value to 20 } return value }",
        "function f(flag: bool, a: FileHandle) -> FileHandle { if flag { return a } return a }",
        "function f(permit: show FileRead) -> natural ! {Disk} { if bind h to Disk.open(permit) { Disk.close(h) } else {} return 7 }",
    ];
    for source in valid {
        forge("check", source, None);
    }

    for (source, diagnostic) in [
        (
            "function f(flag: bool) -> natural { if flag { return 7 } }",
            "reachable function fallthrough",
        ),
        (
            "function f() -> natural {}",
            "reachable function fallthrough",
        ),
        (
            "function f(flag: bool) -> natural { if flag { bind branch_local to 7 } return branch_local }",
            "unknown parameter or local",
        ),
        (
            "function f(flag: bool, a: FileHandle) -> natural ! {Disk} { if flag { Disk.close(a) } return 0 }",
            "incompatible ownership",
        ),
        (
            "function f(permit: show FileRead) -> natural ! {Disk} { if bind h to Disk.open(permit) {} else {} return 7 }",
            "leaves scope without a move",
        ),
        (
            "function f(flag: bool) -> natural { start d at 1 if d != 0 { if flag { set d to 0 } return 12 / d } return 0 }",
            "divisor is zero",
        ),
    ] {
        forge("check", source, Some(diagnostic));
    }
}

#[test]
fn unit_requires_an_explicit_typed_return() {
    forge(
        "check",
        "function produce() -> unit { return } function forward() -> unit { return produce() }",
        None,
    );
    for (source, diagnostic) in [
        ("function f() -> unit {}", "reachable function fallthrough"),
        ("function f() -> natural { return }", "bare return requires a unit result type"),
        ("function f() -> unit { return 0 }", "cannot return 'unit'"),
        ("function f() -> unit { return unit }", "unknown parameter or local"),
        ("function f() -> unit { return () }", "expected integer or identifier"),
        (
            "function f() -> unit { return } function g() -> natural { if f() { return 0 } return 1 }",
            "guard requires a public bool",
        ),
    ] {
        forge("check", source, Some(diagnostic));
    }
}

#[test]
fn affine_induction() {
    // The stuttering edge is safe. Its invariant excludes the false guard.
    forge("check", "function main() -> natural { start n at 0 while n < 10 { if n == 3 { continue } set n to n + 1 } return n }",None);
    forge("check", "function main() -> unit { start x at 0 start y at 100 while true { if x == 100 { set x to 0 set y to 99 } else { set x to x + 1 set y to y - 1 } } }",Some(""));
    forge("check", "function main() -> unit { start a at 0 start b at 0 while true { if a == 5 { set b to b + 1 continue } set a to 5 set b to 0 } }",Some(""));

    forge("check","type Total = natural where itself == 50 function main() -> natural { start remaining at 13 start produced at 11 while remaining > 0 { bind total: Total to produced + remaining * 3 set remaining to remaining - 1 set produced to produced + 2 } return produced }",Some(""));
    forge("check", "function main() -> natural { start n at 0 while n < 3 { while n < 2 { if n == 1 { continue } break } set n to n + 1 } return n }", Some("earlier transfers"));
    // The true guard on the previous iteration and the false exit guard
    // must not share a symbol. Even a nonempty loop has reachable exits.
    for source in [
        "function main() -> natural { start n at 0 while n < 3 { set n to n + 1 } return 1 / (n - 3) }",
        "function main() -> natural { start n at 0 while n < 3 { set n to n + 1 } return 1 / 0 }",
        "function main() -> natural { start i at 0 start s at 0 while i < 10 { set i to i + 1 if i == 3 { continue } set s to s + i } return 10 / s }",
    ] { forge("check", source, Some("reachability unknown")); }
    forge("build", "function wait() -> unit { while true {} } function main() -> natural { start x at 0 while x < 3 { bind done to wait() set x to x + 1 } return x }", Some("iteration-local calls require acyclic callees"));
    for source in [
        "type Amount = natural where itself <= 1000 function process(total: Amount) -> natural { start remaining at total start processed at 0 while remaining > 0 { set remaining to remaining - 1 set processed to processed + 1 } return processed }",
        "function main() -> natural { start i at 0 while i < 10 { set i to i + 3 } return i }",
        "type Amount = natural where itself <= 1000 function count(total: Amount) -> natural { start i at 0 while i < total { set i to i + 1 } return i }",
    ] { forge("check",source,None); }
    for source in [
        "function main() -> natural { start i at 0 while i < 10 { set i to i - 1 } return i }",
        "function main() -> natural { start i at 0 while i < 10 { set i to i - 1 set i to i + 2 } return i }",
        "type Cap = natural where itself <= 10 function main() -> natural { start n: Cap at 0 while n < 10 { set n to n + 2 set n to n - 1 } return n }",
        "function main() -> natural { start n at 0 start s at 2 while n < 10 { if n == 4 { set s to 0 break } set n to n + 1 } return 5 / s }",
        "function main() -> unit { start x at 0 while true { set x to x + 1 } }",
        "function main() -> natural { start x at 0 while x < 5 { start y at 0 while y < 5 { set y to y + 1 set x to x - 1 } set x to x + 1 } return x }",
        "function main() -> natural { start x at 0 while x < 5 { bind snapshot to x set x to x + 1 } return snapshot }",
        "function main() -> unit { start x at 0 while true { if x == 10 { set x to 0 } else { set x to x + 2 } } }",
        "function main() -> unit { start x at 11 while true { if x == 10 { set x to 0 } else { set x to x + 1 } } }",
        "function main() -> natural { start i at 10 while i > 0 { set i to i - 3 } return i }",
        "type Small = natural where itself <= 10 function main() -> natural { start i: Small at 0 while i < 10 { set i to i + 3 } return i }",
    ] { forge("check",source,Some("")); }
}

#[test]
fn loop_syntax_requires_a_guard_and_an_enclosing_loop() {
    forge(
        "check",
        "function main() -> unit { while true { if true { break } } }",
        Some(""),
    );

    forge(
        "check",
        "function main() -> unit { bind 'true' to false while 'true' {} }",
        Some("reachable function fallthrough"),
    );
    let source = "
        function main() -> unit {
            while true {
                while false { continue }
                if false { return }
                break
            }
            return
        }";
    forge("parse", source, None);
    forge("check", source, None);
    forge(
        "check",
        "function main() -> unit { while 0 {} return }",
        Some("guard requires a public bool"),
    );
    forge(
        "parse",
        "function main() -> unit { while {} return }",
        Some("expected integer or identifier"),
    );
    forge(
        "parse",
        "function main() -> unit { break }",
        Some("break requires an enclosing while"),
    );
    forge(
        "parse",
        "function main() -> unit { while true {} continue }",
        Some("continue requires an enclosing while"),
    );
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn native_indefinite_entry_has_no_result() {
    use std::{process::Stdio, time::Duration};
    let dir = std::env::temp_dir().join(format!("forge-cycle-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let source = dir.join("main.mai");
    let bin = dir.join(format!("cycle{}", std::env::consts::EXE_SUFFIX));
    let forge = env!("CARGO_BIN_EXE_forge");
    for program in [
        "function double(value:natural)->natural{return value*2} function main()->unit {start counter at 0 while true {bind result to double(counter) if counter==100 {set counter to 0} else {set counter to counter+1}}}",
        "function main() -> unit { while true {} }",
        "function main() -> natural { start n at 0 while n < 10 { if n == 3 { continue } set n to n + 1 } return n }",
        "type Total = natural where itself == 100 function main() -> unit { start x at 0 start y at 100 while true { bind checkSum: Total to x + y if x == 100 { set x to 0 set y to 100 continue } set x to x + 1 set y to y - 1 } }",
        "function main() -> unit { start a at false start b at true while true { bind old to a set a to b set b to old } }",
        "function main() -> unit { start x at 0 start y at 100 while true { if x == 100 { set x to 0 set y to 100 } else { set x to x + 1 set y to y - 1 } } }",
        "function main() -> unit { start x at 0 start y at 100 while true { if x < 100 { bind old to y set y to old - 1 set x to 1 + x } else { set y to 100 set x to 0 } } }",
        "function run(active: bool) -> natural { start x at 0 start y at 100 while active { if x == 100 { set x to 0 set y to 100 } else { set x to x + 1 set y to y - 1 } } return x + y } function main() -> natural { return run(true) }",
        "function main() -> natural { start n at 42 while true { continue } }",
        "function main() -> unit { start n at 0 while true { if n < 30 { bind old to n set n to old + 1 set n to n + 2 } else { set n to 0 } } }",
        "function main() -> unit { start active at false while true { if active { set active to false } else { set active to true } } }",
        "function main() -> unit { start counter at 0 while true { if counter == 100 { set counter to 0 } else { set counter to counter + 1 } } }",
        "function main() -> natural { if true { while true {} } else { return 7 } }",
        "function wait() -> unit { while true {} } function main() -> natural { bind done to wait() return 7 }",
    ] {
        fs::write(&source, program).unwrap();
        let build = Command::new(forge)
            .arg("build")
            .arg(&source)
            .arg("-o")
            .arg(&bin)
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let check = Command::new(forge)
            .arg("verify")
            .arg(&bin)
            .arg("--source")
            .arg(&source)
            .output()
            .unwrap();
        assert!(
            check.status.success(),
            "{}",
            String::from_utf8_lossy(&check.stderr)
        );
        fs::remove_file(&source).unwrap();
        let replay = Command::new(forge)
            .args(["--json", "verify"])
            .arg(&bin)
            .output()
            .unwrap();
        assert!(
            replay.status.success(),
            "{}",
            String::from_utf8_lossy(&replay.stderr)
        );
        let record: serde_json::Value = serde_json::from_slice(&replay.stdout).unwrap();
        assert_eq!(record["entry_behavior"], "non-returning");
        assert!(record.get("result").is_none());
        assert!(record.get("result_type").is_none());
        assert!(record["verification_coverage"]
            .get("closed_entry_result")
            .is_none());
        let mut child = Command::new(&bin).stdout(Stdio::piped()).spawn().unwrap();
        std::thread::sleep(Duration::from_millis(75));
        assert!(child.try_wait().unwrap().is_none());
        child.kill().unwrap();
        assert!(child.wait_with_output().unwrap().stdout.is_empty());
        fs::remove_file(&bin).unwrap();
    }
    fs::remove_dir(&dir).unwrap();
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn native_entries_replay_return_contracts_without_claiming_results() {
    use sha2::{Digest, Sha256};
    use std::{
        process::Stdio,
        time::{Duration, Instant},
    };
    let dir = std::env::temp_dir().join(format!("forge-contract-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let source = dir.join("main.mai");
    let bin = dir.join(format!("entry{}", std::env::consts::EXE_SUFFIX));
    let forge = env!("CARGO_BIN_EXE_forge");
    let delay = "start a at true start b at true while a { set a to b set b to false }";
    let helper="function run(again: bool) -> natural { start a at true start b at true while a { set a to b set b to again } return 42 }";
    for (program, ty, expected) in [
        (
            format!("function main() -> natural {{ {delay} return 18446744073709551615 }}"),
            "natural",
            Some("18446744073709551615\n"),
        ),
        (
            format!("function main() -> integer {{ {delay} return -9223372036854775808 }}"),
            "integer",
            Some("-9223372036854775808\n"),
        ),
        (
            format!("function main() -> unit {{ {delay} return }}"),
            "unit",
            Some(""),
        ),
        (
            format!("{helper} function main() -> natural {{ return run(false) }}"),
            "natural",
            Some("42\n"),
        ),
        (
            format!("{helper} function main() -> natural {{ return run(true) }}"),
            "natural",
            None,
        ),
    ] {
        fs::write(&source, &program).unwrap();
        let checked = |cmd: &mut Command| {
            let out = cmd.output().unwrap();
            assert!(
                out.status.success(),
                "{program}\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
            out.stdout
        };
        checked(
            Command::new(forge)
                .arg("build")
                .arg(&source)
                .arg("-o")
                .arg(&bin),
        );
        for with_source in [true, false] {
            let mut cmd = Command::new(forge);
            cmd.args(["--json", "verify"])
                .arg(&bin)
                .env("FORGE_TRUSTED_Z3", "unavailable");
            if with_source {
                cmd.arg("--source").arg(&source);
            } else {
                fs::remove_file(&source).unwrap();
            }
            let receipt: serde_json::Value = serde_json::from_slice(&checked(&mut cmd)).unwrap();
            assert_eq!(receipt["entry_behavior"], "unclaimed");
            assert_eq!(receipt["return_contract"]["type"], ty);
            assert!(receipt.get("result").is_none() && receipt.get("result_type").is_none());
            let coverage = &receipt["verification_coverage"];
            assert_eq!(coverage["source_correspondence"], with_source);
            assert_eq!(coverage["entry_return_contract"], "independent-replay");
            assert_eq!(
                coverage["machine_correspondence"],
                "universal-symbolic-per-function"
            );
            for key in ["closed_entry_result", "unit_completion", "non_return"] {
                assert!(coverage.get(key).is_none());
            }
        }
        let mut child = Command::new(&bin).stdout(Stdio::piped()).spawn().unwrap();
        if let Some(stdout) = expected {
            let start = Instant::now();
            while child.try_wait().unwrap().is_none() {
                if start.elapsed() > Duration::from_secs(5) {
                    child.kill().unwrap();
                    child.wait().unwrap();
                    panic!("did not return: {program}");
                }
                std::thread::sleep(Duration::from_millis(5));
            }
            let out = child.wait_with_output().unwrap();
            assert!(out.status.success());
            assert_eq!(out.stdout, stdout.as_bytes());
        } else {
            std::thread::sleep(Duration::from_millis(75));
            assert!(child.try_wait().unwrap().is_none());
            child.kill().unwrap();
            assert!(child.wait_with_output().unwrap().stdout.is_empty());
        }
        let original = fs::read(&bin).unwrap();
        let at = original.len() - 64;
        assert_eq!(&original[at + 8..at + 11], &[15, 8, 5]);
        assert_eq!(original[at + 15], 0xfd);
        for (offset, byte) in [(15, 0xfe), (15, 0xff), (15, 0), (16, 1), (14, 1)] {
            let mut forged = original.clone();
            forged[at + offset] = byte;
            let digest = Sha256::digest(&forged[..at + 32]);
            forged[at + 32..].copy_from_slice(&digest);
            fs::write(&bin, forged).unwrap();
            assert!(!Command::new(forge)
                .arg("verify")
                .arg(&bin)
                .output()
                .unwrap()
                .status
                .success());
        }
        fs::remove_file(&bin).unwrap();
    }
    fs::remove_dir(&dir).unwrap();
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn native_unit_completion_and_call_abi() {
    use sha2::{Digest, Sha256};
    let dir = std::env::temp_dir().join(format!("forge-unit-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let source = dir.join("main.mai");
    let bin = dir.join(format!("result{}", std::env::consts::EXE_SUFFIX));
    let forge = env!("CARGO_BIN_EXE_forge");
    let program = r#"
        type Small = natural where itself <= 10
        function empty() -> unit { return }
        function choose(flag: bool, a: unit, b: unit) -> unit {
            if flag { return a }
            return b
        }
        function sum(a: Small, u: unit, b: Small, c: Small, v: unit, d: Small,
                     e: Small, f: Small, g: Small) -> natural {
            bind completed to choose(true, u, v)
            return a + b + c + d + e + f + g
        }
    "#;
    for (main, stdout, result) in [
        ("function main() -> unit { bind total to sum(1, empty(), 2, 3, empty(), 4, 5, 6, 7) return }", &b""[..], None),
        ("function main() -> natural { return sum(1, empty(), 2, 3, empty(), 4, 5, 6, 7) }", &b"28\n"[..], Some(28)),
    ] {
        fs::write(&source, format!("{program}\n{main}")).unwrap();
        let output = Command::new(forge).arg("build").arg(&source).arg("-o").arg(&bin).output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let run = Command::new(&bin).output().unwrap();
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        assert_eq!(run.stdout, stdout);
        let with_source = Command::new(forge).arg("verify").arg(&bin).arg("--source").arg(&source).output().unwrap();
        assert!(with_source.status.success(), "{}", String::from_utf8_lossy(&with_source.stderr));
        fs::remove_file(&source).unwrap();
        let replay = Command::new(forge).args(["--json", "verify"]).arg(&bin).output().unwrap();
        assert!(replay.status.success(), "{}", String::from_utf8_lossy(&replay.stderr));
        let record: serde_json::Value = serde_json::from_slice(&replay.stdout).unwrap();
        if let Some(result) = result {
            assert_eq!(record["result"], result);
        } else {
            assert_eq!(record["result_type"], "unit");
            assert!(record.get("result").is_none());
            assert!(record.get("representation").is_none());

            let mut image = fs::read(&bin).unwrap();
            let footer = image.len() - 64;
            assert_eq!(&image[footer + 8..footer + 11], &[11, 5, 2]);
            assert_eq!(image[footer + 15], 0xff);
            let startup = if cfg!(windows) { 512 } else { 4096 };
            image[startup + 9] ^= 1;
            let digest_at = image.len() - 32;
            let digest = Sha256::digest(&image[..digest_at]);
            image[digest_at..].copy_from_slice(&digest);
            fs::write(&bin, image).unwrap();
            let rejected = Command::new(forge).arg("verify").arg(&bin).output().unwrap();
            assert!(!rejected.status.success());
        }
        fs::remove_file(&bin).unwrap();
    }
    fs::remove_dir(&dir).unwrap();
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn native_affine_loops_verify_exact_results() {
    let dir = std::env::temp_dir().join(format!("forge-affine-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let source = dir.join("main.mai");
    let bin = dir.join(format!("result{}", std::env::consts::EXE_SUFFIX));
    let forge = env!("CARGO_BIN_EXE_forge");
    let checked = |command: &mut Command| {
        let output = command.output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        output.stdout
    };
    for (program, expected) in [
        (include_str!("fixtures/process.mai"),1000_i128),
        ("function main() -> natural { start n at 0 start a at 1 start b at 2 while n < 3 { start j at 0 while j < 4 { set j to j + 1 set a to a + 1 if j == 2 { continue } set b to b + 2 } set n to n + 1 } return a + b }",33),
        ("function run(active: bool) -> natural { start x at 0 start y at 100 while active { if x == 100 { set x to 0 set y to 100 } else { set x to x + 1 set y to y - 1 } } return x + y } function main() -> natural { return run(false) }",100),
        ("function main() -> natural { start active at true start x at 0 start y at 100 while active { if x == 100 { set x to 0 set y to 100 } else { set x to x + 1 set y to y - 1 } set active to false } return y }",99),
        ("function main() -> natural { start x at 7 while x != 0 { set x to 0 } return x }",0),
        ("type Total = natural where itself == 50 function main() -> natural { start remaining at 13 start produced at 11 while remaining > 0 { bind prev to produced bind total: Total to prev + remaining * 3 set remaining to remaining - 1 set produced to prev + 1 set produced to produced + 2 } return produced }",50),
        ("function main() -> natural { start n at 0 start s at 2 while n < 20 { if n >= 4 { break } set n to n + 1 set s to s + 3 } return s }",14),
        ("function main() -> natural { start n at 0 start s at 2 while n < 20 { if n >= 4 { return s + 1 } set n to n + 1 set s to s + 3 } return s }",15),
        ("function main() -> natural { start n at 0 start s at 1 while n < 6 { set n to n + 1 if n < 3 { continue } if n == 4 { continue } set s to s + 3 } return s }",10),
        ("function main() -> natural { start n at 0 while n < 6 { if n == 3 { start j at 0 while j < 5 { set j to j + 1 if j == 2 { return j + n } } } set n to n + 1 } return 99 }",5),
        ("function main() -> natural { start n at 0 start s at 1 while n < 4 { start j at 0 while j < 5 { set j to j + 1 if j < 3 { continue } set s to s + 2 } set n to n + 1 } return s }",25),
        ("function main() -> natural { start x at 0 while x < 5 { start y at 0 while y < 5 { set y to y + 1 set x to x + 1 } set x to x + 1 } return x }",6),
        ("function main() -> natural { start x at 0 start total at 3 while x < 4 { start j at 0 while j < 5 { set j to j + 1 set total to total + 2 } set x to x + 1 } return total }",43),
        ("function main() -> natural { start n at 0 while 9 > n { bind old to n set n to 1 + old set n to n + 1 } return n }",10),
        ("function main() -> natural { start n at 0 start s at 2 while 10 > n { if n < 4 { set s to s + 3 } else { set s to s + 7 } set n to n + 1 } return s }",56),
        ("type Small = natural where itself <= 100 function work(x: Small) -> natural { return 2 + x } function main() -> natural { start n at 0 while n < 10 { set n to work(n) } return n }",10),
        ("function main() -> natural { start x at 0 while true { while x < 5 { set x to x + 1 if x == 3 { return x } } break } return 99 }",3),
        ("function main() -> natural { start x at 18446744073709551612 while x < 18446744073709551615 { set x to x + 1 } return x }",i128::from(u64::MAX)),
        ("function main() -> integer { start x: integer at -9223372036854775808 while x < -9223372036854775805 { set x to x + 1 } return x }",i128::from(i64::MIN)+3),
        ("function main() -> natural { start outer at 0 while outer < 6 { start j at 0 while j < 5 { set j to j + 1 if j == 2 { break } } set outer to outer + 1 if outer == 4 { break } } return outer }",4),
        ("function main() -> natural { start outer at 0 while outer < 4 { start inner at 0 while inner < 7 { set inner to inner + 1 if inner == 2 { break } } set outer to outer + 1 } return outer }",4),
        ("type Small = natural where itself <= 100 function work(x: Small) -> natural { return x + 1 } function main() -> natural { start counter at 0 while counter < 100 { bind old to counter bind value to work(old) set counter to counter + 1 } return counter }",100),
        ("function main() -> natural { start n at 0 while n < 1000000000000 { set n to n + 1 } return n }",1000000000000),
        ("function main() -> natural { start n at 0 while n < 1 { set n to n + 1 } return n }",1),
        ("function main() -> natural { start counter at 0 start sum at 0 while counter < 5 { set counter to counter + 1 if counter == 3 { continue } set sum to sum + counter } return sum }",12),
        ("function main() -> natural { start i at 2 start s at 7 while i < 10 { set i to i + 3 if i == 6 { continue } set s to s + i } return s }",31),
        ("function main() -> natural { start counter at 0 while counter < 10 { set counter to counter + 1 if counter == 5 { break } } return counter + 100 }",105),
        ("function main() -> natural { start counter at 0 while counter < 10 { set counter to counter + 1 if counter == 5 { return counter } } return counter + 100 }",5),
        ("function main() -> natural { start counter at 0 while counter < 10 { set counter to counter + 3 if counter == 5 { break } } return counter }",12),
        ("function main() -> natural { start n at 100 while n > 0 { set n to n - 5 } return n }",0),
        ("function main() -> integer { start n: integer at -10 while n < 6 { set n to n + 3 } return n }",8),
        ("function main() -> natural { start x at 0 while x < 10 { set x to x + 1 continue } return 100 / x }",10),
        ("function main() -> natural { start x at 1 while true { while x < 5 { set x to x + 1 } break } return x + 100 }",105),
        ("function main() -> natural { start x at 0 while x < 5 { set x to x + 1 } while x == 5 { return x } return 0 }",5),
        ("function main() -> natural { start i at 0 while i < 10 { set i to i + 3 } return i }",12),
        ("type Amount = natural where itself <= 1000 function count(total: Amount) -> natural { start i at 0 while i < total { set i to i + 1 } return i } function main() -> natural { return count(0) + count(255) + count(1000) }",1255),
        ("type Cap = natural where itself <= 500 function scale(n: Cap) -> natural { start a at 9 start b at n start c at 7 bind old to b while b > 0 { set c to c + 2 set a to a + 3 set b to b - 1 } return a + c + old } function main() -> natural { return scale(500) }",3016),
    ] {
        fs::write(&source,program).unwrap();
        checked(Command::new(forge).arg("build").arg(&source).arg("-o").arg(&bin));
        checked(Command::new(forge).arg("verify").arg(&bin).arg("--source").arg(&source));
        fs::remove_file(&source).unwrap();
        let receipt = checked(Command::new(forge).args(["--json","verify"]).arg(&bin));
        let record: serde_json::Value = serde_json::from_slice(&receipt).unwrap();
        assert_eq!(record["result"].to_string(), expected.to_string());
        assert_eq!(record["function_correspondence"], "universal-symbolic-v6");
        // Verify the trillion-iteration program without executing it.
        if expected != 1000000000000 {
            assert_eq!(checked(&mut Command::new(&bin)),format!("{expected}\n").as_bytes());
        }
        fs::remove_file(&bin).unwrap();
    }
    fs::remove_dir(&dir).unwrap();
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn generated_affine_loops_match_reference_execution() {
    let dir = std::env::temp_dir().join(format!("forge-generated-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let source = dir.join("main.mai");
    let bin = dir.join(format!("result{}", std::env::consts::EXE_SUFFIX));
    let forge = env!("CARGO_BIN_EXE_forge");
    for seed in 1..=4usize {
        let start = seed * 3;
        let limit = start + 5 * seed + 2;
        let mut state: Vec<_> = (0..seed).map(|j| seed + j * 7).collect();
        let initial = state.clone();
        let mut i = start;
        while i < limit {
            for (j, value) in state.iter_mut().enumerate() {
                *value += (j + 1) * i + seed;
            }
            i += 2;
        }
        let expected = i + state.iter().sum::<usize>();
        for variant in 0..3 {
            let driver = ["index", "position", "cursor"][variant];
            let mut program = format!("function main() -> natural {{ start {driver} at {start} ");
            let mut updates = Vec::new();
            let mut sum = driver.to_string();
            for (j, value) in initial.iter().enumerate() {
                let name = format!("value{j}");
                program.push_str(&format!("start {name} at {value} "));
                sum.push_str(&format!(" + {name}"));
                let coefficient = j + 1;
                updates.push(if variant == 0 {
                    format!("set {name} to {name} + {driver} * {coefficient} + {seed} ")
                } else {
                    format!(
                        "set {name} to {seed} + {name} set {name} to {coefficient} * old + {name} "
                    )
                });
            }
            if variant == 0 {
                program.push_str(&format!(
                    "while {driver} < {limit} {{ {}set {driver} to {driver} + 2 ",
                    updates.concat()
                ));
            } else {
                updates.reverse();
                let step = if variant == 1 {
                    format!("set {driver} to 1 + old set {driver} to {driver} + 1")
                } else {
                    format!("set {driver} to (old + 4) - 2")
                };
                program.push_str(&format!(
                    "while {limit} > {driver} {{ bind old to {driver} {step} {}",
                    updates.concat()
                ));
            }
            program.push_str(&format!("}} return {sum} }}"));
            fs::write(&source, &program).unwrap();
            let run = |cmd: &mut Command| {
                let output = cmd.output().unwrap();
                assert!(
                    output.status.success(),
                    "{program}\n{}",
                    String::from_utf8_lossy(&output.stderr)
                );
                output.stdout
            };
            run(Command::new(forge)
                .arg("build")
                .arg(&source)
                .arg("-o")
                .arg(&bin));
            run(Command::new(forge)
                .arg("verify")
                .arg(&bin)
                .arg("--source")
                .arg(&source));
            fs::remove_file(&source).unwrap();
            let receipt = run(Command::new(forge).args(["--json", "verify"]).arg(&bin));
            let record: serde_json::Value = serde_json::from_slice(&receipt).unwrap();
            assert_eq!(record["result"], expected, "{program}");
            assert_eq!(
                run(&mut Command::new(&bin)),
                format!("{expected}\n").as_bytes(),
                "{program}"
            );
            fs::remove_file(&bin).unwrap();
        }
    }
    fs::remove_dir(&dir).unwrap();
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn native_shared_continuations_execute_and_reject_tampering() {
    use sha2::{Digest, Sha256};
    let dir = std::env::temp_dir().join(format!("forge-continuation-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let source = dir.join("main.mai");
    let bin = dir.join(format!("result{}", std::env::consts::EXE_SUFFIX));
    let forge = env!("CARGO_BIN_EXE_forge");
    let checked = |command: &mut Command| {
        let output = command.output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        output.stdout
    };
    for (flag, early, expected) in [
        (true, false, 410),
        (false, false, 30),
        (false, true, 54),
        (true, true, 400),
    ] {
        if bin.exists() {
            fs::remove_file(&bin).unwrap();
        }
        let program = format!(
            r#"
            type Cap = natural where itself <= 1000
            function calculate(enabled: bool, early: bool) -> natural {{
                start result: Cap at 10
                bind old to result
                if enabled {{
                    bind next to 400
                    if early {{ return next }}
                    set result to next
                }} else {{
                    set result to 20
                }}
                if early {{ set result to 44 }}
                return result + old
            }}
            function main() -> natural {{ if true {{ return calculate({flag}, {early}) }} }}
        "#
        );
        fs::write(&source, program).unwrap();
        checked(
            Command::new(forge)
                .arg("build")
                .arg(&source)
                .arg("-o")
                .arg(&bin),
        );
        checked(
            Command::new(forge)
                .arg("verify")
                .arg(&bin)
                .arg("--source")
                .arg(&source),
        );
        fs::remove_file(&source).unwrap();
        let receipt = checked(Command::new(forge).args(["--json", "verify"]).arg(&bin));
        let receipt: serde_json::Value = serde_json::from_slice(&receipt).unwrap();
        assert_eq!(receipt["function_correspondence"], "universal-symbolic-v2");
        assert_eq!(receipt["result"], expected);
        assert_eq!(
            checked(&mut Command::new(&bin)),
            format!("{expected}\n").as_bytes()
        );
    }

    let mut image = fs::read(&bin).unwrap();
    let footer = image.len() - 64;
    assert_eq!(&image[footer + 8..footer + 11], &[10, 4, 2]);
    image[footer + 8..footer + 11].copy_from_slice(&[9, 3, 2]);
    let digest_at = image.len() - 32;
    let digest = Sha256::digest(&image[..digest_at]);
    image[digest_at..].copy_from_slice(&digest);
    fs::write(&bin, image).unwrap();
    let rejection = Command::new(forge)
        .arg("verify")
        .arg(&bin)
        .output()
        .unwrap();
    assert!(!rejection.status.success());
    assert!(
        String::from_utf8_lossy(&rejection.stderr).contains("disagrees with Inscription version")
    );
    fs::remove_file(&bin).unwrap();
    fs::remove_dir(&dir).unwrap();
}

#[test]
fn assignment_rejects_invalid_targets_and_contracts() {
    let cases = [
        (
            "set missing to 1 return 0",
            "unknown assignment target 'missing'",
        ),
        ("bind x to 0 set x to 1 return x", "immutable binding 'x'"),
        (
            "start x at 0 set x to -1 return x",
            "cannot mix 'integer' and 'natural'",
        ),
        (
            "start flag: bool at true set flag to 1 return 0",
            "incompatible value for binding 'flag'",
        ),
        (
            "start x at Unseen(0) set x to Unseen(1) return 0",
            "unsupported assignment target 'x'",
        ),
        (
            "start x at 0 set x to Unseen(1) return 0",
            "secret value cannot become a public value",
        ),
        (
            "start x at 1.5 set x to 2.5 return 0",
            "expected a whole-number decimal literal",
        ),
        (
            "start x at 18446744073709551615 set x to x + 1 return x",
            "cannot assign to 'x' because",
        ),
        (
            "start x at 0 set x to 18446744073709551616 return x",
            "64-bit",
        ),
        (
            "if true { start x at 1 return x } else { set x to 2 return 0 }",
            "unknown assignment target 'x'",
        ),
        (
            "start x at 0 if true { bind x to 1 return x } else { return x }",
            "duplicate local or parameter",
        ),
    ];
    for (body, diagnostic) in cases {
        forge(
            "check",
            &format!("function main() -> natural {{ {body} }}"),
            Some(diagnostic),
        );
    }

    for (source, diagnostic) in [
        (
            "start x at 0 return set x to 1",
            "expected integer or identifier",
        ),
        (
            "start x at set x to 1 return x",
            "expected integer or identifier",
        ),
        ("start x return x", "expected at"),
    ] {
        forge(
            "parse",
            &format!("function main() -> natural {{ {source} }}"),
            Some(diagnostic),
        );
    }

    let types = "type Percentage = natural where itself <= 100 && itself != 42";
    for (statement, diagnostic) in [
        (
            "start p: Percentage at 90 set p to p + 20",
            "binding 'p' violates its declared contract",
        ),
        (
            "start p: Percentage at 41 set p to p + 1",
            "binding 'p' violates its declared contract",
        ),
        (
            "bind p: Percentage to 42",
            "binding 'p' violates its declared contract",
        ),
    ] {
        forge(
            "check",
            &format!("{types} function main() -> natural {{ {statement} return p }}"),
            Some(diagnostic),
        );
    }
    forge(
        "check",
        &format!("{types} function change(p: Percentage) -> natural {{ start x at p set x to 110 return x }} function main() -> natural {{ return 1 }}"),
        Some("binding 'x' violates its declared contract"),
    );
    forge(
        "check",
        "type Small = natural where itself <= 100
         function increment(n: Small) -> natural { start x at n set x to x + 1 return x }
         function main() -> natural { return increment(0) }",
        Some("binding 'x' violates its declared contract"),
    );
    forge(
        "check",
        "linear resource R function replace(a: R, b: R) -> R { start r at a set r to b return r }",
        Some("unsupported assignment target 'r'"),
    );
    forge(
        "check",
        "linear resource R function replace(r: lend R) -> natural { set r to r return 0 }",
        Some("unsupported assignment target 'r'"),
    );
    forge(
        "check",
        "linear resource R function move_it(a: R) -> R { start r at a bind moved to r set r to moved return r }",
        Some("unsupported assignment target 'r'"),
    );
    forge(
        "check",
        "function result() -> natural { start x at 0 return x }",
        None,
    );
    forge(
        "check",
        "function main() -> natural { start at at 0 start 'set' at 1 set at to 'set' return at }",
        None,
    );
}

#[test]
fn guard_facts_stay_with_the_tested_version() {
    let prefix = "type Amount = natural where itself <= 100";
    for (division, expected) in [
        ("100 / divisor", Some("divisor is zero")),
        ("100 / previous", None),
    ] {
        forge(
            "check",
            &format!(
                "{prefix}
                function calculate(n: Amount) -> natural {{
                    start divisor at n
                    bind previous to divisor
                    if divisor != 0 {{
                        set divisor to 0
                        return {division}
                    }} else {{ return 0 }}
                }}
                function main() -> natural {{ return calculate(4) }}"
            ),
            expected,
        );
    }
    forge(
        "check",
        &format!(
            "{prefix}
            function calculate(n: Amount) -> natural {{
                start divisor at n
                if divisor != 0 {{ set divisor to 1 return divisor }}
                else {{ return 100 / divisor }}
            }}"
        ),
        Some("divisor is zero"),
    );
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn native_mutation_matches_reference_and_replays() {
    let dir = std::env::temp_dir().join(format!("forge-mutation-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let binary = env!("CARGO_BIN_EXE_forge");
    let numerical = [
        (
            "natural",
            "start x at 250 set x to x + 10 set x to x * 1000 return x",
            260_000,
        ),
        (
            "natural",
            "start x at 255 set x to x + 1 set x to x * 256 set x to x * 65536 return x",
            4_294_967_296,
        ),
        (
            "natural",
            "start x at 0 set x to x + 1 set x to x + 1 return x",
            2,
        ),
        (
            "natural",
            "start x at 10 bind previous to x set x to x + 5 set x to x * 2 return previous + x",
            40,
        ),
        (
            "natural",
            "start x at 18446744073709551614 set x to x + 1 return x",
            i128::from(u64::MAX),
        ),
        (
            "integer",
            "start x: integer at 127 set x to x - 256 set x to x * 256 set x to x * 65536 return x",
            -2_164_260_864,
        ),
        (
            "integer",
            "start x at -1 set x to 5 set x to x - 8 return x",
            -3,
        ),
        (
            "integer",
            "start x: integer at 4 start negative at false set negative to x - 5 < 0
             if negative { return -1 } else { return x }",
            -1,
        ),
        (
            "integer",
            "start x at -1 set x to -9223372036854775808 return x",
            i128::from(i64::MIN),
        ),
    ];
    let mut cases: Vec<_> = numerical
        .into_iter()
        .map(|(ty, body, expected)| (format!("function main() -> {ty} {{ {body} }}"), expected))
        .collect();
    let functions = r#"
        type Amount = natural where itself <= 100
        type Hole = natural where itself <= 100 && itself != 42
        type Result = natural where itself <= 150
        function advance(v: Hole) -> Hole {
            start result: Hole at 0
            set result to v
            return result
        }
        function use_result(value: Result) -> natural { return value }
        function calculate(n: Amount, v: Hole) -> natural {
            start result: natural at n
            start other: natural at advance(v)
            start flag: bool at false
            set flag to n > 50
            if flag {
                if n > 50 {
                    set result to result - 50
                    set other to use_result(result)
                    return other
                } else { return 0 }
            } else {
                if result != 0 {
                    bind previous to result
                    set result to 0
                    set other to 100 / previous
                    return other + result
                } else {
                    set result to result + 50
                    return result
                }
            }
        }
    "#;
    for n in [0, 1, 50, 51, 100] {
        let expected = if n > 50 {
            n - 50
        } else if n != 0 {
            100 / n
        } else {
            50
        };
        cases.push((
            format!("{functions} function main() -> natural {{ return use_result(calculate({n}, 41)) }}"),
            expected,
        ));
    }
    cases.push((include_str!("fixtures/mutation.mai").into(), 90));

    for (i, (source, expected)) in cases.into_iter().enumerate() {
        let image = dir.join(format!("mutation-{i}{}", std::env::consts::EXE_SUFFIX));
        fs::write(&entry, &source).unwrap();
        let built = Command::new(binary)
            .args(["--json", "build"])
            .arg(&entry)
            .arg("-o")
            .arg(&image)
            .output()
            .unwrap();
        assert!(
            built.status.success(),
            "case {i}: {}",
            String::from_utf8_lossy(&built.stderr)
        );
        let build: serde_json::Value = serde_json::from_slice(&built.stdout).unwrap();
        assert_eq!(build["verification"], "closed-public-machine");
        let checked = Command::new(binary)
            .args(["verify"])
            .arg(&image)
            .arg("--source")
            .arg(&entry)
            .output()
            .unwrap();
        assert!(
            checked.status.success(),
            "case {i}: {}",
            String::from_utf8_lossy(&checked.stderr)
        );
        fs::remove_file(&entry).unwrap();
        let verified = Command::new(binary)
            .args(["verify"])
            .arg(&image)
            .output()
            .unwrap();
        assert!(
            verified.status.success(),
            "case {i}: {}",
            String::from_utf8_lossy(&verified.stderr)
        );
        let ran = Command::new(&image).output().unwrap();
        assert!(ran.status.success(), "case {i}: {:?}", ran.status);
        assert_eq!(
            String::from_utf8_lossy(&ran.stdout).trim(),
            expected.to_string(),
            "case {i}"
        );
        let bytes = fs::read(&image).unwrap();
        let footer = bytes.len() - 64;
        assert_eq!(&bytes[footer + 8..footer + 11], &[9, 3, 2]);
        if i == 0 {
            use sha2::{Digest, Sha256};
            let mut downgraded = bytes;
            downgraded[footer + 8..footer + 11].copy_from_slice(&[8, 2, 2]);
            let digest_offset = downgraded.len() - 32;
            let digest = Sha256::digest(&downgraded[..digest_offset]);
            downgraded[digest_offset..].copy_from_slice(&digest);
            fs::write(&image, downgraded).unwrap();
            let rejected = Command::new(binary)
                .arg("verify")
                .arg(&image)
                .output()
                .unwrap();
            assert!(!rejected.status.success());
            assert!(
                String::from_utf8_lossy(&rejected.stderr).contains("binding evidence disagrees")
            );
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn skill_examples_pass_the_checker() {
    let skill = include_str!("../skills/mairon-lang/SKILL.md").replace("\r\n", "\n");
    let mut count = 0;
    for block in skill.split("```mairon\n").skip(1) {
        let (source, _) = block.split_once("\n```").expect("closed Mairon example");
        forge("check", source, None);
        count += 1;
    }
    assert!(count > 0, "skill must contain a runnable example");
}

#[test]
fn capabilities_follow_each_call_including_forward_references() {
    let chain =
        "function middle() -> natural ! {Disk, Env} { return leaf() } function leaf() -> natural ! {Env} { return 7 }";
    forge(
        "check",
        &format!("function root() -> natural ! {{Env, Disk}} {{ return middle() }} {chain}"),
        None,
    );
    forge(
        "check",
        &format!("function root() -> natural ! {{Env}} {{ return middle() }} {chain}"),
        Some("requires capability 'Disk'"),
    );
    forge(
        "check",
        "function pure() -> natural { return effect() } function effect() -> natural ! {Network} { return 0 }",
        Some("requires capability 'Network'"),
    );
    for (effects, error) in [
        ("Disk,Disk", "duplicate capability"),
        ("Magic", "unknown capability"),
        ("Shadow", "requires module approval"),
    ] {
        forge(
            "check",
            &format!("function f() -> natural ! {{{effects}}} {{ return 1 }}"),
            Some(error),
        );
    }
}

#[test]
fn calls_check_both_sides_of_the_contract() {
    let id = "function id(p: Port) -> Port { return p }";
    for (body, error) in [
        ("id(443)", None),
        ("id(p)", Some("counterexample p = 0")),
        ("id(0)", Some("0 violates")),
        ("id()", Some("expected 1 arguments")),
        ("missing(1)", Some("unknown function")),
    ] {
        forge(
            "check",
            &format!("{WORD}{PORT}{id} function f(p: Word) -> Port {{ return {body} }}"),
            error,
        );
    }
    forge(
        "check",
        &format!(
            "{WORD}{PORT}function any(x: Word) -> Word {{ return x }} function f(x: Word) -> Port {{ return any(x) }}"
        ),
        Some("cannot establish refinement 'Port' from call contracts"),
    );
}

#[test]
fn runtime_solver_substitution_fails_verification_only() {
    let example = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/port.mai");
    for (command, succeeds) in [("parse", true), ("check", false)] {
        let output = Command::new(env!("CARGO_BIN_EXE_forge"))
            .env("MAIRON_Z3", example.join("missing-solver"))
            .arg(command)
            .arg(&example)
            .output()
            .unwrap();
        assert_eq!(output.status.success(), succeeds);
        if !succeeds {
            assert!(String::from_utf8_lossy(&output.stderr)
                .contains("untrusted runtime Z3 substitution"));
        }
    }
}

#[test]
fn solver_preserves_full_width_decimal_values() {
    forge(
        "check",
        "function wide() -> natural { return 18446744073709551616 }",
        Some("exceeds supported 64-bit native integer representation"),
    );
    forge(
        "check",
        &format!("{WORD}type All = natural where itself < 18446744073709551615 function f(p: Word) -> All {{ return p }}"),
        None,
    );
}

#[test]
fn linear_transfers_are_nominal_and_exactly_once() {
    let declarations = "linear resource Socket linear resource File ";
    for (body, error) in [
        ("function pass(s: Socket) -> Socket { return s }", None),
        ("function f(s: Socket) -> natural { return 1 + 1 }", Some("without a move")),
        ("function f(s: Socket) -> File { return s }", Some("differs from")),
        ("function f() -> Socket { return 1 }", Some("cannot produce resource")),
        ("function f(s: Socket) -> natural { return s + 0 }", Some("arithmetic requires a whole number")),
        ("function f(s: FileHandle) -> FileHandle ! {Disk} { return pair(s,s) } function pair(a: FileHandle,b: FileHandle) -> FileHandle ! {Disk} { Disk.close(b) return a }", Some("already moved")),
        ("function f(s: Socket) -> Socket { return pass(1) } function pass(x: Socket) -> Socket { return x }", Some("cannot produce resource")),
        ("type Socket = natural where itself > 0 && itself <= 10", Some("duplicate type")),
    ] { forge("check", &format!("{declarations}{body}"), error); }
}

#[test]
fn guards_refine_both_arms_without_leaking_to_siblings() {
    let source =
        "type Word = natural where itself <= 65535\nfunction f(n: Word) -> natural { bind d to n if d != 0 { return 7 / n } else { return 0 } }";
    forge("check", source, None);
    forge(
        "check",
        &source.replace("else { return 0", "else { return 7 / d"),
        Some("divisor is zero"),
    );
    forge("check", &format!("{WORD}function f(n: Word) -> natural {{ if n > 0 {{ if n <= 5 {{ return n - 1 }} else {{ return n }} }} else {{ return n }} }}"), None);
    forge(
        "check",
        &format!("{WORD}function f(n: Word) -> natural {{ if n == 0 {{ bind x to 1 return x }} else {{ return x }} }}"),
        Some("unknown parameter or local"),
    );
    forge(
        "check",
        &format!("{WORD}function f(n: Word) -> natural {{ bind n to 2 return n }}"),
        Some("duplicate local"),
    );
    forge(
        "check",
        "function f() -> natural { bind unused to 18446744073709551616 return 1 }",
        Some("exceeds supported 64-bit native integer representation"),
    );
}

#[test]
fn resources_move_on_each_branch() {
    let valid = "type Word = natural where itself <= 65535\nfunction consume(a: FileHandle,b: FileHandle,n: Word) -> FileHandle ! {Disk} { Disk.close(a) return b } function f(s: FileHandle,t: FileHandle,n: Word) -> FileHandle ! {Disk} { bind x to s if n == 0 { return consume(x,t,n) } else { return consume(t,x,n) } }";
    forge("check", valid, None);
    forge(
        "check",
        &valid.replace("return consume(t,x,n)", "return x"),
        Some("resource 't' leaves scope without a move"),
    );
    forge(
        "check",
        &valid.replace("return consume(t,x,n)", "return consume(t,s,n)"),
        Some("already moved"),
    );
    forge(
        "check",
        &valid.replace("if n == 0", "if x == 0"),
        Some("guard requires a whole number"),
    );
}

#[test]
fn invalid_returns_have_distinct_diagnostics() {
    for (value, error) in [("0", "0 violates itself >= 1"), ("65536", "65536 violates")] {
        forge(
            "check",
            &format!("{PORT}function f() -> Port {{\n return {value}\n}}"),
            Some(error),
        );
    }
    forge(
        "check",
        &format!("{WORD}{PORT}function f(p: Word) -> Port {{ return p }}"),
        Some("counterexample p = 0"),
    );
}

#[test]
fn proof_checks_interior_holes_and_different_refinements() {
    let types = "type A = natural where itself > 9 && itself < 20\ntype B = natural where itself != 15 && itself <= 100\n";
    forge(
        "check",
        &format!("{types}function f(p: A) -> B {{ return p }}"),
        Some("counterexample p = 15"),
    );
    forge(
        "check",
        &format!(
            "{PORT}type Positive = natural where itself > 0 && itself <= 65535\nfunction f(p: Positive) -> Port {{ return p }}"
        ),
        None,
    );
}

#[test]
fn unsupported_or_ill_formed_code_fails_closed() {
    for (source, error) in [
        (
            "function f() -> natural { shadow { return 7 } }",
            ":1:27: shadow blocks are disabled by default",
        ),
        ("function f() -> natural { return 2 + * 4 }", "found '*'"),
        ("function f() -> natural { return p }", "unknown parameter"),
        (
            "function f(p: Mystery) -> natural { return 1 }",
            "unknown or unsupported type",
        ),
        (
            "type W = natural where itself <= 10 function f(p: W, p: W) -> natural { return p }",
            "duplicate parameter",
        ),
        (
            "type Bad = natural where itself > 0 || itself == 0",
            "found '||'",
        ),
        ("function f() -> natural { return 7", "end of file"),
    ] {
        forge("check", source, Some(error));
    }
}

#[test]
fn addition_checks_bounds_and_preserves_input_identity() {
    forge(
        "check",
        "type Max = natural where itself <= 18446744073709551615 function inc(n: Max) -> natural { return n + 1 }",
        Some("18446744073709551615 + 1; 18446744073709551616 exceeds"),
    );
    forge(
        "check",
        "function f() -> natural { return 65535 + 0 }",
        None,
    );
    forge(
        "check",
        "function f() -> natural { return 18446744073709551616 + 0 }",
        Some("exceeds supported 64-bit native integer representation"),
    );
    let types = "type Bit = natural where itself <= 1 type EvenBitSum = natural where itself != 1 && itself <= 2";
    forge(
        "check",
        &format!("{types} function f(a: Bit) -> EvenBitSum {{ return a + a }}"),
        None,
    );
    forge(
        "check",
        &format!("{types} function f(a: Bit,b: Bit) -> EvenBitSum {{ return a + b }}"),
        Some("1 violates itself != 1"),
    );
}

#[test]
fn arithmetic_is_defined_for_every_admitted_input() {
    for (expr, error) in [
        ("0 - 1", Some("below zero")),
        ("65535 - 65535", None),
        (
            "4294967296 * 4294967296",
            Some("exceeds supported 64-bit native integer representation"),
        ),
        ("255 * 257", None),
        ("7 / 0", Some("divisor is zero")),
        ("7 % 0", Some("divisor is zero")),
    ] {
        forge(
            "check",
            &format!("function f() -> natural {{ return {expr} }}"),
            error,
        );
    }
    for op in ["/", "%"] {
        forge(
            "check",
            &format!("{WORD}function f(n: Word) -> natural {{ return 7 {op} n }}"),
            Some("divisor is zero"),
        );
        forge(
            "check",
            &format!(
                "type NZ = natural where itself != 0 && itself <= 65535 function f(n: NZ) -> natural {{ return 7 {op} n }}"
            ),
            None,
        );
    }
    for (expr, result) in [("7 / 3", 2), ("7 % 3", 1), ("n - n", 0)] {
        forge(
            "check",
            &format!(
                "{WORD}type Exact = natural where itself == {result} function f(n: Word) -> Exact {{ return {expr} }}"
            ),
            None,
        );
    }
    forge(
        "check",
        "type Big = natural where itself <= 4294967296 function product(a: Big, b: Big) -> natural { return a * b }",
        Some("exceeds supported 64-bit native integer representation"),
    );
}

#[test]
fn computed_values_retain_relations_across_guards_and_calls() {
    let source = "type Small = natural where itself < 100 type NonZero = natural where itself > 0 && itself <= 100 function id(p: NonZero) -> NonZero { return p } function f(n: Small) -> NonZero { bind next to n + 1 bind p to id(id(next - n)) return p }";
    forge("check", source, None);
    forge(
        "check",
        &format!("{WORD}function f(n: Word) -> natural {{ bind half to n / 2 if half != 0 {{ return 1 / n }} else {{ return 0 }} }}"),
        None,
    );
    forge(
        "check",
        "type Exact = natural where itself == 4 function f() -> Exact { return (2 + 3 * 4) - 6 - 4 }",
        None,
    );
    forge(
        "check",
        "type Max = natural where itself <= 18446744073709551615 function f(n: Max) -> natural { bind unused to n + 1 return 0 }",
        Some("exceeds supported 64-bit native integer representation"),
    );
    forge(
        "check",
        "type Max = natural where itself <= 18446744073709551615 function f(n: Max) -> natural { return (n + 1) - 1 }",
        Some("exceeds supported 64-bit native integer representation"),
    );
    forge(
        "check",
        "function env() -> natural ! {Env} { return 1 } function f() -> natural { bind x to 1 + env() return x }",
        Some("requires capability"),
    );
    forge("check","linear resource R function pass(x: R) -> R { return x } function f(x: R) -> R { bind y to pass(pass(x)) return y }",None);
}

#[test]
fn shared_loans_end_at_the_call_boundary() {
    let helpers = "type Word = natural where itself <= 65535 linear resource R function read(x: show R) -> natural {return 1} function both(x: show R,y: show R) -> natural {return read(y)} function keep(x: R,n: Word) -> R {return x} function view(x: show R,y: R) -> R {return y} ";
    for (body, error) in [
        ("bind n to both(show r,show r) return r", None),
        ("bind n to read(show r) return keep(r,n)", None),
        ("return view(show r,r)", Some("while it is borrowed")),
        ("return keep(r,read(show r))", Some("already moved")),
        (
            "return view(show r,keep(r,1))",
            Some("while it is borrowed"),
        ),
        (
            "bind old to r bind n to read(show r) return old",
            Some("already moved"),
        ),
    ] {
        forge(
            "check",
            &format!("{helpers}function f(owned:R)->R {{ start r at owned {body} }}"),
            error,
        );
    }
    forge(
        "check",
        &format!("{helpers}function f(owned:R)->natural {{ bind n to read(show owned) return n }}"),
        Some("without a move"),
    );
}

#[test]
fn shared_references_cannot_be_forged_or_escape() {
    let helpers =
        "linear resource File linear resource Socket function inspect(f:show File)->natural {return 1} ";
    for (f, error) in [
        (
            "function f(s:show Socket)->natural {return inspect(s)}",
            Some("expected a shared reference to 'File'"),
        ),
        (
            "function f(s:show Socket)->Socket {bind alias to s return alias}",
            Some("cannot transfer ownership"),
        ),
        (
            "function f()->natural {return inspect(7)}",
            Some("expected a shared reference"),
        ),
        (
            "function f(s:Socket)->Socket {bind x to show s return s}",
            Some("directly as a function argument"),
        ),
        (
            "function f(s:show Socket)->show Socket {return s}",
            Some("expected identifier"),
        ),
    ] {
        forge("check", &format!("{helpers}{f}"), error);
    }
}

#[test]
fn exclusive_loans_cover_nested_argument_evaluation() {
    let helpers = "type Word = natural where itself <= 65535 linear resource R function edit(x:lend R)->natural {return 1} function read(x:show R)->natural {return 1} function during(x:lend R,n:Word)->natural {return n} function observe(x:show R,n:Word)->natural {return n} function keep(x:R,n:Word)->R {return x} function handoff(x:lend R,y:R)->R {return y}";
    for (body, error) in [
        (
            "bind n to edit(lend r) bind m to read(show r) return r",
            None,
        ),
        (
            "bind n to during(lend r,edit(lend r)) return r",
            Some("conflicting borrow"),
        ),
        (
            "bind n to during(lend r,read(show r)) return r",
            Some("conflicting borrow"),
        ),
        (
            "bind n to observe(show r,edit(lend r)) return r",
            Some("conflicting borrow"),
        ),
        ("return handoff(lend r,r)", Some("while it is borrowed")),
        ("return keep(r,edit(lend r))", Some("already moved")),
        (
            "bind n to edit(show r) return r",
            Some("expected an exclusive reference"),
        ),
    ] {
        forge(
            "check",
            &format!("{helpers} function f(owned:R)->R {{ start r at owned {body} }}"),
            error,
        );
    }
    forge("check",&format!("{helpers} function separate(left:R,right:R)->R {{ start a at left start b at right bind n to during(lend a,read(show b)) return handoff(lend b,keep(a,n)) }}"),Some("resource 'b' leaves scope"));
    forge(
        "check",
        &format!(
            "{helpers} function independent(a:lend R,b:show R)->natural {{ return during(lend a,read(b)) }}"
        ),
        None,
    );
}

#[test]
fn exclusive_references_move_and_reborrow() {
    let helpers =
        "linear resource R function edit(x:lend R)->natural {return 1} function read(x:show R)->natural {return 1}";
    for (f, error) in [
        (
            "function f(p:lend R)->natural {bind a to edit(lend p) bind b to read(show p) return edit(lend p)}",
            None,
        ),
        ("function f(p:lend R)->natural {start q at p return edit(lend q)}", None),
        (
            "function f(p:lend R)->natural {bind q to p return edit(lend p)}",
            Some("already moved"),
        ),
        (
            "function f(p:show R)->natural {return edit(lend p)}",
            Some("cannot grant exclusive"),
        ),
        (
            "function f(p:lend R)->R {return p}",
            Some("cannot transfer ownership"),
        ),
    ] {
        forge("check", &format!("{helpers} {f}"), error);
    }
}

#[test]
fn disk_handles_are_consumed_on_each_success_path() {
    let source = r#"type Word = natural where itself <= 65535
function inspect(f: show FileHandle) -> natural { return 1 }
function probe(permit: show FileRead, n: Word) -> natural ! {Disk} {
    if bind f to Disk.open(permit) {
        bind status to inspect(show f)
        if n == 0 { Disk.close(f) return status }
        else { Disk.close(f) return 1 }
    } else { return 0 }
}"#;
    forge("check", source, None);
    for (from, to, error) in [
        (
            "else { Disk.close(f) return 1 }",
            "else { return 1 }",
            "without a move",
        ),
        (
            "Disk.close(f) return status",
            "Disk.close(f) Disk.close(f) return status",
            "already moved",
        ),
        (
            "Disk.close(f) return status",
            "Disk.close(f) return inspect(show f)",
            "already moved",
        ),
        (
            "else { return 0 }",
            "else { Disk.close(f) return 0 }",
            "unknown parameter or local",
        ),
        ("! {Disk}", "", "Disk.open requires capability 'Disk'"),
    ] {
        forge("check", &source.replace(from, to), Some(error));
    }
    forge(
        "check",
        "function close(f: FileHandle) -> natural { Disk.close(f) return 0 }",
        Some("Disk.close requires capability 'Disk'"),
    );
    forge(
        "check",
        "function close(f: show FileHandle) -> natural ! {Disk} { Disk.close(f) return 0 }",
        Some("requires an owned FileHandle"),
    );
    forge(
        "check",
        "linear resource FileHandle",
        Some("duplicate type"),
    );
}

#[test]
fn shadow_in_comments_strings_and_longer_names_is_ordinary_source() {
    let source = r#"
// shadow { }
/* shadow { } */
function shadow_probe(permit: show FileRead) -> natural ! {Disk} {
    bind shadow_state to 7
    if bind file to Disk.open(permit) {
        Disk.close(file)
        return shadow_state
    } else {
        return 0
    }
}
"#;
    forge("check", source, None);
}

#[test]
fn plain_english_bindings_and_quoted_names_keep_their_roles() {
    let source = "type Small = natural where itself <= 7 function 'shadow'(to: Small, at: Small) -> natural { bind 'start' to to start 'bind' at at return ('start' + 'bind') % 2 } function 'function'() -> natural { return 'shadow'(7, 0) }";
    forge("parse", source, None);
    forge("check", source, None);
    forge(
        "check",
        &format!(
            "{WORD}function fn(pub: Word, let: Word, self: Word) -> natural {{ return self }}"
        ),
        None,
    );
    forge(
        "check",
        &format!("{WORD}function f(name: Word, 'name': Word) -> natural {{ return name }}"),
        Some("duplicate parameter"),
    );
    for (source, error) in [
        (
            "'function' f() -> natural { return 7 }",
            "expected a declaration",
        ),
        ("function f() -> natural { 'return' 7 }", "expected return"),
        ("type Bad = natural where self > 0", "expected itself"),
        (
            "function f() -> natural { bind x at 7 return x }",
            "expected to",
        ),
        (
            "function f() -> natural { start x to 7 return x }",
            "expected at",
        ),
        ("fn f() -> natural { return 7 }", "expected a declaration"),
        (
            "function f() -> natural { let x = 7 return x }",
            "expected return",
        ),
        (
            "function f() -> natural { bind 'myself' to 1 return 0 }",
            "cannot be escaped",
        ),
        ("type Bad = natural where 'itself' > 0", "cannot be escaped"),
    ] {
        forge("check", source, Some(error));
    }
}

#[test]
fn lending_requires_a_mutable_binding_or_lend_parameter() {
    let helpers = "linear resource R function edit(x: lend R) -> natural { return 1 } ";
    for (function, error) in [
        (
            "function f(r: R) -> R { start owner at r bind n to edit(lend owner) return owner }",
            None,
        ),
        (
            "function f(r: R) -> R { bind owner to r bind n to edit(lend owner) return owner }",
            Some("lend requires a mutable local"),
        ),
        (
            "function f(r: R) -> R { bind n to edit(lend r) return r }",
            Some("lend requires a mutable local"),
        ),
        (
            "function f(r: lend R) -> natural { return edit(lend r) }",
            None,
        ),
        (
            "function f(r: lend R) -> natural { bind alias to r return edit(lend alias) }",
            Some("lend requires a mutable local"),
        ),
    ] {
        forge("check", &format!("{helpers}{function}"), error);
    }
}

#[test]
fn native_build_verifies_then_runs_the_project() {
    let dir = std::env::temp_dir().join(format!("mairon-native-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let helper = dir.join("arithmetic.mai");
    let executable = dir.join(format!("program{}", std::env::consts::EXE_SUFFIX));
    fs::write(
        &helper,
        "type Small = natural where itself < 100 type Bounded = natural where itself <= 100 export function bump(a: Small) -> Bounded { return a + 1 }",
    )
    .unwrap();
    let run_build = |source| {
        fs::write(&entry, source).unwrap();
        Command::new(env!("CARGO_BIN_EXE_forge"))
            .arg("build")
            .arg(&entry)
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap()
    };
    for (source, expected) in [
        (
            "function main() -> natural { return 18446744073709551615 + 1 }",
            "exceeds supported 64-bit native integer representation",
        ),
        (
            "function main() -> natural { bind key to Unseen(7) return 42 }",
            "zeroization",
        ),
        (
            "function main() -> natural { shadow { return 42 } }",
            "disabled by default",
        ),
    ] {
        let output = run_build(source);
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && error.contains(expected),
            "{error}"
        );
        assert!(!executable.exists());
    }
    let source = "import arithmetic type Word = natural where itself <= 65535 function is_zero(n: Word)->bool { return n == 0 } function main() -> natural { bind n to 20 if is_zero(n) { return 0 } else { return arithmetic.bump(n) * 2 } }";
    let output = run_build(source);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let result = Command::new(&executable).output().unwrap();
    assert!(result.status.success());
    assert_eq!(String::from_utf8_lossy(&result.stdout).trim(), "42");
    let output = run_build("function main() -> natural { return 7 }");
    assert!(!output.status.success());
    let result = Command::new(&executable).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&result.stdout).trim(), "42");
    for path in [entry, helper, executable] {
        fs::remove_file(path).unwrap();
    }
    fs::remove_dir(dir).unwrap();
}

#[test]
fn secrets_are_opaque_and_affine() {
    forge(
        "check",
        "function f(s: Secret<natural>)->natural{return 1}",
        Some("expected"),
    );
    let helpers = "type Word = natural where itself <= 65535 function sink(value: Word) -> natural ! {Console} { return value } function keep(key: Unseen<Word>) -> Unseen<Word> { return key } ";
    for (function, error) in [
        ("function f(key: Unseen<Word>) -> Unseen<Word> { bind next to keep(key) return next }", None),
        ("function f(key: Unseen<Word>) -> natural { return 1 }", None),
        ("function f(key: Unseen<Word>) -> natural { bind alias to key if alias == 0 { return 1 } else { return 0 } }", Some("secret values cannot control a branch")),
        ("function f(key: Unseen<Word>) -> natural { return key + 1 }", Some("secret values cannot be used in arithmetic")),
        ("function f(key: Unseen<Word>) -> natural { return key }", Some("secret value cannot become a public value")),
        ("function f(key: Unseen<Word>) -> natural ! {Console} { return sink(keep(key)) }", Some("secret value cannot become a public value")),
        ("function f(key: Unseen<Word>) -> Unseen<Word> { bind alias to key return key }", Some("already moved")),
        ("function f() -> Unseen<Word> { return 7 }", Some("expected a secret value")),
        ("function f() -> Unseen<natural> { return Unseen(18446744073709551616) }", Some("exceeds supported 64-bit native integer representation")),
        ("function f(key: Unseen<u64>) -> natural { return 0 }", Some("unknown or unsupported type 'u64'")),
    ] {
        forge("check", &format!("{helpers}{function}"), error);
    }
}

#[test]
fn shadow_approval_is_explicit_and_module_scoped() {
    let dir = std::env::temp_dir().join(format!("mairon-shadow-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let helper = dir.join("helper.mai");
    let config = dir.join("shadow.txt");
    let run = |source: &str, module: &str, approvals: &str, opt_in| {
        fs::write(&entry, source).unwrap();
        fs::write(&helper, module).unwrap();
        fs::write(&config, approvals).unwrap();
        let mut command = Command::new(env!("CARGO_BIN_EXE_forge"));
        command.arg("check").arg(&entry);
        if opt_in {
            command.arg("--shadow-config").arg(&config);
        }
        let output = command.output().unwrap();
        (
            output.status.success(),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    };
    let root = "import helper function main() -> natural ! {Shadow} { return helper.assume() }";
    let module = "type Positive = natural where itself > 0 && itself <= 65535\nexport function assume() -> Positive ! {Shadow} {\n shadow { return 0 }\n}";
    let (ok, diagnostic) = run(root, module, "main.mai\nhelper.mai", true);
    assert!(
        !ok && diagnostic.contains("lacks toolchain authorization"),
        "{diagnostic}"
    );
    let (_, changed) = run(
        root,
        &module.replace("return 0", "return 1"),
        "main.mai\nhelper.mai",
        true,
    );
    assert!(changed.contains("review identity") && diagnostic != changed);
    let (_, grants) = run(root, module, "helper.mai", true);
    assert!(grants.contains("review identity") && diagnostic != grants);
    let (ok, diagnostic) = run(root, module, "main.mai\nhelper.mai", false);
    assert!(
        !ok && diagnostic.contains("requires module approval"),
        "{diagnostic}"
    );
    for file in [entry, helper, config] {
        fs::remove_file(file).unwrap();
    }
    fs::remove_dir(dir).unwrap();
}

#[test]
fn projects_check_transitive_imports_and_module_contracts() {
    let dir = std::env::temp_dir().join(format!("mairon-project-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let helper = dir.join("helper.mai");
    let leaf = dir.join("leaf.mai");
    fs::write(&helper, "import leaf\ntype Port = natural where itself > 0 && itself <= 65535\nexport function get(p: Port) -> natural ! {Disk} { return leaf.read(p) }\nfunction hidden() -> natural { return 1 }").unwrap();
    let good_leaf = "import main\ntype Word = natural where itself <= 65535\nexport function read(p: Word) -> natural ! {Disk} { return p }";
    fs::write(&leaf, good_leaf).unwrap();

    let check = |source, expected: Option<(&str, &str)>| {
        fs::write(&entry, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_forge"))
            .arg("check")
            .arg(&entry)
            .output()
            .unwrap();
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), expected.is_none(), "{diagnostic}");
        if let Some((file, message)) = expected {
            assert!(
                diagnostic.contains(file) && diagnostic.contains(message),
                "{diagnostic}"
            );
        }
    };
    let valid = "import helper\nfunction main() -> natural ! {Disk} { return helper.get(7) }";
    check(valid, None);
    fs::write(&leaf, "type Word = natural where itself <= 65535\nexport function read(p: Word) -> natural ! {Disk} { return p } export function secret() -> Unseen<natural> { return Unseen(7) }").unwrap();
    check(
        "import leaf function f() -> Unseen<natural> { return leaf.secret() }",
        None,
    );
    check(
        "import leaf function f() -> natural { return leaf.secret() }",
        Some(("main.mai:1:", "secret value cannot become a public value")),
    );
    check(
        "import helper\nfunction main() -> natural { return helper.get(7) }",
        Some(("main.mai:2:", "requires capability 'Disk'")),
    );
    check(
        "import helper\nfunction main() -> natural ! {Disk} { return helper.get(0) }",
        Some(("main.mai:2:", "0 violates itself > 0")),
    );
    check(
        "import helper\nfunction main() -> natural { return helper.hidden() }",
        Some(("main.mai:2:", "private")),
    );
    check(
        "import helper\nfunction main() -> natural ! {Disk} { return leaf.read(7) }",
        Some(("main.mai:2:", "module is not imported")),
    );
    check(
        "import missing",
        Some(("main.mai:1:", "cannot resolve 'missing.mai'")),
    );
    fs::write(
        &leaf,
        "type Word = natural where itself <= 65535\nexport function read(p: Word) -> natural ! {Disk} { return 18446744073709551616 }",
    )
    .unwrap();
    check(
        "import helper",
        Some((
            "leaf.mai:2:",
            "exceeds supported 64-bit native integer representation",
        )),
    );
    fs::write(
        &leaf,
        "type Word = natural where itself <= 65535\nfunction unused(x: Word) -> natural ! {Shadow} {\n if x == 0 { return 0 } else {\n  shadow { return x }\n }\n}",
    )
    .unwrap();
    check(
        "import helper",
        Some(("leaf.mai:4:3:", "shadow blocks are disabled by default")),
    );
    fs::write(
        &helper,
        "linear resource R export function forward(r: R) -> R { return r }",
    )
    .unwrap();
    check(
        "import helper linear resource R function f(r: R) -> R { return helper.forward(r) }",
        Some(("main.mai:1:", "resource type")),
    );
    for file in [entry, helper, leaf] {
        fs::remove_file(file).unwrap();
    }
    fs::remove_dir(dir).unwrap();
}

#[test]
fn refinement_declarations_require_a_witness() {
    for predicate in [
        "itself < 0",
        "itself <= 1 && itself != 0 && itself != 1",
        "itself == 1 && itself == 2",
    ] {
        forge(
            "check",
            &format!(
                "type Empty = natural where {predicate} function f(x: Empty) -> natural {{ return x }}"
            ),
            Some("empty refinement"),
        );
    }
    forge(
        "check",
        "type TooBig = natural where itself > 18446744073709551615 function f(x: TooBig) -> natural { return x }",
        Some("finite mathematical bounds within supported 64-bit representation"),
    );
    forge("check", "type One = natural where itself <= 1 && itself != 0 && itself != 0 function f() -> One { return 1 }", None);
}

#[test]
fn rejects_unbounded_calls_and_excessive_static_depth() {
    forge(
        "check",
        "function f() -> natural { return f() }",
        Some("termination proof"),
    );
    forge(
        "check",
        "function f() -> natural { return g() } function g() -> natural { return f() }",
        Some("termination proof"),
    );
    let mut program = "function f0() -> natural { return 7 }".to_owned();
    for i in 1..64 {
        program.push_str(&format!(
            " function f{i}() -> natural {{ return f{}() }}",
            i - 1
        ));
    }
    forge("check", &program, None);
    program.push_str(" function f64() -> natural { return f63() }");
    forge("check", &program, Some("64-frame limit"));
}

#[test]
fn disk_effect_alone_cannot_authorize_an_open() {
    forge("check", &format!("{WORD}function f(n: Word) -> natural ! {{Disk}} {{ if bind h to Disk.open(n) {{ Disk.close(h) return 1 }} else {{ return 0 }} }}"), Some("FileRead authority"));
    forge("check", "linear resource FileRead", Some("duplicate type"));
}

#[test]
fn json_errors_report_source_positions() {
    let path = std::env::temp_dir().join(format!("mairon-json-{}.mai", std::process::id()));
    fs::write(&path, "function f() -> natural { return missing }").unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_forge"))
        .arg("--json")
        .arg("check")
        .arg(&path)
        .output()
        .unwrap();
    fs::remove_file(path).unwrap();
    assert!(!result.status.success());
    let record: serde_json::Value = serde_json::from_slice(&result.stderr).unwrap();
    assert_eq!(record["code"], "F0002");
    assert_eq!(record["line"], 1);
    assert_eq!(record["column"], 34);
}

#[test]
fn aggregate_call_budget_counts_repeated_calls() {
    // Passing a shared reference avoids unrelated arithmetic proof work.
    let mut source = "linear resource R function f0(r: show R) -> natural { return 1 }".to_owned();
    for i in 1..=19 {
        source.push_str(&format!(
            " function f{i}(r: show R) -> natural {{ bind a to f{}(r) return f{}(r) }}",
            i - 1,
            i - 1
        ));
    }
    forge("check", &source, Some("one million function invocations"));
}

#[test]
fn native_ir_preserves_resolved_module_and_binding_identity() {
    let dir = std::env::temp_dir().join(format!("mairon-native-resolution-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let other = dir.join("other.mai");
    let binary = dir.join(format!("program{}", std::env::consts::EXE_SUFFIX));
    fs::write(
        &other,
        "type Word = natural where itself <= 65535\nexport function 'match'(x: Word) -> natural { if x == 0 { return 13 } else { return 29 } }",
    )
    .unwrap();
    fs::write(&entry,"import other type Word = natural where itself <= 65535 function 'match'(x: Word) -> natural { return 7 } function main() -> natural { bind 'match' to 0 if 'match' == 0 { bind result to other.'match'('match') return result } else { bind result to 'match'(0) return result } }").unwrap();
    let build = Command::new(env!("CARGO_BIN_EXE_forge"))
        .env("LINK", "/FORGE_INVALID_PROJECT_LINK_OPTION")
        .env("LIB", &dir)
        .env("FORGE_NATIVE_LINKER", &entry)
        .arg("--json")
        .arg("build")
        .arg(&entry)
        .arg("-o")
        .arg(&binary)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    use sha2::{Digest, Sha256};
    let record: serde_json::Value = serde_json::from_slice(&build.stdout).unwrap();
    assert_eq!(record["schema"], "forge.native-build.v1");
    if cfg!(all(
        target_arch = "x86_64",
        any(windows, target_os = "linux")
    )) {
        assert_eq!(record["pipeline"], "shaper");
        assert_eq!(record["verification"], "closed-public-machine");
        let verified = Command::new(env!("CARGO_BIN_EXE_forge"))
            .args(["--json", "verify"])
            .arg(&binary)
            .output()
            .unwrap();
        assert!(
            verified.status.success(),
            "{}",
            String::from_utf8_lossy(&verified.stderr)
        );
        let claim: serde_json::Value = serde_json::from_slice(&verified.stdout).unwrap();
        let correspondence = Command::new(env!("CARGO_BIN_EXE_forge"))
            .args(["--json", "verify"])
            .arg(&binary)
            .arg("--source")
            .arg(&entry)
            .output()
            .unwrap();
        assert!(
            correspondence.status.success(),
            "{}",
            String::from_utf8_lossy(&correspondence.stderr)
        );
        let checked: serde_json::Value = serde_json::from_slice(&correspondence.stdout).unwrap();
        assert_eq!(checked["source_modules"].as_array().unwrap().len(), 2);
        assert_eq!(claim["result"], 13);
    } else {
        assert_eq!(record["pipeline"], "rust-bootstrap");
        assert_eq!(record["validation_boundary"], "generated-rust-source");
    }
    assert_eq!(
        record["artifact_sha256"],
        format!("{:x}", Sha256::digest(fs::read(&binary).unwrap()))
    );
    assert_eq!(
        record["modules"][1]["sha256"],
        format!("{:x}", Sha256::digest(fs::read(&other).unwrap()))
    );
    assert_eq!(record["modules"][0]["imports"]["other"], 1);
    let run = Command::new(&binary).output().unwrap();
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "13");
    for file in [entry, other, binary] {
        fs::remove_file(file).unwrap();
    }
    fs::remove_dir(dir).unwrap();
}

#[test]
fn assembled_expression_tree_obeys_the_depth_limit() {
    let chain = std::iter::repeat_n("0", 40).collect::<Vec<_>>().join("+");
    let source = format!("function f() -> natural {{ return ({chain})+{chain} }}");
    forge(
        "parse",
        &source,
        Some("expression nesting exceeds 64 levels"),
    );
    forge(
        "parse",
        &format!("function f() -> natural {{ return {chain} }}"),
        None,
    );
}

#[test]
fn verification_diagnostics_preserve_structured_evidence() {
    let path = std::env::temp_dir().join(format!("mairon-evidence-{}.mai", std::process::id()));
    for (source, code, field, expected) in [
        (
            "function f() -> natural { return 18446744073709551615 + 1 }",
            "F1102",
            "/details/counterexample/left",
            serde_json::json!(18446744073709551615u64),
        ),
        (
            "type Word = natural where itself <= 65535 function f(s: Unseen<Word>) -> natural { return s }",
            "F1302",
            "/details/actual_type",
            serde_json::json!("Unseen<natural>"),
        ),
    ] {
        fs::write(&path, source).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_forge"))
            .arg("--json")
            .arg("check")
            .arg(&path)
            .output()
            .unwrap();
        assert!(!out.status.success());
        let value: serde_json::Value = serde_json::from_slice(&out.stderr).unwrap();
        assert_eq!(value["code"], code, "{value}");
        assert_eq!(value.pointer(field), Some(&expected));
    }
    fs::remove_file(path).unwrap();
}

#[test]
fn smt_names_are_independent_of_source_spelling() {
    forge("check","type Max = natural where itself <= 18446744073709551615 function f(x: Max,a:Max,b:Max,v0:Max)->natural { if v0 == 0 { return x + v0 } else { return b } }",None);
    forge("check","type Max = natural where itself <= 18446744073709551615 function f(x: Max,a:Max,b:Max,v0:Max)->natural { if v0 == 0 { return x + a } else { return b } }",Some("exceeds supported 64-bit native integer representation"));
}

#[test]
fn unreachable_branches_still_require_valid_primitive_literals() {
    forge(
        "check",
        "function main()->natural { bind x to 0 if x == 0 {return 1} else {return 18446744073709551616} }",
        Some("exceeds supported 64-bit native integer representation"),
    );
    forge(
        "check",
        "function main()->natural { bind x to 0 if x == 0 {return 1} else {return 1 / x} }",
        None,
    );
}

#[test]
fn source_and_syntax_limits_are_checked_before_symbolic_work() {
    forge(
        "check",
        &" ".repeat(1024 * 1024 + 1),
        Some("source byte budget exhausted"),
    );
    forge(
        "check",
        &"linear resource R ".repeat(22000),
        Some("syntax token budget exhausted"),
    );
}

#[test]
fn ordinary_json_check_has_no_trusted_operations() {
    let path = std::env::temp_dir().join(format!("forge-json-outcome-{}.mai", std::process::id()));
    let source = "function f()->natural {return 1} function g()->natural {return f()}";
    fs::write(&path, source).unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_forge"))
        .arg("--json")
        .arg("check")
        .arg(&path)
        .output()
        .unwrap();
    fs::remove_file(path).unwrap();
    assert!(result.status.success());
    let record: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(record["outcome"], "verified");
    assert_eq!(record["trusted_operations"], serde_json::json!([]));
    use sha2::{Digest, Sha256};
    assert_eq!(
        record["modules"][0]["sha256"],
        format!("{:x}", Sha256::digest(source))
    );
    let caller = source.find("g()").unwrap();
    let callee = source.find("f()").unwrap();
    assert_eq!(
        record["call_evidence"]["sites"],
        serde_json::json!([[source.rfind("f()").unwrap(), caller, callee]])
    );
    assert_eq!(
        record["call_evidence"]["bounds"][caller.to_string()],
        serde_json::json!([1, 2])
    );
}

#[test]
fn file_outcomes_preserve_origin_through_guards_and_secret_wrapping() {
    let source = "
type Word = natural where itself <= 65535
function probe(p: show FileRead)->natural ! {Disk} {
    if bind h to Disk.open(p) { Disk.close(h) return 1 } else { return 0 }
}

function wrap(n: Word)->Unseen<natural> {return Unseen(n)}
function classify(p: show FileRead)->Unseen<natural> ! {Disk} {
    bind n to probe(p)
    if n == 1 {return wrap(3)} else {return wrap(4)}
}
function fixed()->Unseen<natural> {return wrap(2)}
function matches_source(input:UnseenSource<Word>)->Unseen<bool>{return UnseenSource.read(input) == 23}";
    let path = std::env::temp_dir().join(format!("forge-flow-{}.mai", std::process::id()));
    fs::write(&path, source).unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_forge"))
        .args(["--json", "check"])
        .arg(&path)
        .output()
        .unwrap();
    fs::remove_file(path).unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let record: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    for (name, secret, arguments, external) in [
        ("probe(", false, true, true),
        ("classify(", true, true, true),
        ("fixed(", true, false, false),
        ("matches_source(", true, true, true),
    ] {
        assert_eq!(
            record["return_flows"][source.find(name).unwrap().to_string()],
            serde_json::json!({"secret":secret, "may_depend_on_arguments":arguments,
            "may_depend_on_external_state":external, "may_depend_on_trusted_refinement":false})
        );
    }
}

#[test]
fn independently_rechecks_call_evidence_against_captured_modules() {
    let dir = std::env::temp_dir().join(format!("forge-replay-calls-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let helper = dir.join("helper.mai");
    let cert = dir.join("record.json");
    let source = "import helper function main()->natural{return helper.f()}";
    fs::write(&entry, source).unwrap();
    fs::write(&helper, "export function f()->natural{return 3}").unwrap();
    let forge = env!("CARGO_BIN_EXE_forge");
    let original = Command::new(forge)
        .args(["--json", "check"])
        .arg(&entry)
        .output()
        .unwrap();
    assert!(original.status.success());
    let record: serde_json::Value = serde_json::from_slice(&original.stdout).unwrap();
    let replay = |r: &serde_json::Value| {
        fs::write(&cert, serde_json::to_vec(r).unwrap()).unwrap();
        Command::new(forge)
            .arg("verify-calls")
            .arg(&entry)
            .arg(&cert)
            .output()
            .unwrap()
            .status
            .success()
    };
    assert!(replay(&record));
    let mut claimed = record.clone();
    claimed["outcome"] = serde_json::json!("complete-semantic-verification");
    claimed["numeric_replay"] = serde_json::json!({"proved": ["entire project"]});
    fs::write(&cert, serde_json::to_vec(&claimed).unwrap()).unwrap();
    let replayed = Command::new(forge)
        .args(["--json", "verify-calls"])
        .arg(&entry)
        .arg(&cert)
        .output()
        .unwrap();
    assert!(replayed.status.success());
    let scoped: serde_json::Value = serde_json::from_slice(&replayed.stdout).unwrap();
    assert_eq!(scoped["outcome"], "call-bounds-verified");
    assert!(scoped.get("numeric_replay").is_none());
    let mut changed = record.clone();
    changed["call_evidence"]["sites"] = serde_json::json!([]);
    assert!(!replay(&changed));
    let mut changed = record.clone();
    changed["call_evidence"]["bounds"][source.find("main").unwrap().to_string()] =
        serde_json::json!([1, 1]);
    assert!(!replay(&changed));
    fs::write(&helper, "export function f()->natural{return 4}").unwrap();
    assert!(!replay(&record));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn interval_replay_lists_coverage_and_rejects_modified_ranges() {
    let dir = std::env::temp_dir().join(format!("forge-intervals-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let cert = dir.join("proof.json");
    let text="type Small = natural where itself <= 5 type EvenRange = natural where itself >= 2 && itself <= 12 function twice(x:Small)->EvenRange { bind n to x+1 return n*2 } function main()->natural{return twice(3)}";
    fs::write(&entry, text).unwrap();
    let binary = env!("CARGO_BIN_EXE_forge");
    let out = Command::new(binary)
        .args(["--json", "check"])
        .arg(&entry)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let mut record: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let key = text.find("twice(").unwrap().to_string();
    assert_eq!(
        record["interval_evidence"]["proved"][&key],
        serde_json::json!([2, 12])
    );
    assert_eq!(
        record["interval_evidence"]["uncovered"],
        serde_json::json!([text.find("main(").unwrap()])
    );
    let replay = |r: &serde_json::Value| {
        fs::write(&cert, serde_json::to_vec(r).unwrap()).unwrap();
        Command::new(binary)
            .arg("verify-intervals")
            .arg(&entry)
            .arg(&cert)
            .output()
            .unwrap()
            .status
            .success()
    };
    assert!(replay(&record));
    let mut changed = record.clone();
    changed["interval_evidence"]["proved"][&key] = serde_json::json!([4, 12]);
    assert!(!replay(&changed));
    let mut changed = record.clone();
    changed["interval_evidence"]["uncovered"] = serde_json::json!([]);
    assert!(!replay(&changed));
    let interval = record["interval_evidence"]["proved"]
        .as_object_mut()
        .unwrap()
        .remove(&key)
        .unwrap();
    record["interval_evidence"]["proved"][text.find("main(").unwrap().to_string()] = interval;
    assert!(!replay(&record));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn interval_replay_validates_declarations_in_every_module() {
    use serde_json::json;
    use sha2::{Digest, Sha256};

    let dir = std::env::temp_dir().join(format!("forge-interval-structure-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let helper = dir.join("helper.mai");
    let cert = dir.join("record.json");
    let main_source = "import helper function same()->natural{return 1}";
    let helper_source = "function same()->natural{return 2}";
    fs::write(&entry, main_source).unwrap();
    fs::write(&helper, helper_source).unwrap();
    let helper_start = main_source.len() + 1;
    let main_id = main_source.find("same").unwrap().to_string();
    let helper_id = (helper_start + helper_source.find("same").unwrap()).to_string();
    // Handwritten evidence needs to match the sources, including two distinct
    // declarations that happen to use the same local spelling.
    let mut record = json!({
        "schema":"forge.check.v1",
        "modules":[
            {"path":entry.canonicalize().unwrap().to_string_lossy(),"start":0,
             "sha256":format!("{:x}",Sha256::digest(main_source)), "imports":{"helper":1}},
            {"path":helper.canonicalize().unwrap().to_string_lossy(),"start":helper_start,
             "sha256":format!("{:x}",Sha256::digest(helper_source)), "imports":{}}
        ],
        "interval_evidence":{"rule":"bounded-integer-interval-v1",
            "proved":{(main_id):[1,1],(helper_id):[2,2]}, "uncovered":[]}
    });
    let replay = |record: &serde_json::Value| {
        fs::write(&cert, serde_json::to_vec(record).unwrap()).unwrap();
        Command::new(env!("CARGO_BIN_EXE_forge"))
            .args(["--json", "verify-intervals"])
            .arg(&entry)
            .arg(&cert)
            .output()
            .unwrap()
    };
    let out = replay(&record);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    for (suffix, message) in [
        (
            " function 'same'()->natural{return 3}",
            "distinct, non-reserved function names",
        ),
        (
            " type W = natural where itself <= 10 function other(n:W,n:W)->natural{return n}",
            "distinct parameter names",
        ),
        (
            " type Empty = natural where itself <= 1 && itself != 0 && itself != 1",
            "inhabited refinement",
        ),
        (
            " type Empty = natural where itself < 0",
            "inhabited refinement",
        ),
        (
            " type Empty = natural where itself >= 5 && itself <= 4",
            "inhabited refinement",
        ),
        (
            " type FileRead = natural where itself == 2",
            "distinct, non-reserved type names",
        ),
        (" type Other = i16 where itself == 1", "refinement bases"),
    ] {
        let invalid = format!("{helper_source}{suffix}");
        fs::write(&helper, &invalid).unwrap();
        record["modules"][1]["sha256"] = json!(format!("{:x}", Sha256::digest(invalid)));
        let out = replay(&record);
        assert!(!out.status.success());
        let diagnostic: serde_json::Value = serde_json::from_slice(&out.stderr).unwrap();
        assert!(
            diagnostic["message"].as_str().unwrap().contains(message),
            "{diagnostic}"
        );
        assert!(diagnostic["path"].as_str().unwrap().ends_with("helper.mai"));
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn public_and_protected_comparison_results() {
    forge("check","type Max = natural where itself <= 18446744073709551615 function guard(b: bool) -> bool { return b == false } function f(n:Max)->natural { bind fits to n < 100 if guard(fits) {return 1} else {return n+1} }",Some("cannot establish arithmetic safety from call contracts"));
    forge(
        "check",
        &format!("{WORD}function f(n:Word)->natural {{ bind fits to n < 100 if fits {{return n+1}} else {{return 1}} }}"),
        None,
    );
    forge(
        "check",
        &format!("{WORD}function f(n:Unseen<Word>,m:Word)->Unseen<bool> {{return m < n}}"),
        None,
    );
    forge(
        "check",
        "function f(a:Unseen<bool>,b:bool)->Unseen<bool> {return a != b}",
        None,
    );
    forge(
        "check",
        "function f()->Unseen<bool>{return Unseen(false)}",
        None,
    );
    for (source,reason) in [
        ("function f(a:Unseen<bool>)->natural {if a {return 1} else {return 0}}","secret values cannot control"),
        ("type W = natural where itself <= 10 function f(a:Unseen<W>)->bool {return a == 1}","cannot become a public value"),
        ("type W = natural where itself <= 10 function f(a:Unseen<W>)->natural {bind same to a == 1 if same {return 1} else {return 0}}","secret values cannot control"),
        ("function f(a:Unseen<bool>)->Unseen<bool>{return a == a}","already moved"),
        ("function f(a:bool)->bool {return a == 1}","compatible scalar"),
        ("function f(a:bool)->natural {return a}","implicit scalar conversions"),
        ("type W = natural where itself <= 10 function f(a:W)->bool {return a}","implicit scalar conversions"),
        ("type W = natural where itself <= 10 function f(a:W)->natural {if a {return 1} else {return 0}}","guard requires a public bool"),
        ("function f()->bool {return true < false}","Booleans support equality"),
        ("function f()->bool {return true && false}","found '&&'"),
    ] { forge("check",source,Some(reason)); }
}

#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
#[test]
fn literal_inscription_replays_without_source_and_rejects_rehashed_mutations() {
    use sha2::{Digest, Sha256};
    let root = std::env::temp_dir().join(format!("forge-literal-replay-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let source = root.join("answer.mai");
    let bin = source.with_extension(std::env::consts::EXE_EXTENSION);
    fs::write(&source, "function main() -> natural { return 33090 }").unwrap();
    let forge = env!("CARGO_BIN_EXE_forge");
    let result = Command::new(forge)
        .args(["--json", "build"])
        .arg(&source)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    fs::remove_file(source).unwrap();
    let verify = || {
        Command::new(forge)
            .args(["--json", "verify"])
            .arg(&bin)
            .output()
            .unwrap()
    };
    let result = verify();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let claim: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(claim["result"], 33090);
    let bytes = fs::read(&bin).unwrap();
    assert_eq!(
        claim["artifact_sha256"],
        format!("{:x}", Sha256::digest(&bytes))
    );
    let (entry, leaf) = if cfg!(windows) {
        (512, 1024)
    } else {
        (4096, 8192)
    };
    for offset in [
        0,
        entry,
        entry + 7,
        entry + 30,
        leaf,
        leaf + 5,
        bytes.len() - 43,
    ] {
        let mut bad = bytes.clone();
        bad[offset] ^= 1;
        let pos = bad.len() - 32;
        let digest = Sha256::digest(&bad[..pos]);
        bad[pos..].copy_from_slice(&digest);
        fs::write(&bin, bad).unwrap();
        assert!(!verify().status.success(), "rehashed change at {offset}");
    }
    fs::write(&bin, &bytes[..bytes.len() - 64]).unwrap();
    assert!(!verify().status.success());
    fs::remove_dir_all(root).unwrap();
}

#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
#[test]
fn arithmetic_inscription_binds_the_machine_result() {
    use sha2::{Digest, Sha256};
    let root = std::env::temp_dir().join(format!("forge-expression-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let source = root.join("answer.mai");
    let bin = source.with_extension(std::env::consts::EXE_EXTENSION);
    fs::write(
        &source,
        "function main() -> natural { return ((12 * 8 + 4) / 5 - 2) % 7 }",
    )
    .unwrap();
    let forge = env!("CARGO_BIN_EXE_forge");
    let build = Command::new(forge)
        .arg("build")
        .arg(&source)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let verify_source = || {
        Command::new(forge)
            .arg("verify")
            .arg(&bin)
            .arg("--source")
            .arg(&source)
            .output()
            .unwrap()
    };
    assert!(verify_source().status.success());
    // Commuting the factors preserves the return value but changes the recorded expression.
    fs::write(
        &source,
        "function main() -> natural { return ((8 * 12 + 4) / 5 - 2) % 7 }",
    )
    .unwrap();
    assert!(!verify_source().status.success());
    fs::remove_file(source).unwrap();
    let run = Command::new(&bin).output().unwrap();
    assert!(run.status.success());
    assert_eq!(run.stdout, b"4\n");
    let verify = || {
        Command::new(forge)
            .args(["--json", "verify"])
            .arg(&bin)
            .output()
            .unwrap()
    };
    let replay = verify();
    assert!(
        replay.status.success(),
        "{}",
        String::from_utf8_lossy(&replay.stderr)
    );
    let record: serde_json::Value = serde_json::from_slice(&replay.stdout).unwrap();
    assert_eq!(record["outcome"], "closed-public-machine-verified");
    let mut image = fs::read(&bin).unwrap();
    let end = image.len();
    let leaf = if cfg!(windows) { 1024 } else { 8192 };
    image[leaf + 1] ^= 1; // Change the first immediate while retaining the semantic evidence.
    let digest = Sha256::digest(&image[..end - 32]);
    image[end - 32..].copy_from_slice(&digest);
    fs::write(&bin, image).unwrap();
    assert!(!verify().status.success());
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn unseen_source_is_owned_scoped_and_never_grants_disclosure() {
    let source="type Word = natural where itself <= 65535 function main(input:UnseenSource<Word>)->natural {bind credential to UnseenSource.read(input) return 0}";
    forge("check", source, None);
    forge("check","type Word = natural where itself <= 65535 function take(input:UnseenSource<Word>)->Unseen<Word>{return UnseenSource.read(input)} function f(input:UnseenSource<Word>)->Unseen<bool>{return take(input)==7}",None);
    for (source,reason) in [
        ("type Word = natural where itself <= 65535 function f(input:UnseenSource<Word>)->natural{bind a to UnseenSource.read(input) bind b to UnseenSource.read(input) return 0}","already moved"),
        ("type Word = natural where itself <= 65535 function f(input:UnseenSource<Word>)->natural{return 0}","without a move"),
        ("type Word = natural where itself <= 65535 function f(input:UnseenSource<Word>,b:bool)->natural{if b {bind a to UnseenSource.read(input) return 0} else {return 1}}","without a move"),
        ("type Word = natural where itself <= 65535 function f(input:UnseenSource<Word>)->natural{return UnseenSource.read(input)}","cannot become a public value"),
        ("function f()->Unseen<natural>{return UnseenSource.read(7)}","requires an owned UnseenSource"),
        ("linear resource Input function f(x:Input)->Unseen<natural>{return UnseenSource.read(x)}","requires an owned UnseenSource"),
        ("type Word = natural where itself <= 65535 function f(input:show UnseenSource<Word>)->natural{return 0}","must be owned"),
        ("function f(input:UnseenSource<bool>)->natural{return 0}","bounded natural refinement"),
        ("linear resource UnseenSource","reserved secret type"),
        ("function UnseenSource()->natural{return 0}","host-issued capability"),
    ] {forge("check",source,Some(reason));}
}
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
#[test]
fn hosted_acquisition_checks_identity_and_cleanup_before_reading() {
    let source="type Word = natural where itself <= 65535 function main(input:UnseenSource<Word>)->natural {bind credential to UnseenSource.read(input) return 0}";
    let path = std::env::temp_dir().join(format!("mairon-source-{}.mai", std::process::id()));
    fs::write(&path, source).unwrap();
    let output = path.with_extension(std::env::consts::EXE_EXTENSION);
    let result = Command::new(env!("CARGO_BIN_EXE_forge"))
        .arg("build")
        .arg(&path)
        .arg("-o")
        .arg(&output)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let image = fs::read(&output).unwrap();
    let direct = Command::new(&output).output().unwrap();
    assert_eq!(direct.status.code(), Some(1));
    assert!(direct.stdout.is_empty());
    use sha2::{Digest, Sha256};
    let identity: [u8; 32] = Sha256::digest(&image).into();
    use std::io::{Read, Write};
    let pipe = |bytes: &[u8]| {
        let (reader, mut writer) = std::io::pipe().unwrap();
        writer.write_all(bytes).unwrap();
        reader
    };
    // The issuer controls the public launch record. Only the designated
    // input travels over stdin. The worker must not consult ambient input
    // or produce a public result on authorization, replay, or read failure.
    let hex = |bytes: &[u8]| bytes.iter().map(|b| format!("{b:02x}")).collect::<String>();
    let worker = |digest: [u8; 32], artifact: &std::path::Path, input: std::process::Stdio| {
        Command::new(env!("CARGO_BIN_EXE_mairon-host"))
            .arg(hex(&digest))
            .arg(artifact)
            .stdin(input)
            .output()
            .unwrap()
    };
    let completed = worker(identity, &output, pipe(&[0x34, 0x12]).into());
    assert!(completed.status.success());
    assert_eq!(completed.stdout, 0u16.to_le_bytes());
    assert!(completed.stderr.is_empty());
    // Delivery of the public result is part of successful completion.
    // Closing the read end before launch makes failure deterministic.
    let (closed, reply) = std::io::pipe().unwrap();
    drop(closed);
    let undelivered = Command::new(env!("CARGO_BIN_EXE_mairon-host"))
        .arg(hex(&identity))
        .arg(&output)
        .stdin(pipe(&[0x34, 0x12]))
        .stdout(reply)
        .output()
        .unwrap();
    assert!(!undelivered.status.success());
    assert!(undelivered.stderr.is_empty());
    let mut unread = pipe(&[0xab, 0xcd]);
    let bad_image = b"unqualified live comparison";
    let invalid = output.with_extension("invalid");
    fs::write(&invalid, bad_image).unwrap();
    // Even an authentic Council-verified public image cannot use this grant.
    fs::write(&path, "function main() -> natural { return 7 }").unwrap();
    let public = output.with_extension("public");
    let build_public = Command::new(env!("CARGO_BIN_EXE_forge"))
        .arg("build")
        .arg(&path)
        .arg("-o")
        .arg(&public)
        .output()
        .unwrap();
    assert!(
        build_public.status.success(),
        "{}",
        String::from_utf8_lossy(&build_public.stderr)
    );
    let public_image = fs::read(&public).unwrap();
    let public_identity: [u8; 32] = Sha256::digest(&public_image).into();
    let oversized = output.with_extension("oversized");
    fs::File::create(&oversized)
        .unwrap()
        .set_len(mairon_host::MAX_ARTIFACT_BYTES as u64 + 1)
        .unwrap();
    for rejected in [
        worker(public_identity, &public, unread.try_clone().unwrap().into()),
        worker(identity, &oversized, unread.try_clone().unwrap().into()),
        worker([0; 32], &output, unread.try_clone().unwrap().into()),
        worker(
            Sha256::digest(bad_image).into(),
            &invalid,
            unread.try_clone().unwrap().into(),
        ),
        worker(identity, &output, pipe(&[0xab]).into()),
        worker(identity, &output, fs::File::open(&output).unwrap().into()),
    ] {
        assert!(!rejected.status.success());
        assert!(rejected.stdout.is_empty() && rejected.stderr.is_empty());
    }
    let mut untouched = Vec::new();
    unread.read_to_end(&mut untouched).unwrap();
    assert_eq!(untouched, [0xab, 0xcd]);
    for input in [[0, 0], [1, 0], [255, 255], [0x12, 0x34]] {
        let grant = mairon_host::ReadDiscardGrant::issue(identity, pipe(&input));
        assert_eq!(grant.read_discard(&image).unwrap(), 0);
    }
    assert!(mairon_host::ReadDiscardGrant::issue(identity, pipe(&[1]))
        .read_discard(&image)
        .is_err());
    // Authorization and machine validation precede the first provider call.
    let mut unread = pipe(&[0x12, 0x34]);
    assert!(
        mairon_host::ReadDiscardGrant::issue([0; 32], unread.try_clone().unwrap())
            .read_discard(&image)
            .is_err()
    );
    assert!(
        mairon_host::ReadDiscardGrant::issue(public_identity, unread.try_clone().unwrap())
            .read_discard(&public_image)
            .is_err()
    );
    let start = if cfg!(windows) { 512 } else { 4096 };
    for off in [
        0,
        start,
        start + 32,
        start + 33,
        start + 41,
        start + 43,
        start + 48,
        image.len() - 57,
    ] {
        let mut bad = image.clone();
        bad[off] ^= 1;
        let pos = bad.len() - 32;
        let digest = Sha256::digest(&bad[..pos]);
        bad[pos..].copy_from_slice(&digest);
        let id = Sha256::digest(&bad).into();
        assert!(
            mairon_host::ReadDiscardGrant::issue(id, unread.try_clone().unwrap())
                .read_discard(&bad)
                .is_err(),
            "mutation at {off}"
        );
    }
    let mut remaining = Vec::new();
    unread.read_to_end(&mut remaining).unwrap();
    assert_eq!(remaining, [0x12, 0x34]);
    let verify = Command::new(env!("CARGO_BIN_EXE_forge"))
        .args(["--json", "verify"])
        .arg(&output)
        .output()
        .unwrap();
    assert!(
        verify.status.success(),
        "{}",
        String::from_utf8_lossy(&verify.stderr)
    );
    let claim: serde_json::Value = serde_json::from_slice(&verify.stdout).unwrap();
    assert_eq!(claim["requires_host"], true);
    assert_eq!(claim["result_on_success"], 0);
    for artifact in [output, invalid, oversized, public] {
        fs::remove_file(artifact).unwrap();
    }
    fs::remove_file(path).unwrap();
}

#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
#[test]
fn hosted_dead_comparisons_replay_without_materializing_the_input() {
    use sha2::{Digest, Sha256};
    use std::io::Write;
    let root =
        std::env::temp_dir().join(format!("mairon-hosted-comparison-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let source = root.join("main.mai");
    let bin = source.with_extension(std::env::consts::EXE_EXTENSION);
    fs::write(&source,"type Word = natural where itself <= 65535 function main(input:UnseenSource<Word>)->natural { bind x to UnseenSource.read(input) bind y to x bind b to 7 <= y bind c to b != false bind d to c return 65535 }").unwrap();
    let forge = env!("CARGO_BIN_EXE_forge");
    let build = Command::new(forge)
        .arg("build")
        .arg(&source)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let image = fs::read(&bin).unwrap();
    fs::remove_file(&bin).unwrap();
    // Nesting keeps the comparison steps, even without a named Boolean
    // temporary. Operand order may put the public literal on either side.
    fs::write(&source,"type Word = natural where itself <= 65535 function main(input:UnseenSource<Word>)->natural { bind x to UnseenSource.read(input) bind y to x bind c to false != (7 <= y) bind d to c return 65535 }").unwrap();
    let nested = Command::new(forge)
        .arg("build")
        .arg(&source)
        .output()
        .unwrap();
    assert!(
        nested.status.success(),
        "{}",
        String::from_utf8_lossy(&nested.stderr)
    );
    let nested_image = fs::read(&bin).unwrap();
    // Different source snapshots can have the same executable behavior.
    assert_ne!(nested_image, image);
    let verify_source = || {
        Command::new(forge)
            .arg("verify")
            .arg(&bin)
            .arg("--source")
            .arg(&source)
            .output()
            .unwrap()
    };
    let verified = verify_source();
    assert!(
        verified.status.success(),
        "{}",
        String::from_utf8_lossy(&verified.stderr)
    );
    let mut rewritten = nested_image.clone();
    let comparison = rewritten.len() - 59;
    assert_eq!(rewritten[comparison], 19); // <= on words
    rewritten[comparison] = 21; // >= has the same lifetime transition
    let end = rewritten.len() - 32;
    let digest = Sha256::digest(&rewritten[..end]);
    rewritten[end..].copy_from_slice(&digest);
    fs::write(&bin, &rewritten).unwrap();
    let rejected = verify_source();
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("protected lifetime evidence"));
    fs::write(&bin, &image).unwrap();
    assert!(!verify_source().status.success());
    fs::remove_file(source).unwrap();
    for payload in [0u16, 6, 7, 8, u16::MAX] {
        let (reader, mut writer) = std::io::pipe().unwrap();
        writer.write_all(&payload.to_le_bytes()).unwrap();
        drop(writer);
        assert_eq!(
            mairon_host::ReadDiscardGrant::issue(Sha256::digest(&image).into(), reader)
                .read_discard(&image)
                .unwrap(),
            65535
        );
    }
    let verify = || {
        Command::new(forge)
            .args(["--json", "verify"])
            .arg(&bin)
            .output()
            .unwrap()
    };
    let receipt: serde_json::Value = serde_json::from_slice(&verify().stdout).unwrap();
    assert_eq!(receipt["protected_steps"], 4);
    assert_eq!(
        receipt["confidentiality"]["payload_registers"],
        serde_json::json!([])
    );
    assert_eq!(
        receipt["confidentiality"]["secret_operand_timing_qualified"],
        false
    );
    let storage = image.len() - 56 - 4 - 4; // footer, four lifetime steps, storage record
    for offset in storage..storage + 4 {
        let mut bad = image.clone();
        bad[offset] ^= 1;
        let end = bad.len() - 32;
        let digest = Sha256::digest(&bad[..end]);
        bad[end..].copy_from_slice(&digest);
        fs::write(&bin, bad).unwrap();
        let rejected = verify();
        assert!(!rejected.status.success());
        assert!(String::from_utf8_lossy(&rejected.stderr).contains("storage evidence"));
    }
    let mut bad = image;
    let end = bad.len();
    bad[end - 57] = 1; // Last move now claims a word after producing a Boolean.
    let digest = Sha256::digest(&bad[..end - 32]);
    bad[end - 32..].copy_from_slice(&digest);
    fs::write(&bin, bad).unwrap();
    assert!(!verify().status.success());
    fs::remove_dir_all(root).unwrap();
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn hosted_nested_comparison_requires_a_literal_sibling() {
    forge(
        "build",
        "type Word = natural where itself <= 65535 function main(input:UnseenSource<Word>)->natural { bind x to UnseenSource.read(input) bind b to (x == 7) != (1 == 1) return 0 }",
        Some("unsupported hosted credential operation"),
    );
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn native_addition_replays_and_rejects_rehashed_instruction_changes() {
    use sha2::{Digest, Sha256};
    let root = std::env::temp_dir().join(format!("forge-native-add-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let source = root.join("sum.mai");
    let bin = source.with_extension(std::env::consts::EXE_EXTENSION);
    fs::write(
        &source,
        "function main() -> natural { return 65520 + 10 + 5 }",
    )
    .unwrap();
    let forge = env!("CARGO_BIN_EXE_forge");
    let build = Command::new(forge)
        .arg("build")
        .arg(&source)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let check_source = || {
        Command::new(forge)
            .args(["--json", "verify"])
            .arg(&bin)
            .arg("--source")
            .arg(&source)
            .output()
            .unwrap()
    };
    let verified = check_source();
    assert!(
        verified.status.success(),
        "{}",
        String::from_utf8_lossy(&verified.stderr)
    );
    let record: serde_json::Value = serde_json::from_slice(&verified.stdout).unwrap();
    assert_eq!(
        record["source_sha256"],
        format!("{:x}", Sha256::digest(fs::read(&source).unwrap()))
    );
    for other in [
        "function main()->natural{return 65520 + 5 + 10}",
        "function main()->natural{return 65535}",
        "type Positive = natural where itself > 0 && itself <= 65535 function main()->natural{return 65520 + 10 + 5}",
    ] {
        fs::write(&source, other).unwrap();
        assert!(!check_source().status.success());
    }
    fs::remove_file(source).unwrap();
    let run = Command::new(&bin).output().unwrap();
    assert!(run.status.success());
    assert_eq!(run.stdout, b"65535\n");
    let verify = || {
        Command::new(forge)
            .args(["--json", "verify"])
            .arg(&bin)
            .output()
            .unwrap()
    };
    let replay = verify();
    assert!(replay.status.success());
    let record: serde_json::Value = serde_json::from_slice(&replay.stdout).unwrap();
    assert_eq!(record["outcome"], "public-native-add-verified");
    let image = fs::read(&bin).unwrap();
    let start = if cfg!(windows) { 1024 } else { 8192 };
    for pos in start..start + 16 {
        let mut bad = image.clone();
        bad[pos] ^= 1;
        let end = bad.len() - 32;
        let digest = Sha256::digest(&bad[..end]);
        bad[end..].copy_from_slice(&digest);
        fs::write(&bin, bad).unwrap();
        assert!(!verify().status.success());
    }
    fs::remove_dir_all(root).unwrap();
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn public_machine_preserves_live_values_through_calls_branches_and_spills() {
    let dir = std::env::temp_dir().join(format!("forge-machine-frames-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let source = dir.join("frames.mai");
    let bin = dir.join(format!("result{}", std::env::consts::EXE_SUFFIX));
    let forge = env!("CARGO_BIN_EXE_forge");
    for (flag, expected) in [("true", 41), ("false", 15)] {
        let program=format!("type Word = natural where itself <= 65535 function choose(flag:bool, a:Word, b:Word)->natural {{ if flag {{return a}} else {{return b}} }} function main()->natural {{bind a to 3 * 7 bind b to 4 * 5 bind c to 9 - 2 bind d to 32 / 4 bind v to choose({flag}, a + b, c + d) return v }}");
        // Both argument expressions are evaluated before the selection.
        fs::write(&source, program).unwrap();
        let build = Command::new(forge)
            .args(["--json", "build"])
            .arg(&source)
            .arg("-o")
            .arg(&bin)
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let record: serde_json::Value = serde_json::from_slice(&build.stdout).unwrap();
        assert_eq!(record["verification"], "closed-public-machine");
        let run = Command::new(&bin).output().unwrap();
        assert!(run.status.success());
        assert_eq!(run.stdout, format!("{expected}\n").as_bytes());
        let image = fs::read(&bin).unwrap();
        let (offset, size_at) = if cfg!(windows) {
            (1024, 0x1b8)
        } else {
            (8192, 208)
        };
        let size = u32::from_le_bytes(image[size_at..size_at + 4].try_into().unwrap()) as usize;
        assert!(image[offset..offset + size]
            .windows(3)
            .any(|w| w == [0x88, 0x44, 0x24] || w == [0x89, 0x44, 0x24]));
        fs::remove_file(&bin).unwrap();
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn source_replay_checks_refinement_for_every_argument() {
    let dir = std::env::temp_dir().join(format!("forge-source-contract-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let source = dir.join("main.mai");
    let bin = dir.join(format!("result{}", std::env::consts::EXE_SUFFIX));
    let text="type Word = natural where itself <= 65535 type Small = natural where itself <= 3 type InputSmall = natural where itself <= 3 function reduce(n:Word)->Small {return n % 4} function consume(n:InputSmall)->natural {return n} function forward(n:Word)->natural {bind x to n % 3 return consume(x)} function unused(n:Word)->natural {if n <= 3 {return consume(n)} else {return consume(n % 4)}} function main()->natural{return forward(reduce(0))}";
    fs::write(&source, text).unwrap();
    let forge = env!("CARGO_BIN_EXE_forge");
    let build = Command::new(forge)
        .arg("build")
        .arg(&source)
        .arg("-o")
        .arg(&bin)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let verify = || {
        Command::new(forge)
            .args(["--json", "verify"])
            .arg(&bin)
            .arg("--source")
            .arg(&source)
            .output()
            .unwrap()
    };
    let good = verify();
    assert!(
        good.status.success(),
        "{}",
        String::from_utf8_lossy(&good.stderr)
    );
    fs::write(&source, text.replace("<= 3", "<= 4")).unwrap();
    assert!(
        !verify().status.success(),
        "a weaker but valid replacement contract must fail"
    );
    fs::write(&source, text.replace("<= 3", "<= 2")).unwrap();
    let bad = verify();
    assert!(!bad.status.success());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("refinement"));
    // Keep the machine result and source digest intact. A replacement predicate
    // must hold even for other inputs and for the call in the unused branch.
    fs::remove_file(&source).unwrap();
    let standalone = || {
        Command::new(forge)
            .arg("verify")
            .arg(&bin)
            .output()
            .unwrap()
    };
    assert!(standalone().status.success());
    let original = fs::read(&bin).unwrap();
    let predicate = br#"["LessEqual",3]"#;
    let offsets: Vec<_> = original
        .windows(predicate.len())
        .enumerate()
        .filter_map(|(i, bytes)| (bytes == predicate).then_some(i))
        .collect();
    assert_eq!(offsets.len(), 2);
    for (offset, kind) in offsets.into_iter().zip(["return", "parameter"]) {
        let mut image = original.clone();
        image.splice(
            offset..offset + predicate.len(),
            br#"["LessEqual",2]"#.iter().copied(),
        );
        use sha2::{Digest, Sha256};
        let end = image.len() - 32;
        let digest = Sha256::digest(&image[..end]);
        image[end..].copy_from_slice(&digest);
        fs::write(&bin, image).unwrap();
        let invalid = standalone();
        assert!(!invalid.status.success());
        assert!(String::from_utf8_lossy(&invalid.stderr)
            .contains(&format!("cannot prove recorded {kind} refinement")));
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn numeric_replay_distinguishes_covered_and_forge_checked_obligations() {
    let source = "
        type Word = natural where itself <= 65535
        type Small = natural where itself <= 3
        type Zero = natural where itself == 0
        type One = natural where itself == 1
        type Two = natural where itself == 2
        type Positive = natural where itself > 0 && itself <= 65535
        type BelowMax = natural where itself < 65535
        type EvenSample = natural where itself <= 4 && itself != 1 && itself != 3
        type Thirds = natural where itself <= 6 && itself != 1 && itself != 2 && itself != 4 && itself != 5
        function reduce(n:Word) -> Small { return n % 4 }
        function probe(permit:show FileRead, n:Word) -> Small ! {Disk} {
            if bind file to Disk.open(permit) {
                Disk.close(file)
                return reduce(n)
            } else {
                if n <= 3 { return n } else { return 0 }
            }
        }
        function same(n:Word) -> Zero { return n - n }
        function offset(n:Word) -> One {
            if n < 65535 {
                bind successor to n + 1
                bind copy to successor
                return copy - n
            } else { return 1 }
        }
        function ordered(a:Word, b:Word) -> natural {
            if a >= b { return a - b } else { return 0 }
        }
        function strict(a:Word, b:Word) -> Positive {
            if a <= b { return 1 } else { return a - b }
        }
        function adjacent(a:BelowMax, b:Word) -> One {
            if a + 1 == b {
                bind copy to b
                return copy - a
            } else { return 1 }
        }
        function indirect(a:Word, b:Word, c:Word) -> natural {
            if a >= b {
                if b >= c { return a - c } else { return 0 }
            } else { return 0 }
        }
        function exact_chain(a:BelowMax, b:BelowMax, c:Word) -> Two {
            if b == a + 1 {
                if b + 1 == c { return c - a } else { return 2 }
            } else { return 2 }
        }
        function remainder_sample(n:Word) -> EvenSample {
            bind residue to n % 3
            return residue + residue
        }
        function multiples(n:Word) -> Thirds { return 3 * (n % 3) }
        function accept_even(even:EvenSample) -> natural { return even }
        function pass_even(n:Word) -> natural { return accept_even(4 - 2 * (n % 3)) }
        function repeated_remainders(n:Word) -> Zero {
            return (n % 3) - (n % 3)
        }
        function alias_remainder(n:Word) -> Zero {
            bind residue to n % 3
            return residue - (n % 3)
        }
        function twice_remainder(n:Word) -> EvenSample {
            return (n % 3) + (n % 3)
        }
        function reordered_products(n:Word) -> Zero {
            return ((n % 3) * 2) - (2 * (n % 3))
        }
        function reordered_sum(a:Small, b:Small, c:Small) -> Zero {
            return ((a * b) + c) - (c + (b * a))
        }
        function regrouped_sum(a:Small, b:Small, c:Small) -> Zero {
            bind prefix to a + b
            return (prefix + c) - (a + (b + c))
        }
        function regrouped_shift(a:Small, b:Small, c:Small) -> Zero {
            return ((a + 1) + (b + c)) - (a + ((b + 1) + c))
        }
        function regrouped_product(a:Small, b:Small, c:Small) -> Zero {
            return ((a * b) * c) - (c * (b * a))
        }
        function distributed(a:Small, b:Small, c:Small) -> Zero {
            return (a * (b + c)) - ((a * b) + (a * c))
        }
        function distributed_shift(a:Small, b:Small, c:Small) -> Zero {
            return (a * ((b + 1) + c)) - (((a * b) + (a * c)) + a)
        }
        function quotient_identity(n:Small) -> Zero {
            return ((n * 2) / 2) - n
        }
        function exact_remainder(n:Small) -> Zero {
            return (n * 3) % 3
        }
        function rounded_remainder(n:Word) -> Small {
            return n - 3 * (n / 3)
        }";
    let dir = std::env::temp_dir().join(format!("forge-numeric-replay-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let path = dir.join("main.mai");
    fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_forge"))
        .args(["--json", "check"])
        .arg(&path)
        .output()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let numeric = &receipt["numeric_replay"];
    let covers = |section: &str, function: &str, site: &str, kind: &str| {
        let id = source.find(function).unwrap();
        let body = source[id..].split("\n        function ").next().unwrap();
        let offset = id + body.find(site).unwrap();
        numeric[section].as_array().unwrap().iter().any(|entry| {
            entry["function"] == id && entry["offset"] == offset && entry["kind"] == kind
        })
    };
    assert!(covers("proved", "reduce(n", "% 4", "arithmetic"));
    assert!(covers("proved", "probe(permit", "reduce(n)", "return"));
    assert!(covers(
        "proved",
        "probe(permit",
        "n } else { return 0 }",
        "return"
    ));
    assert!(covers("proved", "same(n", "- n", "arithmetic"));
    assert!(covers("proved", "same(n", "- n", "return"));
    assert!(covers("proved", "offset(n", "+ 1", "arithmetic"));
    assert!(covers("proved", "offset(n", "- n\n", "arithmetic"));
    assert!(covers("proved", "offset(n", "- n\n", "return"));
    assert!(covers("proved", "ordered(a", "- b", "arithmetic"));
    assert!(covers("proved", "strict(a", "- b", "return"));
    assert!(covers("proved", "adjacent(a", "- a", "return"));
    assert!(covers("proved", "indirect(a", "- c", "arithmetic"));
    assert!(covers("proved", "exact_chain(a", "- a", "return"));
    assert!(covers(
        "proved",
        "remainder_sample(n",
        "+ residue",
        "arithmetic"
    ));
    assert!(covers(
        "proved",
        "remainder_sample(n",
        "+ residue",
        "return"
    ));
    assert!(covers("proved", "multiples(n", "* (n", "return"));
    assert!(covers("proved", "pass_even(n", "- 2", "argument"));
    assert!(covers(
        "proved",
        "repeated_remainders(n",
        "- (n",
        "arithmetic"
    ));
    assert!(covers("proved", "repeated_remainders(n", "- (n", "return"));
    assert!(covers("proved", "alias_remainder(n", "- (n", "return"));
    assert!(covers("proved", "twice_remainder(n", "+ (n", "return"));
    assert!(covers(
        "proved",
        "reordered_products(n",
        "- (2",
        "arithmetic"
    ));
    assert!(covers("proved", "reordered_products(n", "- (2", "return"));
    assert!(covers("proved", "reordered_sum(a", "- (c", "return"));
    assert!(covers("proved", "regrouped_sum(a", "- (a", "return"));
    assert!(covers("proved", "regrouped_shift(a", "- (a", "return"));
    assert!(covers("proved", "regrouped_product(a", "- (c", "return"));
    assert!(covers("proved", "distributed(a", "- ((a", "arithmetic"));
    assert!(covers("proved", "distributed(a", "- ((a", "return"));
    assert!(covers("proved", "distributed_shift(a", "- (((a", "return"));
    assert!(covers("proved", "quotient_identity(n", "- n", "return"));
    assert!(covers("proved", "exact_remainder(n", "% 3", "return"));
    assert!(covers(
        "forge_checked",
        "rounded_remainder(n",
        "- 3",
        "arithmetic"
    ));
    assert_eq!(numeric["trusted_returns"], serde_json::json!([]));
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn native_build_rejects_a_source_proof_outside_the_independent_native_rules() {
    let dir = std::env::temp_dir().join(format!("forge-native-solver-only-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let image = dir.join(format!("main{}", std::env::consts::EXE_SUFFIX));
    fs::write(&entry, "type Word = natural where itself <= 65535 function remainder(n:Word) -> natural { return n - 3 * (n / 3) } function main() -> natural { return 1 }").unwrap();
    let binary = env!("CARGO_BIN_EXE_forge");
    let checked = Command::new(binary)
        .arg("check")
        .arg(&entry)
        .output()
        .unwrap();
    let built = Command::new(binary)
        .arg("build")
        .arg(&entry)
        .arg("-o")
        .arg(&image)
        .output()
        .unwrap();
    let published = image.exists();
    fs::remove_dir_all(dir).unwrap();
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    let diagnostic = String::from_utf8_lossy(&built.stderr);
    assert!(!built.status.success() && !published, "{diagnostic}");
    assert!(
        diagnostic.contains("cannot prove public arithmetic"),
        "{diagnostic}"
    );
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn closed_constant_evaluation_reports_an_explicit_encoding_limit() {
    let dir = std::env::temp_dir().join(format!("forge-constant-rule-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let image = dir.join(format!("main{}", std::env::consts::EXE_SUFFIX));
    // Exceed the 4096-byte native `.maiword` code budget without triggering
    // repeated SMT arithmetic queries, exercising Rule 3 constant-evaluation fallback.
    let mut body = String::new();
    for i in 0..450 {
        body.push_str(&format!("bind x{i} to 7\n"));
    }
    let source = format!("function main() -> natural {{\n{body}return x449\n}}");
    fs::write(&entry, source).unwrap();
    let binary = env!("CARGO_BIN_EXE_forge");
    let built = Command::new(binary)
        .args(["--json", "build"])
        .arg(&entry)
        .arg("-o")
        .arg(&image)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let execution = Command::new(&image).output().unwrap();
    fs::remove_dir_all(dir).unwrap();
    let record: serde_json::Value = serde_json::from_slice(&built.stdout).unwrap();
    assert_eq!(record["verification"], "closed-public-program");
    assert_eq!(record["constant_evaluation"]["category"], "encoding-limit");
    assert!(execution.status.success());
    assert_eq!(execution.stdout, b"7\n");
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn native_functions_verify_universally_and_reject_single_result_preserving_mutations() {
    use sha2::{Digest, Sha256};

    let dir = std::env::temp_dir().join(format!("forge-universal-native-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let image = dir.join(format!("app{}", std::env::consts::EXE_SUFFIX));
    let mutated = dir.join(format!("mutated{}", std::env::consts::EXE_SUFFIX));
    let source = "\
type Small = natural where itself <= 1000
type SafeInput = natural where itself <= 65534
type Word = natural where itself <= 65535

function increment(n: SafeInput) -> natural {
    return n + 1
}

function classify(n: Word, flag: bool) -> SafeInput {
    if flag {
        if n >= 100 {
            return n - 100
        } else {
            return n + 1
        }
    } else {
        return n / 2
    }
}

function sum7(a: Small, b: Small, c: Small, d: Small, e: Small, f: Small, g: Small) -> natural {
    return a + b + c + d + e + f + g
}

function main() -> natural {
    bind s to sum7(1, 2, 3, 4, 5, 6, 7)
    bind c to classify(s, true)
    return increment(c)
}
";
    fs::write(&entry, source).unwrap();
    let binary = env!("CARGO_BIN_EXE_forge");

    let built = Command::new(binary)
        .args(["--json", "build"])
        .arg(&entry)
        .arg("-o")
        .arg(&image)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let build_record: serde_json::Value = serde_json::from_slice(&built.stdout).unwrap();
    assert_eq!(build_record["verification"], "closed-public-machine");

    // Execute the built native binary and verify stdout.
    let ran = Command::new(&image).output().unwrap();
    assert!(ran.status.success());
    assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), "30");

    // Standalone `forge --json verify` (no source, no Z3, no execution).
    let verified = Command::new(binary)
        .args(["--json", "verify"])
        .arg(&image)
        .output()
        .unwrap();
    assert!(
        verified.status.success(),
        "{}",
        String::from_utf8_lossy(&verified.stderr)
    );
    let receipt: serde_json::Value = serde_json::from_slice(&verified.stdout).unwrap();
    assert_eq!(receipt["outcome"], "closed-public-machine-verified");
    assert_eq!(receipt["result"], 30);
    assert_eq!(receipt["native_functions"], 4);
    assert_eq!(receipt["function_correspondence"], "universal-symbolic-v1");
    assert_eq!(
        receipt["abi"],
        if cfg!(windows) {
            "microsoft-x64"
        } else {
            "system-v-amd64"
        }
    );
    assert_eq!(
        receipt["verification_coverage"]["source_correspondence"],
        false
    );
    assert!(receipt["semantic_sha256"].as_str().unwrap().len() == 64);

    // Source-assisted `forge --json verify <exe> --source <file.mai>`.
    let with_source = Command::new(binary)
        .args(["--json", "verify"])
        .arg(&image)
        .arg("--source")
        .arg(&entry)
        .output()
        .unwrap();
    assert!(
        with_source.status.success(),
        "{}",
        String::from_utf8_lossy(&with_source.stderr)
    );
    let source_receipt: serde_json::Value = serde_json::from_slice(&with_source.stdout).unwrap();
    assert_eq!(
        source_receipt["source_correspondence"],
        "resolved-public-project-v2"
    );
    assert_eq!(
        source_receipt["verification_coverage"]["source_correspondence"],
        true
    );

    // Adversarial mutation: flip `>=` (0x93) to `>` (0x97) inside `classify`'s
    // native x86-64 code and recompute the Inscription SHA-256 footer.
    // `main()` still returns 30 because 28 >= 100 and 28 > 100 are both false,
    // yet standalone `forge verify` MUST reject the mutated executable!
    let original = fs::read(&image).unwrap();
    let rehash = |mut bytes: Vec<u8>| -> Vec<u8> {
        let end = bytes.len() - 32;
        let digest = Sha256::digest(&bytes[..end]);
        bytes[end..].copy_from_slice(&digest);
        bytes
    };

    let code_start = if cfg!(windows) { 0x400 } else { 0x2000 };
    let mut cmp_mut = original.clone();
    let pos = cmp_mut[code_start..]
        .windows(5)
        .position(|w| w == [0x48, 0x39, 0xc8, 0x0f, 0x93])
        .expect("CMP+SETAE in classify");
    cmp_mut[code_start + pos + 4] = 0x97;
    fs::write(&mutated, rehash(cmp_mut)).unwrap();
    let rejected = Command::new(binary)
        .arg("verify")
        .arg(&mutated)
        .output()
        .unwrap();
    assert!(
        !rejected.status.success(),
        "forge verify must reject single-result-preserving helper mutation"
    );

    // Adversarial evidence mutation: corrupt semantic_digest and rehash footer.
    let footer_start = original.len() - 64;
    let img_len = u64::from_le_bytes(
        original[footer_start + 24..footer_start + 32]
            .try_into()
            .unwrap(),
    ) as usize;
    let proof_start = img_len.next_multiple_of(4096);
    let mut digest_mut = original.clone();
    digest_mut[proof_start + 32] ^= 0xff;
    fs::write(&mutated, rehash(digest_mut)).unwrap();
    let rejected_digest = Command::new(binary)
        .arg("verify")
        .arg(&mutated)
        .output()
        .unwrap();
    assert!(!rejected_digest.status.success());

    // Stripped Inscription must fail verification.
    fs::write(&mutated, &original[..img_len]).unwrap();
    let stripped = Command::new(binary)
        .arg("verify")
        .arg(&mutated)
        .output()
        .unwrap();
    assert!(!stripped.status.success());

    fs::remove_dir_all(dir).unwrap();
}

#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
#[derive(serde::Serialize, serde::Deserialize)]
struct TestFunctionLayout {
    id: usize,
    offset: u32,
    size: u32,
    frame_size: u32,
    param_reps: Vec<Option<String>>,
    return_rep: Option<String>,
}

/// Rebuild a Rule 6 native executable and its Inscription after mutating one
/// or more function code slices, updating PE/ELF section extents, canonical
/// function layouts, image length, padding, and the SHA-256 footer so that
/// integrity and loader checks pass and Council's semantic validation runs.
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn rewrite_rule6_artifact(
    original: &[u8],
    mutate: impl FnOnce(&mut Vec<Vec<u8>>, &mut Vec<TestFunctionLayout>),
) -> Vec<u8> {
    use sha2::{Digest, Sha256};

    let footer_start = original.len() - 64;
    let mut header: [u8; 32] = original[footer_start..footer_start + 32]
        .try_into()
        .unwrap();
    let old_img_len = u64::from_le_bytes(header[24..32].try_into().unwrap()) as usize;
    let old_aligned = old_img_len.next_multiple_of(4096);
    let proof = &original[old_aligned..footer_start];
    let source_and_semantic = &proof[0..64];
    let layout_len = u32::from_le_bytes(proof[64..68].try_into().unwrap()) as usize;
    let mut layouts: Vec<TestFunctionLayout> =
        serde_json::from_slice(&proof[68..68 + layout_len]).unwrap();
    let semantic_subject = &proof[68 + layout_len..];

    let (leaf, old_size) = if cfg!(windows) {
        (
            0x400usize,
            u32::from_le_bytes(original[0x1b8..0x1bc].try_into().unwrap()) as usize,
        )
    } else {
        (
            0x2000usize,
            u64::from_le_bytes(original[208..216].try_into().unwrap()) as usize,
        )
    };
    let old_code = &original[leaf..leaf + old_size];
    let mut funcs: Vec<Vec<u8>> = layouts
        .iter()
        .map(|l| old_code[l.offset as usize..(l.offset + l.size) as usize].to_vec())
        .collect();

    mutate(&mut funcs, &mut layouts);

    let mut new_code = Vec::new();
    for (func, layout) in funcs.iter().zip(layouts.iter_mut()) {
        layout.offset = u32::try_from(new_code.len()).unwrap();
        layout.size = u32::try_from(func.len()).unwrap();
        new_code.extend_from_slice(func);
    }

    let mut new_image = if cfg!(windows) {
        let old_raw = old_size.next_multiple_of(512);
        let rdata = &original[0x400 + old_raw..0x400 + old_raw + 0x200];
        let new_raw = new_code.len().next_multiple_of(512);
        let extra = new_raw - 512;
        let mut img = vec![0u8; 0x400 + new_raw + 0x200];
        img[..0x400].copy_from_slice(&original[..0x400]);
        img[0x400..0x400 + new_code.len()].copy_from_slice(&new_code);
        img[0x400 + new_raw..0x400 + new_raw + 0x200].copy_from_slice(rdata);
        img[0x1b8..0x1bc].copy_from_slice(&(new_code.len() as u32).to_le_bytes());
        img[0x1c0..0x1c4].copy_from_slice(&(new_raw as u32).to_le_bytes());
        img[0x9c..0xa0].copy_from_slice(&((0x200 + new_raw) as u32).to_le_bytes());
        img[0x1ec..0x1f0].copy_from_slice(&((0x600 + extra) as u32).to_le_bytes());
        img
    } else {
        let mut img = vec![0u8; 0x2000 + new_code.len()];
        img[..0x2000].copy_from_slice(&original[..0x2000]);
        img[0x2000..].copy_from_slice(&new_code);
        for offset in [208usize, 216, 672] {
            img[offset..offset + 8].copy_from_slice(&(new_code.len() as u64).to_le_bytes());
        }
        img
    };

    let new_layout_json = serde_json::to_vec(&layouts).unwrap();
    let mut new_proof = Vec::new();
    new_proof.extend_from_slice(source_and_semantic);
    new_proof.extend_from_slice(&(new_layout_json.len() as u32).to_le_bytes());
    new_proof.extend_from_slice(&new_layout_json);
    new_proof.extend_from_slice(semantic_subject);

    header[24..32].copy_from_slice(&(new_image.len() as u64).to_le_bytes());
    let new_aligned = new_image.len().next_multiple_of(4096);
    new_image.resize(new_aligned, 0);
    new_image.extend_from_slice(&new_proof);
    new_image.extend_from_slice(&header);
    let digest = Sha256::digest(&new_image);
    new_image.extend_from_slice(&digest);
    new_image
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn council_rejects_discarded_unsafe_arithmetic() {
    let dir =
        std::env::temp_dir().join(format!("forge-discarded-arithmetic-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let image = dir.join(format!("app{}", std::env::consts::EXE_SUFFIX));
    let mutated = dir.join(format!("mutated{}", std::env::consts::EXE_SUFFIX));
    let source = "\
type Big = natural where itself <= 4294967294

function increment(n: Big) -> natural {
    return n + 1
}

function main() -> natural {
    return increment(41)
}
";
    fs::write(&entry, source).unwrap();
    let binary = env!("CARGO_BIN_EXE_forge");

    let built = Command::new(binary)
        .args(["build"])
        .arg(&entry)
        .arg("-o")
        .arg(&image)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );

    // Unmodified executable must pass standalone `forge verify`.
    let baseline = Command::new(binary)
        .arg("verify")
        .arg(&image)
        .output()
        .unwrap();
    assert!(
        baseline.status.success(),
        "{}",
        String::from_utf8_lossy(&baseline.stderr)
    );
    let original = fs::read(&image).unwrap();

    // `increment` (index 1, frame_size = 24) ends with:
    // MOV EAX, [RSP+8]; JMP +0; ADD RSP, 24; RET
    // Slot [RSP+16] is within the 24-byte frame and unused.
    let expected_tail: &[u8] = &[
        0x8b, 0x44, 0x24, 0x08, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x18, 0xc3,
    ];

    // 1. Discarded division-by-zero (`1 / 0`) whose RAX result is overwritten by
    //    `MOV EAX, [RSP+8]`, preserving the exact final symbolic return `n + 1`.
    let div_zero_artifact = rewrite_rule6_artifact(&original, |funcs, layouts| {
        assert_eq!(layouts[1].frame_size, 24);
        let inc = &mut funcs[1];
        assert!(inc.ends_with(expected_tail));
        let split = inc.len() - expected_tail.len();
        let injected: &[u8] = &[
            0xb8, 0x00, 0x00, 0x00, 0x00, // MOV EAX, 0
            0x89, 0x44, 0x24, 0x10, // MOV [RSP+16], EAX
            0xb8, 0x01, 0x00, 0x00, 0x00, // MOV EAX, 1
            0x8b, 0x4c, 0x24, 0x10, // MOV ECX, [RSP+16]
            0x31, 0xd2, 0x48, 0xf7, 0xf1, // XOR EDX, EDX; DIV RCX (1 / 0!)
        ];
        inc.splice(split..split, injected.iter().copied());
    });
    fs::write(&mutated, &div_zero_artifact).unwrap();
    let rejected_div = Command::new(binary)
        .arg("verify")
        .arg(&mutated)
        .output()
        .unwrap();
    let div_err = String::from_utf8_lossy(&rejected_div.stderr);
    assert!(!rejected_div.status.success(), "must reject discarded 1/0");
    assert!(
        div_err.contains("machine arithmetic lacks a matching verified semantic obligation")
            || div_err
                .contains("unsigned division requires nonnegative dividend and positive divisor"),
        "unexpected rejection reason for discarded div-by-zero: {div_err}"
    );

    // 2. Discarded unjustified addition (`65535 + 65535`) whose RAX
    //    result is overwritten by `MOV EAX, [RSP+8]`, preserving `n + 1`.
    let extra_add_artifact = rewrite_rule6_artifact(&original, |funcs, layouts| {
        assert_eq!(layouts[1].frame_size, 24);
        let inc = &mut funcs[1];
        assert!(inc.ends_with(expected_tail));
        let split = inc.len() - expected_tail.len();
        let injected: &[u8] = &[
            0xb8, 0xff, 0xff, 0x00, 0x00, // MOV EAX, 65535
            0x89, 0x44, 0x24, 0x10, // MOV [RSP+16], EAX
            0x8b, 0x4c, 0x24, 0x10, // MOV ECX, [RSP+16]
            0x48, 0x01, 0xc8, // ADD RAX, RCX
        ];
        inc.splice(split..split, injected.iter().copied());
    });
    fs::write(&mutated, &extra_add_artifact).unwrap();
    let rejected_add = Command::new(binary)
        .arg("verify")
        .arg(&mutated)
        .output()
        .unwrap();
    let add_err = String::from_utf8_lossy(&rejected_add.stderr);
    assert!(
        !rejected_add.status.success(),
        "must reject discarded extra addition"
    );
    assert!(
        add_err.contains("machine arithmetic lacks a matching verified semantic obligation"),
        "unexpected rejection reason for discarded extra addition: {add_err}"
    );

    fs::remove_dir_all(dir).unwrap();
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn council_rejects_discarded_calls_with_invalid_arguments() {
    let dir = std::env::temp_dir().join(format!("forge-call-preconditions-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let image = dir.join(format!("app{}", std::env::consts::EXE_SUFFIX));
    let mutated = dir.join(format!("mutated{}", std::env::consts::EXE_SUFFIX));
    let source = "\
type NonZero = natural where itself >= 1 && itself <= 65535

function invert(d: NonZero) -> natural {
    return 100 / d
}

function main() -> natural {
    bind ignored to invert(2)
    return 7
}
";
    fs::write(&entry, source).unwrap();
    let binary = env!("CARGO_BIN_EXE_forge");

    let built = Command::new(binary)
        .args(["build"])
        .arg(&entry)
        .arg("-o")
        .arg(&image)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );

    // Unmodified executable must pass standalone `forge verify`.
    let baseline = Command::new(binary)
        .arg("verify")
        .arg(&image)
        .output()
        .unwrap();
    assert!(
        baseline.status.success(),
        "{}",
        String::from_utf8_lossy(&baseline.stderr)
    );
    let original = fs::read(&image).unwrap();

    // 1. Modify the discarded call argument `invert(2)` -> `invert(0)` while
    //    `main()` still returns the constant 7.
    let modified_arg_artifact = rewrite_rule6_artifact(&original, |funcs, _| {
        let main = &mut funcs[0];
        let pos = main
            .windows(5)
            .position(|w| w == [0xb8, 2, 0, 0, 0])
            .expect("MOV EAX, 2 for invert(2)");
        main[pos + 1] = 0; // MOV EAX, 0
    });
    fs::write(&mutated, &modified_arg_artifact).unwrap();
    let rejected_mod = Command::new(binary)
        .arg("verify")
        .arg(&mutated)
        .output()
        .unwrap();
    let mod_err = String::from_utf8_lossy(&rejected_mod.stderr);
    assert!(
        !rejected_mod.status.success(),
        "must reject zero argument to NonZero parameter"
    );
    assert!(
        mod_err.contains("CALL operands lack a matching verified semantic precondition"),
        "unexpected rejection reason for modified call arg: {mod_err}"
    );

    // 2. Insert an additional discarded `CALL invert(0)` right after `main()`'s
    //    prologue (before `invert(2)` and `return 7`). Because it is inserted
    //    before the original `CALL invert`, the original CALL's relative offset
    //    to `invert` remains unchanged while `invert`'s offset shifts by +delta.
    let extra_call_artifact = rewrite_rule6_artifact(&original, |funcs, _| {
        let main = &mut funcs[0];
        // Prologue is SUB RSP, imm8 (4 bytes) + ProbeFrame (4 bytes).
        assert_eq!(&main[4..8], &[0xc6, 0x04, 0x24, 0x00]);
        let local0: u8 = if cfg!(windows) { 32 } else { 0 };
        let load_param0_modrm: u8 = if cfg!(windows) { 0x4c } else { 0x7c }; // ECX vs EDI
        let injected_len = 5 + 4 + 4 + 5; // 18 bytes
        let new_invert_offset = (main.len() + injected_len) as i32;
        let call_next_ip = (8 + injected_len) as i32;
        let rel = new_invert_offset - call_next_ip;
        let mut injected = vec![
            0xb8,
            0x00,
            0x00,
            0x00,
            0x00, // MOV EAX, 0
            0x89,
            0x44,
            0x24,
            local0, // MOV [RSP+local0], EAX
            0x8b,
            load_param0_modrm,
            0x24,
            local0, // MOV ECX/EDI, [RSP+local0]
            0xe8,   // CALL invert
        ];
        injected.extend_from_slice(&rel.to_le_bytes());
        assert_eq!(injected.len(), injected_len);
        main.splice(8..8, injected);
    });
    fs::write(&mutated, &extra_call_artifact).unwrap();
    let rejected_extra = Command::new(binary)
        .arg("verify")
        .arg(&mutated)
        .output()
        .unwrap();
    let extra_err = String::from_utf8_lossy(&rejected_extra.stderr);
    assert!(
        !rejected_extra.status.success(),
        "must reject additional discarded CALL invert(0)"
    );
    assert!(
        extra_err.contains("CALL operands lack a matching verified semantic precondition"),
        "unexpected rejection reason for extra discarded call: {extra_err}"
    );

    fs::remove_dir_all(dir).unwrap();
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn council_rejects_stale_stack_facts_after_overlapping_writes() {
    let dir = std::env::temp_dir().join(format!("forge-stack-overlap-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir).unwrap();
    let binary = env!("CARGO_BIN_EXE_forge");

    // Case 1: Mixed-width overlapping local write.
    // A 64-bit store at [RSP + local0] overwrites [local0..local0+8], which
    // overlaps the 8-bit local `b` at [RSP + local0 + 1]. The subsequent
    // load of `[RSP + local0 + 1]` must be rejected.
    let entry1 = dir.join("mixed.mai");
    let image1 = dir.join(format!("mixed{}", std::env::consts::EXE_SUFFIX));
    let mutated1 = dir.join(format!("mixed_mut{}", std::env::consts::EXE_SUFFIX));
    fs::write(
        &entry1,
        "\
type Word = natural where itself <= 65535
function id(x: Word) -> natural {
    return x
}

function main() -> natural {
    bind a to 10
    bind b to 20
    return id(b)
}
",
    )
    .unwrap();
    let built1 = Command::new(binary)
        .args(["build"])
        .arg(&entry1)
        .arg("-o")
        .arg(&image1)
        .output()
        .unwrap();
    assert!(
        built1.status.success(),
        "{}",
        String::from_utf8_lossy(&built1.stderr)
    );
    assert!(Command::new(binary)
        .arg("verify")
        .arg(&image1)
        .output()
        .unwrap()
        .status
        .success());
    let original1 = fs::read(&image1).unwrap();

    let mixed_width_artifact = rewrite_rule6_artifact(&original1, |funcs, _| {
        let main = &mut funcs[0];
        let local0: u8 = if cfg!(windows) { 32 } else { 0 };
        let local1: u8 = local0 + 1;
        // Find `MOV [RSP+local1], AL` (stores `b = 20`) and immediately follow
        // it with a 64-bit `MOV [RSP+local0], RAX` overlapping [local0..local0+8]
        // before the original load of `[RSP+local1]` for `id(b)`.
        let store_b = [0x88, 0x44, 0x24, local1];
        let pos = main
            .windows(4)
            .position(|w| w == store_b)
            .expect("store of local b");
        let insert_at = pos + 4;
        let injected = [0x48, 0x89, 0x44, 0x24, local0]; // MOV [RSP+local0], RAX
        main.splice(insert_at..insert_at, injected);
    });
    fs::write(&mutated1, &mixed_width_artifact).unwrap();
    let rejected1 = Command::new(binary)
        .arg("verify")
        .arg(&mutated1)
        .output()
        .unwrap();
    let err1 = String::from_utf8_lossy(&rejected1.stderr);
    assert!(
        !rejected1.status.success(),
        "must reject 8-bit load after overlapping 64-bit write"
    );
    assert!(
        err1.contains("load from uninitialized or incompatible stack slot"),
        "unexpected rejection reason for mixed-width overlap: {err1}"
    );

    // Case 2: Overlapping outgoing stack argument storage.
    // `main()` writes the first stack argument via 64-bit `MOV [RSP+arg_off], RAX`.
    // Inject a 32-bit `MOV [RSP+arg_off+4], EAX` overlapping its upper half before
    // `CALL sum7`, invalidating the full-width 64-bit outgoing argument cell.
    let entry2 = dir.join("outgoing.mai");
    let image2 = dir.join(format!("outgoing{}", std::env::consts::EXE_SUFFIX));
    let mutated2 = dir.join(format!("outgoing_mut{}", std::env::consts::EXE_SUFFIX));
    fs::write(
        &entry2,
        "\
type Small = natural where itself <= 1000

function sum7(a: Small, b: Small, c: Small, d: Small, e: Small, f: Small, g: Small) -> natural {
    return a + b + c + d + e + f + g
}

function main() -> natural {
    return sum7(1, 2, 3, 4, 5, 6, 7)
}
",
    )
    .unwrap();
    let built2 = Command::new(binary)
        .args(["build"])
        .arg(&entry2)
        .arg("-o")
        .arg(&image2)
        .output()
        .unwrap();
    assert!(
        built2.status.success(),
        "{}",
        String::from_utf8_lossy(&built2.stderr)
    );
    assert!(Command::new(binary)
        .arg("verify")
        .arg(&image2)
        .output()
        .unwrap()
        .status
        .success());
    let original2 = fs::read(&image2).unwrap();

    let outgoing_overlap_artifact = rewrite_rule6_artifact(&original2, |funcs, _| {
        let main = &mut funcs[0];
        let arg_off: u8 = if cfg!(windows) { 32 } else { 0 };
        let store_arg64 = [0x48, 0x89, 0x44, 0x24, arg_off];
        let pos = main
            .windows(5)
            .position(|w| w == store_arg64)
            .expect("64-bit outgoing stack argument store");
        let insert_at = pos + 5;
        // 32-bit store to upper half [arg_off+4..arg_off+8] before CALL sum7.
        let injected = [0x89, 0x44, 0x24, arg_off + 4];
        main.splice(insert_at..insert_at, injected);
    });
    fs::write(&mutated2, &outgoing_overlap_artifact).unwrap();
    let rejected2 = Command::new(binary)
        .arg("verify")
        .arg(&mutated2)
        .output()
        .unwrap();
    let err2 = String::from_utf8_lossy(&rejected2.stderr);
    assert!(
        !rejected2.status.success(),
        "must reject CALL with partially overwritten outgoing 64-bit stack argument"
    );
    assert!(
        err2.contains("CALL missing initialized full-width stack argument"),
        "unexpected rejection reason for outgoing stack arg overlap: {err2}"
    );

    fs::remove_dir_all(dir).unwrap();
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn bounded_integers_widening_euclidean_and_representation_inference() {
    // 1. Public fixed-width types, unbounded parameters, negative naturals, and mixed families fail closed.
    for (source, expected) in [
        ("function f() -> u16 { return 1 }", "unknown or unsupported type 'u16'"),
        ("function f() -> u32 { return 1 }", "unknown or unsupported type 'u32'"),
        ("function f() -> i64 { return 1 }", "unknown or unsupported type 'i64'"),
        ("function f(n: natural) -> natural { return n }", "requires finite mathematical bounds"),
        ("function f(n: integer) -> integer { return n }", "requires finite mathematical bounds"),
        ("type Unbounded = natural where itself >= 5 function f(n: Unbounded) -> natural { return n }", "requires finite mathematical bounds"),
        ("type HalfBounded = integer where itself <= 100 function f(n: HalfBounded) -> integer { return n }", "requires finite mathematical bounds"),
        ("function f() -> natural { return -1 }", "cannot return 'natural'"),
        ("type N = natural where itself <= 10 type I = integer where itself >= -10 && itself <= 10 function f(a: N, b: I) -> integer { return a + b }", "cannot mix 'natural' and 'integer'"),
    ] {
        forge("check", source, Some(expected));
    }

    // 2. End-to-end build, native execution, standalone `forge verify`, and `--source` verify
    //    covering intermediate widening, negative integers, Euclidean div/rem across all 4 sign combos,
    //    inferred return bounds (`multiply`), and negative 64-bit decimal output.
    let dir = std::env::temp_dir().join(format!("forge-bounded-integers-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let image = dir.join(format!("app{}", std::env::consts::EXE_SUFFIX));
    let mutated = dir.join(format!("mutated{}", std::env::consts::EXE_SUFFIX));
    let source = "\
type Factor = natural where itself <= 1000
type Amount = natural where itself <= 65535
type Dividend = integer where itself >= -100 && itself <= 100
type PosDiv = integer where itself >= 1 && itself <= 10
type NegDiv = integer where itself >= -10 && itself <= -1

function multiply(a: Factor, b: Factor) -> natural {
    return a * b
}

function average(a: Amount, b: Amount) -> Amount {
    return (a + b) / 2
}

function div_pos(a: Dividend, b: PosDiv) -> integer {
    return a / b
}

function rem_pos(a: Dividend, b: PosDiv) -> integer {
    return a % b
}

function div_neg(a: Dividend, b: NegDiv) -> integer {
    return a / b
}

function rem_neg(a: Dividend, b: NegDiv) -> integer {
    return a % b
}

function main() -> integer {
    bind m to multiply(1000, 1000)
    bind avg to average(65535, 65535)
    bind q1 to div_pos(-7, 3)
    bind r1 to rem_pos(-7, 3)
    bind q2 to div_neg(-7, -3)
    bind r2 to rem_neg(-7, -3)
    bind q3 to div_neg(7, -3)
    bind r3 to rem_neg(7, -3)
    if m == 1000000 {
        if avg == 65535 {
            return q1 * 1000 + r1 * 100 + q2 * 10 + r2 + q3 + r3
        } else {
            return -9999
        }
    } else {
        return -9999
    }
}
";
    // Expected: q1=-3, r1=2, q2=3, r2=2, q3=-2, r3=1
    // => (-3)*1000 + 2*100 + 3*10 + 2 + (-2) + 1 = -3000 + 200 + 30 + 2 - 2 + 1 = -2769
    fs::write(&entry, source).unwrap();
    let binary = env!("CARGO_BIN_EXE_forge");

    let built = Command::new(binary)
        .args(["--json", "build"])
        .arg(&entry)
        .arg("-o")
        .arg(&image)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let ran = Command::new(&image).output().unwrap();
    assert!(ran.status.success());
    assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), "-2769");

    let verified = Command::new(binary)
        .args(["--json", "verify"])
        .arg(&image)
        .output()
        .unwrap();
    assert!(
        verified.status.success(),
        "{}",
        String::from_utf8_lossy(&verified.stderr)
    );
    let receipt: serde_json::Value = serde_json::from_slice(&verified.stdout).unwrap();
    assert_eq!(receipt["outcome"], "closed-public-machine-verified");
    assert_eq!(receipt["result"], -2769);
    assert_eq!(receipt["representation"], "i32");
    assert_eq!(receipt["native_functions"], 7);

    let with_source = Command::new(binary)
        .args(["--json", "verify"])
        .arg(&image)
        .arg("--source")
        .arg(&entry)
        .output()
        .unwrap();
    assert!(
        with_source.status.success(),
        "{}",
        String::from_utf8_lossy(&with_source.stderr)
    );

    // 3. Adversarial standalone `forge verify` test: downgrade `multiply`'s
    //    claimed parameter representation from `U16` (0..=1000) to `U8` (0..=255)
    //    and rehash Inscription — must fail closed at representation validation.
    let original = fs::read(&image).unwrap();
    let bad_rep = rewrite_rule6_artifact(&original, |_, layouts| {
        layouts[1].param_reps[0] = Some("U8".into());
    });
    fs::write(&mutated, &bad_rep).unwrap();
    let rej = Command::new(binary)
        .arg("verify")
        .arg(&mutated)
        .output()
        .unwrap();
    assert!(!rej.status.success());
    assert!(
        String::from_utf8_lossy(&rej.stderr)
            .contains("claimed parameter representation does not contain verified bounds"),
        "{}",
        String::from_utf8_lossy(&rej.stderr)
    );

    fs::remove_dir_all(dir).unwrap();
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn native_guarded_division_mixed_storage_comparisons_and_64_bit_limits() {
    let dir = std::env::temp_dir().join(format!("forge-guarded-arithmetic-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir).unwrap();
    let binary = env!("CARGO_BIN_EXE_forge");

    // Guarded division, mixed-storage signed comparison and 64-bit boundaries.
    let entry = dir.join("guarded.mai");
    let exe = dir.join(format!("guarded{}", std::env::consts::EXE_SUFFIX));
    let source = "\
type Word = natural where itself <= 65535
type Signed100 = integer where itself >= -100 && itself <= 100
type NonNeg1000 = integer where itself >= 0 && itself <= 1000
type BigInt = integer where itself >= 0 && itself <= 18446744073709551615

function safe_div(n: Word) -> natural {
    if n != 0 {
        return 100 / n
    } else {
        return 0
    }
}

function safe_sdiv(x: Signed100) -> integer {
    if x >= 1 {
        return -100 / x
    } else {
        if x <= -1 {
            return -100 / x
        } else {
            return 0
        }
    }
}

function mixed_cmp(a: Signed100, b: NonNeg1000) -> bool {
    return a < b
}

function above_i64_max(x: BigInt) -> bool {
    return x >= 9223372036854775808
}

function main() -> integer {
    bind d1 to safe_div(4)
    bind d2 to safe_sdiv(-7)
    if mixed_cmp(-5, 10) {
        if above_i64_max(18446744073709551615) {
            if d1 == 25 {
                return d2
            } else {
                return -1
            }
        } else {
            return -2
        }
    } else {
        return -3
    }
}
";
    // -100 div_euclid -7 = 15 (since -7 * 15 + 5 = -100, 0 <= 5 < 7)
    fs::write(&entry, source).unwrap();
    let built = Command::new(binary)
        .args(["--json", "build"])
        .arg(&entry)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let ran = Command::new(&exe).output().unwrap();
    assert!(ran.status.success());
    assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), "15");
    let verified = Command::new(binary)
        .args(["--json", "verify"])
        .arg(&exe)
        .arg("--source")
        .arg(&entry)
        .output()
        .unwrap();
    assert!(
        verified.status.success(),
        "{}",
        String::from_utf8_lossy(&verified.stderr)
    );

    // Exact i64::MIN and u64::MAX native executables run and verify.
    for (name, ret_ty, lit, expected_rep) in [
        ("i64_min", "integer", "-9223372036854775808", "i64"),
        ("u64_max", "natural", "18446744073709551615", "u64"),
    ] {
        let src = dir.join(format!("{name}.mai"));
        let bin = dir.join(format!("{name}{}", std::env::consts::EXE_SUFFIX));
        fs::write(
            &src,
            format!("function main() -> {ret_ty} {{ return {lit} }}"),
        )
        .unwrap();
        let b = Command::new(binary)
            .args(["build"])
            .arg(&src)
            .arg("-o")
            .arg(&bin)
            .output()
            .unwrap();
        assert!(b.status.success(), "{}", String::from_utf8_lossy(&b.stderr));
        let r = Command::new(&bin).output().unwrap();
        assert!(r.status.success());
        assert_eq!(String::from_utf8_lossy(&r.stdout).trim(), lit);
        let v = Command::new(binary)
            .args(["--json", "verify"])
            .arg(&bin)
            .output()
            .unwrap();
        assert!(v.status.success(), "{}", String::from_utf8_lossy(&v.stderr));
        let receipt: serde_json::Value = serde_json::from_slice(&v.stdout).unwrap();
        assert_eq!(receipt["representation"], expected_rep);
    }

    // Cross-sign `==` and `<` between [-10, -1] and [0, u64::MAX]
    //    must fail closed at native build.
    for op in ["==", "!=", "<", ">="] {
        let bad_src = dir.join("cross_sign.mai");
        let bad_bin = dir.join(format!("cross_sign{}", std::env::consts::EXE_SUFFIX));
        fs::write(
            &bad_src,
            format!(
                "type BigInt = integer where itself >= 0 && itself <= 18446744073709551615\n\
                 function check_bad(x: BigInt) -> natural {{ if x {op} -1 {{ return 1 }} else {{ return 0 }} }}\n\
                 function main() -> natural {{ return check_bad(18446744073709551615) }}"
            ),
        )
        .unwrap();
        let b = Command::new(binary)
            .args(["build"])
            .arg(&bad_src)
            .arg("-o")
            .arg(&bad_bin)
            .output()
            .unwrap();
        assert!(!b.status.success(), "cross-sign `{op}` must be rejected");
        assert!(
            String::from_utf8_lossy(&b.stderr).contains("common 64-bit"),
            "{}",
            String::from_utf8_lossy(&b.stderr)
        );
    }

    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn unseen_source_requires_and_preserves_the_complete_domain() {
    // 1. Positive: complete 0..=65535 natural refinements and equivalent predicates
    //    succeed, and the acquired Unseen value preserves the 0..=65535 domain.
    for pred in [
        "itself <= 65535",
        "itself >= 0 && itself <= 65535",
        "itself < 65536",
        "itself <= 65535 && itself != 70000",
    ] {
        forge(
            "check",
            &format!(
                "type Complete = natural where {pred}\n\
                 type Equiv = natural where itself >= 0 && itself < 65536\n\
                 function pass_same(s: UnseenSource<Complete>) -> Unseen<Complete> {{ return UnseenSource.read(s) }}\n\
                 function pass_equiv(s: UnseenSource<Complete>) -> Unseen<Equiv> {{ return UnseenSource.read(s) }}\n\
                 function pass_unrefined(s: UnseenSource<Complete>) -> Unseen<natural> {{ return UnseenSource.read(s) }}"
            ),
            None,
        );
    }

    // 2. Negative: narrower domains, domains with exclusions in 0..=65535, too-wide
    //    domains, and integer-family domains MUST be rejected for UnseenSource<T>.
    for (decl, expected) in [
        (
            "type Narrow = natural where itself <= 100",
            "complete 0..=65535 natural refinement",
        ),
        (
            "type Port = natural where itself >= 1 && itself <= 65535",
            "complete 0..=65535 natural refinement",
        ),
        (
            "type NonZero = natural where itself <= 65535 && itself != 0",
            "complete 0..=65535 natural refinement",
        ),
        (
            "type Hole = natural where itself <= 65535 && itself != 42",
            "complete 0..=65535 natural refinement",
        ),
        (
            "type Wide = natural where itself <= 65536",
            "complete 0..=65535 natural refinement",
        ),
        (
            "type SignedWord = integer where itself >= 0 && itself <= 65535",
            "bounded natural refinement",
        ),
    ] {
        forge(
            "check",
            &format!(
                "{decl}\nfunction f(s: UnseenSource<Narrow>) -> natural {{ bind x to UnseenSource.read(s) return 0 }}"
            )
            .replace(
                "UnseenSource<Narrow>",
                &format!(
                    "UnseenSource<{}>",
                    decl.split_whitespace().nth(1).unwrap()
                ),
            ),
            Some(expected),
        );
    }

    // 3. Negative: acquisition preserves the complete 0..=65535 domain and MUST NOT
    //    satisfy a narrower or excluded Unseen<T> return or parameter contract.
    for (target_decl, target_name) in [
        ("type Narrow = natural where itself <= 100", "Narrow"),
        (
            "type NonZero = natural where itself <= 65535 && itself != 0",
            "NonZero",
        ),
        (
            "type Hole = natural where itself <= 65535 && itself != 42",
            "Hole",
        ),
    ] {
        forge(
            "check",
            &format!(
                "type Complete = natural where itself <= 65535\n\
                 {target_decl}\n\
                 function f(s: UnseenSource<Complete>) -> Unseen<{target_name}> {{ return UnseenSource.read(s) }}"
            ),
            Some("secret domain 'Complete' does not satisfy"),
        );
        forge(
            "check",
            &format!(
                "type Complete = natural where itself <= 65535\n\
                 {target_decl}\n\
                 function sink(x: Unseen<{target_name}>) -> natural {{ return 0 }}\n\
                 function f(s: UnseenSource<Complete>) -> natural {{ return sink(UnseenSource.read(s)) }}"
            ),
            Some("secret domain 'Complete' does not satisfy"),
        );
    }
}

#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
mod aggregate_returns {
    use super::*;
    use sha2::{Digest, Sha256};

    fn build(dir: &std::path::Path, files: &[(&str, &str)], expected: i128) -> Vec<u8> {
        let source = dir.join("main.mai");
        for (name, body) in files {
            fs::write(dir.join(name), body).unwrap()
        }
        let exe = dir.join(format!("tested{}", std::env::consts::EXE_SUFFIX));
        let forge = env!("CARGO_BIN_EXE_forge");
        let run = |cmd: &mut Command| {
            let out = cmd.output().unwrap();
            assert!(
                out.status.success(),
                "{files:?}\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
            String::from_utf8(out.stdout).unwrap()
        };
        run(Command::new(forge)
            .arg("build")
            .arg(&source)
            .arg("-o")
            .arg(&exe));
        run(Command::new(forge)
            .arg("verify")
            .arg(&exe)
            .arg("--source")
            .arg(&source));
        for (name, _) in files {
            let path = dir.join(name);
            assert!(path.is_file());
            fs::remove_file(&path).unwrap();
            assert!(!path.try_exists().unwrap());
        }
        let unavailable = dir.join("unavailable-z3");
        assert!(!unavailable.try_exists().unwrap());
        run(Command::new(forge)
            .env("MAIRON_Z3", unavailable)
            .env_remove("FORGE_TRUSTED_Z3")
            .env_remove("FORGE_TRUSTED_Z3_SHA256")
            .arg("verify")
            .arg(&exe));
        assert_eq!(run(&mut Command::new(&exe)), format!("{expected}\n"));
        let bytes = fs::read(&exe).unwrap();
        fs::remove_file(exe).unwrap();
        bytes
    }
    fn reject(dir: &std::path::Path, bytes: &[u8]) {
        let bad = dir.join("rejected.bin");
        fs::write(&bad, bytes).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_forge"))
            .arg("verify")
            .arg(bad)
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(1),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    // Keep the scalar program, native image and all other evidence intact.
    // Recompute the semantic and envelope digests after editing the project.
    fn change(original: &[u8], old: &str, new: &str) -> Vec<u8> {
        assert_eq!(old.len(), new.len());
        let mut bytes = original.to_vec();
        let end = bytes.len() - 64;
        let read = |i| u32::from_le_bytes(original[i..i + 4].try_into().unwrap()) as usize;
        let proof = read(end + 24).next_multiple_of(4096);
        let subject = proof + 68 + read(proof + 64);
        let version = &original[subject..subject + 2];
        assert!(matches!(version, b"C7" | b"C8"));
        let start = subject + 6;
        let at = start
            + bytes[start..start + read(subject + 2)]
                .windows(old.len())
                .position(|s| s == old.as_bytes())
                .unwrap_or_else(|| panic!("{old}"));
        bytes[at..at + new.len()].copy_from_slice(new.as_bytes());
        let mut hash = Sha256::new();
        hash.update(if version == b"C8" {
            b"mairon-semantic-program-v13"
        } else {
            b"mairon-semantic-program-v12"
        });
        hash.update(&bytes[subject..end]);
        bytes[proof + 32..proof + 64].copy_from_slice(&hash.finalize());
        let digest = Sha256::digest(&bytes[..end + 32]);
        bytes[end + 32..].copy_from_slice(&digest);
        bytes
    }
    fn fixture(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("forge-wide-{name}-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn security_examples_heartbeat_copies_only_the_requested_prefix() {
        let dir = fixture("heartbeat-prefix");
        let (processor, _) = include_str!("../examples/heartbeat/main.mai")
            .split_once("function main()")
            .unwrap();
        for claimed in 0..=4 {
            // Encode the length and all four bytes in a single observable result.
            let source = format!(
                "{processor}function main() -> natural {{
                    bind response to respond([10, 20, 30, 40], {claimed})
                    if response == Response.Rejected {{ return 5 * 4294967296 }}
                    bind bytes to response.bytes
                    return (((response.length * 256 + bytes[0]) * 256 + bytes[1]) * 256 + bytes[2]) * 256 + bytes[3]
                }}"
            );
            let mut bytes = [0; 4];
            bytes[..claimed].copy_from_slice(&[10, 20, 30, 40][..claimed]);
            let expected = ((claimed as i128) << 32) + i128::from(u32::from_be_bytes(bytes));
            build(&dir, &[("main.mai", &source)], expected);
        }
        fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn inferred_calls_verify_both_divisor_predecessors_in_either_order() {
        let dir = fixture("inferred-divisor");
        for (calls, expected) in [
            ("calculate(3)", 4),
            ("calculate(0)", 6),
            ("calculate(3) + calculate(0)", 10),
            ("calculate(0) + calculate(3)", 10),
        ] {
            let source = format!(
                "
                function calculate(d:integer)->integer {{
                    start v:integer at 1
                    if d==0 {{set v to 2}} else {{set v to 3}}
                    return 12 / v
                }}
                function main()->integer {{return {calls}}}"
            );
            build(&dir, &[("main.mai", &source)], expected);
            let unsafe_arm = source.replace("set v to 2", "set v to 0");
            if calls == "calculate(3)" {
                build(&dir, &[("main.mai", &unsafe_arm)], expected);
            } else {
                reject_arithmetic(&dir, &unsafe_arm, "F1102", "divisor is zero");
            }
        }
        fs::remove_dir(dir).unwrap();
    }

    fn reject_arithmetic(dir: &std::path::Path, source: &str, code: &str, reason: &str) {
        let file = dir.join("main.mai");
        let image = dir.join(format!("bad{}", std::env::consts::EXE_SUFFIX));
        fs::write(&file, source).unwrap();
        for command in ["check", "build"] {
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_forge"));
            cmd.args(["--json", command]).arg(&file);
            if command == "build" {
                cmd.arg("-o").arg(&image);
            }
            let out = cmd.output().unwrap();
            assert_eq!(out.status.code(), Some(1), "{source}");
            assert!(!image.try_exists().unwrap());
            let error: serde_json::Value = serde_json::from_slice(&out.stderr).unwrap();
            assert_eq!(error["code"], code, "{source}: {error}");
            assert!(
                error["message"].as_str().unwrap().contains(reason),
                "{error}"
            );
            if code == "F1102" && reason == "divisor is zero" {
                assert_eq!(error["details"]["counterexample"]["right"], 0, "{error}");
            }
        }
        fs::remove_file(file).unwrap();
    }

    #[test]
    fn shifted_array_aliases_use_the_guarded_value_version() {
        let dir = fixture("shifted-alias");
        let source = "
            type N=integer where itself>=-100 && itself<=100
            type WithoutFive=integer where itself>=-95 && itself<=105 && itself!=5
            function divide(t:Array<N,1>)->integer {
                bind x to t[0]
                start y at x-5
                if x==5 {return 0}
                return 12 / y
            }
            function shift(t:Array<N,1>)->integer {
                bind x to t[0]
                bind y to x+5
                if x==0 {return 0}
                bind z:WithoutFive to y
                return z
            }
            function main()->integer {return divide([8])*100 + shift([-3])}";
        build(&dir, &[("main.mai", source)], 402);
        for invalid in [
            source.replace("x==5", "x==6"),
            source.replace("return 12", "set y to 0 return 12"),
        ] {
            reject_arithmetic(&dir, &invalid, "F1102", "divisor is zero");
        }
        fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn signed_divisors_follow_versions_and_continuing_edges() {
        let dir = fixture("signed-edges");
        let source = "
            type N=integer where itself>=-100 && itself<=100
            type Nonzero=integer where itself>=-100 && itself<=100 && itself!=0
            function saved(x:N,d:N)->N {
                start v at d
                bind old to v
                if 0==v {return 0}
                set v to 0
                if old==5 {return 1}
                return x / old
            }
            function joined(x:N,d:N)->N {
                start v at d
                if d<0 { set v to -3 } else { set v to 3 }
                return x % v
            }
            function nested(x:N,d:N)->N {
                if 0!=d {
                    if d==5 {return 1}
                    return (x / d) / d
                }
                return 0
            }
            function named(x:N,d:Nonzero)->N { return x % d }
            function continuing(x:N,d:N)->N {
                if d==0 {return 0}
                start v at d
                if d==0 {set v to 0} else {set v to 3}
                return x / v
            }
            function guarded(x:N,d:N)->N { while d!=0 {return x / d} return 0 }
            function main()->integer {
                return saved(-7,3)*10000 + joined(-7,-3)*1000 + nested(18,-3)*100
                     + named(7,-3)*10 + guarded(-7,-3) + continuing(12,3)
            }";
        forge("check", source, None);
        build(&dir, &[("main.mai", source)], -27783);
        fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn signed_divisors_require_current_nonzero_and_safe_intermediates() {
        let dir = fixture("signed-rejections");
        for (body, code, reason) in [
            ("return x / d", "F1102", "divisor is zero"),
            (
                "if d==5 {return 0} return x % d",
                "F1102",
                "divisor is zero",
            ),
            (
                "if x!=0 {return x / d} return 0",
                "F1102",
                "divisor is zero",
            ),
            (
                "start v at d if v!=0 {set v to 0 return x / v} return 0",
                "F1102",
                "divisor is zero",
            ),
            (
                "start v at d if x>0 {set v to -1} return x % v",
                "F1102",
                "divisor is zero",
            ),
            (
                "start v at d if x>0 {set v to 0} else {set v to -1} return x % v",
                "F1102",
                "divisor is zero",
            ),
            (
                "if d==0{return 0} start v at d while x!=0 {bind q to x / v set v to 0} return 0",
                "F1105",
                "divisor is zero",
            ),
            (
                "if d==0{return 0} return -9223372036854775808 / d",
                "F1102",
                "division overflows",
            ),
            (
                "if d==0{return 0} return -9223372036854775808 % d",
                "F1102",
                "division overflows",
            ),
            (
                "if d==0{return 0} return (9223372036854775807 * x) / d",
                "F1102",
                "exceeds supported 64-bit",
            ),
            (
                "if d==0{return 0} bind q:P to x / d return q",
                "F1104",
                "violates its declared contract",
            ),
        ] {
            let source = format!(
                "type N=integer where itself>=-100 && itself<=100
                type P=integer where itself>=1 && itself<=100
                function f(x:N,d:N)->integer {{ {body} }}
                function main()->integer {{return f(-7,3)}}"
            );
            reject_arithmetic(&dir, &source, code, reason);
        }
        fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn signed_divisors_bind_machine_operands_to_checked_guards() {
        let dir = fixture("signed-machine");
        let source = "type N=integer where itself>=-100 && itself<=100
            function divide(x:N,d:N)->N {if d==0 {return 0} return x / d}
            function remain(x:N,d:N)->N {if d!=0 {return x % d} return 0}
            function main()->integer {
                return divide(-7,3)*1000 + remain(-7,-3)*100 + divide(-7,-3)*10 + remain(7,3)
            }";
        let file = dir.join("main.mai");
        fs::write(&file, source).unwrap();
        let check = Command::new(env!("CARGO_BIN_EXE_forge"))
            .args(["--json", "check"])
            .arg(&file)
            .output()
            .unwrap();
        assert!(
            check.status.success(),
            "{}",
            String::from_utf8_lossy(&check.stderr)
        );
        let record: serde_json::Value = serde_json::from_slice(&check.stdout).unwrap();
        assert_eq!(
            record["numeric_replay"]["forge_checked"],
            serde_json::json!([])
        );
        let original = build(&dir, &[("main.mai", source)], -2769);
        assert!(!file.exists());
        let image = dir.join("verified.bin");
        let verify = |bytes: &[u8]| {
            fs::write(&image, bytes).unwrap();
            Command::new(env!("CARGO_BIN_EXE_forge"))
                .env("MAIRON_Z3", dir.join("unavailable"))
                .env_remove("FORGE_TRUSTED_Z3")
                .env_remove("FORGE_TRUSTED_Z3_SHA256")
                .args(["--json", "verify"])
                .arg(&image)
                .output()
                .unwrap()
        };
        let control = verify(&original);
        assert!(control.status.success());
        let receipt: serde_json::Value = serde_json::from_slice(&control.stdout).unwrap();
        assert_eq!(receipt["outcome"], "closed-public-machine-verified");
        assert_eq!(receipt["representation"], "i32");
        for (fault, expected) in [
            ("guard", "comparison"),
            ("operand", "matching verified semantic obligation"),
            ("width", "claimed parameter representation"),
            ("unsigned", "unsigned division requires"),
        ] {
            let bad = rewrite_rule6_artifact(&original, |functions, layouts| {
                let i = layouts
                    .iter()
                    .position(|l| l.id == source.find("divide").unwrap())
                    .unwrap();
                let code = &mut functions[i];
                assert_eq!(layouts[i].return_rep.as_deref(), Some("I8"));
                let div = code
                    .windows(5)
                    .position(|w| w == [0x48, 0x99, 0x48, 0xf7, 0xf9])
                    .unwrap();
                match fault {
                    "guard" => {
                        let cmp = code
                            .windows(3)
                            .position(|w| w == [0x0f, 0x94, 0xc0])
                            .unwrap();
                        code[cmp + 1] = 0x95;
                    }
                    "operand" => {
                        assert_eq!(&code[div - 6..div - 1], &[0x48, 0x0f, 0xbe, 0x4c, 0x24]);
                        code[div - 1] = code[div - 7];
                    }
                    "width" => layouts[i].param_reps[1] = Some("U8".into()),
                    "unsigned" => {
                        code[div..div + 5].copy_from_slice(&[0x31, 0xd2, 0x48, 0xf7, 0xf1]);
                        // Keep the segment decodable and all branch offsets intact.
                        for neg in code[div + 5..div + 23].as_chunks_mut::<3>().0 {
                            neg.copy_from_slice(&[0x48, 0xf7, 0xd8]);
                        }
                    }
                    _ => unreachable!(),
                }
            });
            let out = verify(&bad);
            assert!(!out.status.success(), "{fault}");
            let error = String::from_utf8_lossy(&out.stderr);
            assert!(error.contains(expected), "{fault}: {error}");
        }
        // Alter semantic evidence without changing the native image or its layouts.
        let x = source.find("x:N").unwrap();
        let d = source.find("d:N").unwrap();
        for (old, new) in [
            (String::from("\"bound\":0"), String::from("\"bound\":1")),
            (format!("\"local\":{d}"), format!("\"local\":{x}")),
            (format!("\"Local\":{d}"), format!("\"Local\":{x}")),
        ] {
            let mut bad = original.clone();
            let end = bad.len() - 64;
            let read = |i| u32::from_le_bytes(original[i..i + 4].try_into().unwrap()) as usize;
            let proof = read(end + 24).next_multiple_of(4096);
            let subject = proof + 68 + read(proof + 64);
            let text = std::str::from_utf8(&bad[subject..end]).unwrap();
            let at = subject + text.find(&old).unwrap();
            bad[at..at + old.len()].copy_from_slice(new.as_bytes());
            let mut hash = Sha256::new();
            hash.update(b"mairon-semantic-program-v3");
            hash.update(&bad[subject..end]);
            bad[proof + 32..proof + 64].copy_from_slice(&hash.finalize());
            let digest = Sha256::digest(&bad[..end + 32]);
            bad[end + 32..].copy_from_slice(&digest);
            let out = verify(&bad);
            assert!(!out.status.success());
            let error = String::from_utf8_lossy(&out.stderr);
            assert!(
                error.contains("cannot prove public arithmetic"),
                "{old}: {error}"
            );
        }
        fs::remove_file(image).unwrap();
        fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn guarded_composite_results_replay_checked_affine_comparisons() {
        let dir = fixture("guarded-results");
        let signed = "type N=integer where itself>= -48 && itself<=48
            bundle P{x:N y:N}where itself.x+itself.y<=48
            function f(x:N,y:N)->P{
                start a at x if a+y>=49{return P{x:0 y:0}}
                bind saved to a set a to 48
                return P{x:saved y:y}
            }
            function main()->integer{bind p to f(21,27) return p.x}";
        build(&dir, &[("main.mai", signed)], 21);
        for condition in ["x+y>cap", "cap<y+x", "y>cap-x", "x>cap-y"] {
            let source = format!(
                "type N=natural where itself<=48
                bundle P{{x:N y:N cap:N}}where itself.x+itself.y<=itself.cap
                function f(x:N,y:N,cap:N)->P{{
                    if x>cap{{return P{{x:0 y:0 cap:0}}}}
                    if y>cap{{return P{{x:0 y:0 cap:0}}}}
                    if {condition}{{return P{{x:0 y:0 cap:0}}}}
                    return P{{x:x y:y cap:cap}}
                }}
                function main()->natural{{bind p to f(21,27,48) return p.x}}"
            );
            build(&dir, &[("main.mai", &source)], 21);
        }
        fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn invalid_guarded_constructions_publish_no_executable() {
        let dir = fixture("guard-rejection");
        let file = dir.join("main.mai");
        let exe = dir.join(format!("invalid{}", std::env::consts::EXE_SUFFIX));
        let predicate = "cannot establish aggregate bundle predicate";
        for (guard, fields, reason) in [
            ("", "x:x y:y", predicate),
            ("if x+y<48{return 0}", "x:x y:y", predicate),
            ("if x+y>49{return 0}", "x:x y:y", predicate),
            ("if y>31-x{return 0}", "x:x y:y", "is below zero"),
            ("if x+y>48{return 0}", "x:x y:x", predicate),
            ("if x+y>48{return 0} set x to 48", "x:x y:y", predicate),
            ("if flag{if x+y>48{return 0}}", "x:x y:y", predicate),
            ("if x+y>48{return 0}", "x:y y:x", predicate),
            (
                "if x+y>48{return 0} start old at P{x:x y:y} set old to P{x:x y:48}",
                "x:x y:y",
                predicate,
            ),
        ] {
            let source = format!(
                "type N=natural where itself<=48
                bundle P{{x:N y:N}}where itself.x+itself.y<=48 && itself.x<=32
                function f(a:Array<N,2>,flag:bool)->natural{{
                    start x at a[0] bind y to a[1] if x>32{{return 0}}
                    {guard} bind p to P{{{fields}}} return p.x
                }} function main()->natural{{return f([20,28],true)}}"
            );
            fs::write(&file, source).unwrap();
            for command in ["check", "build"] {
                let mut cmd = Command::new(env!("CARGO_BIN_EXE_forge"));
                cmd.arg(command).arg(&file);
                if command == "build" {
                    cmd.arg("-o").arg(&exe);
                }
                let out = cmd.output().unwrap();
                assert_eq!(out.status.code(), Some(1), "{guard}");
                let error = String::from_utf8_lossy(&out.stderr);
                assert!(error.contains(reason), "{error}");
                assert!(!exe.try_exists().unwrap());
            }
        }
        fs::remove_file(file).unwrap();
        fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn truetype_aligned_ranges_match_the_last_payload_byte() {
        let dir = fixture("font-ranges");
        let font = include_str!("../examples/truetype/main.mai");
        let decoder = include_str!("../examples/truetype/decoding.mai");
        for start in (28..48).step_by(4) {
            for size in 0..=49 - start {
                let source = font.replace(
                    "0, 0, 0, 28, 0, 0, 0, 4,",
                    &format!("0, 0, 0, {start}, 0, 0, 0, {size},"),
                );
                let expected = if size == 0 || start + size > 48 {
                    256
                } else {
                    65 + (start - 28) + size - 1
                };
                build(
                    &dir,
                    &[("main.mai", &source), ("decoding.mai", decoder)],
                    expected,
                );
            }
        }
        fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn security_examples_execute_and_replay() {
        let dir = fixture("security-examples");
        let heartbeat = include_str!("../examples/heartbeat/main.mai");
        let batch = include_str!("../examples/batch-transfer/main.mai");
        let font = include_str!("../examples/truetype/main.mai");
        let calculator = include_str!("../examples/pdf-calculator/main.mai");
        for (source, from, to, expected) in [
            (heartbeat, "", "", 30),
            (heartbeat, "40], 3", "40], 0", 0),
            (heartbeat, "40], 3", "40], 4", 40),
            (heartbeat, "40], 3", "40], 5", 256),
            (heartbeat, "40], 3", "40], 65535", 256),
            (batch, "", "", 500),
            (batch, "4, 125", "4, 0", 0),
            (batch, "4, 125", "8, 125", 1000),
            (batch, "4, 125", "65535, 65535", 1001),
            (font, "", "", 68),
            (font, "0, 1, 0, 0, 0, 1", "0, 2, 0, 0, 0, 1", 256),
            (font, "0, 0, 0, 28", "0, 0, 0, 32", 72),
            (font, "0, 0, 0, 28", "0, 0, 0, 36", 76),
            (font, "0, 0, 0, 28", "0, 0, 0, 40", 80),
            (font, "0, 0, 0, 28", "0, 0, 0, 44", 84),
            (font, "0, 0, 0, 28", "0, 0, 0, 29", 256),
            (font, "0, 0, 0, 28", "0, 0, 0, 24", 256),
            (font, "0, 0, 0, 28", "0, 0, 0, 48", 256),
            (font, "0, 0, 0, 28", "1, 0, 0, 28", 256),
            (font, "0, 0, 0, 4", "1, 0, 0, 4", 256),
            (font, "28, 0, 0, 0, 4", "44, 0, 0, 0, 5", 256),
            (font, "0, 0, 0, 4", "0, 0, 0, 20", 84),
            (font, "0, 0, 0, 4", "0, 0, 0, 21", 256),
            (font, "0, 1, 0, 16", "0, 2, 0, 16", 256),
            (font, "0, 0, 0, 28", "255, 255, 255, 255", 256),
            (font, "0, 0, 0, 4", "255, 255, 255, 255", 256),
            (font, "0, 0, 0, 4", "0, 0, 0, 0", 256),
            (font, "0, 0, 0, 4", "0, 0, 0, 1", 65),
            (calculator, "", "", -3),
            (calculator, "Instruction.Divide", "Instruction.Exchange", -7),
            (calculator, "Instruction.Divide", "Instruction.Remainder", 2),
            (
                calculator,
                "Instruction.Divide",
                "Instruction.Push { operand: 1 }",
                101,
            ),
            (
                calculator,
                "Instruction.Push { operand: -7 }",
                "Instruction.Divide",
                102,
            ),
            (calculator, "operand: 3", "operand: 0", 103),
            (calculator, "operand: -7", "operand: -100", -34),
            (calculator, "operand: -7", "operand: 100", 33),
            (calculator, "operand: -7", "operand: 7", 2),
            (calculator, "operand: -7", "operand: 0", 0),
            (calculator, "operand: 3", "operand: -3", 3),
        ] {
            assert!(source.contains(from), "{from}");
            let edited = source.replacen(from, to, 1);
            let mut files = vec![("main.mai", edited.as_str())];
            if source == font {
                files.push((
                    "decoding.mai",
                    include_str!("../examples/truetype/decoding.mai"),
                ));
            }
            build(&dir, &files, expected);
        }
        for (left, right, op, result) in [
            (7, -3, "Divide", -2),
            (7, 3, "Remainder", 1),
            (-7, -3, "Remainder", 2),
            (7, -3, "Remainder", 1),
            (0, -3, "Remainder", 0),
            (7, 0, "Remainder", 103),
        ] {
            let edited = calculator
                .replace("operand: -7", &format!("operand: {left}"))
                .replace("operand: 3", &format!("operand: {right}"))
                .replace("Instruction.Divide", &format!("Instruction.{op}"));
            build(&dir, &[("main.mai", &edited)], result);
        }
        fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn security_examples_hosted_credential() {
        use std::io::Write;
        let dir = fixture("credential");
        let source = PathBuf::from("examples/protected-credential/hosted.mai");
        let exe = dir.join(format!("hosted{}", std::env::consts::EXE_SUFFIX));
        let forge = env!("CARGO_BIN_EXE_forge");
        for command in [
            Command::new(forge)
                .arg("build")
                .arg(&source)
                .arg("-o")
                .arg(&exe),
            Command::new(forge).arg("verify").arg(&exe),
            Command::new(forge)
                .arg("verify")
                .arg(&exe)
                .arg("--source")
                .arg(&source),
        ] {
            let output = command.output().unwrap();
            assert!(output.status.success(), "{output:?}");
        }
        assert_eq!(Command::new(&exe).status().unwrap().code(), Some(1));
        let image = fs::read(&exe).unwrap();
        let identity = Sha256::digest(&image).into();
        for bytes in [vec![0], vec![0, 0], vec![42, 0], vec![255, 255]] {
            let (reader, mut writer) = std::io::pipe().unwrap();
            writer.write_all(&bytes).unwrap();
            drop(writer);
            let result =
                mairon_host::ReadDiscardGrant::issue(identity, reader).read_discard(&image);
            if bytes.len() == 1 {
                assert!(result.is_err());
            } else {
                assert_eq!(result.unwrap(), 0);
            }
        }
        fs::remove_file(exe).unwrap();
        fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn call_domains_preserve_results_and_reject_altered_specializations() {
        let dir = fixture("contexts");
        for (src,n) in [
            ("function identity(value:natural)->natural{return value} function main()->natural{return identity(42)}",42),
            ("function identity<T>(value:T)->T{return value} function main()->natural{return identity(42)}",42),
            ("function identity<T>(value:T)->T{return value} function double(v:natural)->natural{return v*2} function main()->natural{return identity(double(identity(21)))}",42),
            ("function double<T>(value:T)->T{return value*2} function main()->natural{bind a to double(10) bind b to double(500) bind c to double(100000) return a+b+c}",201020),
            ("function subtract<X>(first:X,second:X)->X{return first-second} function main()->natural{bind a to subtract(10,5) bind b to subtract(100,90) return a+b}",15),
            ("function double(value:natural)->natural{return value*2} function main()->natural{bind a to double(10) bind b to double(500) bind c to double(100000) return a+b+c}",201020),
            ("function subtract(first:natural,second:natural)->natural{return first-second} function main()->natural{bind a to subtract(10,5) bind b to subtract(100,90) return a+b}",15),
            ("function g(y:integer)->integer{return y*2} function f(x:integer)->integer{return g(x)} function main()->integer{return f(-150)}",-300),
            ("type Age=natural where itself<=150 function larger<X>(a:X,b:X)->X{if a>b{return a} return b} function main()->natural{bind a:Age to 35 return larger(50,a)}",50),
            ("function id<T>(v:T)->T{return v} function wrap<U>(x:U)->U{return id(x)} function main()->integer{if id(true){return wrap(-42)} return 0}",-42),
            ("type Small=natural where itself<=100 function increment(x:natural)->natural{return x+1} function use(n:Small)->natural{if n<50{return increment(n)} return 0} function main()->natural{return use(17)}",18),
            ("bundle B{v:natural} function read(b:B)->natural{return b.v} function main()->natural{return read(B{v:12})}",12),
        ]{build(&dir,&[("main.mai",src)],n);}
        build(
            &dir,
            &[
                (
                    "main.mai",
                    "import lib function main()->natural{return lib.f(20)}",
                ),
                (
                    "lib.mai",
                    "export function f(x:natural)->natural{return x*2}",
                ),
            ],
            40,
        );
        for (i, n) in [0, 255, 256, 65536, 4294967296, u64::MAX]
            .into_iter()
            .enumerate()
        {
            let src=format!("function pass{i}<Item>(value:Item)->Item{{return value}} function main()->natural{{return pass{i}({n})}}");
            let image = build(&dir, &[("main.mai", &src)], i128::from(n));
            reject(&dir, &change(&image, "[\"natural\"]", "[\"integer\"]"));
            reject(&dir, &change(&image, "return value", "return other"));
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn structural_diagnostics_retain_the_application_field() {
        let dir = fixture("field-location");
        let source = "type Small = natural where itself <= 10
bundle Payment { amount: Small }
function main() -> natural {
    bind p to Payment { amount: 11 }
    return p.amount
}";
        let path = dir.join("main.mai");
        fs::write(&path, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_forge"))
            .args(["--json", "check"])
            .arg(&path)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1));
        let report: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(report["code"], "F1104");
        assert_eq!(report["byte_offset"], source.find("amount: 11").unwrap());
        assert!(report["message"].as_str().unwrap().contains("'amount'"));
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn structural_operations_replace_scalar_text() {
        let dir = fixture("op-witness");
        let source = "import lib bundle Pair{x:natural y:natural}
            function swap(p:Pair)->Pair{return Pair{y:p.x x:p.y}}
            function main()->natural{start p at Pair{x:lib.get() y:9} bind saved to p
                set p to swap(p) set p.x to p.x+1 return saved.x+p.x}";
        let bytes = build(
            &dir,
            &[
                ("main.mai", source),
                (
                    "lib.mai",
                    "bundle Spare{flag:bool} export function get()->natural{return 4}",
                ),
            ],
            14,
        );
        let end = bytes.len() - 64;
        let read = |i| u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap()) as usize;
        let proof = read(end + 24).next_multiple_of(4096);
        let subject = proof + 68 + read(proof + 64);
        let start = subject + 6;
        let modules: serde_json::Value =
            serde_json::from_slice(&bytes[start..start + read(subject + 2)]).unwrap();
        assert_eq!(modules[0]["scalar"], "");
        assert_eq!(modules[0]["nominal"], source.replace('\n', " "));
        let ops = modules[0]["structural_v1"].as_array().unwrap();
        for key in [
            "Slot", "Function", "Publish", "Path", "Project", "Init", "Set",
        ] {
            assert!(ops.iter().any(|op| op.get(key).is_some()), "missing {key}");
        }
        for key in ["Slot", "Function", "Project", "Init", "Path"] {
            let op = ops.iter().find(|op| op.get(key).is_some()).unwrap();
            let n = op[key][0].as_u64().unwrap();
            let replacement = if n % 10 == 9 { n - 1 } else { n + 1 };
            reject(
                &dir,
                &change(
                    &bytes,
                    &format!("\"{key}\":[{n},"),
                    &format!("\"{key}\":[{replacement},"),
                ),
            );
        }
        reject(&dir, &change(&bytes, "structural_v1", "structural_v2"));
        let nested = "either Inner { Empty Ready { number: natural } }
            either Outer { Absent Found { result: Inner } }
            function wrap(x: Inner) -> Outer { return Outer.Found { result: x } }
            function main() -> natural {
                bind a to wrap(Inner.Ready { number: 42 })
                if a == Outer.Found {
                    if a.result == Inner.Ready { return a.result.number }
                }
                return 0
            }";
        let nested_image = build(&dir, &[("main.mai", nested)], 42);
        reject(&dir, &change(&nested_image, "Inner.Ready", "Inner.Empty"));
        reject(&dir, &change(&nested_image, "\"Variant\"", "\"Missing\""));
        fs::remove_dir_all(dir).unwrap();
    }
    #[test]
    fn concrete_generic_composites() {
        let dir = fixture("generic-products");
        let src="type Age=natural where itself<=99 type Count=natural where itself<=99
            bundle Pair<A,B>{left:A right:B}
            either Choice<T>{Empty Value{item:T} Failed{code:integer}}
            bundle Wrap<T>{value:Choice<T> done:unit}
            function finish()->unit{return}
            function swap<A,B>(p:Pair<A,B>)->Pair<B,A>{return Pair<B,A>{left:p.right right:p.left}}
            function choose<T>(x:T)->Wrap<T>{return Wrap<T>{value:Choice<T>.Value{item:x} done:finish()}}
            function pass<T>(x:T)->T{return x}
            function read(w:Wrap<Pair<bool,Age>>)->natural{
                if w.value==Choice<Pair<bool,Age>>.Value{
                    if w.value.item.left{return w.value.item.right}
                }
                return 0
            }
            function main()->natural{
                start p at Pair<Age,bool>{left:40 right:true}
                bind saved to pass(p)
                set p.left to 2
                bind q to pass(Pair<Count,bool>{left:1 right:false})
                bind delta to Pair<integer,natural>{left:-1 right:0}
                if delta.left<0{return read(choose(swap(saved)))+p.left}
                return q.left
            }";
        let bytes = build(&dir, &[("main.mai", src)], 42);
        for (old, new) in [
            ("nominal_instances_v1", "nominal_instances_v2"),
            ("#T0", "#T1"),
            ("\"composite\":0", "\"composite\":1"),
            ("\"Project\"", "\"Invalid\""),
            ("Pair<B,A>", "Pair<A,B>"),
            ("item:T", "item:B"),
        ] {
            reject(&dir, &change(&bytes, old, new));
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn generic_composite_flow_and_contracts() {
        let dir = fixture("generic-flow");
        let src = "bundle Bounds<T>{lo:T hi:T} where itself.lo<=itself.hi
            bundle Box<T>{value:T}
            either E<T,U>{First{item:T} Second{item:U}}
            function low<T>(b:Bounds<T>)->T{return b.lo}
            function run<T>(b:Box<T>)->Box<T>{return b}
            function main()->natural{
                start b at Box<Box<natural>>{value:Box<natural>{value:0}}
                while b.value.value<3{set b.value.value to b.value.value+1}
                bind old to run(b)
                start e at E<natural,bool>.Second{item:true}
                if e==E<natural,bool>.Second{
                    if e.item{set e to E<natural,bool>.First{item:old.value.value}}
                }
                if e==E<natural,bool>.First{return low(Bounds<natural>{lo:1 hi:3})+e.item}
                return 0
            }";
        build(&dir, &[("main.mai", src)], 4);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn generic_variant_comparisons_resolve_the_declaration() {
        let dir = fixture("generic-variant-equality");
        let src = "either E<X,Y>{A{item:X} B{item:Y}}
            bundle Box<T>{A:T}
            function id<T>(v:T)->T{return v}
            function main()->natural{
                bind e to E<natural,bool>.B{item:true}
                bind p to Box<E<natural,bool>>{A:e}
                bind q to Box<Box<E<natural,bool>>>{A:p}
                if e==p.A && id(e.item){return 42}
                return 0
            }";
        for comparison in ["e==p.A", "e==q.A.A", "q.A.A==e", "p.A==e"] {
            build(
                &dir,
                &[("main.mai", &src.replace("e==p.A", comparison))],
                42,
            );
        }
        let guard = src.replace(
            "e==p.A && id(e.item)",
            "p.A==E<natural,bool>.B && id(p.A.item)",
        );
        let bytes = build(&dir, &[("main.mai", &guard)], 42);
        reject(
            &dir,
            &change(&bytes, "p.A==E<natural,bool>.B", "p.A==E<natural,bool>.A"),
        );
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn generic_variant_versions_follow_continuing_edges() {
        let dir = fixture("generic-variant-versions");
        let src="either E<X,Y>{A{item:X} B{item:Y}}
            bundle Box<T>{v:T}
            function id<T>(v:T)->T{return v}
            function f(flag:bool)->natural{
                start e at E<natural,bool>.B{item:true}
                bind saved to e
                if flag{set e to E<natural,bool>.A{item:1}}
                else{set e to E<natural,bool>.A{item:2}}
                bind n to id(e.item)
                if flag{set e to saved}else{return n}
                if id(e.item) && id(saved.item){return n+10}
                return 0
            }
            function main()->natural{
                start p at Box<Box<E<natural,bool>>>{v:Box<E<natural,bool>>{v:E<natural,bool>.B{item:true}}}
                bind old to p
                set p.v to Box<E<natural,bool>>{v:E<natural,bool>.A{item:3}}
                bind n to id(p.v.v.item)
                set p.v.v to old.v.v
                if id(p.v.v.item) && id(old.v.v.item){return n+f(true)+f(false)}
                return 0
            }";
        build(&dir, &[("main.mai", src)], 16);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn generic_variant_loop_and_exclusion() {
        let dir = fixture("generic-variant-loop");
        let src = "either E<X,Y>{A{item:X} B{item:Y}}
            function id<T>(v:T)->T{return v}
            function main()->natural{
                start e at E<natural,bool>.B{item:true}
                bind before to e
                while e==E<natural,bool>.B{
                    bind active to id(e.item)
                    set e to E<natural,bool>.A{item:7}
                }
                if e==E<natural,bool>.B{return 0}
                if id(before.item){return id(e.item)}
                return 0
            }";
        build(&dir, &[("main.mai", src)], 7);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn generic_variant_unproven_payloads_are_rejected() {
        for body in [
            "if flag{set e to E<natural,bool>.A{item:1}} return id(e.item)",
            "while e==E<natural,bool>.B{set e to E<natural,bool>.A{item:1}} return id(e.item)",
            "while flag{if id(e.item){set e to E<natural,bool>.A{item:1}}} return 0",
        ] {
            let src = format!(
                "either E<X,Y>{{A{{item:X}} B{{item:Y}}}}
                function id<T>(v:T)->T{{return v}}
                function f(flag:bool)->natural{{start e at E<natural,bool>.B{{item:true}} {body}}}
                function main()->natural{{return f(true)}}"
            );
            forge("check", &src, Some("established alternative"));
        }
        for rhs in ["e==p.A", "p.A==e", "e!=p.A"] {
            let src=format!("either E<X,Y>{{A{{item:X}} B{{item:Y}}}} bundle Box<T>{{A:T}}
                function f(e:E<natural,bool>,p:Box<E<natural,bool>>)->natural{{if {rhs}{{return e.item}} return 0}}");
            forge("check", &src, Some("established alternative"));
        }
    }

    #[test]
    fn generic_composite_rejections() {
        for (src,msg) in [
            ("bundle Pair<A,B>{a:A b:B} function same<T>(p:Pair<T,T>)->T{return p.a} function main()->natural{return same(Pair<natural,bool>{a:1 b:true})}","conflicting nested"),
            ("bundle A<T>{item:T} bundle B<T>{item:T} function main()->natural{bind p:A<bool> to B<bool>{item:true} return 0}","nominal"),
            ("type A=natural where itself<=99 type B=natural where itself<=99 bundle P<T>{v:T} function main()->natural{bind x:P<A> to P<B>{v:1} return x.v}","nominal"),
            ("bundle A<T>{v:T} function main()->natural{return A<natural>{v:1}.x}","unknown field"),
            ("either A<T>{Nil Some{v:T}} function main()->natural{bind a to A<natural>.Bad return 0}","unknown alternative"),
            ("either A<T>{Nil Some{v:T}} function main()->natural{bind a to A<natural>.Nil return a.v}","inactive"),
            ("bundle A<T>{x:T y:T}where itself.x<=itself.y function main()->natural{return A<natural>{x:5 y:1}.x}","below zero"),
        ]{forge("check",src,Some(msg));}
    }
    #[test]
    fn generic_constant_arithmetic() {
        for (x, y, q, r) in [(7, 3, 2, 1), (7, -3, -2, 1), (-7, 3, -3, 2), (-7, -3, 3, 2)] {
            let src = format!(
                "type Q=integer where itself=={q}
                type R=integer where itself=={r}
                function quotient<T>(x:T)->Q{{return {x}/{y}}}
                function remainder<T>(x:T)->R{{return {x}%{y}}}"
            );
            forge("check", &src, None);
        }
        for expr in ["6/((-7%3)-2)", "6%((-7/3)+3)", "6/((-7/-3)-3)"] {
            for calls in ["", "function main()->integer{return leaf(true)}",
                "function outer<U>(x:U)->integer{return leaf(x)} function main()->integer{return outer(true)}"] {
                forge("check",&format!("function leaf<T>(x:T)->integer{{return {expr}}} {calls}"),Some("zero divisor"));
            }
        }
        for (expr, reason) in [
            ("(18446744073709551615+1)-1", "64-bit native"),
            ("-9223372036854775809+1", "64-bit native"),
            (
                "18446744073709551615*18446744073709551615",
                "evaluation capacity",
            ),
            ("-9223372036854775808/-1", "division overflows"),
            ("-9223372036854775808%-1", "division overflows"),
        ] {
            forge(
                "check",
                &format!("function f<T>(x:T)->integer{{return {expr}}}"),
                Some(reason),
            );
        }
        for condition in ["==-1", ">3", "!=2"] {
            forge("check", &format!("type Wrong=integer where itself{condition} function f<T>(x:T)->Wrong{{bind r:integer to -7%3 return r}}"), Some("violates declared refinement"));
            forge("check", &format!("type Wrong=integer where itself{condition} function f<T>(x:T)->Wrong{{return -7%3}}"), Some("violates declared refinement"));
        }
        forge(
            "check",
            "function f<T>(x:T)->integer{bind z:integer to (-7%3)-2 return 6/z}",
            Some("zero divisor"),
        );
        forge(
            "check",
            "function f<T>(x:T)->natural{bind n:natural to 1 return (n-2)+2}",
            Some("below zero"),
        );
        forge(
            "check",
            "function f<T>(x:T)->natural{return -7%3}",
            Some("type compatibility"),
        );
        forge(
            "check",
            "function f<T>(x:T)->integer{return -9223372036854775808}
            function g<T>(x:T)->natural{return 18446744073709551615}",
            None,
        );
    }

    #[test]
    fn generic_scalar_ownership_and_loans() {
        for source in [
            "linear resource R function relay<T>(x:T,b:bool)->T{if b{bind y to x if true{return y}} return x} function entry(x:R)->R{return relay(x,true)}",
            "linear resource R function id<T>(v:T)->T{return v} function f(x:R)->R{return id(x)}",
            "linear resource R function read<T>(x:show T)->natural{return 1} function f(x:R)->R{bind n to read(show x) return x}",
            "linear resource R function edit<T>(x:lend T)->natural{return 1} function f(x:R)->R{start y at x bind n to edit(lend y) return y}",
            "linear resource R function id<T>(v:T)->T{return v} function relay<U>(a:U)->U{return id(a)} function f(x:R)->R{return relay(x)}",
            "linear resource R function id<T>(v:T)->T{return v} function f<T>(x:T,b:bool)->T{if b{return id(x)}return x} function g(x:R)->R{return f(x,true)}",
            "linear resource R function read<T>(x:show T)->natural{return 1} function edit<T>(x:lend T)->natural{return 1} function touch<T>(x:lend T)->natural{bind y to read(show x) return edit(lend x)} function f(r:R)->R{start x at r bind n to touch(lend x) return x}",
            "linear resource R function read<T>(x:show T,y:show T)->natural{return 1} function useit<T>(x:T)->T{bind n to read(show x,show x) return x} function f(x:R)->R{return useit(x)}",
            "linear resource R function f<T>(x:T,b:bool)->T{if b{return x}else{return x}} function useit(r:R)->R{return f(r,true)}",
        ] {
            forge("check",source,None);
        }
        for (source,reason) in [
            ("linear resource R linear resource S function force(x:S)->S{return x} function wrong<T>(x:R)->T{bind y:T to x return force(y)}","resource identity mismatch"),
            ("linear resource R bundle Pair<A,B>{first:A second:B} function duplicate<T>(value:T)->Pair<T,T>{return Pair<T,T>{first:value second:value}} function f(x:R)->Pair<R,R>{return duplicate(x)}","copyable value"),
            ("linear resource R function drop<T>(x:T)->unit{return} function f(x:R)->unit{return drop(x)}","resource transfer"),
            ("linear resource R function f<T>(x:T)->T{bind y to x return x} function g(r:R)->R{return f(r)}","copyable value"),
            ("linear resource R function view<T>(x:show T,y:T)->T{return y} function bad<T>(x:T)->T{return view(show x,x)}","move during active loan"),
            ("linear resource R function bad<T>(x:show T)->T{return x}","borrowed reference"),
            ("linear resource R either Choice<T>{Empty Some{item:T}} bundle Box<T>{inner:T} function twice<T>(x:T)->T{bind copy to x return x} function useit(x:Box<Choice<R>>)->Box<Choice<R>>{return twice(x)}","copyable value"),
            ("linear resource R function f<T>(x:T,b:bool)->T{if b{bind y to x} return x} function g(r:R)->R{return f(r,true)}","resource transfer"),
            ("linear resource R function edit<T>(x:lend T)->natural{return 1} function f<T>(r:show T)->natural{return edit(lend r)}","cannot lend"),
            ("linear resource R linear resource S function id<T>(v:T)->T{return v} function f(x:R)->S{return id(x)}","resource type"),
            ("linear resource R function read<T>(x:show T)->natural{return 1} function f<T>(r:T)->T{bind y to r bind n to read(show r) return y}","borrow after move"),
            ("bundle Box<T>{value:T} function bad<T>(x:Box<Unseen<T>>)->T{return x.value}","protected type"),
            ("linear resource R function h<T>(x:lend T)->natural{return 1} function f<T>(x:lend T)->natural{bind first to h(x) return h(x)}","copyable value"),
            ("linear resource R function f<T>(x:T,b:bool)->T{while b{}return x} function useit(x:R)->R{return f(x,false)}","loop-carried value"),
            ("linear resource R function view<T>(x:lend T,y:show T)->unit{return} function conflict<T>(x:T)->T{start y at x bind n to view(lend y,show y) return y}","conflicting resource loans"),
            ("linear resource R bundle Box<T>{v:T} function id<T>(v:T)->T{return v} function useit(x:Box<R>)->Box<R>{return id(x)}","copyable public fields"),
            ("linear resource R function eq<T>(a:T,b:T)->bool{return a==b} function f(a:R,b:R)->bool{return eq(a,b)}","comparable public value"),
            ("linear resource R function leak<T>(x:T,owned:R)->T{return x}","resource transfer"),
        ] {
            forge("check",source,Some(reason));
        }
        let dir = fixture("generic-resource");
        let file = dir.join("main.mai");
        fs::write(&file, "linear resource R function id<T>(v:T)->T{return v} function f(x:R)->R{return id(x)} function main()->natural{return 1}").unwrap();
        let forge = env!("CARGO_BIN_EXE_forge");
        let record = Command::new(forge)
            .args(["--json", "check"])
            .arg(&file)
            .output()
            .unwrap();
        assert!(
            record.status.success(),
            "{}",
            String::from_utf8_lossy(&record.stderr)
        );
        let certificate = dir.join("record.json");
        fs::write(&certificate, record.stdout).unwrap();
        let check = Command::new(forge)
            .arg("verify-calls")
            .arg(&file)
            .arg(certificate)
            .output()
            .unwrap();
        assert!(
            check.status.success(),
            "{}",
            String::from_utf8_lossy(&check.stderr)
        );
        let bin = dir.join("denied.exe");
        let out = Command::new(forge)
            .arg("build")
            .arg(file)
            .arg("-o")
            .arg(&bin)
            .output()
            .unwrap();
        assert!(!out.status.success() && !bin.exists());
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn generic_copy_requirements_replay() {
        let dir = fixture("generic-copy");
        let source = "bundle Pair<A,B>{first:A second:B}
            either Choice<T>{Empty Some{item:T}}
            function duplicate<T>(value:T)->Pair<T,T>{return Pair<T,T>{first:value second:value}}
            function wrap<U>(x:U)->Pair<U,U>{return duplicate(x)}
            function main()->natural{
                bind p to wrap(Choice<natural>.Some{item:21})
                if p.first==Choice<natural>.Some && p.second==Choice<natural>.Some{return p.first.item+p.second.item}
                return 0
            }";
        let bytes = build(&dir, &[("main.mai", source)], 42);
        reject(&dir, &change(&bytes, "\"Copy\":", "\"Take\":"));
        reject(&dir, &change(&bytes, "OwnershipV1", "OwnershipV2"));
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn generic_immutable_constants() {
        forge(
            "check",
            "function divide<T>(value: T) -> T {
            bind zero: T to 0
            return value / zero
        }",
            Some("zero divisor in generic declaration"),
        );
        for op in ["/", "%"] {
            for bindings in [
                "bind d:T to 0",
                "bind zero:T to 0 bind copy to zero bind d:T to copy",
                "bind a:T to 3 bind b:T to 6 bind d:T to b-a*2",
                "bind a:T to -7 bind d:T to (a%3)-2",
                "bind a:T to 1 bind d:T to a+(-a)",
            ] {
                forge(
                    "check",
                    &format!("function f<T>(x:T)->T{{{bindings} return x{op}d}}"),
                    Some("zero divisor"),
                );
            }
        }
        for (src,error) in [
            ("type Pos=natural where itself>0 function f<T>(x:T)->Pos{bind n:T to 0 return n}", "violates declared refinement"),
            ("function f<T>(x:T)->natural{bind a:T to -1 return a+2}", "type compatibility"),
            ("function f<T>(x:T)->T{bind a:T to 18446744073709551615 return (a+1)-1}", "64-bit native"),
            ("type Big=natural where itself>=10 && itself<=99 function f<T>(x:T)->T{bind d:T to 2 return x/d} function main()->natural{bind b:Big to 84 return f(b)}","violates declared refinement"),
        ] {
            forge("check",src,Some(error));
        }
        forge(
            "check",
            "function f<T>(x:T)->T{start d:T at 0 set d to 2 return x/d}",
            None,
        );
    }

    #[test]
    fn generic_immutable_constants_replay() {
        forge(
            "check",
            "type Pos=integer where itself>0
            function f<T>(x:T,d:integer)->Pos{bind n to d+0 if d==0{return 1} return n}
            function g<T>(x:T)->Pos{return f(x,0)}",
            None,
        );
        let dir = fixture("generic-constants");
        let src = "function leaf<U>(x:U,d:U)->U{bind copy:U to d return x/copy}
            function via<V>(x:V,k:V)->V{return leaf(x,k)}
            function unused<T>(x:T)->T{
                bind a:T to 3
                bind first:T to via(x,a)
                bind b:T to 5
                return via(first,b-a)
            }
            function rem<T>(x:T)->T{bind m:T to 7 return x%m}
            function run<T>(x:T)->T{bind divisor:T to 2 return via(x,divisor)}
            function main()->natural{return run(84)}";
        let bytes = build(&dir, &[("main.mai", src)], 42);
        for (old, new) in [
            ("b:T to 5", "b:T to 3"),
            ("m:T to 7", "m:T to 0"),
            ("divisor:T to 2", "divisor:T to 0"),
        ] {
            forge("check", &src.replace(old, new), Some("zero divisor"));
            reject(&dir, &change(&bytes, old, new));
        }
        forge(
            "check",
            "function guarded<T>(x:T,d:T)->T{if d==0{return x} return x/d}
            function wrapper<T>(x:T)->T{bind z:T to 0 return guarded(x,z)}",
            None,
        );
    }

    #[test]
    fn generic_explicit_completion() {
        for source in [
            "function f<T>(x:T)->unit{}",
            "function f<T>(x:T)->T{}",
            "bundle Box<T>{value:T} function f<T>(x:T)->Box<T>{}",
            "function f<T>(x:T,b:bool)->unit{if b{return}}",
            "function f<T>(x:T,b:bool)->natural{if b{return 42}}",
            "function f<T>(x:T)->unit{if false{return}}",
            "function f<T>(x:T)->unit{while true{break}}",
            "function f<T>(x:T)->unit{while false{return}}",
        ] {
            forge("check", source, Some("explicit return"));
        }
        for source in [
            "function f<T>(x:T)->unit{return}",
            "function f<T>(x:T)->T{while true{}}",
            "function f<T>(x:T)->integer{while true{continue}}",
            "function f<T>(x:T)->T{while true{return x}}",
            "function f<T>(x:T)->T{if false{}else{return x}}",
            "function f<T>(x:T,b:bool)->T{if b{if true{return x}}else{return x}}",
            "function f<T>(x:T,b:bool)->T{if b{return x} return x}",
        ] {
            forge("check", source, None);
        }
        forge(
            "check",
            "function f<T>(x:T)->T{if true{return x}else{return 1/0}}",
            Some("zero divisor"),
        );
    }

    #[test]
    fn generic_constant_and_completion_replay() {
        let dir = fixture("generic-completion");
        let src = "type Two=integer where itself==2
            function unused<T>(x:T)->unit{if true {return}}
            function safe<T>(x:T)->integer{return 6/((-7%3)+1)}
            function leaf<T>(x:T)->Two{if true{return -7%3}}
            function outer<U>(x:U)->integer{return leaf(x)+safe(x)}
            function main()->integer{return outer(true)}";
        let bytes = build(&dir, &[("main.mai", src)], 4);
        reject(
            &dir,
            &change(&bytes, "if true {return}", "if false{return}"),
        );
        reject(&dir, &change(&bytes, "((-7%3)+1)", "((-6%3)+0)"));
    }

    #[test]
    fn generic_requirements_replay_unused_and_transitive_bodies() {
        let dir = fixture("generic-declarations");
        build(
            &dir,
            &[("main.mai", include_str!("fixtures/requirements.mai"))],
            42,
        );
        let src = "bundle Pair<A,B>{first:A second:B}
            either Optional<T>{Absent Some{item:T}}
            function unused<T>(x:Optional<T>,fallback:T)->T{
                if x==Optional<T>.Some{return x.item} return fallback
            }
            function twice<T>(x:T)->Pair<T,T>{return Pair<T,T>{first:x second:x}}
            function bigger<A,B>(p:Pair<A,B>,other:B)->B{
                if p.second>other{return p.second} return other
            }
            function flip<X,Y>(x:X,y:Y)->Y{return bigger(Pair<X,Y>{first:x second:y},y)}
            function outer<X,Y>(x:X,y:Y)->X{return flip(y,x)}
            function main()->natural{return outer(42,true)}";
        let bytes = build(&dir, &[("main.mai", src)], 42);
        for (old, new) in [
            ("requirements_v1", "requirements_v2"),
            ("\"Order\":[\">\",", "\"Order\":[\"<\","),
            ("\"Order\"", "\"Other\""),
            ("\"Transfer\"", "\"Continue\""),
            ("\"Invoke\"", "\"Invent\""),
            ("return x.item", "return x.nope"),
            ("p.second>other", "p.second<other"),
            ("second:x", "second:y"),
        ] {
            reject(&dir, &change(&bytes, old, new));
        }
        let edge = |name: &str| format!("\"Invoke\":[{},", src.find(name).unwrap());
        reject(&dir, &change(&bytes, &edge("bigger<"), &edge("unused<")));
        let only="bundle Unused<T>{x:T} function div<T>(x:T,y:T)->T{return x/y} function main()->natural{return 7}";
        let image = build(&dir, &[("main.mai", only)], 7);
        reject(&dir, &change(&image, "x/y", "x/0"));
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn generic_requirements_reject_invalid_unused_declarations() {
        for (src,msg)in [
            ("function bad<T>(x:T)->natural{return true}","compatibility"),
            ("function bad<T>(x:T)->T{return missing}","unknown value"),
            ("function bad<T>(x:T)->T{set x to x return x}","immutable"),
            ("function bad<T>(x:T)->T{return x/(2-2)}","zero divisor"),
            ("function bad<T>(x:T)->T{if x{return x+x}return x}","arithmetic"),
            ("function bad<T>(x:T)->T{return bad(x)}","recursive"),
            ("function a<T>(x:T)->bool{return b(true)} function b<U>(x:U)->bool{return a(true)}","recursive"),
            ("function bad<T,U>(x:T,y:U)->bool{bind eq to x==y if x{return y<y} return eq}","ordering"),
            ("bundle Span<T>{lo:T hi:T}where itself.lo<=itself.hi function bad<T>(x:T,s:Span<bool>)->T{return x}","ordering"),
            ("either E<T>{Nil Value{x:T}} function bad<T>(x:T)->E<T>{return E<T>.Value}","payload"),
            ("function bad<T>(x:T)->T{return missing(x)}","unknown function"),
            ("function bad<T>(x:T)->natural{return x()}","unknown function"),
            ("type N=natural where itself<=3 function bad<T>(x:T)->N{return 4}","refinement"),
            ("bundle B<T>{x:T} function bad<T>(b:B<T>)->T{return b.y}","unknown field"),
            ("either E<T>{Nil Value{x:T}} function bad<T>(e:E<T>)->T{return e.x}","established alternative"),
            ("bundle B<T>{v:T} where itself.missing>0","unknown field"),
            ("function add<T>(x:T)->T{return x+x} function wrap<U>(x:U)->bool{return add(true)}","wrap -> add"),
            ("function less<T>(x:T)->bool{return x<x} function mid<U>(x:U)->bool{return less(x)} function wrap<V>(v:V)->bool{return mid(true)}","wrap -> mid -> less"),
        ]{forge("check",&format!("{src} function main()->natural{{return 0}}"),Some(msg));}
    }

    #[test]
    fn generic_requirements_check_every_instance() {
        let src = "function twice<T>(x:T)->T{return x+x}
            function wrap<U>(x:U)->U{return twice(x)}
            function main()->natural{bind n to wrap(2) if wrap(true){return n}return 0}";
        forge("check", src, Some("main -> wrap -> twice"));
        forge("parse", src, None);
        let dir = fixture("requirement-diagnostics");
        let path = dir.join("main.mai");
        fs::write(&path, src).unwrap();
        let result = Command::new(env!("CARGO_BIN_EXE_forge"))
            .args(["--json", "check"])
            .arg(&path)
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(1));
        let diagnostic: serde_json::Value = serde_json::from_slice(&result.stderr).unwrap();
        assert_eq!(diagnostic["code"], "F1503");
        assert_eq!(
            diagnostic["details"]["requirement_chain"],
            serde_json::json!(["main", "wrap", "twice"])
        );
        assert_eq!(diagnostic["byte_offset"], src.find('+').unwrap());
        fs::remove_dir_all(dir).unwrap();
    }

    fn generic_module_evidence(bytes: &[u8]) -> serde_json::Value {
        let read = |i| u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap()) as usize;
        let proof = read(bytes.len() - 64 + 24).next_multiple_of(4096);
        let subject = proof + 68 + read(proof + 64);
        let start = subject + 6;
        serde_json::from_slice(&bytes[start..start + read(subject + 2)]).unwrap()
    }

    #[test]
    fn generic_edges_distinguish_equal_signatures_and_results() {
        let dir = fixture("generic-edge");
        let src = "function left<T>(x:T)->T{return x}
            function right<T>(x:T)->T{return x}
            function main()->natural{return left(20)+right(20)}";
        let bytes = build(&dir, &[("main.mai", src)], 40);
        let evidence = generic_module_evidence(&bytes);
        let edges = &evidence[0]["generic"]["typed_instances_v1"][0]["calls"];
        let mut swapped = edges.clone();
        swapped[0][1] = edges[1][1].clone();
        swapped[1][1] = edges[0][1].clone();
        assert_ne!(swapped, *edges);
        reject(
            &dir,
            &change(&bytes, &edges.to_string(), &swapped.to_string()),
        );
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn reordered_generic_declarations_preserve_inventory_and_behavior() {
        let dir = fixture("generic-order");
        let declarations = [
            "bundle Pair<A,B>{a:A b:B}",
            "function first<A,B>(p:Pair<A,B>)->A{return p.a}",
            "function id<T>(x:T)->T{return x}",
            "function main()->natural{if id(true){return first(Pair<natural,bool>{a:id(41) b:id(false)})}return 0}",
        ];
        for src in [
            declarations.join(" "),
            declarations.into_iter().rev().collect::<Vec<_>>().join(" "),
        ] {
            let bytes = build(&dir, &[("main.mai", &src)], 41);
            let evidence = generic_module_evidence(&bytes);
            let g = &evidence[0]["generic"];
            let count = ["typed_instances_v1", "nominal_instances_v1"]
                .into_iter()
                .flat_map(|key| g[key].as_array().unwrap())
                .filter(|row| !row["arguments"].as_array().unwrap().is_empty())
                .count();
            assert_eq!(count, 4);
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn imported_generic_structure_retains_local_and_project_sites() {
        let dir = fixture("generic-relocation");
        let lib = "type Small=natural where itself<=99 bundle Box<T>{item:T}
            function id<T>(x:T)->T{return x}
            function local(x:Small)->Small{return id(Box<Small>{item:x}).item}";
        build(
            &dir,
            &[
                ("main.mai", "import lib function main()->natural{return 42}"),
                ("lib.mai", lib),
            ],
            42,
        );
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn finite_specializations_preserve_native_coordinates() {
        let dir = fixture("finite-native");
        let src = "type Small=natural where itself<=99
            type Wide=integer where itself>=-70000 && itself<=70000
            bundle Product<A,B>{a:A b:B}
            either Result<T>{Empty Value{item:T}}
            function relay<T>(x:T)->T{return x}
            function choose<T>(x:T,ok:bool)->Result<T>{
                if ok{return Result<T>.Value{item:relay(x)}} return Result<T>.Empty
            }
            function main()->integer{
                bind x:Small to 12 bind y:Wide to -66000
                start p at Product<Small,Wide>{a:x b:y}
                bind old to relay(p)
                set p.b to 1
                bind r to choose(relay(old),relay(true))
                if r==Result<Product<Small,Wide>>.Value{
                    if r.item.a==12{return r.item.b+p.b}
                }
                return 0
            }";
        let bytes = build(&dir, &[("main.mai", src)], -65999);
        reject(&dir, &change(&bytes, "relay(old)", "relay(p)  "));
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn typed_instances_retain_canonical_generic_bindings() {
        let dir = fixture("typed-instances");
        let src = "type Age=natural where itself<=150
            function id<T>(v:T)->T{bind copy:T to v return copy}
            function main()->natural{bind age:Age to 35 if id(true){return id(age)} return 0}";
        let bytes = build(&dir, &[("main.mai", src)], 35);
        let evidence = generic_module_evidence(&bytes);
        assert_eq!(evidence[0]["scalar"], "");
        let instances = &evidence[0]["generic"]["typed_instances_v1"];
        reject(
            &dir,
            &change(&bytes, "typed_instances_v1", "typed_instances_v2"),
        );
        assert_eq!(instances.as_array().unwrap().len(), 3);
        assert_eq!(
            instances[2]["arguments"][0]["refinement"],
            src.find("Age").unwrap()
        );
        let call = instances[0]["calls"][0][0].as_u64().unwrap();
        reject(
            &dir,
            &change(&bytes, &format!("[{call},1]"), &format!("[{call},2]")),
        );
        reject(&dir, &change(&bytes, "@1", "@2"));
        reject(
            &dir,
            &change(&bytes, "\"refinement\":5", "\"refinement\":6"),
        );
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn contextual_returns_survive_transitive_calls() {
        let dir = fixture("return-context");
        build(
            &dir,
            &[(
                "main.mai",
                "type Span=natural where itself<=100
            function pass(x:natural)->natural{return x}
            function via(x:Span)->natural{return pass(x)}
            function main()->natural{bind sampled to via(50) return pass(10)-pass(5)}",
            )],
            5,
        );
        for (parameters, ty) in [("", "natural"), ("<Item>", "Item")] {
            let declarations = format!(
                "function identity{parameters}(value:{ty})->{ty}{{return value}}
                function subtract{parameters}(first:{ty},second:{ty})->{ty}{{return first-second}}"
            );
            let simple=format!("{declarations} function main()->natural{{bind a to identity(10) bind b to identity(5) return subtract(a,b)}}");
            let bytes = build(&dir, &[("main.mai", &simple)], 5);
            // Three native functions, independent of the two identity rows.
            let end = bytes.len() - 64;
            let proof = (u32::from_le_bytes(bytes[end + 24..end + 28].try_into().unwrap())
                as usize)
                .next_multiple_of(4096);
            let size =
                u32::from_le_bytes(bytes[proof + 64..proof + 68].try_into().unwrap()) as usize;
            let layouts: serde_json::Value =
                serde_json::from_slice(&bytes[proof + 68..proof + 68 + size]).unwrap();
            assert_eq!(layouts.as_array().unwrap().len(), 3);
            let nested=format!("{declarations}
                function relay{parameters}(x:{ty})->{ty}{{return identity(identity(x))}}
                function main()->natural{{bind a to relay(70000) bind b to relay(17) return subtract(a,b)}}");
            build(&dir, &[("main.mai", &nested)], 69983);
            forge(
                "check",
                &simple.replace("subtract(a,b)", "subtract(b,a)"),
                Some("below zero"),
            );
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn generic_numerical_arrangements() {
        let dir = fixture("arrangements");
        for (i, term) in [
            "(1+2)",
            "carry(1+2)",
            "(carry(1)+2)",
            "carry(carry(3))",
            "(-(-3))",
        ]
        .iter()
        .enumerate()
        {
            for expr in [format!("{term}+amount"), format!("amount+{term}")] {
                let value = 4 + i;
                let src=format!("function carry<Element>(v:Element)->Element{{return v}}
                    function main()->integer{{bind amount:integer to -{value} return carry({expr})}}");
                build(&dir, &[("main.mai", &src)], 3 - value as i128);
            }
        }
        for src in [
            "function id<T>(v:T)->T{return v} function main()->integer{return id(id(2+3))-7}",
            "function id<T>(v:T)->T{return v} function main()->integer{bind amount:integer to -5 bind x to id(id(1+2)+amount) return x}",
            "type Delta=integer where itself>=-10 && itself<=10 function id<T>(v:T)->T{return v} function main()->integer{bind d:Delta to -5 return id((1+2)+d)}",
        ]{build(&dir,&[("main.mai",src)],-2);}
        for expr in ["u+s", "s+u", "id(u)+(1+s)", "(s+1)+id(u)"] {
            let src=format!("function id<T>(v:T)->T{{return v}} function main()->integer{{bind s:integer to -1 bind u:natural to 1 return id({expr})}}");
            forge("check", &src, Some("cannot mix numerical families"));
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn rejects_invalid_call_domains_and_result_contracts() {
        for (src,why) in [
            ("type Age=natural where itself<=150 function doubleAge(x:Age)->Age{return x*2} function main()->natural{return doubleAge(1)}","counterexample"),
            ("type Age=natural where itself<=150 function twice<T>(x:T)->T{return x+x} function main()->natural{bind age:Age to 1 return twice(age)}","counterexample"),
            ("function sub(x:natural,y:natural)->natural{return x-y} function main()->natural{return sub(1,2)}","below zero"),
            ("function inc(x:natural)->natural{return x+1} function main()->natural{return inc(18446744073709551615)}","64-bit"),
            ("function id(x:natural)->natural{return x} function main()->unit{start n at 0 while true{bind seen to id(n) set n to n+1}}","finite"),
            ("type A=natural where itself<=10 type B=natural where itself<=10 function f<T>(x:T,y:T)->T{return x} function main()->natural{bind a:A to 1 bind b:B to 1 return f(a,b)}","conflicting types")
        ]{forge("check",src,Some(why));}
    }

    #[test]
    fn independent_widths_and_lifetimes() {
        let dir = fixture("width");
        let max = i128::from(u64::MAX);
        for (case, expected) in [
            (
                r#"type Value = natural where itself <= 18446744073709551615

bundle Pair {
    first: Value
    second: Value
}

function exchange(pair: Pair) -> Pair {
    return Pair {
        first: pair.second
        second: pair.first
    }
}

function main() -> natural {
    bind result to exchange(Pair {
        first: 18446744073709551615
        second: 42
    })

    return result.second
}"#,
                max,
            ),
            (
                r#"type Identifier = natural where itself <= 1000

type Balance = integer where itself >= -1000 && itself <= 1000

bundle Account {
    id: Identifier
    balance: Balance
}

function preserve(account: Account) -> Account {
    return account
}

function main() -> integer {
    bind result to preserve(Account {
        id: 17
        balance: -250
    })

    return result.balance
}"#,
                -250,
            ),
            (
                r#"type Wide=natural where itself<=18446744073709551615
type Debt=integer where itself>=-9223372036854775808 && itself<=9223372036854775807
bundle Ledger{id:Wide balance:Debt other:Wide active:bool done:unit}
either Report{Empty Ready{data:Ledger}}
function finish()->unit{return}
function choose(row:Ledger,b:bool)->Report{
 if b{return Report.Empty}
 return Report.Ready{data:row}
}
function main()->integer{
 bind row to Ledger{other:18446744073709551615 balance:-9223372036854775808 done:finish() id:8 active:true}
 bind first to choose(row,false)
 bind second to choose(row,true)
 if first==Report.Ready && second==Report.Empty{
 if first.data.active{return first.data.balance}
 }
 return 0
}"#,
                i128::from(i64::MIN),
            ),
            (
                r#"bundle Data{a:natural b:natural c:integer}
function make()->Data{return Data{c:-4000000000000 b:77 a:18446744073709551615}}
function main()->natural{bind d to make() return d.a}"#,
                max,
            ),
            (
                r#"type Wide=natural where itself<=18446744073709551615
bundle Pair{right:Wide left:Wide}
function spin(p:Pair,b:bool)->Pair{
 if b{return p}
 start i at 0
 while i<3{set i to i+1}
 return Pair{left:p.right right:p.left}
}
function main()->natural{
 bind first to spin(Pair{left:18446744073709551615 right:2},false)
 bind second to spin(Pair{right:7 left:11},true)
 if second.left==11{return first.right} return 0
}"#,
                max,
            ),
        ] {
            build(&dir, &[("main.mai", case)], expected);
        }
        let bytes = build(
            &dir,
            &[(
                "main.mai",
                r#"type Value = natural where itself <= 18446744073709551615

bundle Pair {
    first: Value
    second: Value
}

function exchange(pair: Pair) -> Pair {
    return Pair {
        first: pair.second
        second: pair.first
    }
}

function twice(p:Pair)->Pair{return exchange(exchange(p))}
function main() -> natural {
    bind result to twice(Pair {
        first: 18446744073709551615
        second: 42
    })

    return result.first
}"#,
            )],
            max,
        );
        // Control verifies that image rebuilding itself preserves admission.
        assert_eq!(bytes, rewrite_rule6_artifact(&bytes, |_, _| {}));
        for fault in 0..14 {
            let bad = rewrite_rule6_artifact(&bytes, |code, layout| {
                assert_eq!(layout.len(), 3);
                let caller = &mut code[2];
                let calls: Vec<_> = caller
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &b)| (b == 0xe8).then_some(i))
                    .collect();
                let [a, b] = calls[..] else {
                    panic!("expected two nested calls")
                };
                assert_eq!(&caller[a + 5..a + 9], &[0x48, 0x8b, 0x44, 0x24]);
                match fault {
                    0 => layout[1].return_rep = Some("U8".to_string()),
                    1 => layout[2].frame_size -= 16,
                    2 => caller[a + 19] = caller[a + 9], // second read aliases first
                    3 => caller[b + 14] = caller[b + 24], // overlapping snapshots
                    4 => caller[a + 14] = layout[2].frame_size as u8,
                    5 => caller[b + 9] = caller[a + 14], // stale result window
                    6 => {
                        let delta = -(a as i32 + 5);
                        caller[a + 1..a + 5].copy_from_slice(&delta.to_le_bytes());
                    }
                    7 => caller[a + 9] += 1,
                    8 => caller[b + 5] = 0x40, // truncate a qword
                    9 => caller[b + 29] = caller[b + 24], // publish wrong nested field
                    _ => {
                        let callee = &mut code[1];
                        let stores: Vec<_> = callee
                            .windows(4)
                            .enumerate()
                            .filter_map(|(i, w)| (w == [0x48, 0x89, 0x44, 0x24]).then_some(i))
                            .collect();
                        let [x, y] = stores[..] else {
                            panic!("expected two publications")
                        };
                        match fault {
                            10 => callee[y + 4] = callee[x + 4],              // incomplete
                            11 => callee[y + 4] += 8, // unrelated caller local
                            12 => callee[x + 4] = layout[1].frame_size as u8, // saved PC
                            _ => callee[x + 4] += 1,
                        }
                    }
                }
            });
            assert_ne!(bad, bytes);
            reject(&dir, &bad)
        }
        for (old, new) in [
            ("\"Local\":3", "\"Local\":4"),
            ("\"Named\":\"Value\"", "\"Named\":\"Other\""),
            ("\"Slot\"", "\"Lost\""),
            ("-> Pair", "-> Fake"),
            ("18446744073709551615", "18446744073709551614"),
            (".first", ".other"),
        ] {
            reject(&dir, &change(&bytes, old, new))
        }
        fs::remove_dir_all(dir).unwrap()
    }

    #[test]
    fn one_execution_including_empty_and_unclaimed_results() {
        let dir = fixture("one");
        for fields in [1, 3, 12] {
            let declarations = (0..fields)
                .map(|i| format!("x{i}:natural "))
                .collect::<String>();
            let values = (0..fields)
                .map(|i| format!("x{i}:n+{i} "))
                .collect::<String>();
            let src=format!("bundle Data{{{declarations}}}
            function compute()->Data{{start n at 0 while n<100000{{set n to n+1}} return Data{{{values}}}}}
            function main()->natural{{bind d to compute() return d.x0}}");
            let bytes = build(&dir, &[("main.mai", &src)], 100000);
            assert_eq!(
                bytes,
                rewrite_rule6_artifact(&bytes, |code, layout| {
                    assert_eq!(layout.len(), 2);
                    assert_eq!(code[0].iter().filter(|&&b| b == 0xe8).count(), 1);
                })
            );
            // Replace the mandatory invocation, keeping its result loads.
            reject(
                &dir,
                &rewrite_rule6_artifact(&bytes, |code, _| {
                    let i = code[0].iter().position(|&b| b == 0xe8).unwrap();
                    code[0][i..i + 5].copy_from_slice(&[0xb8, 0, 0, 0, 0]);
                }),
            );
        }
        let empty="bundle Empty{} function make()->Empty{return Empty{}} function main()->natural{bind e to make() return 7}";
        let bytes = build(&dir, &[("main.mai", empty)], 7);
        reject(
            &dir,
            &rewrite_rule6_artifact(&bytes, |code, layout| {
                assert_eq!(layout.len(), 2);
                let i = code[0].iter().position(|&b| b == 0xe8).unwrap();
                code[0][i..i + 5].copy_from_slice(&[0xb8, 0, 0, 0, 0]);
            }),
        );
        let delayed="bundle P{x:natural y:bool} function work()->P{start a at true start b at true while a{set a to b set b to false} return P{x:9 y:b}} function main()->natural{return work().x}";
        let bytes = build(&dir, &[("main.mai", delayed)], 9);
        assert_eq!(bytes[bytes.len() - 64 + 15], 0xfd);
        build(&dir,&[("main.mai","bundle D{done:unit} function finish()->unit{return} function run()->D{return D{done:finish()}} function main()->natural{bind d to run() return 8}")],8);
        let source = dir.join("main.mai");
        let exe = dir.join("forever.exe");
        fs::write(&source, empty.replace("return Empty{}", "while true{}")).unwrap();
        let forge = env!("CARGO_BIN_EXE_forge");
        assert!(Command::new(forge)
            .arg("build")
            .arg(&source)
            .arg("-o")
            .arg(&exe)
            .status()
            .unwrap()
            .success());
        assert!(Command::new(forge)
            .arg("verify")
            .arg(&exe)
            .arg("--source")
            .arg(&source)
            .status()
            .unwrap()
            .success());
        fs::remove_file(source).unwrap();
        let out = Command::new(forge)
            .args(["--json", "verify"])
            .arg(&exe)
            .output()
            .unwrap();
        assert!(out.status.success());
        let record: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(record["entry_behavior"], "non-returning");
        assert_eq!(record["native_functions"], 2);
        let mut bad = fs::read(exe).unwrap();
        let end = bad.len() - 64;
        bad[end + 15] = 0xfd;
        let hash = Sha256::digest(&bad[..end + 32]);
        bad[end + 32..].copy_from_slice(&hash);
        reject(&dir, &bad);
        fs::remove_dir_all(dir).unwrap()
    }

    #[test]
    fn result_capacity_tags_and_live_snapshots() {
        let dir = fixture("windows");
        build(&dir,&[("main.mai","type N=natural where itself<=1000 bundle P{x:natural} function f(n:N)->P{if n<8{return P{x:n}} if n==12{return P{x:2}} return P{x:9}} function main()->natural{return f(3).x+f(12).x+f(45).x}")],14);
        let src="either T{Empty Ready{x:natural}} function make()->T{return T.Ready{x:6}} function main()->natural{bind first to make() bind second to make() if first==T.Ready && second==T.Ready{return first.x+second.x} return 0}";
        let bytes = build(&dir, &[("main.mai", src)], 12);
        for fault in 0..4 {
            let bad = rewrite_rule6_artifact(&bytes, |code, layout| {
                let entry = &mut code[0];
                let calls: Vec<_> = entry
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &b)| (b == 0xe8).then_some(i))
                    .collect();
                let [a, b] = calls[..] else {
                    panic!("expected two calls")
                };
                assert_eq!(&entry[a + 5..a + 9], &[0x0f, 0xb6, 0x44, 0x24]);
                match fault {
                    0 => {
                        // Keep prologue and epilogue consistent, allow only one cell.
                        let capacity = if cfg!(windows) { 40 } else { 8 };
                        layout[0].frame_size = capacity;
                        entry[3] = capacity as u8;
                        let end = entry.len();
                        entry[end - 2] = capacity as u8;
                    }
                    1 => entry[a + 9] += 8, // use payload as discriminator
                    2 => entry[b + 13] = entry[a + 13], // overwrite previous tag
                    _ => entry[b + 22] = entry[a + 22], // overwrite previous payload
                }
            });
            reject(&dir, &bad);
        }
        reject(&dir, &change(&bytes, "T.Ready", "T.Empty"));
        reject(&dir, &change(&bytes, "\"Read\"", "\"Lost\""));
        let mut bad = bytes.clone();
        let end = bad.len() - 64;
        bad[end + 15] = 0xfe; // returning body cannot claim divergence
        let hash = Sha256::digest(&bad[..end + 32]);
        bad[end + 32..].copy_from_slice(&hash);
        reject(&dir, &bad);
        build(&dir,&[("main.mai","type N=natural where itself<=9 bundle P{a:N b:N c:N d:N e:N f:N g:N h:N} function flip(p:P)->P{return P{a:p.h b:p.g c:p.f d:p.e e:p.d f:p.c g:p.b h:p.a}} function main()->natural{bind r to flip(P{a:1 b:2 c:3 d:4 e:5 f:6 g:7 h:8}) return r.a*10+r.h}")],81);
        fs::remove_dir_all(dir).unwrap()
    }

    #[test]
    fn project_identity_visibility_and_execution() {
        let dir = fixture("imports");
        let entry = r#"import helper

bundle Point {
    x: natural
    y: natural
}

function read() -> natural {
    bind point to Point {
        x: 9
        y: 3
    }

    return point.x
}

function main() -> natural {
    return helper.get() + read()
}"#;
        let helper = r#"export function get() -> natural {
    return 4
}"#;
        let bytes = build(&dir, &[("helper.mai", helper), ("main.mai", entry)], 4 + 9);
        for (old, new) in [
            (r#""names":["helper"]"#, r#""names":["absent"]"#),
            ("export function", "       function"),
            ("import helper", "import absent"),
            ("function get", "function put"),
            ("helper.get", "helper.put"),
        ] {
            reject(&dir, &change(&bytes, old, new))
        }
        let inside="import leaf type N=natural where itself<=99 bundle M{x:N} function wrap(n:N)->M{return M{x:n}} export function read(n:N)->natural{bind m to wrap(n) return leaf.get()+m.x}";
        let outer="import helper bundle M{x:natural} function main()->natural{bind m to M{x:helper.read(27)} return m.x}";
        for caller in [
            outer,
            "import helper function main()->natural{return helper.read(27)}",
        ] {
            build(
                &dir,
                &[
                    ("leaf.mai", helper),
                    ("helper.mai", inside),
                    ("main.mai", caller),
                ],
                27 + 4,
            );
        }
        build(&dir,&[("helper.mai","export function finish()->unit{return} export function ok()->bool{return true}"),
        ("main.mai","import helper bundle Data{done:unit ready:bool} function make()->Data{return Data{done:helper.finish() ready:helper.ok()}} function main()->natural{bind data to make() if data.ready{return 7} return 0}")],7);
        for (lib,main) in [
        ("function get()->natural{return 4}",entry),
        ("bundle M{x:natural} export function take(p:M)->natural{return p.x}","import helper function main()->natural{return helper.take(1)}"),
        ("bundle M{x:natural} export function make()->M{return M{x:1}}","import helper function main()->natural{return helper.make()}"),
        (helper,"bundle M{x:natural} function main()->natural{bind m to M{x:helper.get()} return m.x}"),
        ("type N=natural where itself<=5 export function read(n:N)->natural{return n}",outer),
        ("export function get()->natural ! {Disk}{return 4}",entry),
    ]{
        fs::write(dir.join("helper.mai"),lib).unwrap();
        fs::write(dir.join("main.mai"),main).unwrap();
        let out=Command::new(env!("CARGO_BIN_EXE_forge")).arg("build").arg(dir.join("main.mai")).arg("-o").arg(dir.join("invalid.exe")).output().unwrap();
        assert_eq!(out.status.code(),Some(1),"{lib} {main}");
        assert!(!dir.join("invalid.exe").exists());
    }
        fs::remove_dir_all(dir).unwrap()
    }
}

#[test]
fn composite_contracts_and_interfaces_coexist_with_scalar_code() {
    let post="type N=natural where itself<=10 bundle P{x:N y:N}where itself.x+itself.y==10 function relay(p:P)->P{return p}";
    forge("check",&format!("{post} function wrong(a:P,b:P)->P{{bind p to relay(a) bind q to relay(b) return P{{x:p.x y:q.y}}}}"),Some("from call contracts"));
    forge(
        "check",
        &format!("{post} function wrong(a:P)->P{{return P{{x:a.x y:a.x}}}}"),
        Some("proof"),
    );
    let active = "bundle P{x:natural} function read()->natural{bind p to P{x:9} return p.x}";
    forge("check",&format!("{active} linear resource R function pass(r:R)->R{{return r}} function other()->natural ! {{Disk}} {{return 8}}"),None);
    forge(
        "check",
        "either Flag{A B} linear resource R function pass(r:R)->R{return r}",
        None,
    );
    forge("check","linear resource R bundle P{x:natural} function take(p:P)->natural{return p.x} function bad()->natural{return take(7)}",Some("composite interface"));
    let dir = std::env::temp_dir().join(format!("mairon-mixed-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("helper.mai"),
        "bundle Unused{x:natural} export function get()->natural{return 4}",
    )
    .unwrap();
    let main = dir.join("main.mai");
    fs::write(
        &main,
        format!("import helper {active} function main()->natural{{return helper.get()+read()}}"),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_forge"))
        .arg("check")
        .arg(main)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn composites_reject_invalid_structure_and_stale_variants() {
    for (source,reason) in [
        ("bundle A{} bundle B{} function f()->A{return B{}}","nominal"),
        ("bundle A{} export function f()->A{return A{}}","unsupported export"),
        ("bundle A{x:natural} bundle B{x:natural} function f()->A{return B{x:0}}","nominal"),
        ("bundle A{x:natural y:natural} function f()->A{return A{x:1}}","missing"),
        ("bundle A{x:natural} function f()->A{return A{x:1 x:2}}","duplicate"),
        ("bundle A{x:natural} function f()->A{return A{y:1}}","unknown"),
        ("bundle A{x:A}","recursive"),
        ("bundle A{x:B} either B{Y{z:A}}","recursive"),
        ("bundle A{x:FileHandle}","copyable"),
        ("linear resource Socket bundle A{x:Socket}","copyable"),
        ("bundle A{x:Unseen<bool>}","identifier"),
        ("bundle A{x:bool} function f()->bool{bind a to A{x:Unseen(true)} return a.x}","unknown"),
        ("either T{A B} either U{A B} function f(t:T)->bool{return t==U.A}","unrelated"),
        ("either T{A B} function f(t:T)->bool{return t==T.Z}","unknown alternative"),
        ("either T{A B{x:natural}} function f()->T{return T.B}","missing"),
        ("either T{A B{x:natural}} function f(t:T)->natural{return t.x}","established alternative"),
        ("either T{A B{x:natural}} function f()->natural{start t at T.B{x:2} if t==T.B{set t to T.A return t.x} return 0}","inactive"),
        ("either T{A B} function f(t:T)->natural{if t==T.A{return 1}}","fallthrough"),
        ("bundle A{x:natural} function f(a:A)->natural{return a.x}","finite"),
        ("bundle A{x:natural} function main()->A{return A{x:1}}","entry"),
        ("type N=natural where itself<=4 bundle A{x:N} function f()->A{return A{x:5}}","5"),
        ("bundle A{x:integer y:integer}where itself.x<=itself.y function f()->A{return A{x:5 y:-1}}","contract"),
        ("bundle A{x:natural y:natural}where itself.x+itself.y==100 function f()->A{start a at A{x:100 y:0} set a.x to 90 return a}","100"),
        ("bundle A{x:natural} function f()->A{bind a to A{x:2} set a.x to 0 return a}","immutable"),
    ] {forge("check",source,Some(reason))}
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn native_composite_values_execute_and_replay_structural_evidence() {
    use sha2::{Digest, Sha256};
    let mut cases=vec![
(r#"bundle Allocation { available:natural allocated:natural } where itself.available + itself.allocated == 100
function main()->natural{start a at Allocation{allocated:0 available:100} bind prev to a set a to Allocation{available:a.available-10 allocated:a.allocated+10} return prev.available+a.allocated}"#.to_owned(),110),
(r#"type Size = natural where itself <= 100
either Shape {Square{side:Size} Rectangle{width:Size height:Size}}
function area(s:Shape)->natural{if s==Shape.Square {return s.side*s.side} else if s==Shape.Rectangle {return s.width*s.height}}
function main()->natural{bind r to Shape.Rectangle{height:5 width:10} return area(r)}"#.to_owned(),50),
(r#"bundle Pair {x:natural y:natural}
function main()->natural{start p at Pair{x:10 y:0} while p.x>0 { set p.x to p.x-1 set p.y to p.y+1 } return p.y}"#.to_owned(),10),
(r#"type Coord = integer where itself>=-1000 && itself<=1000
bundle Point{x:Coord y:Coord}
function origin()->Point{return Point{x:0 y:0}}
function horizontal(p:Point)->integer{return p.x}
function main()->integer{start p at origin() set p.x to -42 return horizontal(p)}"#.to_owned(),-42),
(r#"either Mode{ A B C D E }
bundle Data {m:Mode enabled:bool}
function main()->natural{start d at Data{m:Mode.A enabled:true} bind old to d set d.m to Mode.D if d == old { return 7 } return 42}"#.to_owned(),42),
(r#"either T { A B{v:natural} } function main()->natural{start x at T.A set x to T.B{v:12} if x==T.B && x.v>10 {return x.v} return 0}"#.to_owned(),12),
    (r#"type N=natural where itself<=30
    bundle Point {x:N y:N}
    either T {Absent Present {p:Point}}
    bundle Box {item:T flag:bool done:unit}
    function finish()->unit{return}
    function make(p:Point)->T{return T.Present{p:p}}
    function read(t:T)->natural{if t==T.Absent{return 0} return t.p.x}
    function main()->natural{
        start b at Box{done:finish() flag:true item:make(Point{y:3 x:12})}
        bind before to b
        if b.flag {set b.item.p.x to 14}
        if b==before{return 0}
        return read(b.item)+read(before.item)
    }"#.to_owned(),26),
    ("bundle C{i:natural n:natural} function main()->natural{start c at C{i:0 n:0} while c.i<3{start j at 0 while j<2{set c.n to c.n+3 set j to j+1} set c.i to c.i+1} return c.n}".to_owned(),18),
    (r#"bundle Allocation { available:natural allocated:natural } where itself.available + itself.allocated == 100
function main()->natural{start a at Allocation{allocated:0 available:100} while a.available>0 {set a to Allocation{available:a.available-1 allocated:a.allocated+1}} return a.allocated}"#.to_owned(),100),
    (r#"type N=natural where itself<=100 bundle P {x:N y:N}where itself.x+itself.y==100
function swap(p:P)->P {return P{x:p.y y:p.x}} function main()->natural{bind p to swap(P{x:30 y:70}) return p.x}"#.to_owned(),70),
    (r#"type N=natural where itself<=100 either T{None Some{x:N}} function f(t:T)->natural{if t==T.Some && t.x>0{return 10/t.x} return 0} function main()->natural{return f(T.None)}"#.to_owned(),0),
    (r#"either T {A B C} function f(t:T)->natural{if t==T.A{return 1} if t==T.B{return 2} if t==T.C{return 3}} function main()->natural{return f(T.C)}"#.to_owned(),3),
    (r#"type Positive=natural where itself>=1 && itself<=20
    either Measurement{Missing Reading{n:Positive}}
    function read(m:Measurement)->natural{if m==Measurement.Missing{return 0}return m.n}
    function main()->natural{return read(Measurement.Missing)}"#.to_owned(),0),
    ("either T{A B} function main()->natural{bind t to T.A if t==T.A{return 10} return 0}".to_owned(),10),
    ("bundle P{x:natural y:natural} function main()->natural{start p at P{x:5 y:8}set p to P{x:p.y y:p.x}return p.x*10+p.y}".to_owned(),85),
    (r#"either Flag {Red Green} bundle C{light:Flag step:natural}function main()->natural{start c at C{light:Flag.Red step:0}while c.step<6{set c.step to c.step+1 if c.light==Flag.Red{set c.light to Flag.Green}else{set c.light to Flag.Red}}if c.light==Flag.Red{return c.step}return 0}"#.to_owned(),6),
    (r#"either T{A B} function main()->natural{start t at T.A while t==T.A{set t to T.B} if t==T.B{return 1}return 0}"#.to_owned(),1),
    (r#"either Choice{A B{n:natural}}
    function choose(b:bool)->Choice{if b{return Choice.A}else{return Choice.B{n:19}}}
    function main()->natural{bind x to choose(false) if x==Choice.A{return 1} return x.n}"#.to_owned(),19)
    ];
    cases.extend([
        (
            r#"type Amount = natural where itself <= 100

bundle Allocation {
    available: Amount
    allocated: Amount
} where itself.available + itself.allocated == 100

function distribute(amount: Amount) -> Allocation {
    start allocation at Allocation {
        available: 100
        allocated: 0
    }

    while allocation.allocated < amount {
        set allocation to Allocation {
            available: allocation.available - 1
            allocated: allocation.allocated + 1
        }
    }

    return allocation
}

function main() -> natural {
    bind allocation to distribute(30)
    return allocation.allocated
}"#
            .to_owned(),
            30,
        ),
        (
            r#"type Capacity = natural where itself <= 100

bundle Allocation {
    available: Capacity
    allocated: Capacity
} where itself.available + itself.allocated == 100

either AllocationOutcome {
    Allocated {
        allocation: Allocation
    }

    InsufficientCapacity {
        available: Capacity
    }
}

function allocate(
    current: Allocation,
    requested: Capacity
) -> AllocationOutcome {
    if requested <= current.available {
        return AllocationOutcome.Allocated {
            allocation: Allocation {
                available: current.available - requested
                allocated: current.allocated + requested
            }
        }
    }

    return AllocationOutcome.InsufficientCapacity {
        available: current.available
    }
}

function main() -> natural {
    bind initial to Allocation {
        available: 100
        allocated: 0
    }

    bind outcome to allocate(initial, 30)

    if outcome == AllocationOutcome.Allocated {
        return outcome.allocation.allocated
    }

    return 0
}"#
            .to_owned(),
            30,
        ),
        (
            r#"type Capacity = natural where itself <= 100

bundle Allocation {
    available: Capacity
    allocated: Capacity
} where itself.available + itself.allocated == 100

either AllocationOutcome {
    Allocated {
        allocation: Allocation
    }

    InsufficientCapacity {
        available: Capacity
    }
}

function allocate(
    current: Allocation,
    requested: Capacity
) -> AllocationOutcome {
    if requested <= current.available {
        return AllocationOutcome.Allocated {
            allocation: Allocation {
                available: current.available - requested
                allocated: current.allocated + requested
            }
        }
    }

    return AllocationOutcome.InsufficientCapacity {
        available: current.available
    }
}

function main() -> natural {
    bind initial to Allocation {
        available: 25
        allocated: 75
    }

    bind outcome to allocate(initial, 30)

    if outcome == AllocationOutcome.Allocated {
        return outcome.allocation.allocated
    }

    return outcome.available
}"#
            .to_owned(),
            25,
        ),
        (
            r#"type Capacity = natural where itself <= 100

bundle Allocation {
    allocated: Capacity
    available: Capacity
} where 100 == itself.allocated + itself.available

either AllocationOutcome {
    Allocated {
        allocation: Allocation
    }

    InsufficientCapacity {
        available: Capacity
    }
}

function allocate(
    current: Allocation,
    requested: Capacity
) -> AllocationOutcome {
    if current.available >= requested {
        return AllocationOutcome.Allocated {
            allocation: Allocation {
                available: current.available - requested
                allocated: requested + current.allocated
            }
        }
    }

    return AllocationOutcome.InsufficientCapacity {
        available: current.available
    }
}

function main() -> natural {
    bind initial to Allocation {
        available: 34
        allocated: 66
    }

    bind outcome to allocate(initial, 30)

    if outcome == AllocationOutcome.Allocated {
        return outcome.allocation.allocated
    }

    return 0
}"#
            .to_owned(),
            96,
        ),
        (
            r#"type N=natural where itself<=20
bundle Pair{x:N y:N}
either Choice{Absent Present{p:Pair}}
bundle Wrap{c:Choice ok:bool}
function make(b:bool)->Wrap{
 if b{return Wrap{ok:false c:Choice.Absent}}
 start i at 0
 while i<3{
  start j at 0
  while j<2{set j to j+1 if j==1{continue} if j==2{break}}
  set i to i+1
 }
 return Wrap{c:Choice.Present{p:Pair{x:i y:7}} ok:true}
}
function main()->natural{
 bind first to make(true)
 bind second to make(false)
 if first.c==Choice.Absent && second.c==Choice.Present{return second.c.p.x+second.c.p.y}
 return 0
}"#
            .to_owned(),
            10,
        ),
        (
            r#"type N=natural where itself<=10 bundle P{x:N y:N}
function flip(p:P,b:bool)->P{
 start r at p
 if b{set r to P{y:p.x x:p.y}}else{if p.x==2{return p}}
 return r
}
function main()->natural{
 bind a to flip(P{x:3 y:5},true)
 bind b to flip(a,true)
 return b.x*10+a.x
}"#
            .to_owned(),
            35,
        ),
    ]);
    cases.push(("bundle P{x:bool} function partial(b:bool)->P{if b{while true{}}else{return P{x:true}}} function main()->natural{bind p to partial(false) if p.x{return 1} return 0}".to_owned(),1));
    cases.push((
        r#"type N=natural where itself<=10
bundle P{x:N y:N}where itself.x+itself.y==10
function relay(p:P)->P{return p}
function swap(p:P)->P{bind q to relay(p) return P{x:q.y y:q.x}}
function main()->natural{bind old to P{x:2 y:8} bind new to swap(old) return new.x+old.x}"#
            .to_owned(),
        10,
    ));
    for k in [2, 3, 7, 17] {
        let tags = (0..k).map(|i| format!("V{i} ")).collect::<String>();
        let fields = if k % 2 == 0 {
            format!("n{k}:natural light:Light")
        } else {
            format!("light:Light n{k}:natural")
        };
        let expr = if k % 2 == 0 {
            format!("p.n{k} + {k}")
        } else {
            format!("{k} + p.n{k}")
        };
        cases.push((
            format!(
                "either Light{{{tags}}} bundle Item{{{fields}}}
            function main()->natural{{start p at Item{{light:Light.V0 n{k}:1}}
            set p.n{k} to {expr} set p.light to Light.V{}
            if p.light==Light.V0{{return 0}} return p.n{k}*{k}}}",
                k - 1
            ),
            k * (1 + k),
        ));
    }
    let dir = std::env::temp_dir().join(format!("forge-composites-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let binary = env!("CARGO_BIN_EXE_forge");
    let source = dir.join("main.mai");
    for (index, (program, expected)) in cases.iter().enumerate() {
        let image = dir.join(format!("app{index}{}", std::env::consts::EXE_SUFFIX));
        fs::write(&source, program).unwrap();
        let build = Command::new(binary)
            .arg("build")
            .arg(&source)
            .arg("-o")
            .arg(&image)
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{program}\n{}",
            String::from_utf8_lossy(&build.stderr)
        );
        for assisted in [true, false] {
            let mut verify = Command::new(binary);
            verify.args(["--json", "verify"]).arg(&image);
            if assisted {
                verify.arg("--source").arg(&source);
            } else {
                fs::remove_file(&source).unwrap();
            }
            let out = verify.output().unwrap();
            assert!(
                out.status.success(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            let record: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(record["function_correspondence"], "universal-symbolic-v10");
        }
        let run = Command::new(&image).output().unwrap();
        assert!(run.status.success());
        assert_eq!(
            String::from_utf8_lossy(&run.stdout).trim(),
            expected.to_string()
        );
        if index == 1 {
            let original = fs::read(&image).unwrap();
            let header = original.len() - 64;
            assert_eq!(&original[header + 8..header + 12], &[19, 12, 6, 6]);
            let len =
                u64::from_le_bytes(original[header + 24..header + 32].try_into().unwrap()) as usize;
            let proof = len.next_multiple_of(4096);
            let layout =
                u32::from_le_bytes(original[proof + 64..proof + 68].try_into().unwrap()) as usize;
            let start = proof + 68 + layout;
            assert_eq!(&original[start..start + 2], b"C7");
            let tag = start
                + original[start..]
                    .windows(6)
                    .position(|w| w == b"Square")
                    .unwrap();
            for offset in [header + 8, start + 2, tag, proof + 68, len - 1] {
                let mut bytes = original.clone();
                bytes[offset] ^= 1;
                let digest = Sha256::digest(&bytes[..header + 32]);
                bytes[header + 32..].copy_from_slice(&digest);
                let bad = dir.join("invalid");
                fs::write(&bad, bytes).unwrap();
                assert!(!Command::new(binary)
                    .arg("verify")
                    .arg(&bad)
                    .output()
                    .unwrap()
                    .status
                    .success());
            }
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
fn composite_replay_checks_rehashed_native_cells_and_loop_induction() {
    use sha2::{Digest, Sha256};
    let dir = std::env::temp_dir().join(format!("forge-composite-replay-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let source = dir.join("main.mai");
    let image = dir.join(format!("app{}", std::env::consts::EXE_SUFFIX));
    fs::write(
        &source,
        r#"
        either Flag { Red Green }
        bundle Counter { light: Flag step: natural }
        function main() -> natural {
            start c at Counter { light: Flag.Red step: 1 }
            while c.step < 6 {
                set c.step to c.step + 1
                if c.light == Flag.Red { set c.light to Flag.Green }
                else { set c.light to Flag.Red }
            }
            if c.light == Flag.Red { return c.step }
            return 0
        }
    "#,
    )
    .unwrap();
    let forge = env!("CARGO_BIN_EXE_forge");
    let build = Command::new(forge)
        .arg("build")
        .arg(&source)
        .arg("-o")
        .arg(&image)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    fs::remove_file(source).unwrap();
    let bytes = fs::read(image).unwrap();
    let footer = bytes.len() - 64;
    let read32 =
        |offset: usize| u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap()) as usize;
    let proof = read32(footer + 24).next_multiple_of(4096);
    let subject = proof + 68 + read32(proof + 64);
    let core = subject + 6 + read32(subject + 2);
    let invalid = dir.join("invalid.bin");
    // All corrupt fixtures go exclusively to the verifier. Recompute both
    // digests to exercise the proof rules behind the integrity checks.
    let reject = |mut changed: Vec<u8>| {
        let changed_at = bytes
            .iter()
            .zip(&changed)
            .position(|(a, b)| a != b)
            .unwrap();
        let mut h = Sha256::new();
        h.update(b"mairon-semantic-program-v12");
        h.update(&changed[subject..footer]);
        changed[proof + 32..proof + 64].copy_from_slice(&h.finalize());
        let hash = Sha256::digest(&changed[..footer + 32]);
        changed[footer + 32..].copy_from_slice(&hash);
        fs::write(&invalid, changed).unwrap();
        let out = Command::new(forge)
            .arg("verify")
            .arg(&invalid)
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(1),
            "expected rejection of changed byte {changed_at}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    };
    let locate = |start: usize, end: usize, needle: &[u8]| {
        start
            + bytes[start..end]
                .windows(needle.len())
                .position(|w| w == needle)
                .unwrap()
    };
    let leaf = if cfg!(windows) { 1024 } else { 8192 };
    let end = leaf + read32(if cfg!(windows) { 0x1b8 } else { 208 });
    // Keep every scalar operation, proof and instruction intact. Change
    // only the well-formed nominal input and rehash both evidence layers.
    for (old, new) in [
        ("step: 1", "step: 2"),
        ("step < 6", "step < 5"),
        ("step + 1", "step + 2"),
    ] {
        let at = locate(subject + 6, core, old.as_bytes());
        let mut changed = bytes.clone();
        changed[at..at + new.len()].copy_from_slice(new.as_bytes());
        reject(changed);
    }
    for prefix in [
        &[0x0f, 0xb6, 0x44, 0x24][..], // field reload displacement
        &[0x85, 0xc0, 0x0f, 0x84],     // branch destination
        &[0x48, 0x39, 0xc8, 0x0f],     // guard comparison
    ] {
        let mut changed = bytes.clone();
        changed[locate(leaf, end, prefix) + prefix.len()] ^= 1;
        reject(changed);
    }
    for (old, new) in [
        (r#""hi":6"#, r#""hi":0"#),
        (r#""bound":0"#, r#""bound":1"#),
        (r#""Constant":1"#, r#""Constant":0"#),
        (r#""LessEqual",1"#, r#""LessEqual",0"#),
        ("Inductive", "InductivX"),
    ] {
        let at = locate(core, footer, old.as_bytes());
        let mut changed = bytes.clone();
        changed[at..at + old.len()].copy_from_slice(new.as_bytes());
        reject(changed);
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn arrays_replay_order_bounds_and_contracts() {
    for s in [
        "type Exact = natural where itself == 46 function main()->Exact {bind values to [10, 4*5, 30+3] bind count to values.length bind first to values[0] return first + values[2] + count}",
        "function flags()->bool {bind values:Array<bool,2> to [true,false] return values[1]}",
        "function f()->bool {bind values to [true] return values[0]}",
        "function f()->integer {bind signed:Array<integer,2> to [-5,2] return signed[0] / signed[1]}",
        "type Percentage = natural where itself <= 100 function f()->Percentage {bind p:Array<Percentage,3> to [10,20,30] bind copy to [p[1],p[0]] return copy[1]}",
        "type Zero = natural where itself == 0 function f()->Zero {bind empty:Array<natural,0> to [] return empty.length}",
        "type Wide = integer where itself >= -170141183460469231731687303715884105727 && itself <= 170141183460469231731687303715884105727 function f()->natural { bind a:Array<Wide,0> to [] return a.length }",
        "function f()->natural {bind Array to [7,7] bind length to Array[1] return length}",
        "bundle Record { length:natural } function main()->natural {bind r to Record {length:2} return r.length}",
    ]{
        forge("check",s,None);
    }
    let body = "function main()->natural {bind a to [1] return a[0]}";
    forge("parse", body, None);
    forge("check", body, None);
}

#[test]
fn arrays_reject_invalid_or_unproved_sources() {
    for (bindings, reason) in [
        ("bind a:Array<natural,3> to [1,2]", "differs"),
        ("bind a to [1,true]", "incompatible"),
        ("bind a:Array<P,1> to [101]", "violates"),
        ("bind a to []", "explicit Array"),
        ("bind a to [1] bind x to a[-1]", "nonnegative"),
        ("bind a to [1] bind x to a[1]", "outside length"),
        ("bind a to [1] bind x to a[2]", "outside length"),
        (
            "bind a:Array<bool,0> to [] bind x to a[0]",
            "outside length",
        ),
        ("bind a to [1] bind x to a[true]", "public whole number"),
        ("bind i to 1 bind a to [1] bind x to a[i]", "outside length"),
        ("bind a:Array<bool,-1> to []", "decimal array length"),
        ("bind a:Array<bool,1.0> to []", "decimal array length"),
        (
            "bind a:Array<bool,340282366920938463463374607431768211456> to []",
            "capacity",
        ),
        ("bind a:Array<bool,18446744073709551615> to []", "differs"),
        ("bind a:Array<Array<bool,0>,1> to [[true]]", "differs"),
        ("bind a:Array<FileHandle,0> to []", "public scalar"),
        ("bind a to [Unseen(1)]", "public scalar"),
        ("bind a to [1] bind b to a set b[0] to 2", "immutable"),
        ("bind a to [1] set a to [2]", "immutable"),
        ("bind a to [1 / 0]", "zero"),
        ("bind p:P to 1 bind q:Q to 1 bind a to [p,q]", "identity"),
    ] {
        forge("check",&format!("type P = natural where itself <= 100 type Q = natural where itself <= 100 function main()->natural {{ {bindings} return 0 }}"),Some(reason));
    }
    let deep = format!(
        "function main()->natural {{bind a:{}bool{} to [] return 0}}",
        "Array<".repeat(80),
        ",0>".repeat(80)
    );
    forge("check", &deep, Some("nesting"));
    let wide = format!(
        "function main()->natural {{bind a to [{}0] return a.length}}",
        "0,".repeat(16_383)
    );
    forge(
        "check",
        &wide,
        Some("array proof expansion budget exhausted"),
    );
}

#[test]
fn returned_bundle_predicates_reject_mixed_roots_and_invalid_changes() {
    let same_row = "type Total=natural where itself==100
        bundle P{x:natural y:natural}where itself.x+itself.y==100
        function make<T>(unused:T,flag:bool)->P{
            if flag{return P{x:70 y:30}}return P{x:20 y:80}
        }
        function main()->Total{
            bind a to [1] bind p to make(7,true) bind q to make(7,false)
            if p.x<=100{if q.y<=100{return p.x+q.y}}return 100
        }";
    let error = rejected_array_json("check", same_row);
    assert_eq!(error["code"], "F1105");
    assert_eq!(error["details"]["obligation"], "refinement");
    let excluded = "type N=natural where itself<=1000 && itself!=5
        bundle P{x:N y:natural}where itself.x+itself.y==100
        function make()->P{return P{x:5 y:95}}
        function main()->natural{bind a to [1] bind p to make() return p.x+p.y}";
    let error = rejected_array_json("check", excluded);
    assert_eq!(error["code"], "F1104");
    assert!(error["message"]
        .as_str()
        .unwrap()
        .contains("violates itself != 5"));
    let prefix = "type Total=natural where itself==100
        bundle P{x:natural y:natural}where itself.x+itself.y==100
        function make(flag:bool)->P{if flag{return P{x:70 y:30}}return P{x:20 y:80}}
        function pair()->Array<P,2>{return [make(true),make(false)]}";
    let output = std::env::temp_dir().join(format!("invalid-predicate-{}", std::process::id()));
    fs::create_dir(&output).unwrap();
    let input = output.join("main.mai");
    let exe = output.join(format!("rejected{}", std::env::consts::EXE_SUFFIX));
    for (body, reason) in [
        (
            "bind p to make(true) bind q to make(false) return p.x+q.y",
            "cannot establish arithmetic safety from call contracts",
        ),
        // Bound each operand explicitly to isolate the return refinement
        // from the separate source-level arithmetic safety obligation.
        (
            "bind p to make(true) bind q to make(false)
          if p.x<=100{if q.y<=100{return p.x+q.y}} return 100",
            "cannot establish refinement 'Total' from call contracts",
        ),
        (
            "bind xs to pair() if xs[0].x<=100{if xs[1].y<=100{return xs[0].x+xs[1].y}} return 100",
            "cannot establish refinement 'Total' from call contracts",
        ),
        (
            "bind p to P{x:70 y:31} return 100",
            "cannot establish aggregate bundle predicate",
        ),
        (
            "start p at make(true) set p.x to 99 return 100",
            "cannot assign to 'p' because cannot establish aggregate bundle predicate",
        ),
        (
            "start p at make(true) set p to P{x:70 y:31} return 100",
            "cannot assign to 'p' because cannot establish aggregate bundle predicate",
        ),
    ] {
        let source = format!("{prefix} function main()->Total{{bind a to [1] {body}}}");
        let check = rejected_array_json("check", &source);
        fs::write(&input, &source).unwrap();
        let build = Command::new(env!("CARGO_BIN_EXE_forge"))
            .args(["--json", "build"])
            .arg(&input)
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap();
        assert_eq!(build.status.code(), Some(1));
        assert!(!exe.exists());
        for diagnostic in [check, serde_json::from_slice(&build.stderr).unwrap()] {
            assert_eq!(diagnostic["code"], "F1105", "{body} {diagnostic}");
            assert!(
                diagnostic["message"].as_str().unwrap().contains(reason),
                "{body} {diagnostic}"
            );
        }
    }
    fs::remove_dir_all(output).unwrap();
}

#[test]
fn aggregate_contract_transport() {
    let prefix="type S=natural where itself<=100 type Total=natural where itself==100 bundle P{x:S y:S}where itself.x+itself.y==100";
    for body in [
        "function f(a:Array<P,2>)->Total{return a[0].x+a[0].y}",
        "function relay(p:P)->P{return p} function f(a:Array<P,2>)->Total{bind p to relay(a[0]) return p.x+p.y}",
        "function f(a:Array<Array<P,2>,2>)->Total{start b at a bind old to b[1] set b[1][0] to P{x:30 y:70} return old[0].x+old[0].y}",
        "function f(a:Array<P,2>,flag:bool)->Total{start p at a[0] if flag {set p to a[1]} return p.x+p.y}",
        "function f(a:Array<P,2>)->Total{start b at a set b[0] to P{x:b[0].y y:b[0].x} return b[0].x+b[0].y}",
        "function f(a:Array<P,2>)->Total{start i at 0 while i<a.length {bind t:Total to a[i].x+a[i].y set i to i+1} return 100}",
        "type Both=natural where itself==200 function f(a:Array<P,2>)->Both{start i at 0 start total at 0 while i<a.length {set total to total+(a[i].x+a[i].y) set i to i+1} return total}",
        "bundle Bounds{lo:S hi:S}where itself.lo<=itself.hi function f(a:Array<Bounds,1>)->S{return a[0].hi-a[0].lo}",
        "either E<T>{A B{x:T}} function f(a:Array<E<S>,1>)->S{if a[0]==E<S>.A{return 0} return a[0].x}",
        "bundle Pair<T>{x:T y:T}where itself.x+itself.y==100 function f(a:Array<Pair<S>,1>)->Total{return a[0].x+a[0].y}",
        "either E{A B{x:S}} function f(a:Array<E,1>)->S{if a[0]==E.A{return 0} return a[0].x}",
        "either E{A B C{x:S}} function f(a:Array<E,1>)->S{if a[0]==E.A{return 0} if a[0]==E.B{return 1} return a[0].x}",
    ]{eprintln!("{body}");forge("check",&format!("{prefix} {body}"),None);}
    for body in [
        "function f(a:Array<P,2>)->Total{return a[0].x+a[1].y}",
        "function f(a:Array<P,2>)->Total{start b at a set b[0].x to 50 return b[0].x+b[0].y}",
        "function f(a:Array<P,2>)->Total{start b at a bind old to b set b[0] to P{x:30 y:70} return old[0].x+b[0].y}",
        "either E{A B C{x:S}} function f(a:Array<E,1>)->S{if a[0]==E.A{return 0} return a[0].x}",
    ]{rejected_array_json("check",&format!("{prefix} {body}"));}
}

#[test]
fn aggregate_requirement_reporting_and_import_boundaries() {
    let dir = std::env::temp_dir().join(format!("forge-template-import-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let lib = dir.join("lib.mai");
    fs::write(&entry, "import lib function main()->natural{return 0}").unwrap();
    let run = |cmd: &str, path: &std::path::Path| {
        Command::new(env!("CARGO_BIN_EXE_forge"))
            .arg(cmd)
            .arg(path)
            .output()
            .unwrap()
    };
    let ordinary = "type A=natural where itself<=9 type B=natural where itself<=9
        function make<T>()->T{return 1}
        function local()->natural{bind a:A to make() bind b:B to make() return a+b}";
    fs::write(&lib, ordinary).unwrap();
    let result = run("check", &entry);
    assert!(result.status.success(), "{:?}", result.stderr);
    fs::write(
        &lib,
        format!("{ordinary} function invalid<T>(v:T)->bool{{return missing(v)}}"),
    )
    .unwrap();
    assert!(!run("check", &entry).status.success());
    fs::write(
        &lib,
        format!("{ordinary} function first<T>(v:Array<T,1>)->T{{return v[0]}}"),
    )
    .unwrap();
    let parsed = run("parse", &lib);
    assert!(parsed.status.success());
    let output = String::from_utf8(parsed.stdout).unwrap();
    let (_, requirements) = output.split_once("requirements_v1").unwrap();
    assert!(requirements.contains("Select") && requirements.contains("Literal"));
    assert!(run("check", &lib).status.success());
    let result = run("check", &entry);
    assert!(result.status.success(), "{:?}", result.stderr);
    fs::write(
        &lib,
        format!("{ordinary} export function first<T>(v:Array<T,1>)->T{{return v[0]}}"),
    )
    .unwrap();
    let result = run("check", &entry);
    assert!(!result.status.success());
    assert!(
        String::from_utf8_lossy(&result.stderr).contains("generic functions cannot be exported")
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn unused_array_initializers_require_context_or_exact_identity() {
    let module = |body: &str| {
        format!(
            "type A=natural where itself<=10 type B=natural where itself<=10
         bundle Box<V>{{v:V}} bundle Other<V>{{v:V}}
         function unused<T>(x:T,a:A,b:B)->T{{{body} return x}}
         function main()->natural{{bind xs to [1] return xs[0]}}"
        )
    };
    for body in [
        "bind empty:Array<T,0> to []",
        "bind rows:Array<Array<T,0>,2> to [[],[]]",
        "bind samples to [a,a]",
        "bind samples to [x,x]",
        "bind samples to [x,a]",
        "bind samples to [[1,2],[3,4]]",
        "bind samples:Array<integer,2> to [1,-1]",
        "bind samples to [Box<T>{v:x},Box<T>{v:x}]",
    ] {
        forge("check", &module(body), None);
    }
    for (body, message) in [
        ("bind empty to []", "explicit Array"),
        ("bind rows to [[],[]]", "explicit Array"),
        ("bind rows:Array<Array<T,1>,1> to [[]]", "array length"),
        ("bind samples to [a,b]", "element identity"),
        ("bind samples to [x,a,b]", "element identity"),
        ("bind samples to [1,a]", "element identity"),
        ("start n at 1 bind samples to [n,a]", "element identity"),
        ("bind samples to [1,-1]", "element identity"),
        ("bind samples to [[a],[b]]", "element identity"),
        ("bind samples to [[a],[a,a]]", "array length"),
        ("bind samples to [Box<A>{v:a},Box<B>{v:b}]", "identity"),
        ("bind samples to [Box<A>{v:a},Other<A>{v:a}]", "composite"),
    ] {
        forge("check", &module(body), Some(message));
    }
}

#[test]
fn declaration_call_anchors_agree_with_specialization() {
    for reversed in [false, true] {
        for nested in [false, true] {
            let shape = if nested {
                "Array<Array<T,1>,1>"
            } else {
                "Array<T,1>"
            };
            let params = if reversed {
                format!("fallback:T,values:{shape}")
            } else {
                format!("values:{shape},fallback:T")
            };
            for (element, fallback, valid) in [
                ("1", "a", false),
                ("make()", "a", false),
                ("a", "a", true),
                ("a", "make()", true),
            ] {
                let list = if nested {
                    format!("[[{element}]]")
                } else {
                    format!("[{element}]")
                };
                let args = if reversed {
                    format!("{fallback},{list}")
                } else {
                    format!("{list},{fallback}")
                };
                for result in ["values[0]", "unused(true,1)"] {
                    let source = format!(
                        "type A=natural where itself<=10
                        function make<V>()->V{{return 1}}
                        function select<T>({params})->T{{return fallback}}
                        function unused<U>(x:U,a:A)->A{{return select({args})}}
                        function main()->natural{{bind values to [1] return {result}}}"
                    );
                    if valid {
                        forge("check", &source, None);
                    } else {
                        let error = rejected_array_json("check", &source);
                        assert_eq!(
                            error["details"]["requirement_chain"],
                            serde_json::json!(["unused"]),
                            "{error}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn nested_call_waits_for_all_argument_identities() {
    for args in ["make(),b", "b,make()", "relay(make()),b", "b,relay(make())"] {
        for result in ["values[0]", "unused(true,1)"] {
            for literal in [7, 10] {
                let source = format!(
                    "type A=natural where itself<=10 type B=natural where itself<=9
                    function make<V>()->V{{return {literal}}}
                    function relay<V>(v:V)->V{{return v}}
                    function select<T>(a:T,b:T)->T{{return b}}
                    function unused<U>(x:U,b:B)->A{{return select({args})}}
                    function main()->natural{{bind values to [1] return {result}}}"
                );
                if literal == 7 {
                    forge("check", &source, None);
                } else {
                    let error = rejected_array_json("check", &source);
                    assert_eq!(
                        error["details"]["requirement_chain"],
                        serde_json::json!(["unused", "make"]),
                        "{error}"
                    );
                }
            }
        }
    }
}

#[test]
fn unused_wrappers_replay_contextual_substitutions() {
    let module = |body: &str| {
        format!(
            "type Small=natural where itself<=10
         function make<T>(v:T)->T{{return 1}}
         function unused<U>(x:U)->Small{{{body}}}
         function main()->natural{{bind a to [1] return a[0]}}"
        )
    };
    forge(
        "check",
        &module("return make(20)"),
        Some("literal violates"),
    );
    forge("check", &module("bind n to 20 return make(n)"), None);
    forge("check", &module("return make(10+10)"), None);
    forge("check", &module("return make(x)"), None);
    for (result, call) in [
        ("Small", "make()"),
        ("Small", "relay()"),
        ("Array<Small,1>", "[make()]"),
        ("Small", "accept(make())"),
        ("Small", "take(x,make())"),
        ("Array<Small,1>", "wrap()"),
        ("Box<Small>", "boxed()"),
    ] {
        for n in [10, 20] {
            let source = format!(
                "type Small=natural where itself<=10
                bundle Box<T>{{v:T}}
                function make<T>()->T{{return {n}}}
                function relay<V>()->V{{return make()}}
                function wrap<V>()->Array<V,1>{{return [make()]}}
                function boxed<V>()->Box<V>{{return Box<V>{{v:make()}}}}
                function accept(v:Small)->Small{{return v}}
                function take<W>(w:W,v:Small)->Small{{return v}}
                function unused<U>(x:U)->{result}{{return {call}}}
                function main()->natural{{bind a to [1] return a[0]}}"
            );
            if n == 10 {
                forge("check", &source, None);
            } else {
                let error = rejected_array_json("check", &source);
                let chain = &error["details"]["requirement_chain"];
                assert_eq!(chain[0], "unused", "{error}");
                assert_eq!(chain.as_array().unwrap().last().unwrap(), "make");
            }
        }
    }
}

#[test]
fn array_template_requirements() {
    for decl in [
        "function unused<T>(x:T)->T{return x}",
        "function first<T>(a:Array<T,2>)->T{return a[0]}",
        "bundle Box<T>{v:Array<T,2>} function first<T>(b:Box<T>)->T{return b.v[0]}",
        "either E<T>{Empty Some{x:T}} function first<T>(a:Array<E<T>,1>,fallback:T)->T{if a[0]==E<T>.Some{return a[0].x} return fallback}",
        "function first<T>(a:Array<Array<T,2>,2>)->T{return a[1][0]}",
        "function make<T>()->T{return 1} type A=natural where itself<=10 type B=natural where itself<=10 function g()->natural{bind a:A to make() bind b:B to make() return a+b}",
    ]{eprintln!("{decl}");forge("check",&format!("{decl} function main()->natural{{bind a to [1] return a[0]}}"),None);}
    for decl in [
        "function bad<T>(x:T)->T{return missing(x)}",
        "function bad<T>(x:Array<T,1>)->T{return x[false]}",
        "function bad<T>(x:Array<T,1>)->T{return x[1]}",
        "type S=natural where itself<=10 function bad<T>(x:T)->Array<S,2>{return [20,1]}",
        "function add<T>(x:T)->T{return x+x} function wrap<U>(x:U)->bool{return add(true)}",
        "bundle Span<T>{a:T b:T}where itself.a<=itself.b function bad<T>(x:T,s:Span<bool>)->T{return x}",
    ]{rejected_array_json("check",&format!("{decl} function main()->natural{{bind a to [1] return a[0]}}"));}
}

#[test]
fn array_enclosing_contracts() {
    let prefix="type S=natural where itself<=100 bundle P{x:S y:S}where itself.x+itself.y==100 function f()->S {start a at [P{x:1 y:99}]";
    forge(
        "check",
        &format!("{prefix} set a[0] to P{{x:2 y:98}} set a[0].y to 98 return a[0].x}}"),
        None,
    );
    for bad in ["set a[0].x to 2", "set a[0] to P{x:2 y:99}"] {
        forge(
            "check",
            &format!("{prefix} {bad} return a[0].x}}"),
            Some("predicate"),
        );
    }
}
#[test]
fn arrays_of_nominal_values() {
    let prefix="type S=natural where itself<=100 type Two=natural where itself==2 bundle Item {x:S y:S} bundle Row {a:Array<S,2>} either Opt {Some {data:Array<S,2>} Empty}";
    for f in [
        "function f()->Two {start a at [Item{x:1 y:2}] bind old to a set a[0].y to 9 return old[0].y}",
        "function f()->Two {start a at [Item{x:1 y:1}] set a[0].y to 2 return a[0].y}",
        "function f()->Two {start row at Row{a:[1,2]} set row.a[0] to 5 return row.a[1]}",
        "function f(a:Array<Item,2>)->S {start i at 0 start x at 0 while i<a.length {set x to x+a[i].y set i to i+1} return x/2}",
        "function f(a:Array<Opt,2>)->S {if a[0]==Opt.Some {return a[0].data[1]} return 0}",
        "function f()->Two {bind a to [Opt.Some{data:[1,2]},Opt.Empty] return a[0].data[1]}",
        "function copy(a:Row)->Row {return a} function main()->S {bind b to copy(Row{a:[2,3]}) return b.a[0]}",
    ]{eprintln!("{f}");forge("check",&format!("{prefix} {f}"),None)}
    for f in [
        "function f(a:Array<Opt,2>)->S {return a[0].data[1]}",
        "function f()->S {start a at [Item{x:1 y:2}] set a[0].y to 101 return 0}",
        "function f()->S {bind row to Row{a:[1,2]} return row.a[2]}",
        "bundle Other {x:S y:S} function f()->S {bind a:Array<Item,1> to [Other{x:1 y:2}] return 0}",
    ]{rejected_array_json("check",&format!("{prefix} {f}"));}
}

#[test]
fn aggregate_index_diagnostics_refer_to_original_source() {
    let src="type S=natural where itself<=100 bundle Row<T>{data:Array<T,1>} function f(r:Row<S>)->S{return r.data[1]}";
    let e = rejected_array_json("check", src);
    assert_eq!(e["code"], "F1102", "{e}");
    assert_eq!(e["byte_offset"], src.rfind('1').unwrap());
    assert_eq!(e["details"]["owner"], src.find("r:Row").unwrap());
    assert_eq!(e["details"]["access"], src.find("r.data").unwrap());
}

#[test]
fn aggregate_rejections_and_capacity() {
    for source in [
        "function f()->Array<bool,2>{return [true]}",
        "type S=natural where itself<=10 function f()->Array<S,1>{return [11]}",
        "bundle Box<T>{v:T} function f(a:Array<Box<FileHandle>,2>)->bool{return true}",
        "bundle Box<T>{v:T} function f(a:Array<Box<bool>,2>)->Array<Box<natural>,2>{return a}",
        "function f(a:Array<Array<bool,1>,2>)->bool{start i at 0 while i<a.length {bind b to a[i][i] set i to i+1} return true}",
    ]{rejected_array_json("check",source);}
    let big = format!(
        "function f()->Array<Array<bool,256>,65>{{return [{}]}}",
        vec![format!("[{}]", vec!["true"; 256].join(",")); 65].join(",")
    );
    let diagnostic = rejected_array_json("check", &big);
    assert!(diagnostic.to_string().contains("F1502"), "{diagnostic}");
}

#[test]
fn recursive_array_values() {
    for f in [
        "either Maybe<T>{Empty Some{data:T}} function f()->S {bind a to [Maybe<Array<S,2>>.Some{data:[1,2]}] return a[0].data[0]}",
        "bundle Box<T>{value:T} function get<T>(b:Box<T>)->T {return b.value} function f()->S {bind b to Box<Array<S,2>>{value:[1,2]} bind a to get(b) return a[1]}",
        "bundle Box<T>{value:T} function get(a:Array<Box<S>,2>)->S {return a[1].value} function main()->S {bind a to [Box<S>{value:1},Box<S>{value:2}] return get(a)}",
        "function id<T>(x:T)->T {return x} function f(a:Array<S,2>)->S {bind b to id(a) return b[0]}",
        "function first<T>(a:Array<T,2>)->T {return a[0]} function f(a:Array<S,2>)->S {return first(a)}",
        "function sum<T>(a:Array<T,2>)->natural {start i at 0 start x at 0 while i<a.length {set x to x+a[i] set i to i+1} return x} function f(a:Array<S,2>)->natural {return sum(a)}",
        "function main()->S {bind a:Array<Array<S,3>,2> to [[10,20,30],[40,50,60]] return a[1][2]}",
        "function main()->Two {start a at [[1,2],[3,4]] bind before to a set a[0][1] to 9 return before[0][1]}",
        "function main()->Two {start a at [[1,2],[3,4]] set a[0][1] to 9 set a[1] to [2,3] return a[1][0]}",
        "function main()->Two {start a at [[1,2],[3,4]] bind old to a[0] set a[0][1] to 9 return old[1]}",
        "function main()->Two {bind a to [[1,2],[3,4]] return a[0].length}",
        "function f(a:Array<Array<S,1000000000000>,1000000000000>)->S {return a[999999999999][0]}",
        "function pick(a:Array<S,2>,flag:bool)->Array<S,2> {if flag {return a} return [1,2]} function use(a:Array<S,2>)->S {return a[0]} function main()->S {return use(pick([3,4],true))}",
        "function f(a:Array<Array<S,3>,2>)->S {start b at a start i at 0 while i<a.length {start j at 0 while j<3 {set b[i][j] to a[i][j] set j to j+1} set i to i+1} return b[1][2]}",
    ] {eprintln!("{f}");forge("check",&format!("type S=natural where itself<=100 type Two=natural where itself==2 {f}"),None);}
    for body in [
        "return a[2][0]",
        "return a[1][3]",
        "set a[0][3] to 0 return 0",
        "set a[1][1] to 101 return 0",
        "set a[0] to [1] return 0",
        "return a[2].length",
    ] {
        rejected_array_json("check",&format!("type S=natural where itself<=100 function f()->natural {{start a:Array<Array<S,3>,2> at [[1,2,3],[4,5,6]] {body}}}"));
    }
}

#[test]
fn arrays_source_only_receipt_and_original_locations() {
    let dir = std::env::temp_dir().join(format!("forge-array-source-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let path = dir.join("sample.mai");
    let artifact = dir.join("sample.exe");
    let source = "// λ\nfunction main()->natural { bind a to [7,7] return a[1] }";
    fs::write(&path, source).unwrap();
    let check = || {
        Command::new(env!("CARGO_BIN_EXE_forge"))
            .args(["--json", "check"])
            .arg(&path)
            .output()
            .unwrap()
    };
    let result = check();
    assert!(result.status.success());
    let record: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(record["schema"], "forge.array-check.v1");
    assert_eq!(record["outcome"], "verified");
    let output = Command::new(env!("CARGO_BIN_EXE_forge"))
        .arg("build")
        .arg(&path)
        .arg("-o")
        .arg(&artifact)
        .output()
        .unwrap();
    assert!(
        output.status.success() && artifact.exists(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let run_out = Command::new(&artifact).output().unwrap();
    assert!(run_out.status.success());
    assert_eq!(String::from_utf8_lossy(&run_out.stdout).trim(), "7");
    let verified = Command::new(env!("CARGO_BIN_EXE_forge"))
        .args(["verify"])
        .arg(&artifact)
        .output()
        .unwrap();
    assert!(verified.status.success());
    let _ = fs::remove_file(&artifact);
    for (invalid, token) in [
        (source.replace("[1]", "[22]"), "22"),
        (source.replace("a to", "a:Array<natural,33> to"), "33"),
        // Keep the selected element numerical to isolate homogeneity.
        (
            source.replace("7,7", "7,false").replace("[1]", "[0]"),
            "false",
        ),
    ] {
        fs::write(&path, &invalid).unwrap();
        let result = check();
        assert!(!result.status.success());
        let error: serde_json::Value = serde_json::from_slice(&result.stderr).unwrap();
        assert_eq!(error["byte_offset"], invalid.find(token).unwrap());
        assert_eq!(error["byte_width"], token.len());
    }
    let symbolic =
        format!("{ARRAY_TYPES}function f(a:Array<P,4>,candidate:C)->P {{return a[candidate]}}");
    fs::write(&path, &symbolic).unwrap();
    let result = check();
    assert!(!result.status.success());
    let error: serde_json::Value = serde_json::from_slice(&result.stderr).unwrap();
    assert_eq!(error["code"], "F1102");
    assert_eq!(error["byte_offset"], symbolic.rfind("candidate").unwrap());
    assert_eq!(error["byte_width"], 9);
    assert_eq!(error["details"]["length"], "4");
    fs::remove_dir_all(dir).unwrap();
}

const ARRAY_TYPES: &str = "type P = natural where itself <= 255
type Q = natural where itself <= 255
type I = natural where itself < 4
type C = natural where itself <= 100
type S = integer where itself >= -100 && itself <= 100
type Z = natural where itself == 0
";

#[test]
fn arrays_symbolic_paths() {
    for body in [
        "return a[i]",
        "bind k to i bind m to k+0 return a[m]",
        "return a[(i+j)/2]",
        "if a[i] < a.length {return a[a[i]]} return 0",
        "bind v to a[i] if v >= a.length {return 0} return a[a[i]]",
        "if 1 < 0 {return empty[i]} return 0",
        "return a[a.length-1]",
        "if x < a.length {return a[x]} return 0",
        "bind k to x+1 if k < a.length {return a[k]} return 0",
        "if a.length > x {return a[x]} return 0",
        "if x <= a.length-1 {return a[x]} return 0",
        "if x >= a.length {return 0} return a[x]",
        "if x < 3 {return a[x+1]} return 0",
        "if x > 0 {if x <= 4 {return a[x-1]}} return 0",
        "if s < 0 {return 0} if s >= 4 {return 0} return a[s]",
        "if s >= 0 {if s < 4 {return a[s]}} return 0",
        "if flag {if x >= 4 {return 0}} else {if x > 3 {return 0}} return a[x]",
        "if x < b.length {return a[x]} return 0",
        "if x < empty.length {return empty[x]} return 0",
    ] {
        eprintln!("{body}");
        forge("check",&format!("{ARRAY_TYPES}function f(a:Array<P,4>, b:Array<P,2>, empty:Array<P,0>, i:I,j:I,x:C,s:S,flag:bool)->P {{ {body} }}"),None);
    }
}

#[test]
fn arrays_symbolic_values_and_calls() {
    for s in [
        "function f(a:Array<bool,4>,i:I)->bool {return a[i]}",
        "function f(a:Array<P,1000000000000>,i:C)->P {return a[i]}",
        "function f(a:Array<P,4>,i:I)->Z {bind x to a[i] bind y to a[i+0] return x-y}",
        "function f(a:Array<P,4>,i:I,j:I)->Z {if i == j {return a[i]-a[j]} return 0}",
        "function f(i:I)->P {bind a to [1,3,7,9] return a[i]}",
        "function f(a:Array<P,4>,b:Array<I,4>,i:I)->P {return a[b[i]]}",
        "function get(a:Array<P,4>,i:I)->P {return a[i]} function f(b:Array<P,4>,j:I)->P {return get(b,j)} function main()->P {bind a:Array<P,4> to [1,2,3,4] return f(a,1)}",
        "function pos(i:I)->I {return i} function f(a:Array<P,4>,i:I)->P {return a[pos(i)]}",
    ]{
        eprintln!("{s}");
        forge("check",&format!("{ARRAY_TYPES}{s}"),None);
    }
}

#[test]
fn arrays_symbolic_rejections() {
    for (body, reason) in [
        ("return a[x]", "outside length"),
        (
            "if a[i] < a.length {return a[a[0]]} return 0",
            "outside length",
        ),
        ("if s < 4 {return a[s]} return 0", "nonnegative"),
        ("if x < 4 {return a[y]} return 0", "outside length"),
        ("if x < a.length {return b[x]} return 0", "outside length"),
        ("if x < 4 {bind v to a[x]} return a[x]", "outside length"),
        ("return empty[x]", "outside length"),
        ("return a[(i-1)+1]", "below zero"),
        ("return a[a.length / i]", "zero"),
        ("return a[a]", "public whole number"),
        ("return a[Unseen(1)]", "public whole number"),
        ("if x < 0 {return a[false]} return 0", "public whole number"),
    ] {
        eprintln!("{body}");
        forge("check",&format!("{ARRAY_TYPES}function f(a:Array<P,4>,b:Array<P,2>,empty:Array<P,0>,i:I,x:C,y:C,s:S)->P {{ {body} }}"),Some(reason));
    }
}
#[test]
fn arrays_symbolic_identity_rejections() {
    for s in ["a[i]", "a[i]-a[j]", "a[i]-b[i]"] {
        forge(
            "check",
            &format!(
                "{ARRAY_TYPES}function f(a:Array<P,4>,b:Array<P,4>,i:I,j:I)->Z {{return {s}}}"
            ),
            Some(if s == "a[i]" {
                "violates"
            } else {
                "below zero"
            }),
        );
    }
    for kind in ["P,3", "Q,4"] {
        forge("check",&format!("{ARRAY_TYPES}function get(a:Array<P,4>)->P {{return a[0]}} function f(b:Array<{kind}>)->P {{return get(b)}}"),Some("identical length"));
    }
    forge(
        "check",
        &format!("{ARRAY_TYPES}function f(a:Array<natural,4>,i:I)->natural {{return a[i]}}"),
        Some("finite named"),
    );
    forge(
        "build",
        &format!("{ARRAY_TYPES}function f(a:Array<P,4>,i:I)->P {{return a[i]}}"),
        Some("requires a main function"),
    );
}

fn rejected_array_json(command: &str, source: &str) -> serde_json::Value {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let path = std::env::temp_dir().join(format!(
        "forge-array-{command}-{}-{}.mai",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::write(&path, source).unwrap();
    let mut invocation = Command::new(env!("CARGO_BIN_EXE_forge"));
    invocation.args(["--json", command]).arg(&path);
    let executable = path.with_extension(std::env::consts::EXE_EXTENSION);
    if command == "build" {
        assert!(!executable.exists());
        invocation.arg("-o").arg(&executable);
    }
    let output = invocation.output().unwrap();
    fs::remove_file(path).unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    if command == "build" {
        assert!(
            !executable.exists(),
            "rejected build published {}",
            executable.display()
        );
    }
    let report: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(report["outcome"], "rejected");
    report
}

#[test]
fn generic_length_selections_require_the_declared_type_bounds_and_active_tag() {
    let declarations = "
        type Score=natural where itself<=99
        type Other=natural where itself<=99
        type Tiny=natural where itself<=3
        bundle N{length:Score}
        bundle B{length:bool}
        bundle R{value:natural}
        bundle Row{length:Array<Score,2>}
        either E{Full{length:Score} Empty}
        function choose(b:bool)->E{if b{return E.Full{length:8}} return E.Empty}
        function identity<T>(v:T)->T{return v}
        function same<T>(x:T,y:T)->T{return x}
        function main()->natural{bind a to [1,2]";
    let valid = format!(
        "{declarations} bind r to N{{length:3}} bind small:Tiny to r.length return small}}"
    );
    forge("check", &valid, None);
    for (body, code, reason) in [
        (
            "bind r to 7 return identity(r.length)",
            "F0002",
            "expected a composite",
        ),
        (
            "bind r to R{value:3} return identity(r.length)",
            "F0002",
            "unknown field",
        ),
        ("return identity(a.foo)", "F0002", "unknown array field"),
        (
            "bind r to N{length:4} return identity(r.length[0])",
            "F0002",
            "expected array during specialization",
        ),
        (
            "bind r to B{length:true} bind n:natural to r.length return n",
            "F1104",
            "implicit scalar conversions are unsupported",
        ),
        (
            "bind r to N{length:9} bind small:Tiny to r.length return small",
            "F1104",
            "9 violates itself <= 3",
        ),
        (
            "bind r to N{length:9} bind n:Other to 4 return same(r.length,n)",
            "F0002",
            "conflicting types for 'T' in 'same': Score and Other",
        ),
        (
            "bind r to Row{length:[3,4]} return identity(r.length[2])",
            "F1102",
            "array index 2 outside length 2",
        ),
        (
            "bind e to E.Empty return identity(e.length)",
            "F1105",
            "cannot establish aggregate active alternative",
        ),
        (
            "bind e to choose(true) return identity(e.length)",
            "F1105",
            "cannot establish aggregate active alternative",
        ),
    ] {
        let d = rejected_array_json("check", &format!("{declarations} {body}}}"));
        assert_eq!(d["code"], code, "{body}: {d}");
        assert!(
            d["message"].as_str().unwrap().contains(reason),
            "{body}: {d}"
        );
    }

    let base = "type N=natural where itself<=99 either E{length{length:Array<N,2>} Empty}";
    for (body, reason) in [
        (
            "function take<T>(n:T,e:E)->natural{return e.length[1]}",
            "payload access requires an established alternative",
        ),
        (
            "function make<T>(n:T)->E{return E.length}",
            "missing alternative payload",
        ),
    ] {
        let d = rejected_array_json("check", &format!("{base} {body}"));
        assert_eq!(d["code"], "F0002", "{d}");
        assert!(d["message"].as_str().unwrap().contains(reason), "{d}");
    }
}

#[test]
fn arithmetic_and_refinement_models_distinguish_call_dependencies() {
    let prefix = format!(
        "{ARRAY_TYPES}
        type Signed = integer where itself >= -9223372036854775808 && itself <= 0
        function identity(i:I)->I {{return i}}
        function signed(x:Signed)->Signed {{return x}}
        function zero(z:Z)->Z {{return z}}
        function f(a:Array<P,4>, b:Array<P,2>, i:I)"
    );
    for (body, token, code) in [
        ("->P {return a[identity(i) - i]}", "-", "F1105"),
        ("->P {return b[identity(0)]}", "identity", "F1105"),
        (
            "->P {bind k to identity(i)+0 return a[k - i]}",
            "-",
            "F1105",
        ),
        ("->P {return 1 / identity(1)}", "/", "F1105"),
        ("->integer {return -signed(0)}", "-", "F1105"),
        ("->Z {return identity(0)}", "identity", "F1105"),
        (
            "->Z {bind k:Z to identity(0) return k}",
            "identity",
            "F1105",
        ),
        ("->Z {return zero(identity(0))}", "identity", "F1105"),
        (
            "->Z {bind x:Array<Z,1> to [identity(0)] return x[0]}",
            "identity",
            "F1105",
        ),
        (
            "->Z {bind x:Array<I,2> to [identity(0),0] return x[0]}",
            "x",
            "F1105",
        ),
        (
            "->P {if identity(0) > 0 {return a[4]} return 0}",
            "4",
            "F1105",
        ),
        (
            "->P {if identity(0) == 0 {return 0} return a[4]}",
            "4",
            "F1105",
        ),
        ("->P {bind k to identity(i) return 0 - 1}", "-", "F1102"),
        ("->P {bind k to identity(i) return a[4]}", "4", "F1102"),
        (
            "->P {if identity(i) == 0 {bind k to i} return a[4]}",
            "4",
            "F1102",
        ),
        ("->Z {bind k to identity(i) return 1}", "1", "F1104"),
        (
            "->Z {bind x:Array<I,2> to [identity(0),1] return x[1]}",
            "x",
            "F1104",
        ),
        ("->P {return a[0 - 1]}", "-", "F1102"),
        (
            "->integer {bind k:Signed to -9223372036854775808 return -k}",
            "-",
            "F1102",
        ),
        ("->Z {return 1}", "1", "F1104"),
    ] {
        let source = format!("{prefix}{body}");
        let d = rejected_array_json("check", &source);
        assert_eq!(d["code"], code, "{body} {d}");
        assert_eq!(d["byte_offset"], source.rfind(token).unwrap(), "{body} {d}");
        assert_eq!(d["byte_width"], token.len(), "{body} {d}");
        if code == "F1105" {
            assert_eq!(d["details"]["abstraction"], "call-contract");
            if body.contains("b[identity") {
                assert_eq!(d["details"]["obligation"], "index");
                assert_eq!(d["details"]["length"], "2");
                assert!(d["details"].get("index").is_none());
            }
            assert!(d["details"].get("counterexample").is_none());
            let message = d["message"].as_str().unwrap();
            assert!(
                message.contains("cannot establish")
                    && !message.contains("violates")
                    && !message.contains("counterexample")
            );
        } else if body.contains("0 - 1") {
            assert_eq!(d["details"]["counterexample"]["left"], 0);
        }
    }
}

#[test]
fn array_project_admission_and_imported_diagnostics() {
    let dir = std::env::temp_dir().join(format!("forge-array-imports-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let main = dir.join("main.mai");
    let lib = dir.join("lib.mai");
    let run = |cmd: &str, success: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_forge"));
        command.args(["--json", cmd]).arg(&main);
        let exe = dir.join("invalid.exe");
        if cmd == "build" {
            command.arg("-o").arg(&exe);
        }
        let out = command.output().unwrap();
        assert_eq!(
            out.status.code(),
            Some(if success { 0 } else { 1 }),
            "{out:?}"
        );
        assert!(!exe.exists());
        serde_json::from_slice::<serde_json::Value>(if success { &out.stdout } else { &out.stderr })
            .unwrap()
    };
    fs::write(&main, "// [Array<bool,3>]\nfunction both(a:bool,b:bool)->bool{if a{return b} return false}
        function main()->natural{bind Array to 1 bind x to 2 if both(Array < x, 3 > x){return 9} return 0}").unwrap();
    assert_eq!(run("check", true)["schema"], "forge.check.v1");
    let entry = "import lib function main()->natural{return 0}";
    fs::write(&main, entry).unwrap();
    let source = "// λ\nfunction id<T>(x:T)->T{return x}\nfunction run()->natural{bind a to [id(1)] return a[1]}";
    fs::write(&lib, source.replace("a[1]", "a[0]")).unwrap();
    assert_eq!(run("check", true)["schema"], "forge.array-check.v1");
    fs::write(&lib, source).unwrap();
    for cmd in ["check", "build"] {
        let d = run(cmd, false);
        assert_eq!(d["code"], "F1102", "{d}");
        assert!(d["path"].as_str().unwrap().ends_with("lib.mai"));
        assert_eq!(d["line"], 3);
        assert_eq!(d["byte_offset"], source.rfind('1').unwrap());
        assert_eq!(d["byte_width"], 1);
        assert_eq!(d["details"]["length"], "1");
        assert_eq!(
            d["details"]["access"],
            entry.len() + 1 + source.rfind("a[").unwrap()
        );
        assert_eq!(
            d["details"]["owner"],
            entry.len() + 1 + source.find("a to").unwrap()
        );
    }

    fs::write(
        &main,
        "import lib function main()->natural{bind a to [1] return a[0]}",
    )
    .unwrap();
    for (body, reason) in [
        ("bundle Box{a:Array<Array<FileHandle,0>,1>}","public scalar"),
        ("function f()->natural{bind a to [Unseen(1)] return 0}","public scalar"),
        ("function id<T>(v:T)->T{return v} function f()->natural{bind a:Array<FileHandle,0> to [] bind b to id(a) return 0}","unsupported concrete array argument"),
        ("linear resource R function pass(r:R)->R{return r}","public copyable"),
        ("function f(x:lend FileHandle)->natural{return 0}","public copyable"),
        ("function f()->natural{shadow {return 1}}","public copyable"),
        ("export function f()->natural ! {Disk}{return 1}","no effects"),
        ("bundle Box{x:natural} export function get()->Array<Box,1>{return [Box{x:1}]}","module-local nominal"),
        ("export function id<T>(x:T)->T{return x}","generic functions cannot be exported"),
    ] {
        fs::write(&lib,body).unwrap();
        for cmd in ["check","build"] {
            let d = run(cmd,false);
            assert_eq!(d["code"],"F0002","{d}");
            assert!(d["path"].as_str().unwrap().ends_with("lib.mai"));
            assert!(d["message"].as_str().unwrap().contains(reason),"{d}");
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn arrays_branch_work_is_shared_by_all_conditional_forms() {
    fn function(name: &str, scope: usize, steps: usize, extra: &str, tail: &str) -> String {
        let args = (0..scope - 1)
            .map(|i| format!("p{i}:bool"))
            .collect::<Vec<_>>()
            .join(",");
        format!(
            "function {name}(a:Array<bool,1000000000000>,{args})->natural {{ {} {extra} {tail} }}",
            "if p0 {return 0} ".repeat(steps)
        )
    }
    let reject = |source: &str| {
        let d = rejected_array_json("parse", source);
        assert_eq!(d["code"], "F1502", "{d}");
        assert_eq!(d["category"], "resource-limit");
        let offset = d["byte_offset"].as_u64().unwrap() as usize;
        assert!(
            source[offset..].starts_with("if ")
                || source[offset..].starts_with("p0 ")
                || source[offset..].starts_with("while ")
        );
    };
    // 512 * 767 + sum(1..=512) + 256 = 524288. The extra local
    // contributes one slot at each of the last 256 forks.
    for (steps, tail) in [
        (255, "while p0 {} return 0"),
        (255, "if p0 {return 1} return 0"),
        (255, "if p0 {return 1} else {return 0}"),
        (
            254,
            "if p0 {if p0 {return 1} else {return 2}} else {return 0}",
        ),
    ] {
        let body = format!(
            "bind k to true {} {tail}",
            "if p0 {return 0} ".repeat(steps)
        );
        let valid = function("f", 767, 256, "", &body);
        forge("parse", &valid, None);
        let exhausted = valid.replace("bind k to true", "bind k to a[0]");
        reject(&exhausted);
        if tail.starts_with("while") {
            for command in ["check", "build"] {
                let d = rejected_array_json(command, &exhausted);
                assert_eq!(d["code"], "F1502", "{d}");
                assert_eq!(d["category"], "resource-limit");
                let offset = d["byte_offset"].as_u64().unwrap() as usize;
                assert!(exhausted[offset..].starts_with("while "), "{d}");
            }
        }
    }
    // A retained initializer adds one equation alongside the binding.
    let first = function("first", 895, 256, "", "return 0");
    let second = function(
        "second",
        895,
        0,
        "bind k to true",
        &format!(
            "{} if p0 {{return 1}} else {{return 0}}",
            "if p0 {return 0} ".repeat(255)
        ),
    );
    let both = format!("{first} {second}");
    forge("parse", &both, None);
    reject(&both.replace("bind k to true", "bind k to [true]"));
    let dir = std::env::temp_dir().join(format!("forge-array-forks-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let main = dir.join("main.mai");
    let over = second.replace("bind k to true", "bind k to [true]");
    // At the exact fork limit, even one field map in a functionless
    // dependency adds work to each of the caller's function states.
    for (caller, library) in [
        (&first, over.clone()),
        (&first, over.replace("second(", "second<T>(")),
        (&both, "bundle Flag{value:bool}".to_owned()),
    ] {
        forge("parse", &library, None);
        fs::write(&main, format!("import lib {caller}")).unwrap();
        fs::write(dir.join("lib.mai"), &library).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_forge"))
            .args(["--json", "check"])
            .arg(&main)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        let d: serde_json::Value = serde_json::from_slice(&out.stderr).unwrap();
        assert_eq!(d["code"], "F1502", "{d}");
        assert_eq!(d["category"], "resource-limit");
        assert!(d["path"].as_str().unwrap().ends_with("lib.mai"));
        assert!(d["message"]
            .as_str()
            .unwrap()
            .contains("array proof expansion"));
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn arrays_mutable_versions_and_paths() {
    for s in [
        "function f()->T {start a at [40,2] set a[0] to a[0]+a[1] return a[0]}",
        "function f()->T {start a at [40,2] set a[a.length-1] to 42 return a[1]}",
        "function f(i:I)->bool {start a at [false,false,true,true] set a[i] to a[0] return a[i]}",
        "function f(i:I)->T {start a:Array<P,4> at [1,2,3,4] set a[i] to 42 return a[i+0]}",
        "function f(b:Array<P,4>,i:I,j:I)->T {start a at b bind k to i set a[k] to 0 set a[i] to 42 return a[k]}",
        "function f(b:Array<P,4>,i:I,j:I)->T {start a at b set a[i] to 42 if i==j {return a[j]} return 42}",
        "function f(b:Array<P,4>,i:I)->T {start a at b set a[i] to 42 if i==0 {return a[0]} return 42}",
        "function f(b:Array<P,4>,i:I)->Z {start a at b bind old to a[0] set a[i] to 42 if i!=0 {return a[0]-old} return 0}",
        "function f(i:I)->T {start a at [40,40,40,40] set a[i] to a[i]+2 return a[i]}",
        "function f(s:S)->integer {start a:Array<integer,2> at [-1,0] if s<0 {return 0} if s>=2 {return 0} set a[s] to -2 return a[s]}",
        "function f(b:Array<P,4>,i:I,j:I)->T {start a at b set a[i] to 42 if i!=j {set a[j] to 9 return a[i]} return 42}",
        "function f(b:Array<P,4>,i:I,j:I)->T {start a at b if i==j {set a[i] to 42} else {set a[j] to 42} return a[j]}",
        "function f(b:Array<P,4>,i:I,j:I)->Z {start a at b bind old to a[j] set a[i] to 42 if i==j {return 0} return a[j]-old}",
        "function f(b:Array<P,4>,i:I,j:I)->Z {start a at b set a[i] to a[j] return a[i]-b[j]}",
        "function f(i:I,j:I)->P {start a at [1,2,3,4] set a[i] to 42 return a[j]}",
        "function f(i:I)->T {start a at [2,2,2,2] bind old to a set a[i] to 10 bind mid to a set a[i] to 30 return old[i]+mid[i]+a[i]}",
        "function f()->T {start a at [2,9] start b at a set b[0] to 40 return a[0]+b[0]}",
        "function f()->T {start a:Array<P,2> at [1,42] bind b to a set a to [3,4] set a to b set a to a return a[1]}",
        "function f()->T {start i at 0 start a at [2,40] bind prev to i set a[i] to 2 set i to i+1 return a[i]+a[prev]}",
        "function f(flag:bool)->T {start a at [42,0] if flag {set a[1] to 30} return a[0]}",
        "function f(flag:bool)->Pair {start a at [1,2] if flag {set a[0] to 10} else {set a[0] to 20} return a[0]}",
        "function f(flag:bool)->T {start a at [1,2] start i at 0 if flag {set a[0] to 42} else {set i to 1 set a[1] to 42} return a[i]}",
        "function f(flag:bool,b:bool)->T {start a at [1] start x at a bind p to a if flag {if b {set a to [41]} else {set a[0] to 41}} else {set a to [41] set x to [8]} return a[0]+p[0]}",
        "function f(flag:bool)->T {start a at [1] if flag {set a[0] to 2 return 42} else {set a[0] to 42} return a[0]}",
        "function get(a:Array<P,2>)->P {return a[1]} function f()->P {start a:Array<P,2> at [1,2] bind old to a bind before to get(a) set a[1] to 9 bind after to get(a) return get(old)}",
        "function pos(x:I)->I {return x} function f(i:I)->P {start a:Array<P,4> at [1,2,3,4] set a[pos(i)] to pos(i) return a[i]}",
        "function f(a:Array<P,1000000000000>,i:C)->T {start b at a bind snapshot to b set b[i] to 42 return b[i]}",
    ]{
        eprintln!("{s}");
        forge("check",&format!("{ARRAY_TYPES}type T=natural where itself==42 type Pair=natural where itself>=10 && itself<=20 {s}"),None);
    }
}

#[test]
fn arrays_mutation_requires_current_bounds_and_identity() {
    for (body, reason) in [
        ("set b[0] to 1", "immutable"),
        ("bind snap to a set snap[0] to 1", "immutable"),
        ("set a[-1] to 0", "nonnegative"),
        ("set a[4] to 0", "outside length"),
        ("set a[5] to 0", "outside length"),
        ("set a[x] to 0", "outside length"),
        (
            "start empty:Array<P,0> at [] set empty[0] to 0",
            "outside length",
        ),
        ("set a[false] to 0", "public whole number"),
        ("set a[0] to true", "incompatible"),
        ("set a[0] to 256", "violates element"),
        ("set a[0] to 0 - 1", "below zero"),
        ("set a[0] to a[0]+1", "violates element"),
        ("set a[4] to 0 / 0", "outside length"),
        ("set a to [1,2]", "differs"),
        ("set a to q", "identical length and element identity"),
        ("set a to [0,0,0,300]", "violates"),
        (
            "start k at 0 if k < 4 {set k to 4 set a[k] to 0}",
            "outside length",
        ),
        ("set a[i] to 0 bind z:Z to a[j]", "violates"),
        (
            "bind old to a[j] set a[i] to 0 bind z:Z to old-a[j]",
            "violates",
        ),
        ("if flag {set a[i] to 0} bind z:Z to a[i]", "violates"),
        ("bind p to a set a[i] to 0 bind z:Z to p[i]", "violates"),
        ("set a[0] to Unseen(1)", "secret value"),
        ("set a[0] to [1]", "scalar"),
        ("set a[0] to lend b", "public copyable"),
        ("start f:Array<FileHandle,0> at []", "public scalar"),
    ] {
        eprintln!("{body}");
        forge("check",&format!("{ARRAY_TYPES} function f(b:Array<P,4>,q:Array<Q,4>,i:I,j:I,x:C,flag:bool)->P {{start a at b {body} return 0}}"),Some(reason));
    }
    forge(
        "check",
        "function main()->natural {start a at [1] set a[0] to 2 return a[0]}",
        None,
    );
    let source = format!(
        "function main()->natural {{start a at [1,2] {}return 0}}",
        "set a to [1,2] ".repeat(5461)
    );
    forge("parse", &source, Some("budget exhausted"));
}

#[test]
fn arrays_inductive_traversal() {
    for f in [
        "function f(a:Array<P,4>)->P {start i at 0 start x at 10 while i<4 {set x to x+2*i bind v to a[i] set i to i+1} return x}",
        "function f(a:Array<P,4>)->P {start i at 0 while true {if i==a.length {set i to 0} bind x to a[i] set i to i+1}}",
        "function f(a:Array<P,4>)->P {start i at 0 start b at a while i<4 {set b[i] to 10 set b[i] to 100 bind x:T to b[i] set i to i+1} return b[3]}",
        "function f(a:Array<P,4>)->P {start i at 0 start x at 0 while i<4 {set x to x+1 if i==1 {break} set i to i+1} return x}",
        "function f(a:Array<P,9>)->T {start b at a start i at 0 while i<b.length {if i>0 {bind x:T to b[i-1]} set b[i] to 100 set i to i+1} return b[8]}",
        "function f()->T {start a at [100,1,2] start i at 3 while i>1 {set a[i-1] to 5 set i to i-1} return a[0]}",
        "function f(a:Array<P,3>, other:Array<P,4>)->P {start i at 0 start x at 0 while i<a.length {set x to x+other[i+1] set i to i+1} return x/3}",
        "function f(a:Array<P,3>)->P {start i at 0 start x at 0 while i<3 {set x to x+a[i] if i==1 {set i to i+1 continue} set i to i+1} return x/3}",
        "function f()->T {bind a to [25,25,25,25] start i at 0 start x at 0 while i<a.length {set x to x+a[i] set i to i+1} return x}",
        "function f(a:Array<P,1000000000000>)->T {start b at a start i at 0 while i<b.length {set b[i] to 100 set i to i+1} return b[999999999999]}",
        "function f(a:Array<P,4>,flag:bool)->P {start b at a start i at 0 while i<a.length {start j at 0 if flag {if i==2 {set j to 1} set b[j] to 100} else {set j to 2 set b[j] to 100} bind z:T to b[j] set i to i+1} return b[0]}",
        "function f(a:Array<P,4>)->P {start i at 0 while true {bind x to a[i] set i to i+1 if i==a.length {set i to 0}}}",
        "function f(a:Array<P,4>,flag:bool)->P {start i at 0 start b at a while i<a.length {if flag {set b[i] to 1} else {set b[0] to 2} set i to i+1} return b[0]}",
        "function get(a:Array<P,2>,i:P)->P {if i<2 {return a[i]} return 0} function f(a:Array<P,2>)->P {start i at 0 start b at a while i<2 {bind old to b set b to [10,20] set b[i] to get(old,i) bind x to get(b,i) set i to i+1} return b[0]}",
        "function average(a:Array<P,9>)->P {start i at 0 start total at 0 while i<a.length {set total to total+a[i] set i to i+1} return total/a.length}",
        "function f(a:Array<P,1000000000000>)->natural {start i at 0 start x at 0 while a.length>i {set x to a[i]+x set i to 1+i} return x}",
        "function f(a:Array<P,4>)->P {start i at a.length start x at 0 while i>0 {set i to i-1 set x to x+a[i]} return x/4}",
        "function f(a:Array<S,4>)->S {start i at 0 start x:integer at 0 while i<a.length {set x to x+a[i] set i to i+1} return x/4}",
        "function f(a:Array<P,4>,flag:bool)->P {start i at 1 start x at 10 start y at 0 while i<4 {if flag {set x to x+a[i]} set y to y+a[i] set i to i+1} return (x+y)/8}",
        "function f()->T {start a:Array<P,3> at [0,0,0] start i at 0 while i<a.length {set a[i] to 100 set i to i+1} return a[0]}",
        "function f()->T {start a at [0,0,0] start i at a.length while i>0 {set i to i-1 set a[i] to 100} return a[2]}",
        "function f()->T {start a at [0,0,100] start i at 0 while i<2 {set a[i] to 1 set i to i+1} return a[2]}",
        "function f()->T {start a at [0,100] bind old to a start i at 0 while i<a.length {set a[i] to 1 set i to i+1} return old[1]}",
        "function f(a:Array<bool,0>)->bool {start i at 0 while i<a.length {bind b to a[i] set i to i+1} return true}",
        "function f(a:Array<bool,2>)->bool {start i at 0 while i<a.length {if a[i] {return true} set i to i+1} return false}",
        "function f(a:Array<P,4>)->P {start i at 0 start b at a while i<a.length {bind old to b set b[i] to 100 bind x:T to b[i] set b[i] to old[i] set i to i+1} return b[0]}",
        "function f(a:Array<P,4>)->P {start i at 0 while i<4 {if i==2 {break} bind x to a[i] set i to i+1 if i==3 {continue}} return a[0]}",
        "function f(a:Array<P,4>)->P {start i at 0 while i<4 {start j at 0 while j<4 {bind x to a[j] set j to j+1} set i to i+1} return a[0]}",
    ] {
        forge("check",&format!("type P=natural where itself<=255 type T=natural where itself==100 type S=integer where itself>= -10 && itself<=20 {f}"),None);
    }
}

#[test]
fn arrays_inductive_rejections() {
    let prefix = "type P=natural where itself<=255 type Z=natural where itself==0 function id(x:P)->P {return x} ";
    for (body,code) in [
        ("while i<2 {bind v to a[-1] set i to i+1} return 0","F1102"),
        ("while i<2 {bind v to a[2] set i to i+1} return 0","F1102"),
        ("while i<2 {bind v to a[3] set i to i+1} return 0","F1102"),
        ("while i<2 {bind v to a[i+1] set i to i+1} return 0","F1105"),
        ("while i<3 {set a[i] to 0 set i to i+1} return 0","F1105"),
        ("while i<2 {set a[i] to 256 set i to i+1} return 0","F1104"),
        ("while i<2 {set a[i-1] to 0 set i to i+1} return 0","F1105"),
        ("while i<2 {set i to i+1 bind v to a[i]} return 0","F1105"),
        ("while i<2 {if flag {continue} set i to i+1} return 0","F1105"),
        ("while i<2 {set a[i] to 0 if i==1 {break} set i to i+1} return i","F1105"),
        ("while i<2 {if i>0 {bind wrong:Z to a[i]} set a[i] to 0 set i to i+1} return 0","F1105"),
        ("while i<2 {bind before to a[i] set a[i] to 0 if before==a[i] {return 0} set i to i+1} return a[2]","F1105"),
        ("while i<2 {if flag {set a[0] to 0} else {set a[1] to 0} bind wrong:Z to a[0] set i to i+1} return 0","F1105"),
        ("while i<2 {set i to i+1} bind bad to 0-1 return 0","F1102"),
        ("while i<2 {if flag {break} set a[i] to 0 set i to i+1} return a[0]","F1105"),
        ("while i<1 {set a[i] to 0 set i to i+1} return a[1]","F1105"),
        ("while i<2 {set a[i] to 1 set i to i+1} return a[0]","F1105"),
        ("while i<2 {set a[i] to 0 set i to i+1} return old[0]","F1104"),
        ("while i<2 {set a[i] to 0 set i to i+1} return a[2]","F1102"),
        ("while i<2 {set a[i] to 0 set i to i+1} return id(0)","F1105"),
        ("while i<2 {if flag {set a[i] to 0} set i to i+1} return a[0]","F1105"),
        ("while i<2 {start j at 0 while j<3 {bind v to a[j] set j to j+1} set i to i+1} return 0","F1105"),
        ("while i<2 {bind x to a[id(i)] set i to i+1} return 0","F1105"),
        ("start x at 18446744073709551615 while i<2 {set x to x+a[i] set i to i+1} return 0","F1105"),
        ("start j at 2 while j>0 {bind x to a[j] set j to j-1} return 0","F1105"),
        ("bind e:Array<bool,0> to [] while i<2 {bind x to e[0] set i to i+1} return 0","F1102"),
    ] {
        let source = format!("{prefix} function f(flag:bool)->Z {{start i at 0 start a:Array<P,2> at [1,1] bind old to a {body}}}");
        let d = rejected_array_json("check",&source);
        assert_eq!(d["code"],code,"{body}: {d}");
        if code == "F1105" {
            let kind = if body.contains("id(") {"call-contract"} else {"loop-invariant"};
            assert_eq!(d["details"]["abstraction"],kind,"{body}: {d}");
            assert!(d["details"]["counterexample"].is_null());
        }
    }
    for body in ["set a[i] to 1", "bind p to a set p[i] to 1"] {
        forge("check",&format!("{prefix} function f(a:Array<P,2>)->P {{start i at 0 while i<2 {{{body} set i to i+1}} return 0}}"),Some("immutable"));
    }
    let source="function f(a:Array<bool,2>)->bool {start i at 0 while i<a.length {bind x to a[i] set i to i+1} return true}";
    assert!(rejected_array_json("build", source)["message"]
        .as_str()
        .unwrap()
        .contains("requires a main function"));
}

#[test]
fn arrays_mutation_call_uncertainty_tracks_surviving_values() {
    for (actions, code) in [
        ("set a[0] to id(0)", "F1105"),
        (
            "set a[0] to id(0) bind p to a set a[0] to 0 set a to p",
            "F1105",
        ),
        ("if flag {set a[0] to id(0)}", "F1105"),
        ("set a to [id(0),0]", "F1105"),
        ("start x at 0 set x to id(0) set a[0] to x", "F1105"),
        ("set a[0] to id(0) set a[0] to 3", "F1102"),
        ("set a[1] to id(0) set a[0] to 3", "F1102"),
        ("set a to [id(0),0] set a to [3,0]", "F1102"),
        ("if flag {set a[0] to id(0)} set a[0] to 3", "F1102"),
    ] {
        let source=format!("{ARRAY_TYPES} function id(x:I)->I {{return x}} function f(flag:bool)->bool {{start a:Array<I,2> at [0,0] bind b to [true,false] {actions} return b[a[0]]}}");
        let d = rejected_array_json("check", &source);
        assert_eq!(d["code"], code, "{actions} {d}");
        assert_eq!(d["byte_offset"], source.rfind("a[0]").unwrap());
    }
    let prefix = "type Index = natural where itself < 2 type Z = natural where itself == 0 function identity(i:Index)->Index {return i} function cond()->bool {return true}";
    for (body, site, code, obligation) in [
        (
            "start a at [2,0] bind b to [true,false] set a[identity(0)] to 0 return b[a[0]]",
            "a[0]",
            "F1105",
            Some("index"),
        ),
        (
            "start a at [0,2] bind b to [true,false] set a[identity(1)] to 0 return b[a[1]]",
            "a[1]",
            "F1105",
            Some("index"),
        ),
        (
            "start a at [0,0,2] bind b to [true,false] set a[identity(0)] to 0 return b[a[2]]",
            "a[2]",
            "F1102",
            None,
        ),
        (
            "start a at [2,0] bind b to [true,false] set a[identity(0)] to 0 set a[0] to 2 return b[a[0]]",
            "a[0]",
            "F1102",
            None,
        ),
        (
            "start a at [2,0] bind b to [true,false] bind snap to a set a[identity(0)] to 0 return b[snap[0]]",
            "snap[0]",
            "F1102",
            None,
        ),
        (
            "start a at [2,0] bind b to [true,false] if flag {set a[identity(0)] to 0} return b[a[0]]",
            "a[0]",
            "F1105",
            Some("index"),
        ),
        (
            "start a at [2,2] bind b to [true,false] if cond() {set a[0] to 0} return b[a[0]]",
            "a[0]",
            "F1105",
            Some("index"),
        ),
        (
            "start a at [2,2] bind b to [true,false] if cond() {set a[0] to 0} return b[a[1]]",
            "a[1]",
            "F1102",
            None,
        ),
        (
            "start a at [2,2] bind b to [true,false] if cond() {set a to [0,0]} return b[a[0]]",
            "a[0]",
            "F1105",
            Some("index"),
        ),
    ] {
        let source = format!("{prefix} function f(flag:bool)->bool {{{body}}}");
        let d = rejected_array_json("check", &source);
        assert_eq!(d["code"], code, "{body} {d}");
        assert_eq!(d["byte_offset"], source.rfind(site).unwrap(), "{body} {d}");
        if let Some(kind) = obligation {
            assert_eq!(d["details"]["abstraction"], "call-contract", "{body} {d}");
            assert_eq!(d["details"]["obligation"], kind, "{body} {d}");
            assert_eq!(d["details"]["path_dependent"], false, "{body} {d}");
        }
    }
    let arithmetic = format!(
        "{prefix} function f()->natural {{start a at [0,1] set a[identity(0)] to 1 return a[0] - 1}}"
    );
    let d = rejected_array_json("check", &arithmetic);
    assert_eq!(d["code"], "F1105", "{d}");
    assert_eq!(d["details"]["abstraction"], "call-contract", "{d}");
    assert_eq!(d["details"]["obligation"], "arithmetic", "{d}");
    assert_eq!(d["details"]["path_dependent"], false, "{d}");

    let refinement = format!(
        "{prefix} function f()->Z {{start a at [2,0] set a[identity(0)] to 0 bind z:Z to a[0] return z}}"
    );
    let d = rejected_array_json("check", &refinement);
    assert_eq!(d["code"], "F1105", "{d}");
    assert_eq!(d["details"]["abstraction"], "call-contract", "{d}");
    assert_eq!(d["details"]["obligation"], "refinement", "{d}");
    assert_eq!(d["details"]["path_dependent"], false, "{d}");
}

#[test]
fn arrays_validated_traversal() {
    let declarations = "type N=natural where itself<=65535 type Zero=natural where itself==0
        type One=natural where itself==1 type Small=natural where itself<=4
        bundle Limit{value:N}
        function bound(n:N)->Small{if n>4{return 4} return n}
        function f(n:N,m:N,p:Limit,flag:bool)->natural{
            start a at [0,0,0,0] start b at [0,0,0,0,0] start i at 0 start t at 0 ";
    for body in [
        "if n>a.length{return 0} while i<n{set a[i] to 1 set i to i+1} if n==0{return 0} bind x:One to a[n-1] return x",
        "if n>a.length{return 0} while i<n{set a[i] to 1 set i to i+1} if n<a.length{bind x:Zero to a[n]} return i-n",
        "if a.length<n{return 0} start q at n bind k to q set q to 9 while k>i{set a[i] to i set b[i+1] to a[i] set i to i+1} return n-i",
        "if n>4{return 0} set i to 4 while n<i{set i to i-1 set a[i] to i set t to t+a[i]} return t",
        "while i<bound(n){set a[i] to i set i to i+1} return i",
        "bind k to p.value if k>4{return 0} while i<k{set a[i] to i set i to i+1} return i",
        "if p.value>4{return 0} while i<p.value{set a[i] to i set i to i+1} return i",
        "if n>4{return 0} set i to 2 while i<n{set a[i] to 1 set i to i+1} bind x:Zero to a[1] return x",
        "if n>4{return 0} set i to 2 while i>n{set i to i-1 set a[i] to 1} bind x:Zero to a[2] return x",
        "if n>4{return 0} set i to 1 while i<n{set a[i] to i set i to i+2} return i",
        "if n>=4{return 0} bind j to n while i<4{set a[j] to i set t to t+a[n] set i to i+1} return t",
        "if n>4{return 0} while i<n{bind j to i set a[j] to i bind copy to a set a[i] to 99 set t to t+copy[i+0] set i to i+1} return t",
        "if n>4{return 0} while i<n{if flag{if i==1{break} set i to i+1 continue} if i==2{return 0} set a[i] to i set i to i+1} return i",
        "if n>4{return 0} if n==0{return 0} while i<n{set a[i] to 1 set i to i+1} bind x:One to a[0] return x",
        "set i to 65535 while i<n{set a[i] to 1 set i to i+1} return a[0]",
    ] {
        forge("check",&format!("{declarations}{body}}}"),None);
    }
    let failures = [
        ("if n<4{return 0} while i<n{set a[i] to 1 set i to i+1}", "index", None),
        ("if n>5{return 0} while i<n{set a[i] to 1 set i to i+1}", "index", None),
        ("if n>4{return 0} while i<m{set a[i] to 1 set i to i+1}", "index", None),
        ("if n>4{return 0} while i<n{set a[i+1] to 1 set i to i+1}", "index", None),
        ("if n>b.length{return 0} while i<n{set a[i] to b[i] set i to i+1}", "index", None),
        ("if n>4{return 0} start k at n set k to 5 while i<k{set a[i] to 1 set i to i+1}", "index", None),
        ("if n>4{return 0} start k at n while i<k{set k to 5 set a[i] to 1 set i to i+1}", "consecution", Some("stable finite loop limit")),
        ("if n>4{return 0} while i<n{set a[i] to 1 set i to i+1} bind bad:One to a[0]", "refinement", None),
        ("if n>4{return 0} while i<n{if flag{break} set a[i] to 1 set i to i+1} bind bad:One to a[0]", "refinement", None),
        ("if n>4{return 0} while i<n{set a[i] to 1 set i to i+2} bind bad:One to a[1]", "refinement", None),
        ("if n>4{return 0} set i to 2 while i<n{set a[i] to 1 set i to i+1} bind bad:One to a[1]", "refinement", None),
        ("if n>4{return 0} while i<n{set a[i] to 1 set a[i] to 0 bind bad:One to a[i] set i to i+1}", "refinement", None),
        ("if n>4{return 0} while i<n{set a[i] to 1 bind bad:One to b[i] set i to i+1}", "refinement", None),
        ("if n>4{return 0} while i<n{set a[i] to 1 set i to i+1} bind bad to i-1", "arithmetic", None),
        ("if n>4{return 0} while i<n{set i to i+18446744073709551615}", "consecution", Some("including overshoot")),
        ("if n>4{return 0} while i<n{if flag{continue} set i to i+1}", "consecution", Some("counter progress")),
        ("if n>4{return 0} while i<n{bind old to a set a[i] to i set t to t+old[i] set i to i+1}", "consecution", Some("accumulator change")),
    ];
    for (body, obligation, component) in failures {
        let source = format!(
            "{declarations}{body} return 0}}
            function main()->natural{{return f(4,5,Limit{{value:4}},true)}}"
        );
        for command in ["check", "build"] {
            let d = rejected_array_json(command, &source);
            let details = &d["details"];
            assert_eq!(d["code"], "F1105", "{command} {body}: {d}");
            assert_eq!(details["abstraction"], "loop-invariant", "{body}: {d}");
            assert_eq!(details["obligation"], obligation, "{body}: {d}");
            if obligation == "index" {
                assert_eq!(details["length"], "4", "{body}: {d}");
            }
            if let Some(component) = component {
                assert!(
                    details["component"]
                        .as_str()
                        .is_some_and(|s| s.contains(component)),
                    "{body}: {d}"
                );
            }
        }
    }
}
