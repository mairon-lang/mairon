use std::{
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};

const PORT: &str = "type Port = u16 where self >= 1 && self <= 65535\n";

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
fn example_parses_and_checks() {
    for command in ["parse", "check"] {
        forge(command, include_str!("../examples/port.mai"), None);
    }
}

#[test]
fn skill_examples_pass_the_checker() {
    let skill = include_str!("../skills/mairon-lang/SKILL.md");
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
        "fn middle() -> u16 ! {Disk, Env} { return leaf() } fn leaf() -> u16 ! {Env} { return 7 }";
    forge(
        "check",
        &format!("fn root() -> u16 ! {{Env, Disk}} {{ return middle() }} {chain}"),
        None,
    );
    forge(
        "check",
        &format!("fn root() -> u16 ! {{Env}} {{ return middle() }} {chain}"),
        Some("requires capability 'Disk'"),
    );
    forge(
        "check",
        "fn pure() -> u16 { return effect() } fn effect() -> u16 ! {Network} { return 0 }",
        Some("requires capability 'Network'"),
    );
    for (effects, error) in [
        ("Disk,Disk", "duplicate capability"),
        ("Magic", "unknown capability"),
        ("Shadow", "requires module approval"),
    ] {
        forge(
            "check",
            &format!("fn f() -> u16 ! {{{effects}}} {{ return 1 }}"),
            Some(error),
        );
    }
}

#[test]
fn calls_check_both_sides_of_the_contract() {
    let id = "fn id(p: Port) -> Port { return p }";
    for (body, error) in [
        ("id(443)", None),
        ("id(p)", Some("counterexample p = 0")),
        ("id(0)", Some("0 violates")),
        ("id()", Some("expected 1 arguments")),
        ("missing(1)", Some("unknown function")),
    ] {
        forge(
            "check",
            &format!("{PORT}{id} fn f(p: u16) -> Port {{ return {body} }}"),
            error,
        );
    }
    forge(
        "check",
        &format!("{PORT}fn any() -> u16 {{ return 7 }} fn f() -> Port {{ return any() }}"),
        Some("cannot return 'Port'"),
    );
}

#[test]
fn missing_solver_fails_verification_only() {
    let example = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples/port.mai");
    for (command, succeeds) in [("parse", true), ("check", false)] {
        let output = Command::new(env!("CARGO_BIN_EXE_forge"))
            .env("MAIRON_Z3", example.join("missing-solver"))
            .arg(command)
            .arg(&example)
            .output()
            .unwrap();
        assert_eq!(output.status.success(), succeeds);
        if !succeeds {
            assert!(String::from_utf8_lossy(&output.stderr).contains("could not start Z3"));
        }
    }
}

#[test]
fn solver_preserves_full_width_decimal_values() {
    forge(
        "check",
        "fn wide() -> u16 { return 18446744073709551615 }",
        Some("18446744073709551615 is outside u16"),
    );
    forge(
        "check",
        "type All = u16 where self < 18446744073709551615 fn f(p: u16) -> All { return p }",
        None,
    );
}

#[test]
fn invalid_returns_have_distinct_diagnostics() {
    for (value, error) in [
        ("0", "0 violates self >= 1"),
        ("65536", "65536 is outside u16"),
    ] {
        forge(
            "check",
            &format!("{PORT}fn f() -> Port {{\n return {value}\n}}"),
            Some(&format!(":3:9: cannot return 'Port': {error}")),
        );
    }
    forge(
        "check",
        &format!("{PORT}fn f(p: u16) -> Port {{ return p }}"),
        Some("counterexample p = 0"),
    );
}

#[test]
fn proof_checks_interior_holes_and_different_refinements() {
    let types = "type A = u16 where self > 9 && self < 20\ntype B = u16 where self != 15\n";
    forge(
        "check",
        &format!("{types}fn f(p: A) -> B {{ return p }}"),
        Some("counterexample p = 15"),
    );
    forge(
        "check",
        &format!(
            "{PORT}type Positive = u16 where self > 0\nfn f(p: Positive) -> Port {{ return p }}"
        ),
        None,
    );
}

#[test]
fn unsupported_or_ill_formed_code_fails_closed() {
    for (source, error) in [
        ("fn f() -> u16 { shadow { return 7 } }", "found 'shadow'"),
        ("fn f() -> u16 { return 2 + 3 }", "found '+'"),
        ("fn f() -> u16 { return p }", "unknown parameter"),
        (
            "fn f(p: Mystery) -> u16 { return 1 }",
            "unknown or unsupported type",
        ),
        (
            "fn f(p: u16, r#p: u16) -> u16 { return p }",
            "duplicate parameter",
        ),
        ("type Bad = u16 where self > 0 || self == 0", "found '||'"),
        ("fn f() -> u16 { return 7", "end of file"),
    ] {
        forge("check", source, Some(error));
    }
}
