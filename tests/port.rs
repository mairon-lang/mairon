use std::{
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};

const PORT: &str = "type Port = u16 where itself >= 1 && itself <= 65535\n";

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
        "function middle() -> u16 ! {Disk, Env} { return leaf() } function leaf() -> u16 ! {Env} { return 7 }";
    forge(
        "check",
        &format!("function root() -> u16 ! {{Env, Disk}} {{ return middle() }} {chain}"),
        None,
    );
    forge(
        "check",
        &format!("function root() -> u16 ! {{Env}} {{ return middle() }} {chain}"),
        Some("requires capability 'Disk'"),
    );
    forge(
        "check",
        "function pure() -> u16 { return effect() } function effect() -> u16 ! {Network} { return 0 }",
        Some("requires capability 'Network'"),
    );
    for (effects, error) in [
        ("Disk,Disk", "duplicate capability"),
        ("Magic", "unknown capability"),
        ("Shadow", "requires module approval"),
    ] {
        forge(
            "check",
            &format!("function f() -> u16 ! {{{effects}}} {{ return 1 }}"),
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
            &format!("{PORT}{id} function f(p: u16) -> Port {{ return {body} }}"),
            error,
        );
    }
    forge(
        "check",
        &format!(
            "{PORT}function any() -> u16 {{ return 7 }} function f() -> Port {{ return any() }}"
        ),
        Some("cannot return 'Port'"),
    );
}

#[test]
fn runtime_solver_substitution_fails_verification_only() {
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
            assert!(String::from_utf8_lossy(&output.stderr)
                .contains("untrusted runtime Z3 substitution"));
        }
    }
}

#[test]
fn solver_preserves_full_width_decimal_values() {
    forge(
        "check",
        "function wide() -> u16 { return 18446744073709551615 }",
        Some("18446744073709551615 is outside u16"),
    );
    forge(
        "check",
        "type All = u16 where itself < 18446744073709551615 function f(p: u16) -> All { return p }",
        None,
    );
}

#[test]
fn linear_transfers_are_nominal_and_exactly_once() {
    let declarations = "linear resource Socket linear resource File ";
    for (body, error) in [
        ("function pass(s: Socket) -> Socket { return s }", None),
        ("function f(s: Socket) -> u16 { return 1 + 1 }", Some("without a move")),
        ("function f(s: Socket) -> File { return s }", Some("differs from")),
        ("function f() -> Socket { return 1 }", Some("cannot produce resource")),
        ("function f(s: Socket) -> u16 { return s + 0 }", Some("arithmetic requires an integer")),
        ("function f(s: Socket) -> Socket { return pair(s,s) } function pair(a: Socket,b: Socket) -> Socket { return a }", Some("already moved")),
        ("function f(s: Socket) -> Socket { return pass(1) } function pass(x: Socket) -> Socket { return x }", Some("cannot produce resource")),
        ("type Socket = u16 where itself > 0", Some("duplicate type")),
    ] { forge("check", &format!("{declarations}{body}"), error); }
}

#[test]
fn guards_refine_both_arms_without_leaking_to_siblings() {
    let source =
        "function f(n: u16) -> u16 { bind d to n if d != 0 { return 7 / n } else { return 0 } }";
    forge("check", source, None);
    forge(
        "check",
        &source.replace("else { return 0", "else { return 7 / d"),
        Some("divisor is zero"),
    );
    forge("check", "function f(n: u16) -> u16 { if n > 0 { if n <= 5 { return n - 1 } else { return n } } else { return n } }", None);
    forge(
        "check",
        "function f(n: u16) -> u16 { if n == 0 { bind x to 1 return x } else { return x } }",
        Some("unknown parameter or local"),
    );
    forge(
        "check",
        "function f(n: u16) -> u16 { bind n to 2 return n }",
        Some("duplicate local"),
    );
    forge(
        "check",
        "function f() -> u16 { bind unused to 65536 return 1 }",
        Some("outside u16"),
    );
}

#[test]
fn resources_move_on_each_branch() {
    let valid = "function consume(a: FileHandle,b: FileHandle,n: u16) -> FileHandle ! {Disk} { Disk.close(a) return b } function f(s: FileHandle,t: FileHandle,n: u16) -> FileHandle ! {Disk} { bind x to s if n == 0 { return consume(x,t,n) } else { return consume(t,x,n) } }";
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
        Some("guard requires an integer"),
    );
}

#[test]
fn invalid_returns_have_distinct_diagnostics() {
    for (value, error) in [
        ("0", "0 violates itself >= 1"),
        ("65536", "65536 is outside u16"),
    ] {
        forge(
            "check",
            &format!("{PORT}function f() -> Port {{\n return {value}\n}}"),
            Some(error),
        );
    }
    forge(
        "check",
        &format!("{PORT}function f(p: u16) -> Port {{ return p }}"),
        Some("counterexample p = 0"),
    );
}

#[test]
fn proof_checks_interior_holes_and_different_refinements() {
    let types = "type A = u16 where itself > 9 && itself < 20\ntype B = u16 where itself != 15\n";
    forge(
        "check",
        &format!("{types}function f(p: A) -> B {{ return p }}"),
        Some("counterexample p = 15"),
    );
    forge(
        "check",
        &format!(
            "{PORT}type Positive = u16 where itself > 0\nfunction f(p: Positive) -> Port {{ return p }}"
        ),
        None,
    );
}

#[test]
fn unsupported_or_ill_formed_code_fails_closed() {
    for (source, error) in [
        (
            "function f() -> u16 { shadow { return 7 } }",
            ":1:23: shadow blocks are disabled by default",
        ),
        ("function f() -> u16 { return 2 + * 4 }", "found '*'"),
        ("function f() -> u16 { return p }", "unknown parameter"),
        (
            "function f(p: Mystery) -> u16 { return 1 }",
            "unknown or unsupported type",
        ),
        (
            "function f(p: u16, p: u16) -> u16 { return p }",
            "duplicate parameter",
        ),
        (
            "type Bad = u16 where itself > 0 || itself == 0",
            "found '||'",
        ),
        ("function f() -> u16 { return 7", "end of file"),
    ] {
        forge("check", source, Some(error));
    }
}

#[test]
fn addition_checks_bounds_and_preserves_input_identity() {
    forge(
        "check",
        "function inc(n: u16) -> u16 { return n + 1 }",
        Some("65535 + 1; 65536 is outside u16"),
    );
    forge("check", "function f() -> u16 { return 65535 + 0 }", None);
    forge(
        "check",
        "function f() -> u16 { return 65536 + 0 }",
        Some("outside u16"),
    );
    let types = "type Bit = u16 where itself <= 1 type EvenBitSum = u16 where itself != 1";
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
        ("256 * 256", Some("65536 is outside u16")),
        ("255 * 257", None),
        ("7 / 0", Some("divisor is zero")),
        ("7 % 0", Some("divisor is zero")),
    ] {
        forge(
            "check",
            &format!("function f() -> u16 {{ return {expr} }}"),
            error,
        );
    }
    for op in ["/", "%"] {
        forge(
            "check",
            &format!("function f(n: u16) -> u16 {{ return 7 {op} n }}"),
            Some("divisor is zero"),
        );
        forge(
            "check",
            &format!(
                "type NZ = u16 where itself != 0 function f(n: NZ) -> u16 {{ return 7 {op} n }}"
            ),
            None,
        );
    }
    for (expr, result) in [("7 / 3", 2), ("7 % 3", 1), ("n - n", 0)] {
        forge(
            "check",
            &format!(
                "type Exact = u16 where itself == {result} function f(n: u16) -> Exact {{ return {expr} }}"
            ),
            None,
        );
    }
    forge(
        "check",
        "function product(a: u16, b: u16) -> u16 { return a * b }",
        Some("outside u16"),
    );
}

#[test]
fn computed_values_retain_relations_across_guards_and_calls() {
    let source = "type Small = u16 where itself < 100 type NonZero = u16 where itself > 0 function id(p: NonZero) -> NonZero { return p } function f(n: Small) -> NonZero { bind next to n + 1 bind p to id(id(next - n)) return p }";
    forge("check", source, None);
    forge(
        "check",
        "function f(n: u16) -> u16 { bind half to n / 2 if half != 0 { return 1 / n } else { return 0 } }",
        None,
    );
    forge(
        "check",
        "type Exact = u16 where itself == 4 function f() -> Exact { return (2 + 3 * 4) - 6 - 4 }",
        None,
    );
    forge(
        "check",
        "function f(n: u16) -> u16 { bind unused to n + 1 return 0 }",
        Some("outside u16"),
    );
    forge(
        "check",
        "function f(n: u16) -> u16 { return (n + 1) - 1 }",
        Some("outside u16"),
    );
    forge(
        "check",
        "function env() -> u16 ! {Env} { return 1 } function f() -> u16 { bind x to 1 + env() return x }",
        Some("requires capability"),
    );
    forge("check","linear resource R function pass(x: R) -> R { return x } function f(x: R) -> R { bind y to pass(pass(x)) return y }",None);
}

#[test]
fn shared_loans_end_at_the_call_boundary() {
    let helpers = "linear resource R function read(x: show R) -> u16 {return 1} function both(x: show R,y: show R) -> u16 {return read(y)} function keep(x: R,n: u16) -> R {return x} function view(x: show R,y: R) -> R {return y} ";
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
        &format!("{helpers}function f(owned:R)->u16 {{ bind n to read(show owned) return n }}"),
        Some("without a move"),
    );
}

#[test]
fn shared_references_cannot_be_forged_or_escape() {
    let helpers =
        "linear resource File linear resource Socket function inspect(f:show File)->u16 {return 1} ";
    for (f, error) in [
        (
            "function f(s:show Socket)->u16 {return inspect(s)}",
            Some("expected a shared reference to 'File'"),
        ),
        (
            "function f(s:show Socket)->Socket {bind alias to s return alias}",
            Some("cannot transfer ownership"),
        ),
        (
            "function f()->u16 {return inspect(7)}",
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
    let helpers = "linear resource R function edit(x:lend R)->u16 {return 1} function read(x:show R)->u16 {return 1} function during(x:lend R,n:u16)->u16 {return n} function observe(x:show R,n:u16)->u16 {return n} function keep(x:R,n:u16)->R {return x} function handoff(x:lend R,y:R)->R {return y}";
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
            "{helpers} function independent(a:lend R,b:show R)->u16 {{ return during(lend a,read(b)) }}"
        ),
        None,
    );
}

#[test]
fn exclusive_references_move_and_reborrow() {
    let helpers =
        "linear resource R function edit(x:lend R)->u16 {return 1} function read(x:show R)->u16 {return 1}";
    for (f, error) in [
        (
            "function f(p:lend R)->u16 {bind a to edit(lend p) bind b to read(show p) return edit(lend p)}",
            None,
        ),
        ("function f(p:lend R)->u16 {start q at p return edit(lend q)}", None),
        (
            "function f(p:lend R)->u16 {bind q to p return edit(lend p)}",
            Some("already moved"),
        ),
        (
            "function f(p:show R)->u16 {return edit(lend p)}",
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
    let source = r#"function inspect(f: show FileHandle) -> u16 { return 1 }
function probe(permit: show FileRead, n: u16) -> u16 ! {Disk} {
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
        "function close(f: FileHandle) -> u16 { Disk.close(f) return 0 }",
        Some("Disk.close requires capability 'Disk'"),
    );
    forge(
        "check",
        "function close(f: show FileHandle) -> u16 ! {Disk} { Disk.close(f) return 0 }",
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
function shadow_probe(permit: show FileRead) -> u16 ! {Disk} {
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
    let source = "function 'shadow'(to: u16, at: u16) -> u16 { bind 'start' to to start 'bind' at at return ('start' + 'bind') % 2 } function 'function'() -> u16 { return 'shadow'(7, 0) }";
    // Narrow the inputs so this tests naming and separators independently of overflow.
    let source = format!(
        "type Small = u16 where itself <= 7 {}",
        source.replace("to: u16, at: u16", "to: Small, at: Small")
    );
    forge("parse", &source, None);
    forge("check", &source, None);
    forge(
        "check",
        "function fn(pub: u16, let: u16, self: u16) -> u16 { return self }",
        None,
    );
    forge(
        "check",
        "function f(name: u16, 'name': u16) -> u16 { return name }",
        Some("duplicate parameter"),
    );
    for (source, error) in [
        (
            "'function' f() -> u16 { return 7 }",
            "expected a declaration",
        ),
        ("function f() -> u16 { 'return' 7 }", "expected return"),
        ("type Bad = u16 where self > 0", "expected itself"),
        (
            "function f() -> u16 { bind x at 7 return x }",
            "expected to",
        ),
        (
            "function f() -> u16 { start x to 7 return x }",
            "expected at",
        ),
        ("fn f() -> u16 { return 7 }", "expected a declaration"),
        (
            "function f() -> u16 { let x = 7 return x }",
            "expected return",
        ),
        (
            "function f() -> u16 { bind 'myself' to 1 return 0 }",
            "cannot be escaped",
        ),
        ("type Bad = u16 where 'itself' > 0", "cannot be escaped"),
    ] {
        forge("check", source, Some(error));
    }
}

#[test]
fn lending_requires_a_mutable_binding_or_lend_parameter() {
    let helpers = "linear resource R function edit(x: lend R) -> u16 { return 1 } ";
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
        ("function f(r: lend R) -> u16 { return edit(lend r) }", None),
        (
            "function f(r: lend R) -> u16 { bind alias to r return edit(lend alias) }",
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
        "type Small = u16 where itself < 100 type Bounded = u16 where itself <= 100 export function bump(a: Small) -> Bounded { return a + 1 }",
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
        ("function main() -> u16 { return 65535 + 1 }", "outside u16"),
        (
            "function main() -> u16 { bind key to Unseen(7) return 42 }",
            "zeroization",
        ),
        (
            "function main() -> u16 { shadow { return 42 } }",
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
    let source = "import arithmetic function main() -> u16 { bind n to 20 if n == 0 { return 0 } else { return arithmetic.bump(n) * 2 } }";
    let output = run_build(source);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let result = Command::new(&executable).output().unwrap();
    assert!(result.status.success());
    assert_eq!(String::from_utf8_lossy(&result.stdout).trim(), "42");
    let output = run_build("function main() -> u16 { return 7 }");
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
    let helpers = "function sink(value: u16) -> u16 ! {Console} { return value } function keep(key: Secret<u16>) -> Unseen<u16> { return key } ";
    for (function, error) in [
        ("function f(key: Unseen<u16>) -> Secret<u16> { bind next to keep(key) return next }", None),
        ("function f(key: Secret<u16>) -> u16 { return 1 }", None),
        ("function f(key: Unseen<u16>) -> u16 { bind alias to key if alias == 0 { return 1 } else { return 0 } }", Some("secret values cannot control a branch")),
        ("function f(key: Unseen<u16>) -> u16 { return key + 1 }", Some("secret values cannot be used in arithmetic")),
        ("function f(key: Unseen<u16>) -> u16 { return key }", Some("secret value cannot become a public value")),
        ("function f(key: Unseen<u16>) -> u16 ! {Console} { return sink(keep(key)) }", Some("secret value cannot become a public value")),
        ("function f(key: Unseen<u16>) -> Secret<u16> { bind alias to key return key }", Some("already moved")),
        ("function f() -> Secret<u16> { return 7 }", Some("expected a secret value")),
        ("function f() -> Unseen<u16> { return Unseen(65536) }", Some("outside u16")),
        ("function f(key: Unseen<u64>) -> u16 { return 0 }", Some("currently support only u16")),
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
    let root = "import helper function main() -> u16 ! {Shadow} { return helper.assume() }";
    let module = "type Positive = u16 where itself > 0\nexport function assume() -> Positive ! {Shadow} {\n shadow { return 0 }\n}";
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
    fs::write(&helper, "import leaf\ntype Port = u16 where itself > 0\nexport function get(p: Port) -> u16 ! {Disk} { return leaf.read(p) }\nfunction hidden() -> u16 { return 1 }").unwrap();
    let good_leaf = "import main\nexport function read(p: u16) -> u16 ! {Disk} { return p }";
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
    let valid = "import helper\nfunction main() -> u16 ! {Disk} { return helper.get(7) }";
    check(valid, None);
    fs::write(&leaf, "export function read(p: u16) -> u16 ! {Disk} { return p } export function secret() -> Unseen<u16> { return Unseen(7) }").unwrap();
    check(
        "import leaf function f() -> Secret<u16> { return leaf.secret() }",
        None,
    );
    check(
        "import leaf function f() -> u16 { return leaf.secret() }",
        Some(("main.mai:1:", "secret value cannot become a public value")),
    );
    check(
        "import helper\nfunction main() -> u16 { return helper.get(7) }",
        Some(("main.mai:2:", "requires capability 'Disk'")),
    );
    check(
        "import helper\nfunction main() -> u16 ! {Disk} { return helper.get(0) }",
        Some(("main.mai:2:", "0 violates itself > 0")),
    );
    check(
        "import helper\nfunction main() -> u16 { return helper.hidden() }",
        Some(("main.mai:2:", "private")),
    );
    check(
        "import helper\nfunction main() -> u16 ! {Disk} { return leaf.read(7) }",
        Some(("main.mai:2:", "module is not imported")),
    );
    check(
        "import missing",
        Some(("main.mai:1:", "cannot resolve 'missing.mai'")),
    );
    fs::write(
        &leaf,
        "export function read(p: u16) -> u16 ! {Disk} { return 65536 }",
    )
    .unwrap();
    check("import helper", Some(("leaf.mai:1:", "outside u16")));
    fs::write(
        &leaf,
        "function unused(x: u16) -> u16 ! {Shadow} {\n if x == 0 { return 0 } else {\n  shadow { return x }\n }\n}",
    )
    .unwrap();
    check(
        "import helper",
        Some(("leaf.mai:3:3:", "shadow blocks are disabled by default")),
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
        "itself > 65535",
        "itself < 0",
        "itself > 18446744073709551615",
        "itself <= 1 && itself != 0 && itself != 1",
        "itself == 1 && itself == 2",
    ] {
        forge(
            "check",
            &format!(
                "type Empty = u16 where {predicate} function f(x: Empty) -> u16 {{ return x }}"
            ),
            Some("empty refinement"),
        );
    }
    forge("check", "type One = u16 where itself <= 1 && itself != 0 && itself != 0 function f() -> One { return 1 }", None);
}

#[test]
fn rejects_unbounded_calls_and_excessive_static_depth() {
    forge(
        "check",
        "function f() -> u16 { return f() }",
        Some("termination proof"),
    );
    forge(
        "check",
        "function f() -> u16 { return g() } function g() -> u16 { return f() }",
        Some("termination proof"),
    );
    let mut program = "function f0() -> u16 { return 7 }".to_owned();
    for i in 1..64 {
        program.push_str(&format!(
            " function f{i}() -> u16 {{ return f{}() }}",
            i - 1
        ));
    }
    forge("check", &program, None);
    program.push_str(" function f64() -> u16 { return f63() }");
    forge("check", &program, Some("64-frame limit"));
}

#[test]
fn disk_effect_alone_cannot_authorize_an_open() {
    forge("check", "function f(n: u16) -> u16 ! {Disk} { if bind h to Disk.open(n) { Disk.close(h) return 1 } else { return 0 } }", Some("FileRead authority"));
    forge("check", "linear resource FileRead", Some("duplicate type"));
}

#[test]
fn json_errors_report_source_positions() {
    let path = std::env::temp_dir().join(format!("mairon-json-{}.mai", std::process::id()));
    fs::write(&path, "function f() -> u16 { return missing }").unwrap();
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
    assert_eq!(record["column"], 30);
}

#[test]
fn aggregate_call_budget_counts_repeated_calls() {
    // Passing a shared reference avoids unrelated arithmetic proof work.
    let mut source = "linear resource R function f0(r: show R) -> u16 { return 1 }".to_owned();
    for i in 1..=19 {
        source.push_str(&format!(
            " function f{i}(r: show R) -> u16 {{ bind a to f{}(r) return f{}(r) }}",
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
        "export function 'match'(x: u16) -> u16 { if x == 0 { return 13 } else { return 29 } }",
    )
    .unwrap();
    fs::write(&entry,"import other function 'match'(x: u16) -> u16 { return 7 } function main() -> u16 { bind 'match' to 0 if 'match' == 0 { bind result to other.'match'('match') return result } else { bind result to 'match'(0) return result } }").unwrap();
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
    assert!(record["native_toolchain_sha256"]
        .as_str()
        .unwrap()
        .eq_ignore_ascii_case(env!("FORGE_NATIVE_TOOLCHAIN_SHA256")));
    assert_eq!(record["schema"], "forge.native-build.v1");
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
    let source = format!("function f() -> u16 {{ return ({chain})+{chain} }}");
    forge(
        "parse",
        &source,
        Some("expression nesting exceeds 64 levels"),
    );
    forge(
        "parse",
        &format!("function f() -> u16 {{ return {chain} }}"),
        None,
    );
}

#[test]
fn verification_diagnostics_preserve_structured_evidence() {
    let path = std::env::temp_dir().join(format!("mairon-evidence-{}.mai", std::process::id()));
    for (source, code, field, expected) in [
        (
            "function f() -> u16 { return 65535 + 1 }",
            "F1102",
            "/details/counterexample/left",
            serde_json::json!(65535),
        ),
        (
            "function f(s: Unseen<u16>) -> u16 { return s }",
            "F1302",
            "/details/actual_type",
            serde_json::json!("Unseen<u16>"),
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
    forge("check","function f(x: u16,a:u16,b:u16,v0:u16)->u16 { if v0 == 0 { return x + v0 } else { return b } }",None);
    forge("check","function f(x: u16,a:u16,b:u16,v0:u16)->u16 { if v0 == 0 { return x + a } else { return b } }",Some("outside u16"));
}

#[test]
fn unreachable_branches_still_require_valid_primitive_literals() {
    forge(
        "check",
        "function main()->u16 { bind x to 0 if x == 0 {return 1} else {return 65536} }",
        Some("outside u16"),
    );
    forge(
        "check",
        "function main()->u16 { bind x to 0 if x == 0 {return 1} else {return 1 / x} }",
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
    fs::write(&path, "function f()->u16 {return 1}").unwrap();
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
}
