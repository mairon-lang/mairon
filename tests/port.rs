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
    let source = "import arithmetic function is_zero(n:u16)->bool { return n == 0 } function main() -> u16 { bind n to 20 if is_zero(n) { return 0 } else { return arithmetic.bump(n) * 2 } }";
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
    forge(
        "check",
        "function f(s: Secret<u16>)->u16{return 1}",
        Some("expected"),
    );
    let helpers = "function sink(value: u16) -> u16 ! {Console} { return value } function keep(key: Unseen<u16>) -> Unseen<u16> { return key } ";
    for (function, error) in [
        ("function f(key: Unseen<u16>) -> Unseen<u16> { bind next to keep(key) return next }", None),
        ("function f(key: Unseen<u16>) -> u16 { return 1 }", None),
        ("function f(key: Unseen<u16>) -> u16 { bind alias to key if alias == 0 { return 1 } else { return 0 } }", Some("secret values cannot control a branch")),
        ("function f(key: Unseen<u16>) -> u16 { return key + 1 }", Some("secret values cannot be used in arithmetic")),
        ("function f(key: Unseen<u16>) -> u16 { return key }", Some("secret value cannot become a public value")),
        ("function f(key: Unseen<u16>) -> u16 ! {Console} { return sink(keep(key)) }", Some("secret value cannot become a public value")),
        ("function f(key: Unseen<u16>) -> Unseen<u16> { bind alias to key return key }", Some("already moved")),
        ("function f() -> Unseen<u16> { return 7 }", Some("expected a secret value")),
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
        "import leaf function f() -> Unseen<u16> { return leaf.secret() }",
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
    let source = "function f()->u16 {return 1} function g()->u16 {return f()}";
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
function probe(p: show FileRead)->u16 ! {Disk} {
    if bind h to Disk.open(p) { Disk.close(h) return 1 } else { return 0 }
}

function wrap(n: u16)->Unseen<u16> {return Unseen(n)}
function classify(p: show FileRead)->Unseen<u16> ! {Disk} {
    bind n to probe(p)
    if n == 1 {return wrap(3)} else {return wrap(4)}
}
function fixed()->Unseen<u16> {return wrap(2)}
function matches_source(input:UnseenSource<u16>)->Unseen<bool>{return UnseenSource.read(input) == 23}";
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
    let source = "import helper function main()->u16{return helper.f()}";
    fs::write(&entry, source).unwrap();
    fs::write(&helper, "export function f()->u16{return 3}").unwrap();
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
    fs::write(&helper, "export function f()->u16{return 4}").unwrap();
    assert!(!replay(&record));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn interval_replay_lists_coverage_and_rejects_modified_ranges() {
    let dir = std::env::temp_dir().join(format!("forge-intervals-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let cert = dir.join("proof.json");
    let text="type Small = u16 where itself <= 5 type EvenRange = u16 where itself >= 2 && itself <= 12 function twice(x:Small)->EvenRange { bind n to x+1 return n*2 } function main()->u16{return twice(3)}";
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
    let main_source = "import helper function same()->u16{return 1}";
    let helper_source = "function same()->u16{return 2}";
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
        "interval_evidence":{"rule":"u16-interval-v1",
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
            " function 'same'()->u16{return 3}",
            "distinct, non-reserved function names",
        ),
        (
            " function other(n:u16,n:u16)->u16{return n}",
            "distinct parameter names",
        ),
        (
            " type Empty = u16 where itself <= 1 && itself != 0 && itself != 1",
            "inhabited refinement",
        ),
        (" type Empty = u16 where itself < 0", "inhabited refinement"),
        (
            " type Empty = u16 where itself > 18446744073709551615",
            "inhabited refinement",
        ),
        (
            " type FileRead = u16 where itself == 2",
            "distinct, non-reserved type names",
        ),
        (
            " type Other = i16 where itself == 1",
            "u16 refinement bases",
        ),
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
    forge("check","function guard(b: bool) -> bool { return b == false } function f(n:u16)->u16 { bind fits to n < 100 if guard(fits) {return 1} else {return n+1} }",Some("65536"));
    forge(
        "check",
        "function f(n:u16)->u16 { bind fits to n < 100 if fits {return n+1} else {return 1} }",
        None,
    );
    forge(
        "check",
        "function f(n:Unseen<u16>,m:u16)->Unseen<bool> {return m < n}",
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
        ("function f(a:Unseen<bool>)->u16 {if a {return 1} else {return 0}}","secret values cannot control"),
        ("function f(a:Unseen<u16>)->bool {return a == 1}","cannot become a public value"),
        ("function f(a:Unseen<u16>)->u16 {bind same to a == 1 if same {return 1} else {return 0}}","secret values cannot control"),
        ("function f(a:Unseen<bool>)->Unseen<bool>{return a == a}","already moved"),
        ("function f(a:bool)->bool {return a == 1}","compatible scalar"),
        ("function f(a:bool)->u16 {return a}","implicit scalar conversions"),
        ("function f(a:u16)->bool {return a}","implicit scalar conversions"),
        ("function f(a:u16)->u16 {if a {return 1} else {return 0}}","guard requires a public bool"),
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
    fs::write(&source, "function main() -> u16 { return 33090 }").unwrap();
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
    fs::write(&bin, &bytes[..bytes.len() - 56]).unwrap();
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
        "function main() -> u16 { return ((12 * 8 + 4) / 5 - 2) % 7 }",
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
        "function main() -> u16 { return ((8 * 12 + 4) / 5 - 2) % 7 }",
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
    let source="function main(input:UnseenSource<u16>)->u16 {bind credential to UnseenSource.read(input) return 0}";
    forge("check", source, None);
    forge("check","function take(input:UnseenSource<u16>)->Unseen<u16>{return UnseenSource.read(input)} function f(input:UnseenSource<u16>)->Unseen<bool>{return take(input)==7}",None);
    for (source,reason) in [
        ("function f(input:UnseenSource<u16>)->u16{bind a to UnseenSource.read(input) bind b to UnseenSource.read(input) return 0}","already moved"),
        ("function f(input:UnseenSource<u16>)->u16{return 0}","without a move"),
        ("function f(input:UnseenSource<u16>,b:bool)->u16{if b {bind a to UnseenSource.read(input) return 0} else {return 1}}","without a move"),
        ("function f(input:UnseenSource<u16>)->u16{return UnseenSource.read(input)}","cannot become a public value"),
        ("function f()->Unseen<u16>{return UnseenSource.read(7)}","requires an owned UnseenSource"),
        ("linear resource Input function f(x:Input)->Unseen<u16>{return UnseenSource.read(x)}","requires an owned UnseenSource"),
        ("function f(input:show UnseenSource<u16>)->u16{return 0}","must be owned"),
        ("function f(input:UnseenSource<bool>)->u16{return 0}","supports only u16"),
        ("linear resource UnseenSource","reserved secret type"),
        ("function UnseenSource()->u16{return 0}","host-issued capability"),
    ] {forge("check",source,Some(reason));}
}
#[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
#[test]
fn hosted_acquisition_checks_identity_and_cleanup_before_reading() {
    let source="function main(input:UnseenSource<u16>)->u16 {bind credential to UnseenSource.read(input) return 0}";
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
    fs::write(&path, "function main() -> u16 { return 7 }").unwrap();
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
    fs::write(&source,"function main(input:UnseenSource<u16>)->u16 { bind x to UnseenSource.read(input) bind y to x bind b to 7 <= y bind c to b != false bind d to c return 65535 }").unwrap();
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
    fs::write(&source,"function main(input:UnseenSource<u16>)->u16 { bind x to UnseenSource.read(input) bind y to x bind c to false != (7 <= y) bind d to c return 65535 }").unwrap();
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
        "function main(input:UnseenSource<u16>)->u16 { bind x to UnseenSource.read(input) bind b to (x == 7) != (1 == 1) return 0 }",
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
    fs::write(&source, "function main() -> u16 { return 65520 + 10 + 5 }").unwrap();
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
        "function main()->u16{return 65520 + 5 + 10}",
        "function main()->u16{return 65535}",
        "type Positive = u16 where itself > 0 function main()->u16{return 65520 + 10 + 5}",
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
        let program=format!("function choose(flag:bool, a:u16, b:u16)->u16 {{ if flag {{return a}} else {{return b}} }} function main()->u16 {{bind a to 3 * 7 bind b to 4 * 5 bind c to 9 - 2 bind d to 32 / 4 bind v to choose({flag}, a + b, c + d) return v }}");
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
            .any(|w| w == [0x89, 0x44, 0x24]));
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
    let text="type Small = u16 where itself <= 3 type InputSmall = u16 where itself <= 3 function reduce(n:u16)->Small {return n % 4} function consume(n:InputSmall)->u16 {return n} function forward(n:u16)->u16 {bind x to n % 3 return consume(x)} function unused(n:u16)->u16 {if n <= 3 {return consume(n)} else {return consume(n % 4)}} function main()->u16{return forward(reduce(0))}";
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
        type Small = u16 where itself <= 3
        type Zero = u16 where itself == 0
        type One = u16 where itself == 1
        type Two = u16 where itself == 2
        type Positive = u16 where itself > 0
        type BelowMax = u16 where itself < 65535
        type EvenSample = u16 where itself <= 4 && itself != 1 && itself != 3
        type Thirds = u16 where itself <= 6 && itself != 1 && itself != 2 && itself != 4 && itself != 5
        function reduce(n:u16) -> Small { return n % 4 }
        function probe(permit:show FileRead, n:u16) -> Small ! {Disk} {
            if bind file to Disk.open(permit) {
                Disk.close(file)
                return reduce(n)
            } else {
                if n <= 3 { return n } else { return 0 }
            }
        }
        function same(n:u16) -> Zero { return n - n }
        function offset(n:u16) -> One {
            if n < 65535 {
                bind successor to n + 1
                bind copy to successor
                return copy - n
            } else { return 1 }
        }
        function ordered(a:u16, b:u16) -> u16 {
            if a >= b { return a - b } else { return 0 }
        }
        function strict(a:u16, b:u16) -> Positive {
            if a <= b { return 1 } else { return a - b }
        }
        function adjacent(a:BelowMax, b:u16) -> One {
            if a + 1 == b {
                bind copy to b
                return copy - a
            } else { return 1 }
        }
        function indirect(a:u16, b:u16, c:u16) -> u16 {
            if a >= b {
                if b >= c { return a - c } else { return 0 }
            } else { return 0 }
        }
        function exact_chain(a:BelowMax, b:BelowMax, c:u16) -> Two {
            if b == a + 1 {
                if b + 1 == c { return c - a } else { return 2 }
            } else { return 2 }
        }
        function remainder_sample(n:u16) -> EvenSample {
            bind residue to n % 3
            return residue + residue
        }
        function multiples(n:u16) -> Thirds { return 3 * (n % 3) }
        function accept_even(even:EvenSample) -> u16 { return even }
        function pass_even(n:u16) -> u16 { return accept_even(4 - 2 * (n % 3)) }
        function repeated_remainders(n:u16) -> Zero {
            return (n % 3) - (n % 3)
        }
        function alias_remainder(n:u16) -> Zero {
            bind residue to n % 3
            return residue - (n % 3)
        }
        function twice_remainder(n:u16) -> EvenSample {
            return (n % 3) + (n % 3)
        }
        function reordered_products(n:u16) -> Zero {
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
        function rounded_remainder(n:u16) -> Small {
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
    fs::write(&entry, "function remainder(n:u16) -> u16 { return n - 3 * (n / 3) } function main() -> u16 { return 1 }").unwrap();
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
    fs::write(
        &entry,
        "function main() -> u16 { bind x to 3 if x < 4294967296 { return 7 } else { return 9 } }",
    )
    .unwrap();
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
    assert_eq!(
        record["constant_evaluation"]["category"],
        "unsupported-encoding"
    );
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
type Small = u16 where itself <= 1000
type SafeInput = u16 where itself <= 65534

function increment(n: SafeInput) -> u16 {
    return n + 1
}

function classify(n: u16, flag: bool) -> SafeInput {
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

function sum7(a: Small, b: Small, c: Small, d: Small, e: Small, f: Small, g: Small) -> u16 {
    return a + b + c + d + e + f + g
}

function main() -> u16 {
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
        .windows(4)
        .position(|w| w == [0x39, 0xc8, 0x0f, 0x93])
        .expect("CMP+SETGE in classify");
    cmp_mut[code_start + pos + 3] = 0x97;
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
    let footer_start = original.len() - 56;
    let img_len = u64::from_le_bytes(
        original[footer_start + 16..footer_start + 24]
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

    let footer_start = original.len() - 56;
    let mut header: [u8; 24] = original[footer_start..footer_start + 24]
        .try_into()
        .unwrap();
    let old_img_len = u64::from_le_bytes(header[16..24].try_into().unwrap()) as usize;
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

    header[16..24].copy_from_slice(&(new_image.len() as u64).to_le_bytes());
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
fn mr023_executable_rejects_discarded_unsafe_arithmetic() {
    let dir = std::env::temp_dir().join(format!("forge-mr023-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let image = dir.join(format!("app{}", std::env::consts::EXE_SUFFIX));
    let mutated = dir.join(format!("mutated{}", std::env::consts::EXE_SUFFIX));
    let source = "\
type SafeInput = u16 where itself <= 65534

function increment(n: SafeInput) -> u16 {
    return n + 1
}

function main() -> u16 {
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

    // 1. Discarded division-by-zero (`1 / 0`) whose EAX result is overwritten by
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
            0x31, 0xd2, 0xf7, 0xf1, // XOR EDX, EDX; DIV ECX (1 / 0!)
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
        div_err.contains("machine arithmetic lacks a matching verified semantic obligation"),
        "unexpected rejection reason for discarded div-by-zero: {div_err}"
    );

    // 2. Discarded unjustified overflowing addition (`65535 + 65535`) whose EAX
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
            0x01, 0xc8, // ADD EAX, ECX (unjustified 65535 + 65535!)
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
fn mr024_executable_rejects_invalid_native_call_preconditions() {
    let dir = std::env::temp_dir().join(format!("forge-mr024-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir).unwrap();
    let entry = dir.join("main.mai");
    let image = dir.join(format!("app{}", std::env::consts::EXE_SUFFIX));
    let mutated = dir.join(format!("mutated{}", std::env::consts::EXE_SUFFIX));
    let source = "\
type NonZero = u16 where itself >= 1

function invert(d: NonZero) -> u16 {
    return 100 / d
}

function main() -> u16 {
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
fn mr025_executable_rejects_overlapping_stack_widths() {
    let dir = std::env::temp_dir().join(format!("forge-mr025-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir).unwrap();
    let binary = env!("CARGO_BIN_EXE_forge");

    // Case 1: Mixed-width overlapping local write.
    // A 64-bit store at [RSP + local0] overwrites [local0..local0+8], which
    // overlaps the 32-bit local at [RSP + local0 + 4]. The subsequent 32-bit
    // load of [RSP + local0 + 4] would previously have obtained a stale value.
    let entry1 = dir.join("mixed.mai");
    let image1 = dir.join(format!("mixed{}", std::env::consts::EXE_SUFFIX));
    let mutated1 = dir.join(format!("mixed_mut{}", std::env::consts::EXE_SUFFIX));
    fs::write(
        &entry1,
        "\
function id(x: u16) -> u16 {
    return x
}

function main() -> u16 {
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
        let local1: u8 = local0 + 4;
        // Find `MOV [RSP+local1], EAX` (stores `b = 20`) and immediately follow
        // it with a 64-bit `MOV [RSP+local0], RAX` overlapping [local0..local0+8]
        // before the original 32-bit load of `[RSP+local1]` for `id(b)`.
        let store_b = [0x89, 0x44, 0x24, local1];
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
        "must reject 32-bit load after overlapping 64-bit write"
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
type Small = u16 where itself <= 1000

function sum7(a: Small, b: Small, c: Small, d: Small, e: Small, f: Small, g: Small) -> u16 {
    return a + b + c + d + e + f + g
}

function main() -> u16 {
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
