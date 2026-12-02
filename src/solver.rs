use crate::parser::Refinement;
use std::{
    env,
    io::Write,
    path::PathBuf,
    process::{Command, Stdio},
};

pub enum Premise<'a> {
    Literal(u64),
    Typed(Option<&'a Refinement<'a>>),
}

fn domain(ty: Option<&Refinement<'_>>) -> String {
    let mut formula = String::from("(and (<= 0 x) (<= x 65535)");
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
            formula.push_str(&format!(" ({symbol} x {bound})"));
        }
    }
    formula.push(')');
    formula
}

fn executable() -> Result<PathBuf, String> {
    if let Some(path) = env::var_os("MAIRON_Z3") {
        let path = PathBuf::from(path);
        return path
            .is_absolute()
            .then_some(path)
            .ok_or_else(|| "MAIRON_Z3 must be an absolute executable path".into());
    }
    let name = if cfg!(windows) { "z3.exe" } else { "z3" };
    env::split_paths(&env::var_os("PATH").unwrap_or_default())
        .filter(|dir| dir.is_absolute()).map(|dir| dir.join(name)).find(|path| path.is_file())
        .ok_or_else(|| "Z3 unavailable\nhelp: install Z3 on PATH or set MAIRON_Z3 to its absolute executable path".into())
}

fn query(script: &str) -> Result<String, String> {
    let mut child = Command::new(executable()?)
        .args(["-in", "-smt2", "-T:5"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("could not start Z3: {e}"))?;
    let write = child
        .stdin
        .take()
        .expect("piped stdin")
        .write_all(script.as_bytes());
    let output = child
        .wait_with_output()
        .map_err(|e| format!("could not read Z3 response: {e}"))?;
    write.map_err(|e| format!("could not send proof obligation to Z3: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "Z3 failed ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    String::from_utf8(output.stdout).map_err(|_| "invalid Z3 response encoding".into())
}

pub fn counterexample(
    value: &Premise<'_>,
    target: Option<&Refinement<'_>>,
) -> Result<Option<u64>, String> {
    let premise = match value {
        Premise::Literal(n) => format!("(= x {n})"),
        Premise::Typed(ty) => domain(*ty),
    };
    let mut script = format!("(set-logic QF_LIA)\n(declare-const x Int)\n(assert {premise})\n(assert (not {}))\n(check-sat)\n", domain(target));
    match query(&script)?.trim() {
        "unsat" => return Ok(None),
        "sat" => (),
        status => return Err(format!("Z3 did not establish the proof: {status}")),
    }
    // Request a model only for satisfiable obligations. Z3 treats get-value
    // after unsat as a protocol error.
    script.push_str("(get-value (x))\n");
    let response = query(&script)?;
    let compact: String = response.split_whitespace().collect();
    compact
        .strip_prefix("sat((x")
        .and_then(|s| s.strip_suffix("))"))
        .and_then(|n| n.parse::<u64>().ok())
        .map(Some)
        .ok_or_else(|| format!("invalid Z3 counterexample: {}", response.trim()))
}
