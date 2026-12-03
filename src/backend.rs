use crate::check::native::{Arithmetic, Block, Comparison, Exit, Expr, Program};
use std::{
    env, fs,
    io::Write as _,
    path::{Path, PathBuf},
    process::{self, Stdio},
};

pub struct GeneratedSource(String);

pub fn lower(program: &Program) -> GeneratedSource {
    let mut out = String::from("#![forbid(unsafe_code)]\n#![allow(dead_code, unused_variables)]\n");
    for f in program.functions() {
        let params = f
            .parameters
            .iter()
            .map(|id| format!("v{id}: u16"))
            .collect::<Vec<_>>()
            .join(", ");
        out.push_str(&format!("fn f{}({params}) -> u16 {{\n", f.id));
        emit_block(&mut out, &f.body);
        out.push_str("}\n");
    }
    out.push_str(&format!(
        "fn main() {{ println!(\"{{}}\", f{}()); }}\n",
        program.entry()
    ));
    GeneratedSource(out)
}

fn emit_block(out: &mut String, block: &Block) {
    for (id, value) in &block.bindings {
        out.push_str(&format!("let v{id} = {};\n", expression(value)));
    }
    match &block.exit {
        Exit::Return(value) => out.push_str(&expression(value)),
        Exit::If {
            local,
            comparison,
            bound,
            yes,
            no,
        } => {
            let op = match comparison {
                Comparison::Equal => "==",
                Comparison::Unequal => "!=",
                Comparison::Less => "<",
                Comparison::LessEqual => "<=",
                Comparison::Greater => ">",
                Comparison::GreaterEqual => ">=",
            };
            out.push_str(&format!("if u64::from(v{local}) {op} {bound}u64 {{\n"));
            emit_block(out, yes);
            out.push_str("} else {\n");
            emit_block(out, no);
            out.push('}');
        }
    }
    out.push('\n');
}

fn expression(expr: &Expr) -> String {
    match expr {
        Expr::Constant(n) => format!("{n}u16"),
        Expr::Local(id) => format!("v{id}"),
        Expr::Call(id, args) => format!(
            "f{id}({})",
            args.iter().map(expression).collect::<Vec<_>>().join(", ")
        ),
        Expr::Binary(op, a, b) => {
            let method = match op {
                Arithmetic::Add => "checked_add",
                Arithmetic::Subtract => "checked_sub",
                Arithmetic::Multiply => "checked_mul",
                Arithmetic::Divide => "checked_div",
                Arithmetic::Remainder => "checked_rem",
            };
            format!(
                "({}).{method}({}).expect(\"verified Mairon arithmetic\")",
                expression(a),
                expression(b)
            )
        }
    }
}

struct Staging(PathBuf);

impl Drop for Staging {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn file_digest(path: &Path) -> Result<String, String> {
    use sha2::{Digest, Sha256};
    let mut input =
        fs::File::open(path).map_err(|e| format!("could not open {}: {e}", path.display()))?;
    let mut hash = Sha256::new();
    std::io::copy(&mut input, &mut hash)
        .map_err(|e| format!("could not hash {}: {e}", path.display()))?;
    Ok(format!("{:x}", hash.finalize()))
}

pub fn compile(source: &GeneratedSource, output: &Path) -> Result<serde_json::Value, String> {
    let parent = output
        .parent()
        .filter(|path| !path.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let staging = (0..100)
        .find_map(|index| {
            let path = parent.join(format!(".forge-{}-{index}", process::id()));
            match crate::staging::create(&path) {
                Ok(()) => Some(Ok(Staging(path))),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => None,
                Err(error) => Some(Err(error)),
            }
        })
        .ok_or("could not allocate a build staging directory")?
        .map_err(|error| format!("could not create build staging directory: {error}"))?;
    let staging_dir = staging.0.canonicalize().map_err(|e| e.to_string())?;
    let binary = staging_dir.join(format!("program{}", env::consts::EXE_SUFFIX));
    use sha2::{Digest, Sha256};
    let rustc = Path::new(
        option_env!("FORGE_TRUSTED_RUSTC").ok_or("Forge was built without a trusted rustc path")?,
    );
    let digest = option_env!("FORGE_TRUSTED_RUSTC_SHA256")
        .ok_or("Forge was built without a trusted rustc digest")?;
    if !rustc.is_absolute() {
        return Err("trusted rustc must have an absolute path".into());
    }
    let rustc_identity = file_digest(rustc)?;
    if !rustc_identity.eq_ignore_ascii_case(digest) {
        return Err("trusted rustc integrity check failed".into());
    }
    let (mut command, toolchain_identity) = crate::toolchain::compiler(rustc, &staging_dir)?;
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
    }
    let mut compiler = command
        .args([
            "--edition=2021",
            "--crate-name",
            "mairon_program",
            "-C",
            "opt-level=2",
            "-o",
        ])
        .arg(&binary)
        .arg("-")
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|error| format!("could not start rustc: {error}"))?;
    use std::{
        io::Read,
        thread,
        time::{Duration, Instant},
    };
    let mut input = compiler.stdin.take().expect("piped stdin");
    let errors = compiler.stderr.take().expect("piped stderr");
    let bytes = source.0.clone();
    let writer = thread::spawn(move || input.write_all(bytes.as_bytes()));
    let reader = thread::spawn(move || {
        let mut bytes = Vec::new();
        errors.take(65537).read_to_end(&mut bytes)?;
        if bytes.len() > 65536 {
            return Err(std::io::Error::other(
                "native diagnostic output limit exceeded",
            ));
        }
        Ok(bytes)
    });
    let deadline = Instant::now() + Duration::from_secs(60);
    let status = loop {
        match compiler.try_wait() {
            Ok(Some(s)) if writer.is_finished() && reader.is_finished() => break s,
            Ok(_) if Instant::now() < deadline => thread::sleep(Duration::from_millis(10)),
            result => {
                #[cfg(target_os = "linux")]
                // SAFETY: rustc is launched as group leader for this compilation.
                unsafe {
                    libc::kill(-(compiler.id() as i32), libc::SIGKILL);
                }
                let _ = compiler.kill();
                let _ = compiler.wait();
                return Err(result.err().map_or_else(
                    || "native compilation deadline exceeded".into(),
                    |e| format!("could not supervise rustc: {e}"),
                ));
            }
        }
    };
    let stderr = reader
        .join()
        .map_err(|_| "native diagnostics worker failed")?
        .map_err(|e| e.to_string())?;
    let written = writer.join().map_err(|_| "native input worker failed")?;
    if !status.success() {
        return Err(format!(
            "native compilation failed:\n{}",
            String::from_utf8_lossy(&stderr)
        ));
    }
    written.map_err(|e| format!("could not send source to rustc: {e}"))?;
    // The staging directory is on the destination filesystem. Publish the
    // measured handle atomically and fail if the destination already exists.
    let forge_path = env::current_exe().map_err(|e| format!("could not locate Forge: {e}"))?;
    let mut artifact = crate::staging::locked_file(&binary, true).map_err(|e| e.to_string())?;
    let mut artifact_hash = Sha256::new();
    std::io::copy(&mut artifact, &mut artifact_hash).map_err(|e| e.to_string())?;
    let record = serde_json::json!({
        "schema": "forge.native-build.v1",
        "artifact_sha256": format!("{:x}",artifact_hash.finalize()),
        "generated_rust_sha256": format!("{:x}", Sha256::digest(source.0.as_bytes())),
        "forge_sha256": file_digest(&forge_path)?,
        "rustc_sha256": rustc_identity,
        "native_toolchain_sha256": toolchain_identity,
        "configured_z3_sha256": option_env!("FORGE_TRUSTED_Z3_SHA256"),
        "verification": "checked-public-u16"
    });
    crate::staging::publish(&artifact, &binary, output)
        .map_err(|error| format!("could not publish {}: {error}", output.display()))?;
    Ok(record)
}

#[cfg(all(test, target_os = "linux"))]
mod differential {
    use super::*;
    use std::collections::HashMap;
    #[derive(Clone, Copy)]
    enum Operation {
        Add,
        Subtract,
        Multiply,
        Divide,
        Remainder,
    }
    struct Case {
        op: Operation,
        constant: u16,
        input_first: bool,
        threshold: u16,
        upper: bool,
    }
    impl Case {
        fn source(&self, id: usize) -> String {
            let operator = match self.op {
                Operation::Add => "+",
                Operation::Subtract => "-",
                Operation::Multiply => "*",
                Operation::Divide => "/",
                Operation::Remainder => "%",
            };
            let k = self.constant.to_string();
            let (left, right) = if self.input_first {
                ("n", k.as_str())
            } else {
                (k.as_str(), "n")
            };
            let guard = if self.upper { "<=" } else { ">=" };
            format!("function sample{id}(n:u16)->u16 {{ if n {guard} {} {{return {left} {operator} {right}}} else {{return 0}} }}",self.threshold)
        }
        // Evaluate with widened mathematical operands and explicitly check
        // representability at the expression boundary.
        fn interpret(&self, n: u16) -> Option<u16> {
            if (self.upper && n > self.threshold) || (!self.upper && n < self.threshold) {
                return Some(0);
            }
            let (a, b) = if self.input_first {
                (n, self.constant)
            } else {
                (self.constant, n)
            };
            let (a, b) = (i64::from(a), i64::from(b));
            u16::try_from(match self.op {
                Operation::Add => a + b,
                Operation::Subtract => a - b,
                Operation::Multiply => a * b,
                Operation::Divide => a.checked_div(b)?,
                Operation::Remainder => a.checked_rem(b)?,
            })
            .ok()
        }
    }
    #[test]
    fn guarded_arithmetic_agrees_with_reference_for_all_u16_inputs() {
        use Operation::*;
        let cases = [
            (Add, 1, true, 65534, true),
            (Subtract, 1, true, 1, false),
            (Multiply, 2, true, 32767, true),
            (Divide, 100, false, 1, false),
            (Remainder, 97, true, 65535, true),
        ];
        let cases = cases.map(|(op, constant, input_first, threshold, upper)| Case {
            op,
            constant,
            input_first,
            threshold,
            upper,
        });
        let mut source = cases
            .iter()
            .enumerate()
            .map(|(i, c)| c.source(i))
            .collect::<Vec<_>>()
            .join(" ");
        source.push_str(" function main()->u16 {return sample0(0)}");
        let programs =
            [crate::parser::parse(crate::lexer::lex(&source).unwrap(), source.len()).unwrap()];
        let imports = [HashMap::new()];
        let verified = crate::check::check(
            &crate::project::AdmittedProject::untrusted_fixture(&programs, &imports).unwrap(),
        )
        .unwrap();
        let mut rust = lower(&verified.native().unwrap());
        rust.0.truncate(rust.0.rfind("fn main()").unwrap());
        rust.0.push_str("fn main(){ for n in 0..=u16::MAX {");
        for f in &programs[0].functions[..cases.len()] {
            rust.0
                .push_str(&format!("println!(\"{{}}\",f{}(n));", f.name.offset));
        }
        rust.0.push_str("}}");
        let dir = env::temp_dir().join(format!("forge-exhaustive-{}", process::id()));
        fs::create_dir(&dir).unwrap();
        let output = dir.join("program");
        compile(&rust, &output).unwrap();
        let result = std::process::Command::new(output).output().unwrap();
        fs::remove_dir_all(dir).unwrap();
        assert!(result.status.success());
        let values = String::from_utf8(result.stdout).unwrap();
        let mut lines = values.lines();
        for n in 0..=u16::MAX {
            for case in &cases {
                assert_eq!(
                    lines.next().unwrap().parse::<u16>().ok(),
                    case.interpret(n),
                    "input {n}"
                );
            }
        }
        assert!(lines.next().is_none());
        for case in [
            Case {
                op: Add,
                constant: 1,
                input_first: true,
                threshold: 65535,
                upper: true,
            },
            Case {
                op: Divide,
                constant: 100,
                input_first: false,
                threshold: 0,
                upper: false,
            },
        ] {
            assert!((0..=u16::MAX).any(|n| case.interpret(n).is_none()));
            let text = case.source(0);
            let programs =
                [crate::parser::parse(crate::lexer::lex(&text).unwrap(), text.len()).unwrap()];
            let project =
                crate::project::AdmittedProject::untrusted_fixture(&programs, &imports).unwrap();
            assert!(crate::check::check(&project).is_err());
        }
    }
}
