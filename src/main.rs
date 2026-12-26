mod bootstrap;
mod budget;
mod check;
mod council;
mod instance;
mod lexer;
mod parser;
mod project;
mod shaper;
mod solver;
#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
mod solver_linux;
mod staging;
mod structural;
mod toolchain;

#[derive(Debug)]
pub struct Diagnostic(usize, usize, Message);
#[derive(Debug)]
struct Message {
    text: String,
    code: &'static str,
    category: &'static str,
    details: Option<Box<serde_json::Value>>,
}
impl Diagnostic {
    fn evidence(mut self, evidence: serde_json::Value) -> Self {
        self.2.details = Some(Box::new(evidence));
        self
    }
}
impl From<String> for Message {
    fn from(text: String) -> Self {
        Self {
            text,
            code: "F0002",
            details: None,
            category: "source",
        }
    }
}
impl From<&str> for Message {
    fn from(text: &str) -> Self {
        text.to_owned().into()
    }
}

use std::{env, process::ExitCode};

struct Report {
    human: String,
    structured: serde_json::Value,
}
impl From<String> for Report {
    fn from(human: String) -> Self {
        Self {
            structured: serde_json::json!({"code":"F0001","category":"driver","outcome":"rejected","message":human}),
            human,
        }
    }
}
impl From<&str> for Report {
    fn from(message: &str) -> Self {
        message.to_owned().into()
    }
}
impl std::fmt::Display for Report {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if json_errors() {
            self.structured.fmt(out)
        } else {
            out.write_str(&self.human)
        }
    }
}
fn json_errors() -> bool {
    env::args_os().nth(1).is_some_and(|s| s == "--json")
}

fn print_verification(record: &serde_json::Value, source: bool) {
    let subject = if source {
        "source and executable"
    } else {
        "public entry"
    };
    if record["requires_host"] == true {
        println!(
            "verified hosted read and discard, returning {} on success",
            record["result_on_success"]
        );
    } else if let Some(value) = record.get("result") {
        println!("verified {subject} returning {value}");
    } else if record["entry_behavior"] == "non-returning" {
        println!("verified non-returning {subject}");
    } else if record["entry_behavior"] == "unclaimed" {
        println!(
            "verified {subject} with {} return contract, no termination or result claim",
            record["return_contract"]["type"]
                .as_str()
                .unwrap_or("public")
        );
    } else {
        println!("verified {subject} returning unit");
    }
}
fn run() -> Result<(), Report> {
    let args: Vec<_> = env::args_os()
        .skip(1 + usize::from(json_errors()))
        .collect();
    #[cfg(any(windows, target_os = "linux"))]
    if args.first().and_then(|a| a.to_str()).is_some_and(|s| {
        matches!(
            s,
            "check" | "build" | "verify" | "parse" | "lex" | "verify-calls" | "verify-intervals"
        )
    }) {
        budget::contain_compiler()?;
    }
    if let [command, artifact, flag, source] = args.as_slice() {
        if command == "verify" && flag == "--source" {
            let record = project::verify_with_source(artifact.as_ref(), source.as_ref())?;
            if json_errors() {
                println!("{record}")
            } else {
                print_verification(&record, true);
            }
            return Ok(());
        }
    }
    if let [command, path] = args.as_slice() {
        if command == "verify" {
            let record = council::inscription::verify(path.as_ref(), None)?;
            if json_errors() {
                println!("{record}");
            } else {
                print_verification(&record, false);
            }
            return Ok(());
        }
        if command == "build" {
            let entry = std::path::Path::new(path);
            let output = entry.with_extension(std::env::consts::EXE_EXTENSION);
            project::process(entry, None, Some(&output))?;
            if !json_errors() {
                println!("built {}", output.display());
            }
            return Ok(());
        }
    }
    if let [command, root, linker, libs @ ..] = args.as_slice() {
        if command == "toolchain-id" {
            let paths = libs
                .iter()
                .map(std::path::PathBuf::from)
                .collect::<Vec<_>>();
            println!(
                "{}",
                toolchain::identity(root.as_ref(), linker.as_ref(), &paths)?
            );
            return Ok(());
        }
    }
    #[cfg(windows)]
    if args.len() == 1 && args[0] == "--internal-z3-worker" {
        return solver::worker().map_err(Report::from);
    }
    if let [command, entry, option, output] = args.as_slice() {
        if command == "build" && option == "-o" {
            let output = std::path::Path::new(output);
            project::process(std::path::Path::new(entry), None, Some(output))?;
            if !json_errors() {
                println!("built {}", output.display());
            }
            return Ok(());
        }
    }
    let shadow_config = match args.as_slice() {
        [command, entry, certificate] if command == "verify-calls" || command=="verify-intervals" => {
            let intervals=command=="verify-intervals";
            let result=project::verify_record(entry.as_ref(), certificate.as_ref(),intervals)?;
            if json_errors() {
                println!("{result}");
            } else if intervals {
                println!("verified intervals for {} functions ({} uncovered)",
                    result["interval_evidence"]["proved"].as_object().expect("verified interval map").len(),
                    result["interval_evidence"]["uncovered"].as_array().expect("verified coverage list").len());
            } else {
                println!("verified source call bounds");
            }
            return Ok(());
        }
        [command, _] if matches!(command.to_str(), Some("lex" | "parse" | "check")) => None,
        [command, _, option, config] if command == "check" && option == "--shadow-config" =>
            Some(std::path::Path::new(config)),
        _ => return Err("usage: forge <lex|parse|check> <file.mai>\n       forge check <file.mai> --shadow-config <file>\n       forge <verify-calls|verify-intervals> <file.mai> <record.json>\n       forge build <file.mai> [-o <executable>]\n       forge verify <executable> [--source <file.mai>]".into()),
    };
    let path = args[1].to_string_lossy();
    if args[0] == "check" {
        project::process(std::path::Path::new(&args[1]), shadow_config, None)?;
        if !json_errors() {
            println!("checked {path}");
        }
        return Ok(());
    }
    let source =
        project::read_input(std::path::Path::new(&args[1])).map_err(|e| format!("{path}: {e}"))?;
    let report = |error| render(&path, &source, error);
    let tokens = lexer::lex(&source).map_err(report)?;
    if args[0] == "lex" {
        for token in tokens {
            println!("{}\t{}\t{:?}", token.offset, token.kind, token.text);
        }
    } else if parser::arrays::detect(&tokens).is_some() {
        let (syntax, templates) =
            parser::arrays::parse_templates(&tokens, source.len()).map_err(report)?;
        if templates.parameters.is_empty() {
            println!("{syntax:#?}");
        } else {
            let requirements =
                check::typed::generics::discover(&syntax, &templates).map_err(report)?;
            println!("{syntax:#?}\n{templates:#?}\nrequirements_v1 {requirements:#?}");
        }
    } else if parser::has_templates(&tokens) {
        let (program, templates) =
            parser::parse_module(tokens, source.len(), true).map_err(report)?;
        let requirements =
            check::typed::generics::discover(&program, &templates).map_err(report)?;
        println!("{program:#?}\n{templates:#?}\nrequirements_v1 {requirements:#?}");
    } else {
        let program = parser::parse(tokens, source.len()).map_err(report)?;
        println!("{program:#?}");
    }
    Ok(())
}

fn render(path: &str, source: &str, Diagnostic(offset, width, message): Diagnostic) -> Report {
    let prefix = &source[..offset];
    let line = prefix.bytes().filter(|b| *b == b'\n').count() + 1;
    let col = prefix.rsplit('\n').next().unwrap().chars().count() + 1;
    let line_text = source
        .split('\n')
        .nth(line - 1)
        .unwrap_or("")
        .trim_end_matches('\r');
    let padding: String = line_text
        .chars()
        .take(col - 1)
        .map(|c| if c == '\t' { '\t' } else { ' ' })
        .collect();
    let (problem, help) = message.text.split_once("\n").unwrap_or((&message.text, ""));
    let mut output = format!(
        "{path}:{line}:{col}: {problem}\n{line_text}\n{padding}{}",
        "^".repeat(width)
    );
    if !help.is_empty() {
        output.push('\n');
        output.push_str(help);
    }
    Report {
        human: output,
        structured: serde_json::json!({"code":message.code,"category":message.category,"path":path,"line":line,"column":col,"byte_offset":offset,"byte_width":width,"message":problem,"details":message.details,"help":help.strip_prefix("help: ").unwrap_or(help)}),
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(mut error) => {
            error.structured["outcome"] = "rejected".into();
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
