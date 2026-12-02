mod check;
mod lexer;
mod parser;
mod solver;

#[derive(Debug)]
pub struct Diagnostic(usize, usize, String);

use std::{env, fs, process::ExitCode};

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if args.len() != 2 || !matches!(args[0].to_str(), Some("lex" | "parse" | "check")) {
        return Err("usage: forge <lex|parse|check> <file.mai>".into());
    }
    let path = args[1].to_string_lossy();
    let source = fs::read_to_string(&args[1]).map_err(|e| format!("{path}: {e}"))?;
    let render = |Diagnostic(offset, width, message)| {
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
        let (problem, help) = message.split_once("\n").unwrap_or((&message, ""));
        let mut output = format!(
            "{path}:{line}:{col}: {problem}\n{line_text}\n{padding}{}",
            "^".repeat(width)
        );
        if !help.is_empty() {
            output.push('\n');
            output.push_str(help);
        }
        output
    };
    let tokens = lexer::lex(&source).map_err(render)?;
    if args[0] == "lex" {
        for token in tokens {
            println!("{}\t{}\t{:?}", token.offset, token.kind, token.text);
        }
    } else {
        let program = parser::parse(tokens, source.len()).map_err(render)?;
        if args[0] == "parse" {
            println!("{program:#?}");
        } else {
            check::check(&program).map_err(render)?;
            println!("checked {path}");
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
