//! Recognize only the canonical Rust translation of this verified program.
//! Consume exact bytes so comments, attributes and trailing items cannot hide
//! additional Rust syntax. This checker does not invoke the source emitter.
use crate::check::native::{Arithmetic, Block, Comparison, Exit, Expr, Program, Scalar};

struct Reader<'a>(&'a str);
type Result = std::result::Result<(), &'static str>;

impl Reader<'_> {
    fn take(&mut self, expected: &str) -> Result {
        self.0 = self
            .0
            .strip_prefix(expected)
            .ok_or("generated Rust disagrees with verified native program")?;
        Ok(())
    }

    fn scalar(&mut self, s: Scalar) -> Result {
        self.take(match s {
            Scalar::Word => "u16",
            Scalar::Bool => "bool",
        })
    }
    fn expr(&mut self, e: &Expr) -> Result {
        match e {
            Expr::Bool(v) => self.take(if *v { "true" } else { "false" }),
            Expr::Compare(op, a, b) => {
                self.take("(")?;
                self.expr(a)?;
                self.take(match op {
                    Comparison::Equal => " == ",
                    Comparison::Unequal => " != ",
                    Comparison::Less => " < ",
                    Comparison::LessEqual => " <= ",
                    Comparison::Greater => " > ",
                    Comparison::GreaterEqual => " >= ",
                })?;
                self.expr(b)?;
                self.take(")")
            }
            Expr::Local(id) => self.take(&format!("v{id}")),
            Expr::Constant(n) => self.take(&format!("{n}u16")),
            Expr::Call(id, _, args) => {
                self.take(&format!("f{id}("))?;
                for (i, arg) in args.iter().enumerate() {
                    if i > 0 {
                        self.take(", ")?;
                    }
                    self.expr(arg)?;
                }
                self.take(")")
            }
            Expr::Binary(op, a, b) => {
                self.take("(")?;
                self.expr(a)?;
                self.take(match op {
                    Arithmetic::Add => ").checked_add(",
                    Arithmetic::Subtract => ").checked_sub(",
                    Arithmetic::Multiply => ").checked_mul(",
                    Arithmetic::Divide => ").checked_div(",
                    Arithmetic::Remainder => ").checked_rem(",
                })?;
                self.expr(b)?;
                self.take(").expect(\"verified Mairon arithmetic\")")
            }
        }
    }

    fn block(&mut self, b: &Block) -> Result {
        for (id, e) in &b.bindings {
            self.take(&format!("let v{id} = "))?;
            self.expr(e)?;
            self.take(";\n")?;
        }
        match &b.exit {
            Exit::Return(e) => self.expr(e)?,
            Exit::When { condition, yes, no } => {
                self.take("if ")?;
                self.expr(condition)?;
                self.take(" {\n")?;
                self.block(yes)?;
                self.take("} else {\n")?;
                self.block(no)?;
                self.take("}")?;
            }
            Exit::If {
                local,
                comparison,
                bound,
                yes,
                no,
            } => {
                self.take(&format!("if u64::from(v{local}) "))?;
                self.take(match comparison {
                    Comparison::Equal => "==",
                    Comparison::Unequal => "!=",
                    Comparison::Less => "<",
                    Comparison::Greater => ">",
                    Comparison::LessEqual => "<=",
                    Comparison::GreaterEqual => ">=",
                })?;
                self.take(&format!(" {bound}u64 {{\n"))?;
                self.block(yes)?;
                self.take("} else {\n")?;
                self.block(no)?;
                self.take("}")?;
            }
        }
        self.take("\n")
    }
}

pub struct CheckedWord([u8; 5]);

impl CheckedWord {
    pub fn value(&self) -> u16 {
        u16::from_le_bytes([self.0[1], self.0[2]])
    }
    #[cfg(test)]
    pub fn bytes(&self) -> &[u8; 5] {
        &self.0
    }
}

pub(crate) fn check_word(expected: u16, bytes: &[u8]) -> std::result::Result<CheckedWord, String> {
    let &[0xb8, lo, hi, 0, 0] = bytes else {
        return Err("unsupported public x86-64 result instruction".into());
    };
    if u16::from(lo) + 256 * u16::from(hi) != expected {
        return Err("x86-64 result differs from the verified return value".into());
    }
    Ok(CheckedWord(
        bytes.try_into().expect("five matched instruction bytes"),
    ))
}

#[cfg(test)]
pub fn check_literal_entry(
    program: &Program,
    bytes: &[u8],
) -> std::result::Result<CheckedWord, String> {
    let Some(Expr::Constant(expected)) = program.entry_expression() else {
        return Err("literal proof requires a literal entry".into());
    };
    check_word(*expected, bytes)
}

pub struct CheckedRust(String);

impl CheckedRust {
    pub fn text(&self) -> &str {
        &self.0
    }
}

pub fn check_rust(program: &Program, source: String) -> std::result::Result<CheckedRust, String> {
    validate(program, &source)?;
    Ok(CheckedRust(source))
}

fn validate(program: &Program, source: &str) -> Result {
    let mut r = Reader(source);
    r.take("#![forbid(unsafe_code)]\n#![allow(dead_code, unused_variables)]\n")?;
    for f in program.functions() {
        r.take(&format!("fn f{}(", f.id))?;
        for (i, (id, ty)) in f.parameters.iter().enumerate() {
            if i > 0 {
                r.take(", ")?;
            }
            r.take(&format!("v{id}: "))?;
            r.scalar(ty.scalar())?;
        }
        r.take(") -> ")?;
        r.scalar(f.result.scalar())?;
        r.take(" {\n")?;
        r.block(&f.body)?;
        r.take("}\n")?;
    }
    r.take(&format!(
        "fn main() {{ println!(\"{{}}\", f{}()); }}\n",
        program.entry()
    ))?;
    if r.0.is_empty() {
        Ok(())
    } else {
        Err("unexpected trailing generated Rust")
    }
}

pub(crate) mod inscription;
mod interval;
pub(crate) mod linked;
pub(crate) mod literal;
pub(crate) use interval::evidence as interval_evidence;

pub fn replay(
    programs: &[crate::parser::Program<'_>],
    imports: &[std::collections::HashMap<String, usize>],
    record: &serde_json::Value,
    intervals: bool,
    report: impl FnOnce(crate::Diagnostic) -> crate::Report,
) -> std::result::Result<serde_json::Value, crate::Report> {
    if intervals {
        let expected = interval::evidence(programs).map_err(report)?;
        if expected != record["interval_evidence"] {
            return Err("interval certificate differs from source".into());
        }
        if expected["proved"].as_object().is_none_or(|m| m.is_empty()) {
            return Err("no certified integer returns".into());
        }
        return Ok(
            serde_json::json!({"schema":"forge.intervals.v1","outcome":"listed-intervals-verified","interval_evidence":expected}),
        );
    }
    crate::check::verify_call_record(programs, imports, &record["call_evidence"])?;
    Ok(serde_json::json!({"schema":"forge.call-bounds.v1","outcome":"call-bounds-verified"}))
}

#[cfg(test)]
mod x64_tests {
    use super::check_word;
    use crate::shaper::load_public_result;

    #[test]
    fn public_result_covers_each_word_and_rejects_changes() {
        for word in 0..=u16::MAX {
            let bytes = load_public_result(word);
            assert_eq!(check_word(word, &bytes).unwrap().bytes(), &bytes);
        }
        let word = 0x8142;
        let bytes = load_public_result(word);
        for i in 0..bytes.len() {
            for bit in 0..8 {
                let mut changed = bytes;
                changed[i] ^= 1 << bit;
                assert!(check_word(word, &changed).is_err());
            }
        }
        for len in 0..bytes.len() {
            assert!(check_word(word, &bytes[..len]).is_err());
        }
        let mut trailing = bytes.to_vec();
        trailing.push(0x90);
        assert!(check_word(word, &trailing).is_err());
    }
}
pub(crate) mod credential;
mod erase;
pub(crate) mod public;

mod layout;
mod machine;
pub(crate) mod semantic;
pub(crate) mod source;
