//! Recognize only the canonical Rust translation of this verified program.
//! Consume exact bytes so comments, attributes and trailing items cannot hide
//! additional Rust syntax. This checker does not invoke the source emitter.
mod array_correspondence;
pub(crate) mod array_machine;
#[cfg(test)]
mod arrays;
pub(crate) mod correspondence;
pub(crate) mod generic;
pub(crate) mod generic_requirements;
pub(crate) mod induction;
pub(crate) mod interface;
pub(crate) mod relations;
pub(crate) mod structure;
use crate::check::native::{Arithmetic, Block, Comparison, Exit, Expr, IntRep, Program, Scalar};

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
            Scalar::Num(_) => "i128",
            Scalar::Bool => "bool",
            Scalar::Unit => "()",
        })
    }
    fn expr(&mut self, e: &Expr) -> Result {
        match e {
            Expr::Unit => self.take("()"),
            Expr::Bool(v) => self.take(if *v { "true" } else { "false" }),
            Expr::Negate(inner) => {
                self.take("(")?;
                self.expr(inner)?;
                self.take(").checked_neg().expect(\"verified Mairon negation\")")
            }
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
            Expr::Constant(n) => self.take(&format!("{n}i128")),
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
                    Arithmetic::Divide => ").checked_div_euclid(",
                    Arithmetic::Remainder => ").checked_rem_euclid(",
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
            Exit::Loop { .. }
            | Exit::Unreachable
            | Exit::Transfer { .. }
            | Exit::Resume
            | Exit::Join { .. } => return Err("unsupported bootstrap conditional continuation"),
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
                self.take(&format!("if v{local} "))?;
                self.take(match comparison {
                    Comparison::Equal => "==",
                    Comparison::Unequal => "!=",
                    Comparison::Less => "<",
                    Comparison::Greater => ">",
                    Comparison::LessEqual => "<=",
                    Comparison::GreaterEqual => ">=",
                })?;
                self.take(&format!(" {bound}i128 {{\n"))?;
                self.block(yes)?;
                self.take("} else {\n")?;
                self.block(no)?;
                self.take("}")?;
            }
        }
        self.take("\n")
    }
}

pub struct CheckedWord {
    value: i128,
    rep: IntRep,
    #[cfg(test)]
    bytes: Vec<u8>,
}

impl CheckedWord {
    pub fn value(&self) -> i128 {
        self.value
    }
    pub fn rep(&self) -> IntRep {
        self.rep
    }
    #[cfg(test)]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

pub(crate) fn check_word(expected: i128, bytes: &[u8]) -> std::result::Result<CheckedWord, String> {
    let rep = IntRep::for_bounds(crate::check::native::Bounds::singleton(expected))
        .ok_or("result exceeds 64-bit representation")?;
    let actual: i128 = match bytes {
        [0xb8, b0, b1, b2, b3] => i128::from(u32::from_le_bytes([*b0, *b1, *b2, *b3])),
        [0x48, 0xb8, b0, b1, b2, b3, b4, b5, b6, b7] => {
            let bits = u64::from_le_bytes([*b0, *b1, *b2, *b3, *b4, *b5, *b6, *b7]);
            if rep.signed() {
                i128::from(bits as i64)
            } else {
                i128::from(bits)
            }
        }
        _ => return Err("unsupported public x86-64 result instruction".into()),
    };
    if actual != expected {
        return Err("x86-64 result differs from the verified return value".into());
    }
    Ok(CheckedWord {
        value: expected,
        rep,
        #[cfg(test)]
        bytes: bytes.to_vec(),
    })
}

pub(crate) fn check_word_with_rep(
    expected: i128,
    rep: IntRep,
    bytes: &[u8],
) -> std::result::Result<CheckedWord, String> {
    if !rep.contains(crate::check::native::Bounds::singleton(expected)) {
        return Err("result outside claimed representation".into());
    }
    let mut checked = check_word(expected, bytes)?;
    checked.rep = rep;
    Ok(checked)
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
pub(crate) mod interval;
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
    if crate::check::verify_call_record(programs, imports, &record["call_evidence"])? {
        return Ok(
            serde_json::json!({"schema":"forge.call-bounds.v2","outcome":"static-call-bounds-verified","cost_scope":"static-call-sites"}),
        );
    }
    Ok(serde_json::json!({"schema":"forge.call-bounds.v1","outcome":"call-bounds-verified"}))
}

#[cfg(test)]
mod x64_tests {
    use super::check_word;
    use crate::{check::native::IntRep, shaper::load_public_result};

    #[test]
    fn public_result_covers_each_word_and_rejects_changes() {
        for word in 0..=u16::MAX {
            let v = i128::from(word);
            let bytes = load_public_result(v, IntRep::U16);
            assert_eq!(check_word(v, &bytes).unwrap().bytes(), bytes.as_slice());
        }
        for (v, rep) in [
            (i128::from(i64::MIN), IntRep::I64),
            (-100i128, IntRep::I8),
            (i128::from(u64::MAX), IntRep::U64),
        ] {
            let bytes = load_public_result(v, rep);
            assert_eq!(check_word(v, &bytes).unwrap().bytes(), bytes.as_slice());
        }
        let word = 0x8142i128;
        let bytes = load_public_result(word, IntRep::U16);
        for i in 0..bytes.len() {
            for bit in 0..8 {
                let mut changed = bytes.clone();
                changed[i] ^= 1 << bit;
                assert!(check_word(word, &changed).is_err());
            }
        }
        for len in 0..bytes.len() {
            assert!(check_word(word, &bytes[..len]).is_err());
        }
        let mut trailing = bytes.clone();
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
