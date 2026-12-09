//! A solver-free sufficient rule for straight-line integer returns.
use crate::{
    parser::{Exit, Expression, Program, Refinement, Statement},
    Diagnostic,
};
use serde_json::{json, Value};
use std::collections::{BTreeSet, HashMap, HashSet};

const MAX: u64 = u16::MAX as u64;
#[derive(Clone, Copy)]
pub(super) struct Range(u64, u64);

pub(super) const WORD: Range = Range(0, MAX);

pub(super) struct Domain {
    pub(super) range: Range,
    excluded: BTreeSet<u64>,
}

impl Domain {
    pub(super) fn contains(&self, range: Range) -> bool {
        self.range.0 <= range.0
            && range.1 <= self.range.1
            && self.excluded.range(range.0..=range.1).next().is_none()
    }
}

pub(super) fn domain(ty: &Refinement<'_>) -> Option<Domain> {
    let mut r = WORD;
    let mut excluded = BTreeSet::new();
    for (op, k) in &ty.conditions {
        match op.text {
            "==" => {
                r.0 = r.0.max(*k);
                r.1 = r.1.min(*k);
            }
            ">=" => r.0 = r.0.max(*k),
            ">" => r.0 = r.0.max(k.checked_add(1)?),
            "<=" => r.1 = r.1.min(*k),
            "<" => r.1 = r.1.min(k.checked_sub(1)?),
            "!=" => {
                excluded.insert(*k);
            }
            _ => return None,
        }
    }
    if r.0 > r.1 || excluded.range(r.0..=r.1).count() as u64 > r.1 - r.0 {
        return None;
    }
    Some(Domain { range: r, excluded })
}

pub(super) fn evaluate(e: &Expression<'_>, env: &HashMap<&str, Range>) -> Option<Range> {
    let r = match e {
        Expression::Atom(t) if t.kind == "number" => {
            let n = t.integer().ok()?;
            Range(n, n)
        }
        Expression::Atom(t) if t.boolean() => return None,
        Expression::Atom(t) => *env.get(t.text)?,
        Expression::Binary(op, a, b) => {
            let a = evaluate(a, env)?;
            let b = evaluate(b, env)?;
            match op.text {
                "+" => Range(a.0 + b.0, a.1 + b.1),
                "-" => Range(a.0.checked_sub(b.1)?, a.1 - b.0),
                "*" => Range(a.0 * b.0, a.1 * b.1),
                "/" if b.0 > 0 => Range(0, a.1),
                "%" if b.0 > 0 => Range(0, b.1 - 1),
                _ => return None,
            }
        }
        _ => return None,
    };
    (r.1 <= MAX).then_some(r)
}

pub fn evidence(programs: &[Program<'_>]) -> Result<Value, Diagnostic> {
    let mut proved = serde_json::Map::new();
    let mut uncovered = Vec::new();
    for p in programs {
        let mut names = HashSet::from([
            "u16",
            "bool",
            "FileRead",
            "FileHandle",
            "Unseen",
            "UnseenSource",
        ]);
        let mut types = HashMap::new();
        for token in p
            .resources
            .iter()
            .copied()
            .chain(p.types.iter().map(|t| t.name))
        {
            if !names.insert(token.text) {
                return Err(
                    token.error("interval evidence requires distinct, non-reserved type names")
                );
            }
        }
        for ty in &p.types {
            if ty.base.text != "u16" {
                return Err(ty
                    .base
                    .error("interval evidence requires u16 refinement bases"));
            }
            let domain = domain(ty).ok_or_else(|| {
                ty.name
                    .error("interval evidence requires an inhabited refinement")
            })?;
            types.insert(ty.name.text, domain);
        }
        let resolve = |name: &str| {
            if name == "u16" {
                Some(None)
            } else {
                types.get(name).map(Some)
            }
        };
        let mut functions = HashSet::new();
        for f in &p.functions {
            if matches!(f.name.text, "Unseen" | "UnseenSource") || !functions.insert(f.name.text) {
                return Err(f
                    .name
                    .error("interval evidence requires distinct, non-reserved function names"));
            }
            let mut parameters = HashSet::new();
            for (name, _) in &f.parameters {
                if !parameters.insert(name.text) {
                    return Err(name.error("interval evidence requires distinct parameter names"));
                }
            }
            let prove = || {
                if !f.effects.is_empty() || f.result.inner.is_some() || f.result.borrow.is_some() {
                    return None;
                }
                let mut env = HashMap::new();
                for (n, t) in &f.parameters {
                    if t.inner.is_some() || t.borrow.is_some() {
                        return None;
                    }
                    env.insert(n.text, resolve(t.name.text)?.map_or(WORD, |d| d.range));
                }
                for s in &f.body.statements {
                    let Statement::Bind { name, value, .. } = s else {
                        return None;
                    };
                    let r = evaluate(value, &env)?;
                    if env.insert(name.text, r).is_some() {
                        return None;
                    }
                }
                let Exit::Return(value) = &f.body.exit else {
                    return None;
                };
                let r = evaluate(value, &env)?;
                resolve(f.result.name.text)?
                    .is_none_or(|d| d.contains(r))
                    .then_some(r)
            };
            if let Some(Range(lo, hi)) = prove() {
                proved.insert(f.name.offset.to_string(), json!([lo, hi]));
            } else {
                uncovered.push(f.name.offset);
            }
        }
    }
    Ok(json!({"rule":"u16-interval-v1","proved":proved,"uncovered":uncovered}))
}

#[cfg(test)]
mod tests {
    fn infer(source: &str) -> serde_json::Value {
        let p = crate::parser::parse(crate::lexer::lex(source).unwrap(), source.len()).unwrap();
        super::evidence(&[p]).unwrap()
    }

    #[test]
    fn dangerous_intermediates_and_excluded_results_have_no_certificate() {
        for expression in ["65535+1-1", "0-1", "256*256", "2/0", "3%0", "3"] {
            let source=format!("type Allowed = u16 where itself != 3 function f()->Allowed {{return {expression}}}");
            assert!(
                infer(&source)["proved"].as_object().unwrap().is_empty(),
                "{expression}"
            );
        }
    }

    #[test]
    fn certified_ranges_cover_every_concrete_input_in_representative_cases() {
        struct Case {
            expression: &'static str,
            inputs: std::ops::RangeInclusive<u64>,
            evaluate: fn(u64) -> u64,
        }
        for case in [
            Case {
                expression: "n+1",
                inputs: 0..=65534,
                evaluate: |n| n + 1,
            },
            Case {
                expression: "n-1",
                inputs: 1..=65535,
                evaluate: |n| n - 1,
            },
            Case {
                expression: "2*n",
                inputs: 0..=32767,
                evaluate: |n| 2 * n,
            },
            Case {
                expression: "65535/n",
                inputs: 1..=65535,
                evaluate: |n| 65535 / n,
            },
            Case {
                expression: "n%7",
                inputs: 0..=65535,
                evaluate: |n| n % 7,
            },
        ] {
            let source = format!(
                "type Input = u16 where itself >= {} && itself <= {} function f(n:Input)->u16 {{return {}}}",
                case.inputs.start(), case.inputs.end(), case.expression
            );
            let record = infer(&source);
            let key = source.find("f(").unwrap().to_string();
            let range = &record["proved"][key];
            let certified = range[0].as_u64().unwrap()..=range[1].as_u64().unwrap();
            for input in case.inputs {
                assert!(
                    certified.contains(&(case.evaluate)(input)),
                    "{} at {input}",
                    case.expression
                );
            }
        }
    }

    #[test]
    fn input_exclusions_check_inhabitance_without_narrowing_endpoints() {
        let source = "type Input = u16 where itself <= 1 && itself != 0 && itself != 0
                      function keep(n:Input)->u16 {return n}
                      function divide(n:Input)->u16 {return 100/n}";
        let record = infer(source);
        assert_eq!(
            record["proved"][source.find("keep(").unwrap().to_string()],
            serde_json::json!([0, 1])
        );
        assert_eq!(
            record["uncovered"],
            serde_json::json!([source.find("divide(").unwrap()])
        );
    }
}
