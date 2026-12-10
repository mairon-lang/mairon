//! A solver-free sufficient rule for straight-line integer returns.
use crate::check::native::{Arithmetic, Comparison};
use crate::{
    parser::{Exit, Expression, Program, Refinement, Statement},
    Diagnostic,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeSet, HashMap, HashSet},
    ops::RangeInclusive,
};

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
        self.contains_where(range, |_| true)
    }

    pub(super) fn contains_where(&self, range: Range, possible: impl Fn(u64) -> bool) -> bool {
        self.range.0 <= range.0
            && range.1 <= self.range.1
            && !self
                .excluded
                .range(range.0..=range.1)
                .any(|&value| possible(value))
    }
}

pub(super) fn domain(ty: &Refinement<'_>) -> Option<Domain> {
    let conditions = ty
        .conditions
        .iter()
        .map(|(op, k)| Some((Comparison::resolve(*op).ok()?, *k)));
    make_domain(conditions)
}

pub(super) fn make_domain(
    conditions: impl Iterator<Item = Option<(Comparison, u64)>>,
) -> Option<Domain> {
    let mut r = WORD;
    let mut excluded = BTreeSet::new();
    for condition in conditions {
        let (op, k) = condition?;
        match op {
            Comparison::Equal => {
                r.0 = r.0.max(k);
                r.1 = r.1.min(k);
            }
            Comparison::GreaterEqual => r.0 = r.0.max(k),
            Comparison::Greater => r.0 = r.0.max(k.checked_add(1)?),
            Comparison::LessEqual => r.1 = r.1.min(k),
            Comparison::Less => r.1 = r.1.min(k.checked_sub(1)?),
            Comparison::Unequal => {
                excluded.insert(k);
            }
        }
    }
    if r.0 > r.1 || excluded.range(r.0..=r.1).count() as u64 > r.1 - r.0 {
        return None;
    }
    Some(Domain { range: r, excluded })
}

impl Range {
    pub(super) fn literal(n: u16) -> Self {
        Self(n.into(), n.into())
    }

    pub(super) fn singleton(self) -> Option<u16> {
        if self.0 != self.1 {
            return None;
        }
        u16::try_from(self.0).ok()
    }

    /// Hull of words satisfying the comparison on this arm. Interior holes
    /// stay in the hull, so subsequent checks remain conservative.
    pub(super) fn branch(self, op: Comparison, k: u64, taken: bool) -> Option<Self> {
        use Comparison::*;
        let op = if taken { op } else { op.negated() };
        let Self(lo, hi) = self;
        let range = match op {
            Equal => Self(lo.max(k), hi.min(k)),
            Unequal if k == lo => Self(lo + 1, hi),
            Unequal if k == hi => Self(lo, hi.checked_sub(1)?),
            Unequal => self,
            Less => Self(lo, hi.min(k.checked_sub(1)?)),
            LessEqual => Self(lo, hi.min(k)),
            Greater => Self(lo.max(k.checked_add(1)?), hi),
            GreaterEqual => Self(lo.max(k), hi),
        };
        (range.0 <= range.1).then_some(range)
    }

    pub(super) fn arithmetic(self, op: Arithmetic, b: Self) -> Option<Self> {
        let a = self;
        let r = match op {
            Arithmetic::Add => Range(a.0 + b.0, a.1 + b.1),
            Arithmetic::Subtract => return a.subtract(b, i64::MIN..=i64::MAX),
            Arithmetic::Multiply => Range(a.0 * b.0, a.1 * b.1),
            Arithmetic::Divide if b.0 > 0 => Range(a.0 / b.1, a.1 / b.0),
            Arithmetic::Remainder if b.0 > 0 => Range(0, a.1.min(b.1 - 1)),
            _ => return None,
        };
        (r.1 <= MAX).then_some(r)
    }

    /// Intersect the interval bounds for the mathematical difference with
    /// facts established about this same difference on the current path.
    pub(super) fn subtract(self, rhs: Self, bounds: RangeInclusive<i64>) -> Option<Self> {
        let lo = (self.0 as i64 - rhs.1 as i64).max(*bounds.start());
        let hi = (self.1 as i64 - rhs.0 as i64).min(*bounds.end());
        (0 <= lo && lo <= hi && hi <= MAX as i64).then_some(Self(lo as u64, hi as u64))
    }
}
fn evaluate(e: &Expression<'_>, env: &HashMap<&str, Range>) -> Option<Range> {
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
            return a.arithmetic(Arithmetic::resolve(*op).ok()?, b);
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
