use crate::{
    lexer::Token,
    parser::{Program, Refinement},
    solver::{self, Premise},
    Diagnostic,
};
use std::collections::{HashMap, HashSet};

// A missing refinement represents the complete primitive u16 domain.
type Domain<'a> = Option<&'a Refinement<'a>>;

fn failure(domain: Domain<'_>, value: u64) -> Option<String> {
    if value > u16::MAX.into() {
        return Some(format!("{value} is outside u16 (0..=65535)"));
    }
    for (op, bound) in &domain?.conditions {
        let holds = match op.text {
            ">=" => value >= *bound,
            ">" => value > *bound,
            "<=" => value <= *bound,
            "<" => value < *bound,
            "==" => value == *bound,
            "!=" => value != *bound,
            _ => unreachable!("parser accepts only comparison operators"),
        };
        if !holds {
            return Some(format!("{value} violates self {} {bound}", op.text));
        }
    }
    None
}

pub fn check(program: &Program<'_>) -> Result<(), Diagnostic> {
    let mut types = HashMap::new();
    for ty in &program.types {
        if ty.base.name() != "u16" {
            return Err(ty.base.error("only u16 refinement bases are supported"));
        }
        if ty.name.name() == "u16" || types.insert(ty.name.name(), ty).is_some() {
            return Err(ty.name.error("duplicate type"));
        }
    }
    let resolve = |t: Token<'_>| {
        if t.name() == "u16" {
            Ok(None)
        } else {
            types
                .get(t.name())
                .copied()
                .map(Some)
                .ok_or_else(|| t.error(format!("unknown or unsupported type '{}'", t.text)))
        }
    };
    let mut functions = HashMap::new();
    for f in &program.functions {
        if functions.insert(f.name.name(), f).is_some() {
            return Err(f.name.error("duplicate function"));
        }
        let mut effects = HashSet::new();
        for effect in &f.effects {
            match effect.name() {
                "Disk" | "Network" | "Console" | "Clock" | "Random" | "Env" => (),
                "Shadow" => {
                    return Err(effect.error(
                        "Shadow requires module approval, which Forge does not yet support",
                    ))
                }
                _ => return Err(effect.error("unknown capability")),
            }
            if !effects.insert(effect.name()) {
                return Err(effect.error("duplicate capability"));
            }
        }
    }
    for f in &program.functions {
        let target = resolve(f.result)?;
        let mut parameters = HashMap::new();
        for (name, ty) in &f.parameters {
            if parameters.insert(name.name(), resolve(*ty)?).is_some() {
                return Err(name.error("duplicate parameter"));
            }
        }
        let atom = |t: Token<'_>| {
            if t.kind == "number" {
                Ok(Premise::Literal(t.integer()?))
            } else {
                parameters
                    .get(t.name())
                    .copied()
                    .map(Premise::Typed)
                    .ok_or_else(|| t.error("unknown parameter"))
            }
        };
        let value = if let Some(args) = &f.arguments {
            let callee = functions
                .get(f.value.name())
                .ok_or_else(|| f.value.error("unknown function"))?;
            if args.len() != callee.parameters.len() {
                return Err(f.value.error(format!(
                    "expected {} arguments, got {}",
                    callee.parameters.len(),
                    args.len()
                )));
            }
            for effect in &callee.effects {
                if !f.effects.iter().any(|e| e.name() == effect.name()) {
                    return Err(f.value.error(format!("calling '{}' requires capability '{}' in '{}'\nhelp: use a function within the caller's declared permissions, or review the caller's contract", callee.name.text, effect.text, f.name.text)));
                }
            }
            for (arg, (name, ty)) in args.iter().zip(&callee.parameters) {
                if let Some(reason) = violation(atom(*arg)?, resolve(*ty)?, *arg)? {
                    return Err(arg.error(format!(
                        "argument '{}' requires '{}': {reason}",
                        name.text, ty.text
                    )));
                }
            }
            Premise::Typed(resolve(callee.result)?)
        } else {
            atom(f.value)?
        };
        if let Some(reason) = violation(value, target, f.value)? {
            return Err(f.value.error(format!("cannot return '{}': {reason}\nhelp: return a value satisfying the declared result type '{}'", f.result.text, f.result.text)));
        }
    }
    Ok(())
}

fn violation(
    value: Premise<'_>,
    target: Domain<'_>,
    token: Token<'_>,
) -> Result<Option<String>, Diagnostic> {
    let Some(n) = solver::counterexample(&value, target).map_err(|e| token.error(e))? else {
        return Ok(None);
    };
    let valid_input = match value {
        Premise::Literal(literal) => n == literal,
        Premise::Typed(input) => failure(input, n).is_none(),
    };
    let reason = failure(target, n)
        .filter(|_| valid_input)
        .ok_or_else(|| token.error("Z3 returned an inconsistent counterexample"))?;
    Ok(Some(match value {
        Premise::Literal(_) => reason,
        Premise::Typed(_) => format!("counterexample {} = {n}; {reason}", token.text),
    }))
}
