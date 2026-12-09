//! Reconstruct a project's public semantic program directly from parsed
//! source. Declaration offsets bind each use to its lexical declaration.
use super::interval::{self, Domain, Range};
use crate::check::native::{Arithmetic, Block, Comparison, Exit, Expr, Function, Scalar};
use crate::parser;
use std::collections::{HashMap, HashSet};
type Result<T> = std::result::Result<T, String>;

fn scalar(ty: &parser::SignatureType, refinements: &HashSet<&str>) -> Result<Scalar> {
    if ty.inner.is_some() || ty.borrow.is_some() {
        return Err("unsupported source parameter or return type".into());
    }
    match ty.name.text {
        "bool" => Ok(Scalar::Bool),
        "u16" => Ok(Scalar::Word),
        n if refinements.contains(n) => Ok(Scalar::Word),
        _ => Err("unsupported public source type".into()),
    }
}

struct Names<'a, 'p> {
    contracts: &'p HashMap<usize, Vec<Option<&'p Domain>>>,
    ranges: HashMap<&'a str, Range>,
    imports: &'p HashMap<String, usize>,
    exports: &'p [HashMap<&'a str, usize>],
    functions: HashMap<&'a str, usize>,
    locals: HashMap<&'a str, usize>,
}

impl<'a> Names<'a, '_> {
    fn call(&self, id: usize, args: &[parser::Expression<'a>]) -> Result<Expr> {
        let parameters = self.contracts.get(&id).ok_or("missing source signature")?;
        if parameters.len() != args.len() {
            return Err("source call arity mismatch".into());
        }
        let mut operands = Vec::new();
        for (arg, domain) in args.iter().zip(parameters) {
            if let Some(domain) = domain {
                if !interval::evaluate(arg, &self.ranges).is_some_and(|r| domain.contains(r)) {
                    return Err(
                        "source argument refinement lacks an independent interval proof".into(),
                    );
                }
            }
            operands.push(self.expr(arg)?);
        }
        Ok(Expr::Call(id, operands))
    }

    fn expr(&self, e: &parser::Expression<'a>) -> Result<Expr> {
        use parser::Expression::*;
        Ok(match e {
            Atom(t) if t.kind == "number" => Expr::Constant(
                t.integer()
                    .ok()
                    .and_then(|n| u16::try_from(n).ok())
                    .ok_or("invalid source word")?,
            ),
            Atom(t) if t.boolean() => Expr::Bool(t.text == "true"),
            Atom(t) => Expr::Local(*self.locals.get(t.text).ok_or("unresolved source local")?),
            Binary(op, a, b) => {
                let (a, b) = (Box::new(self.expr(a)?), Box::new(self.expr(b)?));
                if op.comparison() {
                    Expr::Compare(
                        Comparison::resolve(*op).map_err(|_| "invalid source comparison")?,
                        a,
                        b,
                    )
                } else {
                    Expr::Binary(
                        Arithmetic::resolve(*op).map_err(|_| "invalid source arithmetic")?,
                        a,
                        b,
                    )
                }
            }
            Call(Some(module), name, args) => {
                let target = *self
                    .imports
                    .get(module.text)
                    .ok_or("unresolved source import")?;
                let id = *self.exports[target]
                    .get(name.text)
                    .ok_or("source call requires exported function")?;
                self.call(id, args)?
            }
            Call(None, name, args) if !matches!(name.text, "Unseen" | "UnseenSource") => self
                .call(
                    *self
                        .functions
                        .get(name.text)
                        .ok_or("unresolved source function")?,
                    args,
                )?,
            _ => return Err("unsupported public source expression".into()),
        })
    }

    fn block(&mut self, source: &parser::Block<'a>) -> Result<Block> {
        let mut bindings = Vec::new();
        let mut declared = Vec::new();
        for stmt in &source.statements {
            let parser::Statement::Bind {
                name,
                value,
                mutable: false,
            } = stmt
            else {
                return Err("source replay requires immutable public bindings".into());
            };
            bindings.push((name.offset, self.expr(value)?));
            if self.locals.insert(name.text, name.offset).is_some() {
                return Err("duplicate source local".into());
            }
            if let Some(range) = interval::evaluate(value, &self.ranges) {
                self.ranges.insert(name.text, range);
            }
            declared.push(name.text);
        }
        let exit = match &source.exit {
            parser::Exit::Return(e) => Exit::Return(self.expr(e)?),
            parser::Exit::When { condition, yes, no } => Exit::When {
                condition: self.expr(condition)?,
                yes: Box::new(self.block(yes)?),
                no: Box::new(self.block(no)?),
            },
            parser::Exit::If {
                name,
                op,
                bound,
                yes,
                no,
            } => Exit::If {
                local: *self
                    .locals
                    .get(name.text)
                    .ok_or("unresolved source guard")?,
                comparison: Comparison::resolve(*op).map_err(|_| "invalid source comparison")?,
                bound: *bound,
                yes: Box::new(self.block(yes)?),
                no: Box::new(self.block(no)?),
            },
            _ => return Err("unsupported source exit".into()),
        };
        for name in declared {
            self.locals.remove(name);
            self.ranges.remove(name);
        }
        Ok(Block { bindings, exit })
    }
}

pub(super) fn check(
    programs: &[parser::Program],
    imports: &[HashMap<String, usize>],
    proof: &[u8],
) -> Result<serde_json::Value> {
    let coverage = super::interval::evidence(programs).map_err(|e| e.2.text)?;
    let entry = programs[0]
        .functions
        .iter()
        .find(|f| f.name.text == "main")
        .ok_or("missing source main")?
        .name
        .offset;
    let exports: Vec<HashMap<_, _>> = programs
        .iter()
        .map(|p| {
            p.functions
                .iter()
                .filter(|f| f.public)
                .map(|f| (f.name.text, f.name.offset))
                .collect()
        })
        .collect();
    let domains = programs
        .iter()
        .map(|p| {
            p.types
                .iter()
                .map(|t| {
                    Ok((
                        t.name.text,
                        interval::domain(t).ok_or("invalid refinement domain")?,
                    ))
                })
                .collect::<Result<HashMap<_, _>>>()
        })
        .collect::<Result<Vec<_>>>()?;
    let contracts = programs
        .iter()
        .zip(&domains)
        .flat_map(|(p, types)| {
            p.functions.iter().map(move |f| {
                (
                    f.name.offset,
                    f.parameters
                        .iter()
                        .map(|(_, t)| types.get(t.name.text))
                        .collect(),
                )
            })
        })
        .collect();
    let mut functions = Vec::new();
    for ((p, aliases), types) in programs.iter().zip(imports).zip(&domains) {
        if !p.resources.is_empty() {
            return Err("unsupported source resource".into());
        }
        let refinements = p.types.iter().map(|t| t.name.text).collect::<HashSet<_>>();
        let mut names = Names {
            contracts: &contracts,
            ranges: HashMap::new(),
            imports: aliases,
            exports: &exports,
            functions: p
                .functions
                .iter()
                .map(|f| (f.name.text, f.name.offset))
                .collect(),
            locals: HashMap::new(),
        };

        for f in &p.functions {
            if !f.effects.is_empty() {
                return Err("source replay requires effect-free functions".into());
            }
            let mut parameters = Vec::new();
            for (name, t) in &f.parameters {
                let kind = scalar(t, &refinements)?;
                if matches!(kind, Scalar::Word) {
                    names.ranges.insert(
                        name.text,
                        types.get(t.name.text).map_or(interval::WORD, |d| d.range),
                    );
                }
                parameters.push((name.offset, kind));
                names.locals.insert(name.text, name.offset);
            }
            if refinements.contains(f.result.name.text)
                && coverage["proved"].get(f.name.offset.to_string()).is_none()
            {
                return Err("source return refinement lacks an independent interval proof".into());
            }
            functions.push(Function {
                id: f.name.offset,
                parameters,
                result: scalar(&f.result, &refinements)?,
                body: names.block(&f.body)?,
            });
            names.locals.clear();
            names.ranges.clear();
        }
    }
    let bytes = serde_json::to_vec(&(entry, functions, super::public::contracts(programs)?))
        .map_err(|e| e.to_string())?;
    if bytes != proof {
        return Err("source declarations or body disagree with semantic evidence".into());
    }
    Ok(coverage)
}

#[cfg(test)]
mod tests {
    #[test]
    fn rejects_call_with_an_excluded_value_even_in_an_unused_function() {
        let source = "type Allowed = u16 where itself != 3 function consume(n:Allowed)->u16{return n} function unused(n:u16)->u16{return consume(n % 4)} function main()->u16{return 0}";
        let parsed =
            crate::parser::parse(crate::lexer::lex(source).unwrap(), source.len()).unwrap();
        let err = super::check(&[parsed], &[Default::default()], &[]).unwrap_err();
        assert!(err.contains("source argument refinement"), "{err}");
    }
}
