//! Reconstruct a project's public semantic program directly from parsed
//! source. Declaration offsets bind each use to its lexical declaration.
use crate::check::native::{
    Arithmetic, BindingTransition, Block, CallKind, Comparison, Exit, Expr, Function, Module,
    NumFamily, NumRefinement, Scalar, Signature,
};
use crate::parser;
use std::collections::{BTreeMap, HashMap, HashSet};
type Result<T> = std::result::Result<T, String>;

fn signature(
    ty: &parser::SignatureType,
    refinements: &HashMap<&str, (NumFamily, usize)>,
) -> Result<Signature> {
    if ty.inner.is_some() || ty.borrow.is_some() {
        return Err("unsupported source parameter or return type".into());
    }
    match ty.name.text {
        "bool" => Ok(Signature::Bool),
        "natural" => Ok(Signature::Num(NumFamily::Natural)),
        "integer" => Ok(Signature::Num(NumFamily::Integer)),
        name => refinements
            .get(name)
            .copied()
            .map(|(f, id)| Signature::Refined(f, id))
            .ok_or_else(|| "unsupported public source type".into()),
    }
}

struct Names<'a, 'p> {
    imports: &'p HashMap<String, usize>,
    exports: &'p [HashMap<&'a str, usize>],
    functions: HashMap<&'a str, usize>,
    refinements: HashMap<&'a str, (NumFamily, usize)>,
    locals: HashMap<&'a str, (usize, usize)>,
}

impl<'a> Names<'a, '_> {
    fn call(&self, id: usize, kind: CallKind, args: &[parser::Expression<'a>]) -> Result<Expr> {
        let operands = args
            .iter()
            .map(|arg| self.expr(arg))
            .collect::<Result<_>>()?;
        Ok(Expr::Call(id, kind, operands))
    }

    fn expr(&self, e: &parser::Expression<'a>) -> Result<Expr> {
        use parser::Expression::*;
        Ok(match e {
            Atom(t) if t.kind == "number" => {
                Expr::Constant(t.integer().map_err(|_| "invalid source literal")?)
            }
            Negate(_, inner) => match &**inner {
                Atom(t) if t.kind == "number" => Expr::Constant(
                    t.integer()
                        .ok()
                        .and_then(i128::checked_neg)
                        .ok_or("invalid negative source literal")?,
                ),
                _ => Expr::Negate(Box::new(self.expr(inner)?)),
            },
            Atom(t) if t.boolean() => Expr::Bool(t.text == "true"),
            Atom(t) => Expr::Local(self.locals.get(t.text).ok_or("unresolved source local")?.1),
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
                self.call(id, CallKind::Imported, args)?
            }
            Call(None, name, args) if !matches!(name.text, "Unseen" | "UnseenSource") => self
                .call(
                    *self
                        .functions
                        .get(name.text)
                        .ok_or("unresolved source function")?,
                    CallKind::Local,
                    args,
                )?,
            _ => return Err("unsupported public source expression".into()),
        })
    }

    fn block(&mut self, source: &parser::Block<'a>) -> Result<Block> {
        let mut bindings = Vec::new();
        let mut transitions = BTreeMap::new();
        let mut changes = Vec::new();
        for stmt in &source.statements {
            match stmt {
                parser::Statement::Bind {
                    name,
                    annotation,
                    value,
                    mutable,
                } => {
                    let id = name.offset;
                    bindings.push((id, self.expr(value)?));
                    if self.locals.insert(name.text, (id, id)).is_some() {
                        return Err("duplicate source local".into());
                    }
                    changes.push((name.text, None));
                    if *mutable || annotation.is_some() {
                        transitions.insert(
                            id,
                            BindingTransition::Declare {
                                writable: *mutable,
                                annotation: annotation
                                    .map(|ty| signature(&ty, &self.refinements))
                                    .transpose()?,
                            },
                        );
                    }
                }
                parser::Statement::Set { name, value } => {
                    let id = name.offset;
                    let &(binding, previous) = self
                        .locals
                        .get(name.text)
                        .ok_or("unknown source assignment target")?;
                    bindings.push((id, self.expr(value)?));
                    transitions.insert(id, BindingTransition::Set { binding, previous });
                    changes.push((name.text, self.locals.insert(name.text, (binding, id))));
                }
                parser::Statement::Close(..) => {
                    return Err("unsupported public source statement".into())
                }
            }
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
                local: self
                    .locals
                    .get(name.text)
                    .ok_or("unresolved source guard")?
                    .1,
                comparison: Comparison::resolve(*op).map_err(|_| "invalid source comparison")?,
                bound: *bound,
                yes: Box::new(self.block(yes)?),
                no: Box::new(self.block(no)?),
            },
            _ => return Err("unsupported source exit".into()),
        };
        for (name, previous) in changes.into_iter().rev() {
            if let Some(previous) = previous {
                self.locals.insert(name, previous);
            } else {
                self.locals.remove(name);
            }
        }
        Ok(Block {
            bindings,
            transitions,
            exit,
        })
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
    let mut functions = Vec::new();
    for (module, (p, aliases)) in programs.iter().zip(imports).enumerate() {
        if !p.resources.is_empty() {
            return Err("unsupported source resource".into());
        }
        let refinements = p
            .types
            .iter()
            .map(|t| {
                let f = NumFamily::from_name(t.base.text)
                    .ok_or_else(|| "unsupported source refinement base".to_owned())?;
                Ok((t.name.text, (f, t.name.offset)))
            })
            .collect::<Result<HashMap<_, _>>>()?;
        let mut names = Names {
            imports: aliases,
            exports: &exports,
            functions: p
                .functions
                .iter()
                .map(|f| (f.name.text, f.name.offset))
                .collect(),
            refinements,
            locals: HashMap::new(),
        };

        for f in &p.functions {
            if !f.effects.is_empty() {
                return Err("source replay requires effect-free functions".into());
            }
            let mut parameters = Vec::new();
            for (name, t) in &f.parameters {
                parameters.push((name.offset, signature(t, &names.refinements)?));
                if names
                    .locals
                    .insert(name.text, (name.offset, name.offset))
                    .is_some()
                {
                    return Err("duplicate source parameter".into());
                }
            }
            functions.push(Function {
                id: f.name.offset,
                module,
                exported: f.public,
                parameters,
                result: signature(&f.result, &names.refinements)?,
                body: names.block(&f.body)?,
            });
            names.locals.clear();
        }
    }
    let refinements = programs
        .iter()
        .enumerate()
        .flat_map(|(i, p)| p.types.iter().map(move |ty| NumRefinement::lower(i, ty)))
        .collect::<std::result::Result<Vec<_>, _>>()
        .map_err(|e| e.2.text)?;
    let modules = imports.iter().map(Module::resolved).collect::<Vec<_>>();
    let bytes = super::public::encode(entry, &modules, &functions, &refinements)?;
    if bytes != proof {
        return Err("source declarations or body disagree with semantic evidence".into());
    }
    Ok(coverage)
}

/// Replay the closed hosted source subset without checker-issued types or authority.
pub(crate) fn check_hosted(programs: &[parser::Program], result: u16, steps: &[u8]) -> Result<()> {
    use crate::check::native::ProtectedStep;
    use parser::{Expression, Statement};

    let [module] = programs else {
        return Err("hosted source replay requires one module".into());
    };
    let [main] = module.functions.as_slice() else {
        return Err("hosted source replay requires a single entry".into());
    };
    let [(input, ty)] = main.parameters.as_slice() else {
        return Err("hosted source replay requires one credential capability".into());
    };
    let inner_name = ty
        .inner
        .map(|t| t.text)
        .ok_or("hosted source requires bounded UnseenSource refinement")?;
    let source_refinement = module
        .types
        .iter()
        .find(|t| t.name.text == inner_name)
        .ok_or("hosted source UnseenSource refinement not found")?;
    let source_domain = super::interval::domain(source_refinement)
        .ok_or("hosted source UnseenSource refinement must be finite and inhabited")?;
    if !module.imports.is_empty()
        || !module.resources.is_empty()
        || module.types.len() != 1
        || !source_domain.is_complete_u16()
        || main.name.text != "main"
        || !main.effects.is_empty()
        || ty.name.text != "UnseenSource"
        || ty.borrow.is_some()
        || main.result.name.text != "natural"
        || main.result.borrow.is_some()
        || main.result.inner.is_some()
    {
        return Err("unsupported hosted source contract".into());
    }
    let [Statement::Bind {
        name: first,
        annotation: None,
        value: Expression::Acquire(_, arg),
        ..
    }, rest @ ..] = main.body.statements.as_slice()
    else {
        return Err("hosted source replay requires acquisition at entry".into());
    };
    if !matches!(arg.as_ref(), Expression::Atom(t) if t.text == input.text && t.kind != "number" && !t.boolean())
    {
        return Err("hosted source acquisition must consume the entry capability".into());
    }
    if !matches!(&main.body.exit, parser::Exit::Return(Expression::Atom(t)) if
        t.kind == "number" && t.integer().ok() == Some(i128::from(result)))
    {
        return Err("hosted source disagrees with the public result".into());
    }

    fn literal(expr: &Expression) -> Option<Scalar> {
        match expr {
            Expression::Atom(t)
                if t.kind == "number"
                    && t.integer().ok().is_some_and(|n| u16::try_from(n).is_ok()) =>
            {
                Some(Scalar::Num(NumFamily::Natural))
            }
            Expression::Atom(t) if t.boolean() => Some(Scalar::Bool),
            _ => None,
        }
    }

    fn consume_step(expected: ProtectedStep, steps: &mut std::slice::Iter<'_, u8>) -> Result<()> {
        if steps.next().copied() != Some(expected.evidence()) {
            return Err("hosted source disagrees with protected lifetime evidence".into());
        }
        Ok(())
    }

    fn operand(
        expr: &Expression,
        live: &str,
        ty: Scalar,
        steps: &mut std::slice::Iter<'_, u8>,
    ) -> Result<Scalar> {
        match expr {
            Expression::Atom(t) if t.text == live && literal(expr).is_none() => Ok(ty),
            Expression::Binary(op, lhs, rhs) => {
                let (protected, public_kind) = match (literal(lhs), literal(rhs)) {
                    (Some(kind), None) => (rhs, kind),
                    (None, Some(kind)) => (lhs, kind),
                    _ => return Err("hosted comparison requires one public literal".into()),
                };
                let input = operand(protected, live, ty, steps)?;
                let comparison = Comparison::resolve(*op).map_err(|e| e.2.text)?;
                if input != public_kind
                    || (input == Scalar::Bool
                        && !matches!(comparison, Comparison::Equal | Comparison::Unequal))
                {
                    return Err("unsupported hosted comparison operands".into());
                }
                consume_step(ProtectedStep::Compare(input, comparison), steps)?;
                Ok(Scalar::Bool)
            }
            _ => Err("hosted source must consume its single live protected value".into()),
        }
    }

    let mut declared = HashSet::from([input.text]);
    let mut live = first.text;
    if !declared.insert(live) {
        return Err("duplicate hosted source binding".into());
    }
    let mut ty = Scalar::Num(NumFamily::Natural);
    let mut evidence = steps.iter();
    for stmt in rest {
        let Statement::Bind {
            name,
            annotation: None,
            value,
            ..
        } = stmt
        else {
            return Err("unsupported hosted source statement".into());
        };
        if !declared.insert(name.text) {
            return Err("duplicate hosted source binding".into());
        }
        ty = operand(value, live, ty, &mut evidence)?;
        if matches!(value, Expression::Atom(_)) {
            consume_step(ProtectedStep::Move(ty), &mut evidence)?;
        }
        live = name.text;
    }
    if !evidence.as_slice().is_empty() {
        return Err("unused hosted lifetime evidence".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    #[test]
    fn source_reconstruction_requires_an_exported_qualified_target() {
        let parse =
            |text| crate::parser::parse(crate::lexer::lex(text).unwrap(), text.len()).unwrap();
        let mut programs = [
            parse("import helper function main()->natural{return helper.value()}"),
            parse("function value()->natural{return 7}"),
        ];
        let imports = [
            std::collections::HashMap::from([("helper".into(), 1)]),
            Default::default(),
        ];
        let error = super::check(&programs, &imports, &[]).unwrap_err();
        assert!(error.contains("requires exported function"), "{error}");
        programs[1].functions[0].public = true;
        let error = super::check(&programs, &imports, &[]).unwrap_err();
        assert!(error.contains("disagree with semantic evidence"), "{error}");
    }
}
