//! Reconstruct a project's public semantic program directly from parsed
//! source. Declaration offsets bind each use to its lexical declaration.
use crate::check::native::{
    Arithmetic, BindingTransition, Block, CallKind, Comparison, Exit, Expr, Function, JoinValue,
    Module, NumFamily, NumRefinement, Scalar, Signature,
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
        "unit" => Ok(Signature::Unit),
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
    locals: Locals<'a>,
    writable: HashSet<usize>,
    join_version: &'p mut usize,
}

type Locals<'a> = HashMap<&'a str, (usize, usize)>;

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
        self.region(&source.statements, &source.exit, 0)
    }

    fn region(
        &mut self,
        statements: &[parser::Statement<'a>],
        exit: &parser::Exit<'a>,
        depth: usize,
    ) -> Result<Block> {
        let mut bindings = Vec::new();
        let mut transitions = BTreeMap::new();
        for (index, stmt) in statements.iter().enumerate() {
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
                    if *mutable {
                        self.writable.insert(id);
                    }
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
                    self.locals.insert(name.text, (binding, id));
                }
                parser::Statement::Branch { branch, .. } => {
                    if depth >= 64 {
                        return Err("public source continuation exceeds nesting limit".into());
                    }
                    let (branch, incoming) = self.exit(branch, depth + 1)?;
                    let mut visible: Vec<_> = self.locals.iter_mut().collect();
                    visible.sort_unstable_by_key(|(_, (binding, _))| *binding);
                    let mut joins = Vec::new();
                    for (&name, (binding, version)) in visible {
                        let incoming = incoming.each_ref().map(|edge| {
                            edge.as_ref()
                                .and_then(|edge| edge.get(name))
                                .map(|(_, version)| *version)
                        });
                        if incoming
                            .iter()
                            .flatten()
                            .any(|incoming| incoming != version)
                        {
                            let joined = *self.join_version;
                            *self.join_version += 1;
                            joins.push(JoinValue {
                                version: joined,
                                binding: *binding,
                                incoming,
                            });
                            *version = joined;
                        }
                    }
                    return Ok(Block {
                        bindings,
                        transitions,
                        exit: Exit::Join {
                            branch: Box::new(branch),
                            joins,
                            next: Box::new(self.region(
                                &statements[index + 1..],
                                exit,
                                depth + 1,
                            )?),
                        },
                    });
                }
                parser::Statement::While {
                    site,
                    condition,
                    body,
                    ..
                } => {
                    if depth >= 64 {
                        return Err("loop nesting exceeds limit".into());
                    }
                    let condition = self.expr(condition)?;
                    let mut outer = self.locals.clone();
                    let body = Box::new(self.region(&body.statements, &body.exit, depth + 1)?);
                    let mut carried = Vec::new();
                    for (name, (binding, input)) in &mut outer {
                        let output = self.locals[name].1;
                        if *input != output {
                            carried.push(crate::check::native::Carry {
                                binding: *binding,
                                input: *input,
                                output,
                            });
                            *input = output;
                        }
                    }
                    carried.sort_by_key(|edge| edge.binding);
                    self.locals = outer;
                    return Ok(Block {
                        bindings,
                        transitions,
                        exit: Exit::Loop {
                            changes: Vec::new(),
                            site: site.offset,
                            carried,
                            condition,
                            body,
                            next: Box::new(self.region(
                                &statements[index + 1..],
                                exit,
                                depth + 1,
                            )?),
                        },
                    });
                }
                parser::Statement::Close(..) => {
                    return Err("unsupported public source statement".into())
                }
            }
        }
        Ok(Block {
            bindings,
            transitions,
            exit: self.exit(exit, depth)?.0,
        })
    }

    fn exit(
        &mut self,
        source: &parser::Exit<'a>,
        depth: usize,
    ) -> Result<(Exit, [Option<Locals<'a>>; 2])> {
        let Some([yes, no]) = source.arms() else {
            return Ok((
                match source {
                    parser::Exit::Cycle(_, source) => {
                        if depth >= 64 {
                            return Err("cycle nesting exceeds limit".into());
                        }
                        let outer = self.locals.clone();
                        let body =
                            Box::new(self.region(&source.statements, &source.exit, depth + 1)?);
                        let mut changed = outer.iter().filter_map(|(name, (_, input))| {
                            let output = self.locals.get(name)?.1;
                            (*input != output).then_some((*input, output))
                        });
                        let (input, output) = changed.next().ok_or("missing cycle edge")?;
                        if changed.next().is_some() {
                            return Err("unexpected cyclic input".into());
                        }
                        self.locals = outer;
                        Exit::Cycle {
                            input,
                            output,
                            invariant: None,
                            body,
                        }
                    }
                    parser::Exit::Repeat(_) => Exit::Repeat,
                    parser::Exit::Break { .. } | parser::Exit::Continue { .. } => {
                        let mut versions: Vec<_> = self
                            .locals
                            .values()
                            .filter(|(id, _)| self.writable.contains(id))
                            .copied()
                            .collect();
                        versions.sort_unstable();
                        Exit::Transfer {
                            leaves: matches!(source, parser::Exit::Break { .. }),
                            versions,
                        }
                    }
                    parser::Exit::Fallthrough(_) => Exit::Resume,
                    parser::Exit::ReturnUnit(_) => Exit::Return(Expr::Unit),
                    parser::Exit::Return(e) => Exit::Return(self.expr(e)?),
                    _ => return Err("unsupported public source exit".into()),
                },
                [None, None],
            ));
        };
        let outer = self.locals.clone();
        let first = Box::new(self.region(&yes.statements, &yes.exit, depth + 1)?);
        let yes_locals = std::mem::replace(&mut self.locals, outer.clone());
        let second = Box::new(self.region(&no.statements, &no.exit, depth + 1)?);
        let no_locals = std::mem::replace(&mut self.locals, outer);
        let exit = match source {
            parser::Exit::When { condition, .. } => Exit::When {
                condition: self.expr(condition)?,
                yes: first,
                no: second,
            },
            parser::Exit::If {
                name, op, bound, ..
            } => Exit::If {
                local: self
                    .locals
                    .get(name.text)
                    .ok_or("unresolved source guard")?
                    .1,
                comparison: Comparison::resolve(*op).map_err(|_| "invalid source comparison")?,
                bound: *bound,
                yes: first,
                no: second,
            },
            _ => return Err("unsupported source exit".into()),
        };
        let incoming = [
            matches!(yes.exit, parser::Exit::Fallthrough(_)).then_some(yes_locals),
            matches!(no.exit, parser::Exit::Fallthrough(_)).then_some(no_locals),
        ];
        Ok((exit, incoming))
    }
}

pub(crate) fn check(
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
    let mut join_version = crate::budget::SOURCE_BYTES + crate::budget::MODULES;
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
            writable: HashSet::new(),
            join_version: &mut join_version,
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
    let domains = super::public::loop_evidence(proof)?;
    for f in &mut functions {
        f.body.exit.attach_domains(&domains);
    }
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
        let unrelated = super::super::public::encode(0, &[], &[], &[]).unwrap();
        let error = super::check(&programs, &imports, &unrelated).unwrap_err();
        assert!(error.contains("disagree with semantic evidence"), "{error}");
    }
}
