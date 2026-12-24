//! Match the checked tree against its admitted source. Validation of the
//! tree's types and resource transitions is handled by semantic replay.
use super::{require, Result, Type};
use crate::{
    check::{
        native::{Arithmetic, CallKind, Comparison},
        typed::{Body, End, Instruction, Local, Term, TermKind, TypedProject},
        Effect,
    },
    lexer::Token,
    parser::{Block, Exit, Expression, Program, SignatureType, Statement},
    Diagnostic,
};
use std::collections::HashSet;

pub(super) fn check(ir: &TypedProject<'_>, programs: &[Program<'_>]) -> Result<()> {
    if ir.array_source != programs.iter().any(|p| p.arrays.is_some()) {
        return Err(project_error("array module status differs from source"));
    }
    for source in programs {
        let mut names = HashSet::from([
            "natural",
            "integer",
            "bool",
            "Unseen",
            "UnseenSource",
            "FileRead",
            "FileHandle",
        ]);
        for name in source
            .resources
            .iter()
            .copied()
            .chain(source.types.iter().map(|r| r.name))
        {
            require(
                names.insert(name.text),
                name,
                "duplicate or reserved type name",
            )?;
        }
    }
    let exact_declarations = programs
        .iter()
        .enumerate()
        .flat_map(|(module, p)| p.types.iter().map(move |ty| (module, ty)))
        .map(|(module, ty)| (module, std::ptr::from_ref(ty)))
        .eq(ir
            .refinements
            .iter()
            .map(|&(module, ty)| (module, std::ptr::from_ref(ty))))
        && programs
            .iter()
            .enumerate()
            .flat_map(|(module, p)| {
                p.resources
                    .iter()
                    .map(move |t| (module, t.text, Some(t.offset)))
            })
            .eq(ir
                .resources
                .iter()
                .map(|&(module, r)| (module, r.name, r.declaration)));
    if !exact_declarations
        || ir.functions.len() != programs.iter().map(|p| p.functions.len()).sum::<usize>()
    {
        return Err(project_error("declarations differ from admitted source"));
    }
    let mut matched = SourceMatch {
        arrays: programs.first().and_then(|p| p.arrays.as_ref()),
        ir,
        sites: Vec::new(),
    };
    for (resolved, (module, source)) in ir.functions.iter().zip(
        programs
            .iter()
            .enumerate()
            .flat_map(|(i, p)| p.functions.iter().map(move |f| (i, f))),
    ) {
        let c = &resolved.contract;
        let parameters_match = c.parameters.len() == source.parameters.len()
            && c.parameters.iter().zip(&source.parameters).all(
                |((binding, spelling), (name, declared))| {
                    binding.name == *name
                        && spelling == declared
                        && matched.type_matches(binding.ty, *declared)
                },
            );
        let effects_match = c.effects.len() == source.effects.len()
            && c.effects
                .iter()
                .zip(&source.effects)
                .all(|(&(token, effect), &declared)| {
                    token == declared
                        && Effect::resolve(declared).is_ok_and(|found| found == effect)
                });
        require(
            c.module == module
                && c.name == source.name
                && c.exported == source.public
                && c.result_spelling == source.result
                && type_matches(c.result, source.result)
                && parameters_match
                && effects_match,
            source.name,
            "function contract differs from admitted source",
        )?;
        matched.block(&resolved.body, &source.body, module, source.name)?;
    }
    matched.sites.sort_unstable();
    if matched.sites != ir.sites {
        return Err(project_error("call evidence differs from admitted source"));
    }
    Ok(())
}

fn project_error(message: &str) -> Diagnostic {
    Diagnostic(0, 1, format!("Council semantic replay: {message}").into())
}

fn type_matches(ty: Type<'_>, source: SignatureType<'_>) -> bool {
    let name = source.name.text;
    match (ty, source.borrow, source.inner.map(|inner| inner.text)) {
        (Type::Num(family, None), None, None) => name == family.name(),
        (Type::Num(_, Some(r)), None, None) => r.name.text == name,
        (Type::Bool, None, None) => name == "bool",
        (Type::Unit, None, None) => name == "unit",
        (Type::Secret(family, None), None, Some(inner)) => {
            name == "Unseen" && inner == family.name()
        }
        (Type::Secret(_, Some(r)), None, Some(inner)) => name == "Unseen" && inner == r.name.text,
        (Type::SecretBool, None, Some("bool")) => name == "Unseen",
        (Type::SecretSource(r), None, Some(inner)) => {
            name == "UnseenSource" && inner == r.name.text
        }
        (Type::Resource(r), None, None) => r.name == name,
        (Type::Reference(r, actual), Some(expected), None) => actual == expected && r.name == name,
        _ => false,
    }
}

fn local_matches(resolved: Local<'_>, source: Token<'_>) -> bool {
    resolved.site == source && resolved.declaration.name.text == source.text
}

struct SourceMatch<'ir, 'a> {
    arrays: Option<&'ir crate::parser::arrays::Syntax<'a>>,
    ir: &'ir TypedProject<'a>,
    sites: Vec<(usize, usize, usize)>,
}

impl SourceMatch<'_, '_> {
    fn type_matches(&self, ty: Type<'_>, source: SignatureType<'_>) -> bool {
        if let Some((element, n)) = self
            .arrays
            .and_then(|s| s.annotations.get(&source.name.offset))
        {
            let Type::Array(shape) = ty else { return false };
            return source.name.text == "Array"
                && source.borrow.is_none()
                && source.inner.is_none()
                && n.text.parse::<u128>() == Ok(shape.count)
                && type_matches(
                    shape.element.ty(),
                    SignatureType {
                        name: *element,
                        borrow: None,
                        inner: None,
                    },
                );
        }
        type_matches(ty, source)
    }
    fn block(
        &mut self,
        ir: &Body<'_>,
        source: &Block<'_>,
        module: usize,
        function: Token<'_>,
    ) -> Result<()> {
        require(
            ir.statements.len() == source.statements.len(),
            function,
            "statement list differs from admitted source",
        )?;
        for (instruction, statement) in ir.statements.iter().zip(&source.statements) {
            match (instruction, statement) {
                (
                    Instruction::Bind(binding, term),
                    Statement::Bind {
                        name,
                        annotation,
                        value,
                        mutable,
                    },
                ) if binding.name == *name
                    && binding.writable == *mutable
                    && binding.annotation == *annotation
                    && annotation.is_none_or(|ty| self.type_matches(binding.ty, ty)) =>
                {
                    if self.arrays.is_some() && annotation.is_none() {
                        default_family(term)?;
                    }
                    self.term(term, value, module, function)?
                }
                (Instruction::Set(target, term), Statement::Set { name, value })
                    if local_matches(*target, *name) =>
                {
                    if let Some(s) = self.arrays {
                        if let Some(access) = s.accesses.get(&name.offset) {
                            let (
                                crate::parser::arrays::Access::Index(open, index),
                                TermKind::Update(w),
                            ) = (access, &term.kind)
                            else {
                                return Err(name.error("missing indexed update"));
                            };
                            require(
                                term.site == *name
                                    && local_matches(w.position.owner, *name)
                                    && w.position.open == *open
                                    && s.assignments.get(&name.offset) == Some(&(w.set, w.start)),
                                *name,
                                "array assignment sites differ",
                            )?;
                            default_family(&w.position.index)?;
                            self.term(&w.position.index, index, module, function)?;
                            self.term(&w.value, value, module, function)?;
                            continue;
                        }
                    }
                    self.term(term, value, module, function)?
                }
                (
                    Instruction::Loop {
                        site,
                        condition,
                        body,
                        ..
                    },
                    Statement::While {
                        site: expected,
                        condition: guard,
                        body: source,
                    },
                ) if site == expected => {
                    self.term(condition, guard, module, function)?;
                    self.block(body, source, module, function)?;
                }
                (Instruction::Close { site, handle }, Statement::Close(disk, name))
                    if site == disk && local_matches(*handle, *name) => {}
                (
                    Instruction::Branch { site, branch, .. },
                    Statement::Branch {
                        site: expected,
                        branch: expected_branch,
                    },
                ) if site == expected => self.exit(branch, expected_branch, module, function)?,
                _ => return require(false, function, "statement differs from admitted source"),
            }
        }
        self.exit(&ir.exit, &source.exit, module, function)
    }

    fn exit(
        &mut self,
        ir: &End<'_>,
        source: &Exit<'_>,
        module: usize,
        function: Token<'_>,
    ) -> Result<()> {
        let (yes, no) = match (ir, source) {
            (
                End::Return {
                    value,
                    trusted: None,
                },
                Exit::ReturnUnit(site),
            ) if value.site == *site && matches!(value.kind, TermKind::Unit) => return Ok(()),
            (End::Unreachable(site), Exit::Unreachable(expected)) if site == expected => {
                return Ok(())
            }
            (
                End::Transfer {
                    site, leaves: true, ..
                },
                Exit::Break { site: expected, .. },
            )
            | (
                End::Transfer {
                    site,
                    leaves: false,
                    ..
                },
                Exit::Continue { site: expected, .. },
            ) if site == expected => return Ok(()),
            (End::Fallthrough { site, .. }, Exit::Fallthrough(expected)) if site == expected => {
                return Ok(());
            }
            (
                End::Return {
                    value,
                    trusted: None,
                },
                Exit::Return(expr),
            ) => return self.term(value, expr, module, function),
            (
                End::Return {
                    value,
                    trusted: Some(site),
                },
                Exit::Shadow(expected, expr),
            ) if site == expected => return self.term(value, expr, module, function),
            (
                End::When { condition, yes, no },
                Exit::When {
                    condition: expr,
                    yes: first,
                    no: second,
                },
            ) => {
                self.term(condition, expr, module, function)?;
                ((yes, first), (no, second))
            }
            (
                End::If {
                    local,
                    comparison,
                    bound,
                    yes,
                    no,
                },
                Exit::If {
                    name,
                    op,
                    bound: expected,
                    yes: first,
                    no: second,
                },
            ) if local_matches(*local, *name)
                && bound == expected
                && Comparison::resolve(*op)? == *comparison =>
            {
                ((yes, first), (no, second))
            }
            (
                End::Open {
                    site,
                    permit,
                    result,
                    success,
                    failure,
                },
                Exit::Open {
                    name,
                    disk,
                    permit: key,
                    success: first,
                    failure: second,
                },
            ) if site == disk && local_matches(*permit, *key) && result.name == *name => {
                ((success, first), (failure, second))
            }
            _ => {
                return require(
                    false,
                    function,
                    "branch or return differs from admitted source",
                )
            }
        };
        self.block(yes.0, yes.1, module, function)?;
        self.block(no.0, no.1, module, function)
    }

    fn term(
        &mut self,
        ir: &Term<'_>,
        source: &Expression<'_>,
        module: usize,
        function: Token<'_>,
    ) -> Result<()> {
        let site = source.site();
        require(
            ir.site == site,
            site,
            "expression location differs from admitted source",
        )?;
        if let (Some(s), Expression::Atom(t)) = (self.arrays, source) {
            use crate::parser::arrays::Access;
            if let Some(access) = s.accesses.get(&t.offset) {
                return match (access, &ir.kind) {
                    (Access::Length(field), TermKind::Length(owner, actual))
                        if field == actual && local_matches(*owner, *t) =>
                    {
                        Ok(())
                    }
                    (Access::Index(open, index), TermKind::Select(r))
                        if *open == r.open && local_matches(r.owner, *t) =>
                    {
                        default_family(&r.index)?;
                        self.term(&r.index, index, module, function)
                    }
                    _ => Err(site.error("Council array access differs from source")),
                };
            }
            if let Some(items) = s.literals.get(&t.offset) {
                let TermKind::Array(terms) = &ir.kind else {
                    return Err(site.error("missing array construction"));
                };
                require(
                    items.len() == terms.len(),
                    site,
                    "wrong array initializer count",
                )?;
                for ((start, e), (actual, v)) in items.iter().zip(terms) {
                    require(start == actual, *start, "array position mismatch")?;
                    self.term(v, e, module, function)?;
                }
                return Ok(());
            }
        }
        match (&ir.kind, source) {
            (TermKind::Literal(value), Expression::Atom(word))
                if word.kind == "number" && word.integer()? == *value => {}
            (TermKind::Literal(value), Expression::Negate(_, inner)) if matches!(&**inner, Expression::Atom(word) if word.kind == "number" && word.integer().ok().and_then(i128::checked_neg) == Some(*value)) =>
                {}
            (TermKind::Negate(inner), Expression::Negate(_, operand)) => {
                self.term(inner, operand, module, function)?
            }
            (TermKind::Bool(value), Expression::Atom(flag))
                if flag.boolean() && (flag.text == "true") == *value => {}
            (TermKind::Read(local), Expression::Atom(name))
                if name.kind == "identifier" && local_matches(*local, *name) => {}
            (TermKind::Borrow(local, kind), Expression::Borrow(name, expected))
                if kind == expected && local_matches(*local, *name) => {}
            (TermKind::Acquire(inner), Expression::Acquire(_, operand)) => {
                self.term(inner, operand, module, function)?
            }
            (TermKind::Wrap(inner), Expression::Call(None, name, args))
                if name.text == "Unseen" =>
            {
                let [operand] = args.as_slice() else {
                    return require(
                        false,
                        site,
                        "constructor arity differs from admitted source",
                    );
                };
                self.term(inner, operand, module, function)?;
            }
            (TermKind::Arithmetic(op, left, right), Expression::Binary(token, a, b))
                if !token.comparison() && Arithmetic::resolve(*token)? == *op =>
            {
                self.term(left, a, module, function)?;
                self.term(right, b, module, function)?;
            }
            (TermKind::Compare(op, left, right), Expression::Binary(token, a, b))
                if token.comparison() && Comparison::resolve(*token)? == *op =>
            {
                if self.arrays.is_some() && unsigned_literals(left) && unsigned_literals(right) {
                    default_family(left)?;
                    default_family(right)?;
                }
                self.term(left, a, module, function)?;
                self.term(right, b, module, function)?;
            }
            (
                TermKind::Call {
                    target,
                    kind,
                    arguments,
                },
                Expression::Call(alias, name, args),
            ) => {
                let callee = &self.ir.functions[*target].contract;
                let expected = match alias {
                    Some(alias) => (*kind == CallKind::Imported)
                        .then(|| self.ir.imports[module].get(alias.text).copied())
                        .flatten(),
                    None => (*kind == CallKind::Local).then_some(module),
                };
                require(
                    expected == Some(callee.module)
                        && name.text == callee.name.text
                        && arguments.len() == args.len(),
                    site,
                    "call operands differ from admitted source",
                )?;
                self.sites
                    .push((site.offset, function.offset, callee.name.offset));
                for (term, source) in arguments.iter().zip(args) {
                    self.term(term, source, module, function)?;
                }
            }
            _ => return require(false, site, "expression differs from admitted source"),
        }
        Ok(())
    }
}

// A context-free expression made solely of unsigned literals and binary
// arithmetic has no operand supplying an integer family. A folded -0 still
// has a minus site. Each inferred initializer has its own context.
fn unsigned_literals(t: &Term<'_>) -> bool {
    match &t.kind {
        TermKind::Literal(_) => t.site.kind == "number",
        TermKind::Arithmetic(_, a, b) => unsigned_literals(a) && unsigned_literals(b),
        _ => false,
    }
}

fn default_family(t: &Term<'_>) -> Result<()> {
    if let TermKind::Array(items) = &t.kind {
        for (_, item) in items {
            default_family(item)?;
        }
    } else if unsigned_literals(t) {
        require(
            matches!(
                t.ty,
                Type::Num(crate::check::native::NumFamily::Natural, None)
            ),
            t.site,
            "wrong default numerical family",
        )?;
    }
    Ok(())
}
