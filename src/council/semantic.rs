//! Solver-free replay of structural, ownership and authority obligations on
//! the resolved source program. Arithmetic and refinement proofs have their
//! own rules and are outside this replay.
mod flows;
pub(crate) mod numeric;
mod source;
pub(crate) use flows::verify as verify_flows;

use crate::{
    check::{
        native::{CallKind, Comparison},
        typed::{
            BindingDecl, Body, Contract, End, Instruction, Local, Term, TermKind, TypedProject,
        },
        Effect, Resource, Type, FILE_HANDLE, FILE_READ,
    },
    lexer::Token,
    parser::{BorrowKind, Refinement},
    project::AdmittedProject,
    Diagnostic,
};
use std::collections::{BTreeMap, HashMap, HashSet};

type Result<T> = std::result::Result<T, Diagnostic>;

pub(crate) fn replay(
    ir: &TypedProject<'_>,
    admitted: &AdmittedProject<'_>,
    trusted: &[Token<'_>],
) -> Result<()> {
    if ir.source_digest != admitted.source_digest() || ir.imports != admitted.imports() {
        return Err(Diagnostic(
            0,
            1,
            "Council semantic replay: project snapshot mismatch".into(),
        ));
    }
    let approvals: Vec<_> = admitted
        .authorizations()
        .map(|(_, allowed)| *allowed)
        .collect();
    let mut validator = Validator {
        ir,
        approvals: &approvals,
        trusted: trusted.iter().map(|t| t.offset).collect(),
        identities: HashSet::new(),
        next_join: crate::budget::SOURCE_BYTES + crate::budget::MODULES,
        refinements: HashMap::new(),
        resources: HashMap::new(),
        call_cost: 0,
    };
    validator.project()?;
    if !validator.trusted.is_empty() {
        return Err(Diagnostic(
            0,
            1,
            "Council semantic replay: missing trusted return".into(),
        ));
    }
    source::check(ir, admitted.programs())
}

#[derive(Clone, Copy)]
struct Slot<'a> {
    declaration: BindingDecl<'a>,
    version: usize,
    live: bool,
    shared: usize,
    exclusive: bool,
}

#[derive(Clone, Default)]
struct Frame<'a> {
    slots: HashMap<usize, Slot<'a>>,
    names: HashSet<&'a str>,
}

struct Validator<'a, 'r> {
    ir: &'r TypedProject<'a>,
    approvals: &'r [bool],
    trusted: HashSet<usize>,
    identities: HashSet<usize>,
    next_join: usize,
    refinements: HashMap<usize, (usize, &'a Refinement<'a>)>,
    resources: HashMap<usize, (usize, Resource<'a>)>,
    call_cost: usize,
}

fn require(condition: bool, site: Token<'_>, message: &str) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(site.error(format!("Council semantic replay: {message}")))
    }
}

fn same(a: Type<'_>, b: Type<'_>) -> bool {
    match (a, b) {
        (Type::Record(x), Type::Record(y)) => std::ptr::eq(x, y),
        (Type::Array(x), Type::Array(y)) => {
            x.count == y.count && same(x.element.ty(), y.element.ty())
        }
        (Type::Num(fa, Some(a)), Type::Num(fb, Some(b))) => fa == fb && std::ptr::eq(a, b),
        (Type::Num(fa, None), Type::Num(fb, None)) => fa == fb,
        (Type::Secret(fa, Some(a)), Type::Secret(fb, Some(b))) => fa == fb && std::ptr::eq(a, b),
        (Type::Secret(fa, None), Type::Secret(fb, None)) => fa == fb,
        (Type::SecretSource(a), Type::SecretSource(b)) => std::ptr::eq(a, b),
        (Type::Bool, Type::Bool)
        | (Type::Unit, Type::Unit)
        | (Type::SecretBool, Type::SecretBool) => true,
        (Type::Resource(x), Type::Resource(y)) => x == y,
        (Type::Reference(x, a), Type::Reference(y, b)) => x == y && a == b,
        _ => false,
    }
}

fn compatible(a: Type<'_>, b: Type<'_>) -> bool {
    match (a, b) {
        (Type::Num(fa, _), Type::Num(fb, _)) => fa == fb,
        (Type::Secret(fa, da), Type::Secret(fb, db)) if fa == fb => match (da, db) {
            (_, None) => true,
            (Some(a), Some(b)) if std::ptr::eq(a, b) => true,
            (Some(a), Some(b)) => {
                match (
                    crate::council::interval::domain(a),
                    crate::council::interval::domain(b),
                ) {
                    (Some(da), Some(db)) => db.contains_domain(&da),
                    _ => false,
                }
            }
            (None, Some(_)) => false,
        },
        _ => same(a, b),
    }
}

fn slot<'a, 'r>(frame: &'r mut Frame<'a>, reference: Local<'_>) -> Result<&'r mut Slot<'a>> {
    let claim = reference.declaration;
    let slot = frame.slots.get_mut(&claim.name.offset).ok_or_else(|| {
        reference
            .site
            .error("Council semantic replay: local is outside its scope")
    })?;
    require(
        claim.name == slot.declaration.name
            && same(claim.ty, slot.declaration.ty)
            && claim.writable == slot.declaration.writable
            && claim.annotation == slot.declaration.annotation
            && reference.version == slot.version,
        reference.site,
        "local reference disagrees with its declaration",
    )?;
    require(slot.live, reference.site, "local was already consumed")?;
    Ok(slot)
}

fn read<'a>(frame: &mut Frame<'a>, reference: Local<'_>) -> Result<Type<'a>> {
    let slot = slot(frame, reference)?;
    let ty = slot.declaration.ty;
    if matches!(
        ty,
        Type::Resource(_)
            | Type::SecretSource(_)
            | Type::Reference(_, BorrowKind::Exclusive)
            | Type::Secret(..)
            | Type::SecretBool
    ) {
        require(
            slot.shared == 0 && !slot.exclusive,
            reference.site,
            "cannot move a loaned value",
        )?;
        slot.live = false;
    }
    Ok(ty)
}

fn loan<'a>(frame: &mut Frame<'a>, reference: Local<'_>, kind: BorrowKind) -> Result<Type<'a>> {
    let slot = slot(frame, reference)?;
    let resource = match slot.declaration.ty {
        Type::Resource(r) | Type::Reference(r, BorrowKind::Exclusive) => r,
        Type::Reference(r, BorrowKind::Shared) if kind == BorrowKind::Shared => r,
        _ => {
            return Err(reference
                .site
                .error("Council semantic replay: invalid loan source"))
        }
    };
    require(
        !slot.exclusive,
        reference.site,
        "loan conflicts with the source",
    )?;
    match kind {
        BorrowKind::Shared => slot.shared += 1,
        BorrowKind::Exclusive => {
            require(
                slot.declaration.writable && slot.shared == 0,
                reference.site,
                "exclusive loan requires writable, unloaned storage",
            )?;
            slot.exclusive = true;
        }
    }
    Ok(Type::Reference(resource, kind))
}

impl<'a> Validator<'a, '_> {
    fn project(&mut self) -> Result<()> {
        for &(module, decl) in &self.ir.refinements {
            require(
                module < self.ir.imports.len() && self.identities.insert(decl.name.offset),
                decl.name,
                "invalid refinement identity",
            )?;
            self.refinements.insert(decl.name.offset, (module, decl));
        }
        for &(module, resource) in &self.ir.resources {
            let Some(id) = resource.declaration else {
                return Err(Diagnostic(
                    0,
                    1,
                    "Council semantic replay: missing resource declaration".into(),
                ));
            };
            if module >= self.ir.imports.len() || !self.identities.insert(id) {
                return Err(Diagnostic(
                    id,
                    1,
                    "Council semantic replay: invalid resource identity".into(),
                ));
            }
            self.resources.insert(id, (module, resource));
        }
        if self.ir.bounds.len() != self.ir.functions.len() {
            return Err(Diagnostic(
                0,
                1,
                "Council semantic replay: incomplete call bounds".into(),
            ));
        }
        let mut names = HashSet::new();
        for f in &self.ir.functions {
            let c = &f.contract;
            require(
                c.module < self.ir.imports.len()
                    && self.identities.insert(c.name.offset)
                    && names.insert((c.module, c.name.text)),
                c.name,
                "invalid function identity",
            )?;
            require(
                self.ir
                    .bounds
                    .get(&c.name.offset)
                    .is_some_and(|(rank, count)| {
                        (1..=64).contains(rank) && (1..=1_000_000).contains(count)
                    }),
                c.name,
                "invalid function call bound",
            )?;
            require(
                !matches!(c.result, Type::Reference(..)),
                c.name,
                "borrowed result",
            )?;
            self.signature_type(c.result, c.module, c.name)?;
            let mut effects = Vec::new();
            for &(site, effect) in &c.effects {
                require(
                    !effects.contains(&effect)
                        && (effect != Effect::Shadow || self.approvals[c.module]),
                    site,
                    "duplicate or unauthorized effect",
                )?;
                effects.push(effect);
            }
            for &(binding, _) in &c.parameters {
                let mut element = binding.ty;
                while let Type::Array(shape) = element {
                    element = shape.element.ty();
                    if let Type::Num(_, d) = shape.element.ty() {
                        require(
                            d.and_then(crate::council::interval::domain).is_some(),
                            binding.name,
                            "unbounded array element parameter",
                        )?;
                    }
                }
                self.signature_type(binding.ty, c.module, binding.name)?;
                let writable = matches!(binding.ty, Type::Reference(_, BorrowKind::Exclusive));
                require(
                    binding.writable == writable,
                    binding.name,
                    "invalid parameter loan eligibility",
                )?;
            }
        }
        for f in &self.ir.functions {
            let mut frame = Frame::default();
            for &(parameter, _) in &f.contract.parameters {
                self.bind(&mut frame, parameter)?;
            }
            self.call_cost = 1;
            require(
                self.body(&f.body, &f.contract, frame)?.is_none(),
                f.contract.name,
                "reachable function fallthrough",
            )?;
            require(
                self.call_cost <= self.ir.bounds[&f.contract.name.offset].1,
                f.contract.name,
                "function exceeds its recorded invocation bound",
            )?;
        }
        Ok(())
    }

    fn signature_type(&self, ty: Type<'a>, module: usize, site: Token<'_>) -> Result<()> {
        let valid = match ty {
            Type::Record(d) => self
                .ir
                .records
                .declarations
                .get(&d.name.offset)
                .is_some_and(|other| std::ptr::eq(*other, d)),
            Type::Num(family, Some(r)) | Type::Secret(family, Some(r)) => self
                .refinements
                .get(&r.name.offset)
                .is_some_and(|(owner, found)| {
                    *owner == module
                        && std::ptr::eq(*found, r)
                        && crate::check::native::NumFamily::from_name(r.base.text) == Some(family)
                }),
            Type::Array(a) => self.signature_type(a.element.ty(), module, site).is_ok(),
            Type::SecretSource(r) => {
                self.refinements
                    .get(&r.name.offset)
                    .is_some_and(|(owner, found)| {
                        *owner == module
                            && std::ptr::eq(*found, r)
                            && crate::council::interval::domain(r)
                                .is_some_and(|d| d.is_complete_u16())
                    })
            }
            Type::Resource(r) | Type::Reference(r, _) => match r.declaration {
                Some(id) => self.resources.get(&id) == Some(&(module, r)),
                None => [FILE_READ, FILE_HANDLE].contains(&r),
            },
            Type::Num(_, None)
            | Type::Secret(_, None)
            | Type::Bool
            | Type::Unit
            | Type::SecretBool => true,
        };
        require(
            valid,
            site,
            "signature type has no matching declaration in its module",
        )
    }

    fn bind(&mut self, frame: &mut Frame<'a>, declaration: BindingDecl<'a>) -> Result<()> {
        require(
            self.identities.insert(declaration.name.offset)
                && frame.names.insert(declaration.name.text),
            declaration.name,
            "duplicate local declaration",
        )?;
        frame.slots.insert(
            declaration.name.offset,
            Slot {
                declaration,
                version: declaration.name.offset,
                live: true,
                shared: 0,
                exclusive: false,
            },
        );
        Ok(())
    }

    fn body(
        &mut self,
        body: &Body<'a>,
        c: &Contract<'a>,
        mut frame: Frame<'a>,
    ) -> Result<Option<Frame<'a>>> {
        for instruction in &body.statements {
            match instruction {
                Instruction::Bind(declaration, value) => {
                    let ty = self.term(value, c, &mut frame)?;
                    let valid = if declaration.annotation.is_some() {
                        self.signature_type(declaration.ty, c.module, declaration.name)?;
                        matches!(
                            declaration.ty,
                            Type::Num(..) | Type::Bool | Type::Array(_) | Type::Record(_)
                        ) && compatible(ty, declaration.ty)
                    } else {
                        same(ty, declaration.ty)
                    };
                    require(valid, value.site, "binding changes the resolved type")?;
                    self.bind(&mut frame, *declaration)?;
                }
                Instruction::Set(target, value) => {
                    if let TermKind::Update(w) = &value.kind {
                        require(
                            w.position.owner.declaration.name == target.declaration.name
                                && w.position.owner.version == target.version,
                            target.site,
                            "wrong update predecessor",
                        )?;
                    }
                    let ty = self.term(value, c, &mut frame)?;
                    let destination = slot(&mut frame, *target)?;
                    let contract = destination.declaration.ty;
                    require(
                        destination.declaration.writable
                            && destination.shared == 0
                            && !destination.exclusive
                            && matches!(
                                contract,
                                Type::Num(..) | Type::Bool | Type::Array(_) | Type::Record(_)
                            )
                            && compatible(ty, contract)
                            && self.identities.insert(target.site.offset),
                        target.site,
                        "unauthorized assignment or invalid binding contract",
                    )?;
                    destination.version = target.site.offset;
                }
                Instruction::Loop {
                    site,
                    condition,
                    body,
                    carried,
                } => {
                    require(
                        matches!(self.term(condition, c, &mut frame)?, Type::Bool),
                        *site,
                        "invalid loop guard",
                    )?;
                    require(
                        frame.slots.values().all(|slot| {
                            slot.shared == 0
                                && !slot.exclusive
                                && (!slot.live
                                    || !matches!(
                                        slot.declaration.ty,
                                        Type::Resource(_) | Type::SecretSource(_)
                                    ))
                        }),
                        *site,
                        "loop carries an owned resource or active loan",
                    )?;
                    // Check each edge against the lexically nearest header.
                    // An unchanged header binding cannot be reassigned only
                    // on a side exit with no corresponding carried cell.
                    let mut pending = vec![body.as_ref()];
                    while let Some(region) = pending.pop() {
                        if let End::Transfer { versions, .. } = &region.exit {
                            for (binding, slot) in &frame.slots {
                                if slot.declaration.writable
                                    && !carried.iter().any(|e| e.binding == *binding)
                                {
                                    require(
                                        versions.get(binding) == Some(&slot.version),
                                        *site,
                                        "missing carried value on transfer edge",
                                    )?;
                                }
                            }
                        }
                        pending.extend(region.exit.arms().into_iter().flatten());
                        for instruction in &region.statements {
                            if let Instruction::Branch { branch, .. } = instruction {
                                pending.extend(branch.arms().into_iter().flatten());
                            }
                        }
                    }
                    let after = self
                        .body(body, c, frame.clone())?
                        .ok_or_else(|| site.error("missing loop backedge"))?;
                    let mut expected = Vec::new();
                    for (&binding, slot) in &mut frame.slots {
                        let new = after
                            .slots
                            .get(&binding)
                            .ok_or_else(|| site.error("missing binding after iteration"))?;
                        require(
                            slot.live == new.live
                                && slot.shared == new.shared
                                && slot.exclusive == new.exclusive,
                            *site,
                            "loop changes ownership state",
                        )?;
                        if slot.version != new.version {
                            expected.push(crate::check::native::Carry {
                                binding,
                                input: slot.version,
                                output: new.version,
                            });
                            slot.version = new.version;
                        }
                    }
                    expected.sort_by_key(|e| e.binding);
                    require(
                        expected == *carried
                            && after.slots.iter().all(|(id, s)| {
                                frame.slots.contains_key(id)
                                    || matches!(
                                        s.declaration.ty,
                                        Type::Num(..)
                                            | Type::Bool
                                            | Type::Unit
                                            | Type::Array(_)
                                            | Type::Record(_)
                                    )
                            }),
                        *site,
                        "invalid loop edge or iteration-local resource",
                    )?;
                }
                Instruction::Close { site, handle } => {
                    require(c.allows(Effect::Disk), *site, "file close requires Disk")?;
                    require(
                        same(read(&mut frame, *handle)?, Type::Resource(FILE_HANDLE)),
                        *site,
                        "file close requires its owned handle",
                    )?;
                }
                Instruction::Branch {
                    site,
                    branch,
                    joins,
                } => {
                    let mut edges = self.branch(branch, c, frame.clone())?;
                    if self.ir.array_source {
                        let arms = branch
                            .arms()
                            .ok_or_else(|| site.error("missing conditional arms"))?;
                        let mut expected = Vec::new();
                        for (&id, slot) in &frame.slots {
                            if !slot.declaration.writable {
                                continue;
                            }
                            let incoming = arms.map(|arm| match &arm.exit {
                                End::Fallthrough { versions, .. } => versions.get(&id).copied(),
                                _ => None,
                            });
                            if incoming.iter().flatten().any(|v| *v != slot.version) {
                                expected.push((id, incoming));
                            }
                        }
                        expected.sort_unstable_by_key(|p| p.0);
                        require(
                            expected.len() == joins.len(),
                            *site,
                            "missing or extra continuation version",
                        )?;
                        for (join, (id, incoming)) in joins.iter().zip(expected) {
                            require(
                                join.binding == id
                                    && join.incoming == incoming
                                    && join.version == self.next_join,
                                *site,
                                "incorrect continuation identity",
                            )?;
                            self.next_join = self
                                .next_join
                                .checked_add(1)
                                .ok_or_else(|| site.error("version capacity exhausted"))?;
                        }
                    }
                    for join in joins {
                        require(
                            self.identities.insert(join.version)
                                && frame.slots.get(&join.binding).is_some_and(|slot| {
                                    slot.declaration.writable
                                        && match slot.declaration.ty {
                                            Type::Num(family, _) => Some(family) == join.family,
                                            Type::Bool | Type::Array(_) | Type::Record(_) => {
                                                join.family.is_none()
                                            }
                                            _ => false,
                                        }
                                }),
                            *site,
                            "invalid joined binding identity or declaration",
                        )?;
                    }
                    for (index, edge) in edges.iter_mut().enumerate() {
                        let Some(edge) = edge else { continue };
                        for slot in edge.slots.values() {
                            if !frame.slots.contains_key(&slot.declaration.name.offset) {
                                require(
                                    slot.shared == 0 && !slot.exclusive
                                        && (!slot.live || !matches!(slot.declaration.ty, Type::Resource(_) | Type::SecretSource(_))),
                                    slot.declaration.name,
                                    "branch-local resource leaves scope without a move or has an active loan",
                                )?;
                            }
                        }
                        edge.slots.retain(|id, _| frame.slots.contains_key(id));
                        edge.names.clone_from(&frame.names);
                        for join in joins {
                            let slot = edge.slots.get_mut(&join.binding).ok_or_else(|| {
                                site.error(
                                    "Council semantic replay: joined binding is out of scope",
                                )
                            })?;
                            require(
                                slot.live
                                    && slot.shared == 0
                                    && !slot.exclusive
                                    && Some(slot.version) == join.incoming[index],
                                *site,
                                "joined binding disagrees with its incoming version",
                            )?;
                            slot.version = join.version;
                        }
                        require(
                            edge.slots.iter().all(|(id, slot)| {
                                slot.version == frame.slots[id].version
                                    || joins.iter().any(|join| {
                                        join.binding == *id && join.version == slot.version
                                    })
                            }),
                            *site,
                            "continuing assignment has no joined value",
                        )?;
                    }
                    let [yes, no] = edges;
                    frame = match (yes, no) {
                        (None, None) => return Ok(None),
                        (Some(frame), None) | (None, Some(frame)) => frame,
                        (Some(first), Some(second)) => {
                            require(
                                first.slots.iter().all(|(id, slot)| {
                                    let other = &second.slots[id];
                                    (slot.version, slot.live, slot.shared, slot.exclusive)
                                        == (
                                            other.version,
                                            other.live,
                                            other.shared,
                                            other.exclusive,
                                        )
                                }),
                                *site,
                                "incompatible ownership or binding state at conditional join",
                            )?;
                            first
                        }
                    };
                }
            }
        }
        match &body.exit {
            End::Unreachable(site) => {
                require(
                    frame.slots.values().all(|slot| {
                        slot.shared == 0
                            && !slot.exclusive
                            && (!slot.live
                                || !matches!(
                                    slot.declaration.ty,
                                    Type::Resource(_) | Type::SecretSource(_)
                                ))
                    }),
                    *site,
                    "invalid ownership at indefinite loop header",
                )?;
                Ok(None)
            }
            End::Fallthrough { site, versions } | End::Transfer { site, versions, .. } => {
                let expected: BTreeMap<_, _> = frame
                    .slots
                    .iter()
                    .filter_map(|(&id, slot)| {
                        (slot.declaration.writable
                            && matches!(
                                slot.declaration.ty,
                                Type::Num(..) | Type::Bool | Type::Array(_) | Type::Record(_)
                            ))
                        .then_some((id, slot.version))
                    })
                    .collect();
                require(
                    &expected == versions,
                    *site,
                    "fallthrough does not carry the current values",
                )?;
                if matches!(body.exit, End::Transfer { .. }) {
                    require(
                        frame.slots.values().all(|s| {
                            s.shared == 0
                                && !s.exclusive
                                && (!s.live
                                    || !matches!(
                                        s.declaration.ty,
                                        Type::Resource(_) | Type::SecretSource(_)
                                    ))
                        }),
                        *site,
                        "invalid transfer ownership",
                    )?;
                    return Ok(None);
                }
                Ok(Some(frame))
            }
            End::Return { value, trusted } => {
                let ty = self.term(value, c, &mut frame)?;
                require(compatible(ty, c.result), value.site, "invalid return type")?;
                if let Some(site) = trusted {
                    require(
                        c.allows(Effect::Shadow)
                            && self.approvals[c.module]
                            && self.trusted.remove(&site.offset),
                        *site,
                        "unapproved trusted return",
                    )?;
                }
                require(
                    frame.slots.values().all(|slot| {
                        slot.shared == 0
                            && !slot.exclusive
                            && (!slot.live
                                || !matches!(
                                    slot.declaration.ty,
                                    Type::Resource(_) | Type::SecretSource(_)
                                ))
                    }),
                    value.site,
                    "return leaves an owned resource or active loan",
                )?;
                Ok(None)
            }
            branch => {
                let edges = self.branch(branch, c, frame)?;
                require(
                    edges.iter().all(Option::is_none),
                    c.name,
                    "terminal conditional has a continuing arm",
                )?;
                Ok(None)
            }
        }
    }

    fn branch(
        &mut self,
        branch: &End<'a>,
        c: &Contract<'a>,
        mut frame: Frame<'a>,
    ) -> Result<[Option<Frame<'a>>; 2]> {
        let mut edges = match branch {
            End::If {
                local,
                bound,
                yes,
                no,
                ..
            } => {
                let guard = read(&mut frame, *local)?;
                require(
                    matches!(guard, Type::Num(f, _) if !(f == crate::check::native::NumFamily::Natural && *bound < 0)),
                    local.site,
                    "word guard is not public",
                )?;
                [self.body(yes, c, frame.clone())?, self.body(no, c, frame)?]
            }
            End::When { condition, yes, no } => {
                let guard = self.term(condition, c, &mut frame)?;
                require(
                    same(guard, Type::Bool),
                    condition.site,
                    "Boolean guard is not public",
                )?;
                [self.body(yes, c, frame.clone())?, self.body(no, c, frame)?]
            }
            End::Open {
                site,
                permit,
                result,
                success,
                failure,
            } => {
                require(c.allows(Effect::Disk), *site, "file open requires Disk")?;
                require(
                    same(
                        read(&mut frame, *permit)?,
                        Type::Reference(FILE_READ, BorrowKind::Shared),
                    ),
                    *site,
                    "file open requires a shared FileRead capability",
                )?;
                require(
                    same(result.ty, Type::Resource(FILE_HANDLE)) && !result.writable,
                    result.name,
                    "invalid file-open result",
                )?;
                let mut opened = frame.clone();
                self.bind(&mut opened, *result)?;
                [
                    self.body(success, c, opened)?,
                    self.body(failure, c, frame)?,
                ]
            }
            _ => {
                return Err(c
                    .name
                    .error("Council semantic replay: expected a conditional branch"))
            }
        };
        if let Some(taken) = branch.literal_arm() {
            edges[1 - taken] = None;
        }
        Ok(edges)
    }

    fn nested(
        &mut self,
        r: &crate::check::typed::arrays::Selection<'a>,
        mut ty: Type<'a>,
        c: &Contract<'a>,
        frame: &mut Frame<'a>,
    ) -> Result<Type<'a>> {
        for (at, index, count) in &r.tail {
            let Type::Array(shape) = ty else {
                return Err(at.error("invalid nested owner"));
            };
            require(
                shape.count == *count && matches!(self.term(index, c, frame)?, Type::Num(..)),
                *at,
                "wrong nested interval",
            )?;
            ty = shape.element.ty();
        }
        Ok(ty)
    }

    fn term(
        &mut self,
        term: &Term<'a>,
        c: &Contract<'a>,
        frame: &mut Frame<'a>,
    ) -> Result<Type<'a>> {
        let ty = match &term.kind {
            TermKind::Record(op) => {
                use crate::check::typed::records::{members, Operation, Step};
                match op.as_ref() {
                    Operation::Build {
                        declaration: d,
                        variant,
                        fields,
                    } => {
                        self.signature_type(Type::Record(d), c.module, term.site)?;
                        let mut expected: HashMap<_, _> = members(d)
                            .filter(|(i, _, _)| i == variant)
                            .map(|(_, k, _)| (k.text, k))
                            .collect();
                        for (site, k, v) in fields {
                            let child = self.term(v, c, frame)?;
                            require(
                                expected.remove(site.text) == Some(*k)
                                    && compatible(child, self.ir.records.fields[&k.offset]),
                                *site,
                                "invalid record field",
                            )?;
                        }
                        require(expected.is_empty(), term.site, "incomplete constructor")?;
                        Type::Record(d)
                    }
                    Operation::Test { input, variant, .. } => {
                        require(
                            matches!(self.term(input,c,frame)?,Type::Record(d) if *variant<d.variants.len()),
                            term.site,
                            "invalid alternative",
                        )?;
                        Type::Bool
                    }
                    Operation::Path {
                        owner,
                        steps,
                        value,
                    } => {
                        let original = read(frame, **owner)?;
                        let mut ty = original;
                        for step in steps {
                            ty = match (step, ty) {
                                (Step::Field(at, k), Type::Record(d)) => {
                                    require(
                                        at.text == k.text && members(d).any(|(_, n, _)| n == *k),
                                        *at,
                                        "field declaration mismatch",
                                    )?;
                                    self.ir.records.fields[&k.offset]
                                }
                                (Step::Index(at, index, n), Type::Array(a)) => {
                                    require(
                                        a.count == *n
                                            && matches!(self.term(index, c, frame)?, Type::Num(..)),
                                        *at,
                                        "wrong mixed index interval",
                                    )?;
                                    a.element.ty()
                                }
                                (Step::Length(_), Type::Array(a))
                                    if value.is_none() && u64::try_from(a.count).is_ok() =>
                                {
                                    Type::Num(crate::check::native::NumFamily::Natural, None)
                                }
                                _ => return Err(term.site.error("invalid field path")),
                            }
                        }
                        if let Some(replacement) = value {
                            require(
                                compatible(self.term(replacement, c, frame)?, ty),
                                term.site,
                                "wrong nested replacement",
                            )?;
                            original
                        } else {
                            ty
                        }
                    }
                }
            }
            TermKind::Array(items) => {
                let Type::Array(shape) = term.ty else {
                    return Err(term.site.error("expected array type"));
                };
                require(
                    shape.count == items.len() as u128,
                    term.site,
                    "invalid construction count",
                )?;
                for (start, e) in items {
                    let actual = self.term(e, c, frame)?;
                    require(
                        compatible(actual, shape.element.ty()),
                        *start,
                        "invalid array initializer type",
                    )?;
                }
                term.ty
            }
            TermKind::Length(owner, _) => {
                let Type::Array(shape) = read(frame, *owner)? else {
                    return Err(term.site.error("invalid length owner"));
                };
                require(
                    u64::try_from(shape.count).is_ok(),
                    term.site,
                    "unrepresentable length",
                )?;
                Type::Num(crate::check::native::NumFamily::Natural, None)
            }
            TermKind::Update(w) => {
                let owner = read(frame, w.position.owner)?;
                let Type::Array(shape) = owner else {
                    return Err(term.site.error("expected array owner"));
                };
                let index = self.term(&w.position.index, c, frame)?;
                require(
                    matches!(index, Type::Num(..)) && w.position.required == (0, shape.count),
                    w.position.open,
                    "invalid write interval",
                )?;
                let selected = self.nested(&w.position, shape.element.ty(), c, frame)?;
                let replacement = self.term(&w.value, c, frame)?;
                require(
                    w.position.length.is_none() && compatible(replacement, selected),
                    w.start,
                    "wrong element contract",
                )?;
                owner
            }
            TermKind::Select(selection) => {
                let Type::Array(shape) = read(frame, selection.owner)? else {
                    return Err(term.site.error("invalid array owner"));
                };
                let index = self.term(&selection.index, c, frame)?;
                require(
                    matches!(index, Type::Num(..)) && selection.required == (0, shape.count),
                    term.site,
                    "invalid index type or required interval",
                )?;
                let selected = self.nested(selection, shape.element.ty(), c, frame)?;
                if let Some(length) = selection.length {
                    require(
                        matches!(selected,Type::Array(s) if u64::try_from(s.count).is_ok()),
                        length,
                        "invalid nested length",
                    )?;
                    Type::Num(crate::check::native::NumFamily::Natural, None)
                } else {
                    selected
                }
            }
            TermKind::Literal(value) => {
                if self.ir.array_source {
                    require(
                        i64::try_from(*value).is_ok() || u64::try_from(*value).is_ok(),
                        term.site,
                        "unrepresentable scalar literal",
                    )?;
                }
                let Type::Num(family, None) = term.ty else {
                    return Err(term
                        .site
                        .error("Council semantic replay: invalid literal classification"));
                };
                require(
                    !(family == crate::check::native::NumFamily::Natural && *value < 0),
                    term.site,
                    "negative literal in natural context",
                )?;
                Type::Num(family, None)
            }
            TermKind::Negate(inner) => {
                let inner_ty = self.term(inner, c, frame)?;
                require(
                    matches!(
                        inner_ty,
                        Type::Num(crate::check::native::NumFamily::Integer, _)
                    ),
                    inner.site,
                    "negation operand is not a public integer",
                )?;
                Type::Num(crate::check::native::NumFamily::Integer, None)
            }
            TermKind::Bool(_) => Type::Bool,
            TermKind::Unit => Type::Unit,
            TermKind::Read(local) => read(frame, *local)?,
            TermKind::Borrow(..) => {
                return Err(term
                    .site
                    .error("Council semantic replay: loan must be a call argument"))
            }
            TermKind::Acquire(source) => {
                let ty = self.term(source, c, frame)?;
                let Type::SecretSource(refinement) = ty else {
                    return Err(term.site.error(
                        "Council semantic replay: acquisition requires an owned UnseenSource",
                    ));
                };
                Type::Secret(crate::check::native::NumFamily::Natural, Some(refinement))
            }
            TermKind::Wrap(arg) => match self.term(arg, c, frame)? {
                Type::Num(family, domain) => Type::Secret(family, domain),
                Type::Bool => Type::SecretBool,
                _ => {
                    return Err(term
                        .site
                        .error("Council semantic replay: invalid protected constructor"))
                }
            },
            TermKind::Compare(op, left, right) => {
                let a = self.term(left, c, frame)?;
                let b = self.term(right, c, frame)?;
                let valid = match (a, b) {
                    (
                        Type::Num(fa, _) | Type::Secret(fa, _),
                        Type::Num(fb, _) | Type::Secret(fb, _),
                    ) => fa == fb,
                    (Type::Bool | Type::SecretBool, Type::Bool | Type::SecretBool) => {
                        matches!(op, Comparison::Equal | Comparison::Unequal)
                    }
                    _ => false,
                };
                require(valid, term.site, "invalid comparison operands")?;
                if matches!(a, Type::Secret(..) | Type::SecretBool)
                    || matches!(b, Type::Secret(..) | Type::SecretBool)
                {
                    Type::SecretBool
                } else {
                    Type::Bool
                }
            }
            TermKind::Arithmetic(_, left, right) => {
                let a = self.term(left, c, frame)?;
                let b = self.term(right, c, frame)?;
                let (Type::Num(fa, _), Type::Num(fb, _)) = (a, b) else {
                    return Err(term.site.error(
                        "Council semantic replay: arithmetic operand is not a public number",
                    ));
                };
                require(
                    fa == fb,
                    term.site,
                    "mixed numerical families in arithmetic",
                )?;
                Type::Num(fa, None)
            }
            TermKind::Call {
                target,
                kind,
                arguments,
            } => self.call(term.site, *target, *kind, arguments, c, frame)?,
        };
        require(
            same(ty, term.ty),
            term.site,
            "expression classification disagrees with replay",
        )?;
        Ok(ty)
    }

    fn call(
        &mut self,
        site: Token<'_>,
        target: usize,
        kind: CallKind,
        arguments: &[Term<'a>],
        caller: &Contract<'a>,
        frame: &mut Frame<'a>,
    ) -> Result<Type<'a>> {
        let callee = &self
            .ir
            .functions
            .get(target)
            .ok_or_else(|| site.error("Council semantic replay: unknown call target"))?
            .contract;
        let visible = match kind {
            CallKind::Local => callee.module == caller.module,
            CallKind::Imported => {
                callee.exported
                    && self.ir.imports[caller.module]
                        .values()
                        .any(|&id| id == callee.module)
            }
        };
        require(visible, site, "call target is outside module visibility")?;
        require(
            self.ir.bounds[&caller.name.offset].0 < self.ir.bounds[&callee.name.offset].0,
            site,
            "call fails the termination rank",
        )?;
        self.call_cost += self.ir.bounds[&callee.name.offset].1;
        require(
            self.call_cost <= 1_000_000,
            site,
            "invocation bound exceeded",
        )?;
        require(
            callee
                .effects
                .iter()
                .all(|&(_, effect)| caller.allows(effect)),
            site,
            "callee effect is absent from caller contract",
        )?;
        require(
            arguments.len() == callee.parameters.len(),
            site,
            "call arity mismatch",
        )?;
        let mut loans = Vec::new();
        for (argument, (parameter, _)) in arguments.iter().zip(&callee.parameters) {
            let ty = match argument.kind {
                TermKind::Borrow(local, kind) => {
                    let ty = loan(frame, local, kind)?;
                    require(same(ty, argument.ty), argument.site, "loan type changed")?;
                    loans.push((local.declaration.name.offset, kind));
                    ty
                }
                _ => self.term(argument, caller, frame)?,
            };
            require(
                compatible(ty, parameter.ty),
                argument.site,
                "argument disagrees with parameter type",
            )?;
        }
        for (id, kind) in loans.into_iter().rev() {
            let slot = frame.slots.get_mut(&id).expect("live loan keeps its slot");
            match kind {
                BorrowKind::Shared => slot.shared -= 1,
                BorrowKind::Exclusive => slot.exclusive = false,
            }
        }
        Ok(callee.result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn exercise(text: &str, change: impl FnOnce(&mut TypedProject<'_>), expected: &str) {
        let parsed = [crate::parser::parse(crate::lexer::lex(text).unwrap(), text.len()).unwrap()];
        let imports = [HashMap::new()];
        let project = AdmittedProject::untrusted_fixture(&parsed, &imports).unwrap();
        let mut ir = TypedProject::resolve(&parsed, &imports, project.source_digest()).unwrap();
        replay(&ir, &project, &[]).unwrap_or_else(|e| panic!("valid fixture: {}", e.2.text));
        change(&mut ir);
        let failure = replay(&ir, &project, &[]).unwrap_err();
        assert!(failure.2.text.contains(expected), "{}", failure.2.text);
    }

    #[test]
    fn cl02_source_replay_checks_mutability_annotations_and_versions() {
        let source = "
            function f() -> natural {
                start x: natural at 0
                bind previous to x
                set x to x + 1
                return previous + x
            }";
        exercise(
            source,
            |ir| {
                let Instruction::Set(target, _) = &mut ir.functions[0].body.statements[2] else {
                    panic!()
                };
                target.version = target.site.offset;
            },
            "local reference disagrees",
        );
        exercise(
            "function f() -> natural { bind x to 0 return 0 }",
            |ir| {
                let Instruction::Bind(binding, _) = &mut ir.functions[0].body.statements[0] else {
                    panic!()
                };
                binding.writable = true;
            },
            "statement differs from admitted source",
        );
        exercise(
            "function f() -> natural { bind x: natural to 1 return 0 }",
            |ir| {
                let Instruction::Bind(binding, _) = &mut ir.functions[0].body.statements[0] else {
                    panic!()
                };
                binding.annotation = None;
            },
            "statement differs from admitted source",
        );
    }

    #[test]
    fn replay_rejects_lost_cleanup_and_substituted_authority() {
        let source = "
            function f(permit: show FileRead, handle: show FileHandle) -> natural ! {Disk} {
                if bind opened to Disk.open(permit) {
                    Disk.close(opened)
                    return 0
                } else { return 0 }
            }";
        exercise(
            source,
            |ir| {
                let End::Open { success, .. } = &mut ir.functions[0].body.exit else {
                    panic!()
                };
                success.statements.clear();
            },
            "return leaves an owned resource",
        );
        exercise(
            source,
            |ir| {
                let f = &mut ir.functions[0];
                let End::Open { permit, .. } = &mut f.body.exit else {
                    panic!()
                };
                permit.declaration = f.contract.parameters[1].0;
                permit.version = permit.declaration.name.offset;
            },
            "shared FileRead capability",
        );
        exercise(
            source,
            |ir| ir.functions[0].contract.effects.clear(),
            "file open requires Disk",
        );
    }

    #[test]
    fn replay_rejects_redirected_loans_and_effects() {
        let source = "
            linear resource R
            function borrow(a: lend R, b: show R) -> natural ! {Disk} { return 0 }
            function f(x: lend R, y: show R) -> natural ! {Disk} {
                return borrow(lend x, show y)
            }";
        exercise(
            source,
            |ir| {
                let f = &mut ir.functions[1];
                let End::Return { value, .. } = &mut f.body.exit else {
                    panic!()
                };
                let TermKind::Call { arguments, .. } = &mut value.kind else {
                    panic!()
                };
                let TermKind::Borrow(local, _) = &mut arguments[1].kind else {
                    panic!()
                };
                local.declaration = f.contract.parameters[0].0;
                local.version = local.declaration.name.offset;
            },
            "loan conflicts",
        );
        exercise(
            source,
            |ir| ir.functions[1].contract.effects.clear(),
            "callee effect",
        );
        exercise(
            source,
            |ir| {
                let End::Return { value, .. } = &mut ir.functions[1].body.exit else {
                    panic!()
                };
                let TermKind::Call { target, .. } = &mut value.kind else {
                    panic!()
                };
                *target = 1;
            },
            "termination rank",
        );
    }

    #[test]
    fn replay_rejects_secret_classification_and_unapproved_trusted_returns() {
        let source = "
            type SecretWord = natural where itself <= 65535
            function f(s:UnseenSource<SecretWord>) -> natural {
                bind credential to UnseenSource.read(s)
                bind yes to credential == 7
                return 0
            }";
        exercise(
            source,
            |ir| {
                let Instruction::Bind(_, comparison) = &mut ir.functions[0].body.statements[1]
                else {
                    panic!()
                };
                comparison.ty = Type::Bool;
            },
            "expression classification",
        );
        exercise(
            source,
            |ir| {
                let End::Return { value, trusted } = &mut ir.functions[0].body.exit else {
                    panic!()
                };
                *trusted = Some(value.site);
            },
            "unapproved trusted return",
        );
        exercise(
            source,
            |ir| ir.source_digest[0] = 1,
            "project snapshot mismatch",
        );
    }

    #[test]
    fn mr036_replay_checks_unseen_source_domain_and_preservation() {
        let source = "
            type Complete = natural where itself <= 65535
            type Equivalent = natural where itself >= 0 && itself < 65536
            type Narrow = natural where itself <= 100
            function f(s: UnseenSource<Complete>) -> Unseen<Equivalent> {
                return UnseenSource.read(s)
            }";
        // Replacing UnseenSource<Complete> with UnseenSource<Equivalent> consistently
        // in IR must still fail source correspondence even though both are complete 0..=65535 domains.
        exercise(
            source,
            |ir| {
                let eq_ref = ir.refinements[1].1;
                ir.functions[0].contract.parameters[0].0.ty = Type::SecretSource(eq_ref);
                let End::Return { value, .. } = &mut ir.functions[0].body.exit else {
                    panic!()
                };
                value.ty = Type::Secret(crate::check::native::NumFamily::Natural, Some(eq_ref));
                let TermKind::Acquire(inner) = &mut value.kind else {
                    panic!()
                };
                inner.ty = Type::SecretSource(eq_ref);
                let TermKind::Read(local) = &mut inner.kind else {
                    panic!()
                };
                local.declaration.ty = Type::SecretSource(eq_ref);
            },
            "function contract differs from admitted source",
        );
        // Replacing UnseenSource<Complete> with UnseenSource<Narrow> in IR
        // must fail Council's signature_type complete-domain check.
        exercise(
            source,
            |ir| {
                let narrow_ref = ir.refinements[2].1;
                ir.functions[0].contract.parameters[0].0.ty = Type::SecretSource(narrow_ref);
            },
            "signature type has no matching declaration",
        );
        // Replacing return type Unseen<Equivalent> with Unseen<Narrow> in IR
        // must fail Council's return compatibility / source correspondence check.
        exercise(
            source,
            |ir| {
                let narrow_ref = ir.refinements[2].1;
                ir.functions[0].contract.result =
                    Type::Secret(crate::check::native::NumFamily::Natural, Some(narrow_ref));
            },
            "return",
        );
    }

    #[test]
    fn replay_binds_operation_and_guard_even_when_their_types_still_match() {
        exercise(
            "function f() -> natural { return 2 + 2 }",
            |ir| {
                let End::Return { value, .. } = &mut ir.functions[0].body.exit else {
                    panic!()
                };
                let TermKind::Arithmetic(op, ..) = &mut value.kind else {
                    panic!()
                };
                *op = crate::check::native::Arithmetic::Multiply;
            },
            "expression differs from admitted source",
        );
        exercise(
            "type Bound = natural where itself <= 100 function f(n:Bound) -> natural { if n <= 6 { return 0 } else { return 0 } }",
            |ir| {
                let End::If { bound, .. } = &mut ir.functions[0].body.exit else {
                    panic!()
                };
                *bound = 7;
            },
            "branch or return differs from admitted source",
        );
    }

    #[test]
    fn replay_rejects_weakened_contracts_and_missing_call_evidence() {
        exercise(
            "type Small = natural where itself <= 6 function f() -> Small { return 1 }",
            |ir| {
                ir.functions[0].contract.result =
                    Type::Num(crate::check::native::NumFamily::Natural, None)
            },
            "function contract differs from admitted source",
        );
        exercise(
            "function f() -> natural { return 1 } function g() -> natural { return f() }",
            |ir| ir.sites.clear(),
            "call evidence differs from admitted source",
        );
        exercise(
            "function spare() -> natural { return 1 } function main() -> natural { return 1 }",
            |ir| {
                let removed = ir.functions.remove(0);
                ir.bounds.remove(&removed.contract.name.offset);
            },
            "declarations differ from admitted source",
        );
    }
}
