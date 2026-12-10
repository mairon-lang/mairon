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
        Effect, Resource, Type, FILE_HANDLE, FILE_READ, UNSEEN_WORD_SOURCE,
    },
    lexer::Token,
    parser::{BorrowKind, Refinement},
    project::AdmittedProject,
    Diagnostic,
};
use std::collections::{HashMap, HashSet};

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
        (Type::Integer(Some(a)), Type::Integer(Some(b))) => std::ptr::eq(a, b),
        (Type::Integer(None), Type::Integer(None))
        | (Type::Bool, Type::Bool)
        | (Type::Secret, Type::Secret)
        | (Type::SecretBool, Type::SecretBool) => true,
        (Type::Resource(x), Type::Resource(y)) => x == y,
        (Type::Reference(x, a), Type::Reference(y, b)) => x == y && a == b,
        _ => false,
    }
}

fn compatible(a: Type<'_>, b: Type<'_>) -> bool {
    matches!((a, b), (Type::Integer(_), Type::Integer(_))) || same(a, b)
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
            && claim.writable == slot.declaration.writable,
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
            | Type::Reference(_, BorrowKind::Exclusive)
            | Type::Secret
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
        resource != UNSEEN_WORD_SOURCE && !slot.exclusive,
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
            self.body(&f.body, &f.contract, frame)?;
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
            Type::Integer(Some(r)) => self
                .refinements
                .get(&r.name.offset)
                .is_some_and(|(owner, found)| *owner == module && std::ptr::eq(*found, r)),
            Type::Reference(r, _) if r == UNSEEN_WORD_SOURCE => false,
            Type::Resource(r) | Type::Reference(r, _) => match r.declaration {
                Some(id) => self.resources.get(&id) == Some(&(module, r)),
                None => [UNSEEN_WORD_SOURCE, FILE_READ, FILE_HANDLE].contains(&r),
            },
            Type::Integer(None) | Type::Bool | Type::Secret | Type::SecretBool => true,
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
                live: true,
                shared: 0,
                exclusive: false,
            },
        );
        Ok(())
    }

    fn body(&mut self, body: &Body<'a>, c: &Contract<'a>, mut frame: Frame<'a>) -> Result<()> {
        for instruction in &body.statements {
            match instruction {
                Instruction::Bind(declaration, value) => {
                    let ty = self.term(value, c, &mut frame)?;
                    require(
                        same(ty, declaration.ty),
                        value.site,
                        "binding changes the resolved type",
                    )?;
                    self.bind(&mut frame, *declaration)?;
                }
                Instruction::Close { site, handle } => {
                    require(c.allows(Effect::Disk), *site, "file close requires Disk")?;
                    require(
                        same(read(&mut frame, *handle)?, Type::Resource(FILE_HANDLE)),
                        *site,
                        "file close requires its owned handle",
                    )?;
                }
            }
        }
        match &body.exit {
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
                            && (!slot.live || !matches!(slot.declaration.ty, Type::Resource(_)))
                    }),
                    value.site,
                    "return leaves an owned resource or active loan",
                )
            }
            End::If { local, yes, no, .. } => {
                let guard = read(&mut frame, *local)?;
                require(
                    matches!(guard, Type::Integer(_)),
                    local.site,
                    "word guard is not public",
                )?;
                self.body(yes, c, frame.clone())?;
                self.body(no, c, frame)
            }
            End::When { condition, yes, no } => {
                let guard = self.term(condition, c, &mut frame)?;
                require(
                    same(guard, Type::Bool),
                    condition.site,
                    "Boolean guard is not public",
                )?;
                self.body(yes, c, frame.clone())?;
                self.body(no, c, frame)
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
                self.body(success, c, opened)?;
                self.body(failure, c, frame)
            }
        }
    }

    fn term(
        &mut self,
        term: &Term<'a>,
        c: &Contract<'a>,
        frame: &mut Frame<'a>,
    ) -> Result<Type<'a>> {
        let ty = match &term.kind {
            TermKind::Word(_) => Type::Integer(None),
            TermKind::Bool(_) => Type::Bool,
            TermKind::Read(local) => read(frame, *local)?,
            TermKind::Borrow(..) => {
                return Err(term
                    .site
                    .error("Council semantic replay: loan must be a call argument"))
            }
            TermKind::Acquire(source) => {
                let ty = self.term(source, c, frame)?;
                require(
                    same(ty, Type::Resource(UNSEEN_WORD_SOURCE)),
                    term.site,
                    "acquisition requires an owned UnseenSource",
                )?;
                Type::Secret
            }
            TermKind::Wrap(arg) => match self.term(arg, c, frame)? {
                Type::Integer(_) => Type::Secret,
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
                    (Type::Integer(_) | Type::Secret, Type::Integer(_) | Type::Secret) => true,
                    (Type::Bool | Type::SecretBool, Type::Bool | Type::SecretBool) => {
                        matches!(op, Comparison::Equal | Comparison::Unequal)
                    }
                    _ => false,
                };
                require(valid, term.site, "invalid comparison operands")?;
                if matches!(a, Type::Secret | Type::SecretBool)
                    || matches!(b, Type::Secret | Type::SecretBool)
                {
                    Type::SecretBool
                } else {
                    Type::Bool
                }
            }
            TermKind::Arithmetic(_, left, right) => {
                for operand in [left, right] {
                    let ty = self.term(operand, c, frame)?;
                    require(
                        matches!(ty, Type::Integer(_)),
                        operand.site,
                        "arithmetic operand is not a public word",
                    )?;
                }
                Type::Integer(None)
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
    fn replay_rejects_lost_cleanup_and_substituted_authority() {
        let source = "
            function f(permit: show FileRead, handle: show FileHandle) -> u16 ! {Disk} {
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
            function borrow(a: lend R, b: show R) -> u16 ! {Disk} { return 0 }
            function f(x: lend R, y: show R) -> u16 ! {Disk} {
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
            function f(s:UnseenSource<u16>) -> u16 {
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
    fn replay_binds_operation_and_guard_even_when_their_types_still_match() {
        exercise(
            "function f() -> u16 { return 2 + 2 }",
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
            "function f(n:u16) -> u16 { if n <= 6 { return 0 } else { return 0 } }",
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
            "type Small = u16 where itself <= 6 function f() -> Small { return 1 }",
            |ir| ir.functions[0].contract.result = Type::Integer(None),
            "function contract differs from admitted source",
        );
        exercise(
            "function f() -> u16 { return 1 } function g() -> u16 { return f() }",
            |ir| ir.sites.clear(),
            "call evidence differs from admitted source",
        );
        exercise(
            "function spare() -> u16 { return 1 } function main() -> u16 { return 1 }",
            |ir| {
                let removed = ir.functions.remove(0);
                ir.bounds.remove(&removed.contract.name.offset);
            },
            "declarations differ from admitted source",
        );
    }
}
