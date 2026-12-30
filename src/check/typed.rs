use super::*;
pub(crate) mod arrays;
pub(crate) mod generics;
pub(crate) mod records;
use native::{Arithmetic, CallKind, Comparison};
use std::{cell::Cell, collections::BTreeMap};

/// Discover only public scalar results before local product expansion.
/// The normal resolved project still checks each full signature and call.
pub(crate) fn scalar_exports(p: &Program) -> BTreeMap<String, &'static str> {
    p.functions
        .iter()
        .filter_map(|f| {
            if !f.public
                || !f.effects.is_empty()
                || f.result.inner.is_some()
                || f.parameters.iter().any(|(_, t)| {
                    t.inner.is_some()
                        || t.borrow.is_some()
                        || p.composites.iter().any(|d| d.name.text == t.name.text)
                })
            {
                return None;
            }
            let name = f.result.name.text;
            let family = p
                .types
                .iter()
                .find(|r| r.name.text == name)
                .map_or(name, |r| r.base.text);
            let result = match family {
                "integer" => "integer",
                "natural" => "natural",
                "unit" => "unit",
                "bool" => "bool",
                _ => return None,
            };
            Some((f.name.text.to_owned(), result))
        })
        .collect()
}

/// Resolved program. Only the source checker can promote it to a VerifiedProject.
pub(crate) struct TypedProject<'a> {
    pub records: records::Schema<'a>,
    pub(crate) array_source: bool,
    pub outputs: HashMap<usize, Vec<usize>>,
    pub source_digest: [u8; 32],
    pub bounds: HashMap<usize, (usize, usize)>,
    pub sites: Vec<(usize, usize, usize)>,
    pub imports: &'a [HashMap<String, usize>],
    pub refinements: Vec<(usize, &'a Refinement<'a>)>,
    pub resources: Vec<(usize, Resource<'a>)>,
    pub functions: Vec<TypedFunction<'a>>,
}

pub(crate) struct TypedFunction<'a> {
    pub contract: Contract<'a>,
    pub body: Body<'a>,
}

pub(crate) struct Contract<'a> {
    pub module: usize,
    pub name: Token<'a>,
    pub exported: bool,
    pub result: Type<'a>,
    pub result_spelling: SignatureType<'a>,
    pub parameters: Vec<(BindingDecl<'a>, SignatureType<'a>)>,
    pub effects: Vec<(Token<'a>, Effect)>,
}

impl Contract<'_> {
    pub fn allows(&self, effect: Effect) -> bool {
        self.effects.iter().any(|&(_, declared)| declared == effect)
    }

    pub fn is_entry(&self) -> bool {
        self.module == 0 && self.name.text == "main"
    }
}

#[derive(Clone, Copy)]
pub(crate) struct BindingDecl<'a> {
    pub name: Token<'a>,
    pub ty: Type<'a>,
    pub writable: bool,
    pub annotation: Option<SignatureType<'a>>,
}

#[derive(Clone, Copy)]
pub(crate) struct Local<'a> {
    pub site: Token<'a>,
    pub declaration: BindingDecl<'a>,
    pub version: usize,
}

pub(crate) struct Body<'a> {
    pub statements: Vec<Instruction<'a>>,
    pub exit: End<'a>,
}

pub(crate) enum Instruction<'a> {
    Loop {
        site: Token<'a>,
        condition: Term<'a>,
        body: Box<Body<'a>>,
        carried: Vec<native::Carry>,
    },
    Bind(BindingDecl<'a>, Term<'a>),
    Set(Local<'a>, Term<'a>),
    Close {
        site: Token<'a>,
        handle: Local<'a>,
    },
    Branch {
        site: Token<'a>,
        branch: Box<End<'a>>,
        joins: Vec<Join>,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Join {
    pub binding: usize,
    pub version: usize,
    pub incoming: [Option<usize>; 2],
    pub family: Option<native::NumFamily>,
}

pub(crate) enum End<'a> {
    Transfer {
        site: Token<'a>,
        leaves: bool,
        versions: BTreeMap<usize, usize>,
    },
    Unreachable(Token<'a>),
    Fallthrough {
        site: Token<'a>,
        versions: BTreeMap<usize, usize>,
    },
    Return {
        value: Term<'a>,
        trusted: Option<Token<'a>>,
    },
    When {
        condition: Term<'a>,
        yes: Box<Body<'a>>,
        no: Box<Body<'a>>,
    },
    If {
        local: Local<'a>,
        comparison: Comparison,
        bound: i128,
        yes: Box<Body<'a>>,
        no: Box<Body<'a>>,
    },
    Open {
        site: Token<'a>,
        permit: Local<'a>,
        result: BindingDecl<'a>,
        success: Box<Body<'a>>,
        failure: Box<Body<'a>>,
    },
}

impl<'a> End<'a> {
    pub(crate) fn arms(&self) -> Option<[&Body<'a>; 2]> {
        match self {
            Self::If { yes, no, .. } | Self::When { yes, no, .. } => Some([yes, no]),
            Self::Open {
                success, failure, ..
            } => Some([success, failure]),
            Self::Unreachable(_)
            | Self::Transfer { .. }
            | Self::Return { .. }
            | Self::Fallthrough { .. } => None,
        }
    }

    /// Resolved guard coordinates include module and specialization relocation.
    pub(crate) fn guard_site(&self) -> Option<usize> {
        match self {
            Self::When { condition, .. } => Some(condition.site.offset),
            Self::If { local, .. } => Some(local.site.offset),
            _ => None,
        }
    }

    pub(crate) fn literal_arm(&self) -> Option<usize> {
        match self {
            Self::When { condition, .. } => match condition.kind {
                TermKind::Bool(value) => Some(usize::from(!value)),
                _ => None,
            },
            _ => None,
        }
    }
}

pub(crate) struct Term<'a> {
    pub site: Token<'a>,
    pub ty: Type<'a>,
    pub kind: TermKind<'a>,
}

pub(crate) enum TermKind<'a> {
    Record(Box<records::Operation<'a>>),
    Array(Vec<(Token<'a>, Term<'a>)>),
    Length(Local<'a>, Token<'a>),
    Select(Box<arrays::Selection<'a>>),
    Update(Box<arrays::Update<'a>>),
    Unit,
    Literal(i128),
    Bool(bool),
    Negate(Box<Term<'a>>),
    Read(Local<'a>),
    Borrow(Local<'a>, BorrowKind),
    Acquire(Box<Term<'a>>),
    Wrap(Box<Term<'a>>),
    Compare(Comparison, Box<Term<'a>>, Box<Term<'a>>),
    Arithmetic(Arithmetic, Box<Term<'a>>, Box<Term<'a>>),
    Call {
        target: usize,
        kind: CallKind,
        arguments: Vec<Term<'a>>,
    },
}

fn effects<'a>(f: &Function<'a>) -> Result<Vec<(Token<'a>, Effect)>, Diagnostic> {
    let mut effects = Vec::new();
    for &site in &f.effects {
        let effect = Effect::resolve(site)?;
        if effects.iter().any(|&(_, earlier)| earlier == effect) {
            return Err(site.error("duplicate capability"));
        }
        effects.push((site, effect));
    }
    Ok(effects)
}

type Scope<'a> = HashMap<&'a str, (BindingDecl<'a>, usize)>;

impl<'a> TypedProject<'a> {
    pub fn resolve(
        programs: &'a [Program<'a>],
        imports: &'a [HashMap<String, usize>],
        source_digest: [u8; 32],
    ) -> Result<Self, Diagnostic> {
        if let Some(d) = programs
            .iter()
            .filter(|p| p.arrays.is_none())
            .flat_map(|p| &p.composites)
            .next()
        {
            return Err(d.name.error("unresolved composite declaration"));
        }
        let modules = programs
            .iter()
            .zip(imports)
            .map(|(p, i)| collect(p, i))
            .collect::<Result<Vec<_>, _>>()?;
        let records = records::Schema::resolve_all(programs, &modules)?;
        fn contains_record(ty: Type<'_>) -> bool {
            match ty {
                Type::Record(_) => true,
                Type::Array(a) => contains_record(a.element.ty()),
                _ => false,
            }
        }
        let mut contracts = Vec::new();
        let mut indices = HashMap::new();
        for (i, p) in programs.iter().enumerate() {
            for f in &p.functions {
                if indices.insert(f.name.offset, contracts.len()).is_some() {
                    return Err(f.name.error("duplicate function identity"));
                }
                let parameters = f
                    .parameters
                    .iter()
                    .map(|&(name, spelling)| {
                        let ty = modules[i].signature_type(spelling)?;
                        if p.arrays.is_some() {
                            arrays::check_parameter(ty, name)?;
                            if f.public && contains_record(ty) {
                                return Err(name.error(
                                    "exported functions cannot expose module-local nominal composites",
                                ));
                            }
                        }

                        Ok((
                            BindingDecl {
                                name,
                                ty,
                                writable: spelling.borrow == Some(BorrowKind::Exclusive),
                                annotation: None,
                            },
                            spelling,
                        ))
                    })
                    .collect::<Result<_, Diagnostic>>()?;
                let result = modules[i].signature_type(f.result)?;
                if p.arrays.is_some() {
                    if !matches!(
                        result,
                        Type::Num(..) | Type::Bool | Type::Array(_) | Type::Record(_)
                    ) {
                        return Err(f
                            .result
                            .name
                            .error("array modules require public scalar returns"));
                    }
                    if f.public && contains_record(result) {
                        return Err(f.result.name.error(
                            "exported functions cannot expose module-local nominal composites",
                        ));
                    }
                }
                contracts.push(Contract {
                    module: i,
                    name: f.name,
                    exported: f.public,
                    effects: effects(f)?,
                    result,
                    result_spelling: f.result,
                    parameters,
                });
            }
        }
        let resolver = Resolver {
            records: &records,
            update_work: Cell::new(crate::budget::GENERIC_WORK),
            modules: &modules,
            indices: &indices,
            contracts: &contracts,
            join_versions: Cell::new(crate::budget::SOURCE_BYTES + crate::budget::MODULES),
        };
        let mut bodies = Vec::new();
        for (f, contract) in programs.iter().flat_map(|p| &p.functions).zip(&contracts) {
            let mut scope = Scope::new();
            for &(parameter, _) in &contract.parameters {
                if scope
                    .insert(parameter.name.text, (parameter, parameter.name.offset))
                    .is_some()
                {
                    return Err(parameter.name.error("duplicate parameter"));
                }
            }
            bodies.push(resolver.block(contract, &f.body, scope)?);
        }
        let functions: Vec<_> = contracts
            .into_iter()
            .zip(bodies)
            .map(|(contract, body)| TypedFunction { contract, body })
            .collect();

        let sites = evidence::check_sites(programs, imports, &functions)?;
        let edges = sites
            .iter()
            .map(|&(_, caller, callee)| (caller, callee))
            .collect::<Vec<_>>();
        let bounds = check_call_limits(programs, edges.clone())?;
        if !valid_call_bounds(&bounds, &edges) {
            return Err(Diagnostic(
                0,
                1,
                "call bounds disagree with admitted syntax".into(),
            ));
        }
        let mut outputs = HashMap::new();
        for program in programs.iter().filter(|p| !p.products.is_empty()) {
            for (owner, fields) in &program.products {
                outputs.insert(*owner, fields.clone());
            }
        }
        Ok(Self {
            records,
            array_source: programs.iter().any(|p| p.arrays.is_some()),
            outputs,
            source_digest,
            bounds,
            sites,
            imports,
            functions,
            resources: programs
                .iter()
                .enumerate()
                .flat_map(|(module, p)| {
                    p.resources.iter().map(move |site| {
                        (
                            module,
                            Resource {
                                name: site.text,
                                declaration: Some(site.offset),
                            },
                        )
                    })
                })
                .collect(),
            refinements: programs
                .iter()
                .enumerate()
                .flat_map(|(i, p)| p.types.iter().map(move |ty| (i, ty)))
                .collect(),
        })
    }
}

/// Read the actual call operands carried by the resolved tree.
pub(super) fn call_sites(functions: &[TypedFunction<'_>]) -> HashMap<usize, (usize, usize)> {
    fn term(
        t: &Term,
        caller: usize,
        functions: &[TypedFunction],
        sites: &mut HashMap<usize, (usize, usize)>,
    ) {
        match &t.kind {
            TermKind::Array(items) => {
                for (_, item) in items {
                    term(item, caller, functions, sites)
                }
            }
            TermKind::Record(op) => {
                for child in op.operands() {
                    term(child, caller, functions, sites)
                }
            }
            TermKind::Length(..) => {}
            TermKind::Select(read) => {
                for index in read.indices() {
                    term(index, caller, functions, sites)
                }
            }
            TermKind::Update(write) => {
                for index in write.position.indices() {
                    term(index, caller, functions, sites)
                }
                term(&write.value, caller, functions, sites);
            }
            TermKind::Compare(_, left, right) | TermKind::Arithmetic(_, left, right) => {
                term(left, caller, functions, sites);
                term(right, caller, functions, sites);
            }
            TermKind::Wrap(arg) | TermKind::Acquire(arg) | TermKind::Negate(arg) => {
                term(arg, caller, functions, sites)
            }
            TermKind::Call {
                target, arguments, ..
            } => {
                sites.insert(
                    t.site.offset,
                    (caller, functions[*target].contract.name.offset),
                );
                for arg in arguments {
                    term(arg, caller, functions, sites);
                }
            }
            TermKind::Literal(_)
            | TermKind::Bool(_)
            | TermKind::Unit
            | TermKind::Read(_)
            | TermKind::Borrow(..) => {}
        }
    }
    fn block(
        body: &Body,
        caller: usize,
        functions: &[TypedFunction],
        sites: &mut HashMap<usize, (usize, usize)>,
    ) {
        for statement in &body.statements {
            match statement {
                Instruction::Bind(_, value) | Instruction::Set(_, value) => {
                    term(value, caller, functions, sites);
                }
                Instruction::Loop {
                    condition, body, ..
                } => {
                    term(condition, caller, functions, sites);
                    block(body, caller, functions, sites);
                }
                Instruction::Branch { branch, .. } => end(branch, caller, functions, sites),
                Instruction::Close { .. } => {}
            }
        }
        end(&body.exit, caller, functions, sites);
    }
    fn end(
        exit: &End,
        caller: usize,
        functions: &[TypedFunction],
        sites: &mut HashMap<usize, (usize, usize)>,
    ) {
        match exit {
            End::Unreachable(_) | End::Transfer { .. } | End::Fallthrough { .. } => {}
            End::Return { value, .. } => term(value, caller, functions, sites),
            End::When { condition, yes, no } => {
                term(condition, caller, functions, sites);
                block(yes, caller, functions, sites);
                block(no, caller, functions, sites);
            }
            End::If { yes, no, .. }
            | End::Open {
                success: yes,
                failure: no,
                ..
            } => {
                block(yes, caller, functions, sites);
                block(no, caller, functions, sites);
            }
        }
    }
    let mut sites = HashMap::new();
    for f in functions {
        block(&f.body, f.contract.name.offset, functions, &mut sites);
    }
    sites
}

struct Resolver<'a, 'r> {
    records: &'r records::Schema<'a>,
    update_work: Cell<usize>,
    modules: &'r [Module<'a>],
    indices: &'r HashMap<usize, usize>,
    contracts: &'r [Contract<'a>],
    join_versions: Cell<usize>,
}

impl<'a> Resolver<'a, '_> {
    fn mutable_versions(scope: &Scope<'_>) -> BTreeMap<usize, usize> {
        scope
            .values()
            .filter_map(|(binding, version)| {
                (binding.writable
                    && matches!(
                        binding.ty,
                        Type::Num(..) | Type::Bool | Type::Array(_) | Type::Record(_)
                    ))
                .then_some((binding.name.offset, *version))
            })
            .collect()
    }

    fn binding_value(site: Token<'_>, value: &Term<'_>, ty: Type<'_>) -> Result<(), Diagnostic> {
        if let Some(reason) = value.ty.base_mismatch(ty) {
            return Err(site.property(
                "F1104",
                "type",
                format!("incompatible value for binding '{}': {reason}", site.text),
            ));
        }
        Ok(())
    }

    fn local(site: Token<'a>, scope: &Scope<'a>) -> Result<Local<'a>, Diagnostic> {
        let (declaration, version) = *scope
            .get(site.text)
            .ok_or_else(|| site.error("unknown parameter or local"))?;
        Ok(Local {
            site,
            declaration,
            version,
        })
    }

    fn bind(declaration: BindingDecl<'a>, scope: &mut Scope<'a>) -> Result<(), Diagnostic> {
        if scope
            .insert(
                declaration.name.text,
                (declaration, declaration.name.offset),
            )
            .is_some()
        {
            return Err(declaration.name.error("duplicate local or parameter"));
        }
        Ok(())
    }

    fn block(
        &self,
        function: &Contract<'a>,
        body: &Block<'a>,
        mut scope: Scope<'a>,
    ) -> Result<Body<'a>, Diagnostic> {
        let mut statements = Vec::new();
        for statement in &body.statements {
            statements.push(match statement {
                Statement::FieldSet(t,..)=>return Err(t.error("unresolved field assignment")),
                Statement::Bind {
                    name,
                    annotation,
                    value,
                    mutable,
                } => {
                    let annotated = annotation
                        .map(|spelling| self.modules[function.module].signature_type(spelling))
                        .transpose()?;
                    if annotated.is_some_and(|ty| !matches!(ty, Type::Num(..) | Type::Bool | Type::Array(_) | Type::Record(_))) {
                        return Err(name.error("binding annotations require a public whole number or bool"));
                    }
                    let arrays = self.modules[function.module].arrays;
                    let value = if let Some(items) =
                        arrays.and_then(|s| s.literals.get(&value.site().offset))
                    {
                        self.construction(
                            function.module, value.site(), items, annotated, *annotation, &scope,
                        )?
                    } else {
                        let term = self.expr(
                            function.module, value, &scope, annotated.and_then(Type::num_family),
                        )?;
                        if arrays.is_some() && !matches!(term.ty, Type::Bool | Type::Num(..) | Type::Array(_) | Type::Record(_)) {
                            return Err(term.site.error("array modules require public scalar bindings"));
                        }
                        term
                    };

                    let declaration = BindingDecl {
                        name: *name,
                        ty: annotated.unwrap_or(value.ty),
                        writable: *mutable,
                        annotation: *annotation,
                    };
                    Self::binding_value(*name, &value, declaration.ty)?;
                    Self::bind(declaration, &mut scope)?;
                    Instruction::Bind(declaration, value)
                }
                Statement::Set { name, value } => {
                    let target = Self::local(*name, &scope)
                        .map_err(|_| name.error(format!("unknown assignment target '{}'", name.text)))?;
                    let declaration = target.declaration;
                    if !declaration.writable {
                        return Err(name.property(
                            "F1202", "ownership", format!("cannot assign to immutable binding '{}'", name.text),
                        ));
                    }
                    if !matches!(declaration.ty, Type::Num(..) | Type::Bool | Type::Array(_) | Type::Record(_)) {
                        return Err(name.property(
                            "F1202", "ownership", format!("unsupported assignment target '{}'; set requires a public whole number or bool", name.text),
                        ));
                    }
                    let value = self.assignment(function.module, target, value, &scope)?;
                    if self.modules[function.module].arrays.is_some(){
                        self.charge_assignment(*name,declaration.ty,&value)?;
                    }
                    Self::binding_value(*name, &value, declaration.ty)?;
                    scope.insert(name.text, (declaration, name.offset));
                    Instruction::Set(target, value)
                }
                Statement::Close(site, name) => {
                    let handle = Self::local(*name, &scope)?;
                    if !matches!(handle.declaration.ty, Type::Resource(r) if r == FILE_HANDLE) {
                        return Err(name.property(
                            "F1203",
                            "ownership",
                            "Disk.close requires an owned FileHandle",
                        ));
                    }
                    Instruction::Close {
                        site: *site,
                        handle,
                    }
                }
                Statement::Branch { site, branch } => {
                    let branch = self.exit(function, branch, &scope)?;
                    let arms = branch.arms().ok_or_else(|| site.error("expected a conditional branch"))?;
                    let mut joins = Vec::new();
                    let mut visible: Vec<_> = scope.values().filter(|(binding, _)| {
                        binding.writable && matches!(binding.ty, Type::Num(..) | Type::Bool | Type::Array(_) | Type::Record(_))
                    }).collect();
                    visible.sort_unstable_by_key(|(binding, _)| binding.name.offset);
                    for &(declaration, previous) in visible {
                        let binding = declaration.name.offset;
                        let incoming = arms.map(|arm| match &arm.exit {
                            End::Fallthrough { versions, .. } => versions.get(&binding).copied(),
                            _ => None,
                        });
                        if incoming.iter().flatten().any(|&version| version != previous) {
                            let version = self.join_versions.get();
                            if version >= crate::budget::SOURCE_BYTES + crate::budget::MODULES + crate::budget::TOKENS {
                                return Err(site.property("F1502", "resource-limit", "joined value budget exhausted"));
                            }
                            self.join_versions.set(version + 1);
                            joins.push(Join {
                                binding,
                                version,
                                incoming,
                                family: declaration.ty.num_family(),
                            });
                        }
                    }
                    for (declaration, version) in scope.values_mut() {
                        if let Ok(index) = joins.binary_search_by_key(&declaration.name.offset, |join| join.binding) {
                            *version = joins[index].version;
                        }
                    }
                    Instruction::Branch {
                        site: *site,
                        branch: Box::new(branch),
                        joins,
                    }
                }
                Statement::While { site, condition, body } => {
                    let condition = self.expr(function.module, condition, &scope, None)?;
                    Self::public_guard(&condition)?;
                    let body = Box::new(self.block(function,body,scope.clone())?);
                    let End::Fallthrough { versions, .. } = &body.exit else {
                        return Err(site.error("while requires independent inductive verification of the backedge"));
                    };
                    let mut carried = Vec::new();
                    for (decl, version) in scope.values_mut() {
                        let binding = decl.name.offset;
                        if let Some(&output) = versions.get(&binding) {
                            if *version != output {
                                carried.push(native::Carry {binding,input:*version,output});
                                *version = output;
                            }
                        }
                    }
                    carried.sort_by_key(|edge| edge.binding);
                    Instruction::Loop { site: *site, condition, body, carried }
                }
            });
        }
        let exit = self.exit(function, &body.exit, &scope)?;
        Ok(Body { statements, exit })
    }

    fn exit(
        &self,
        function: &Contract<'a>,
        exit: &Exit<'a>,
        scope: &Scope<'a>,
    ) -> Result<End<'a>, Diagnostic> {
        Ok(match exit {
            Exit::Unreachable(site) => End::Unreachable(*site),
            Exit::Fallthrough(site) => End::Fallthrough {
                site: *site,
                versions: Self::mutable_versions(scope),
            },
            Exit::ReturnUnit(site) => {
                if !matches!(function.result, Type::Unit) {
                    return Err(site.error("bare return requires a unit result type"));
                }
                End::Return {
                    value: Term {
                        site: *site,
                        ty: Type::Unit,
                        kind: TermKind::Unit,
                    },
                    trusted: None,
                }
            }
            Exit::Break { site, header } | Exit::Continue { site, header } => {
                if header.text != "while" || header.offset >= site.offset {
                    return Err(site.error("invalid enclosing while for loop transfer"));
                }
                End::Transfer {
                    site: *site,
                    leaves: matches!(exit, Exit::Break { .. }),
                    versions: Self::mutable_versions(scope),
                }
            }
            Exit::Return(value) | Exit::Shadow(_, value) => {
                let value =
                    self.contextual(function.module, value, scope, Some(function.result))?;
                if let Some(reason) = value.ty.base_mismatch(function.result) {
                    return Err(value.ty.contract_error(
                        value.site,
                        function.result,
                        format!("cannot return '{}': {reason}", function.result_spelling),
                        function.result_spelling,
                    ));
                }
                let trusted = match exit {
                    Exit::Shadow(site, _) => Some(*site),
                    _ => None,
                };
                End::Return { value, trusted }
            }
            Exit::When { condition, yes, no } => {
                let condition = self.expr(function.module, condition, scope, None)?;
                Self::public_guard(&condition)?;
                End::When {
                    condition,
                    yes: Box::new(self.block(function, yes, scope.clone())?),
                    no: Box::new(self.block(function, no, scope.clone())?),
                }
            }
            Exit::If {
                name,
                op,
                bound,
                yes,
                no,
            } => {
                let comparison = Comparison::resolve(*op)?;
                let local = Self::local(*name, scope)?;
                match local.declaration.ty {
                    Type::Num(native::NumFamily::Natural, _) if *bound < 0 => {
                        return Err(op.error("cannot compare natural with a negative literal"))
                    }
                    Type::Num(..) => (),
                    Type::Secret(..) | Type::SecretBool => {
                        return Err(name.property(
                            "F1301",
                            "confidentiality",
                            "secret values cannot control a branch",
                        ))
                    }
                    _ => return Err(name.error("guard requires a whole number")),
                }
                End::If {
                    local,
                    comparison,
                    bound: *bound,
                    yes: Box::new(self.block(function, yes, scope.clone())?),
                    no: Box::new(self.block(function, no, scope.clone())?),
                }
            }
            Exit::Open {
                name,
                permit,
                disk,
                success,
                failure,
                ..
            } => {
                let permit = Self::local(*permit, scope)?;
                if !matches!(permit.declaration.ty, Type::Reference(r, BorrowKind::Shared) if r == FILE_READ)
                {
                    return Err(permit.site.property(
                        "F1402",
                        "authority",
                        "Disk.open requires a shared FileRead authority for the target file",
                    ));
                }
                let mut opened = scope.clone();
                let result = BindingDecl {
                    name: *name,
                    ty: Type::Resource(FILE_HANDLE),
                    writable: false,
                    annotation: None,
                };
                Self::bind(result, &mut opened)?;
                End::Open {
                    site: *disk,
                    permit,
                    result,
                    success: Box::new(self.block(function, success, opened)?),
                    failure: Box::new(self.block(function, failure, scope.clone())?),
                }
            }
        })
    }

    fn public_guard(condition: &Term<'_>) -> Result<(), Diagnostic> {
        match condition.ty {
            Type::Bool => Ok(()),
            Type::SecretBool | Type::Secret(..) => Err(condition.site.property(
                "F1301",
                "confidentiality",
                "secret values cannot control a branch",
            )),
            _ => Err(condition.site.error("guard requires a public bool")),
        }
    }

    fn infer_family(
        &self,
        module: usize,
        expr: &Expression<'a>,
        scope: &Scope<'a>,
    ) -> Option<native::NumFamily> {
        match expr {
            Expression::Atom(t) if t.kind == "number" || t.boolean() => None,
            Expression::Field(..) | Expression::Construct(..) => None,
            Expression::Negate(..) => Some(native::NumFamily::Integer),
            Expression::Atom(t) => scope.get(t.text).and_then(|(d, _)| match d.ty {
                Type::Array(_) | Type::Record(_) => {
                    use crate::parser::arrays::Access;
                    let s = self.modules[module].arrays?;
                    let mut ty = d.ty;
                    for p in s
                        .accesses
                        .get(&t.offset)
                        .into_iter()
                        .chain(s.suffixes.get(&t.offset).into_iter().flatten())
                    {
                        ty = match (ty, p) {
                            (Type::Array(shape), Access::Index(..)) => shape.element.ty(),
                            (Type::Array(_), Access::Length(_)) => {
                                Type::Num(native::NumFamily::Natural, None)
                            }
                            (Type::Record(d), Access::Field(k) | Access::Length(k)) => {
                                let (_, name, _) =
                                    records::members(d).find(|(_, name, _)| name.text == k.text)?;
                                self.records.fields[&name.offset]
                            }
                            _ => return None,
                        };
                    }
                    ty.num_family()
                }
                ty => ty.num_family(),
            }),
            Expression::Acquire(..) => Some(native::NumFamily::Natural),
            Expression::Borrow(..) => None,
            Expression::Binary(op, a, b) if !op.comparison() => self
                .infer_family(module, a, scope)
                .or_else(|| self.infer_family(module, b, scope)),
            Expression::Binary(..) => None,
            Expression::Call(None, t, args) if t.text == "Unseen" => args
                .first()
                .and_then(|a| self.infer_family(module, a, scope)),
            Expression::Call(q, t, _) => {
                let owner = match q {
                    Some(alias) => *self.modules[module].imports.get(alias.text)?,
                    None => module,
                };
                let f = self.modules[owner].functions.get(t.text)?;
                let target = self.indices.get(&f.name.offset)?;
                self.contracts[*target].result.num_family()
            }
        }
    }

    fn expr(
        &self,
        module: usize,
        expr: &Expression<'a>,
        scope: &Scope<'a>,
        expected: Option<native::NumFamily>,
    ) -> Result<Term<'a>, Diagnostic> {
        if !self.records.declarations.is_empty() {
            if let Some(value) = self.record_expr(module, expr, scope)? {
                return Ok(value);
            }
        }
        let (ty, kind) = match expr {
            Expression::Field(..) | Expression::Construct(..) => {
                return Err(expr.site().error("unresolved composite expression"))
            }
            Expression::Atom(t) if t.boolean() => (Type::Bool, TermKind::Bool(t.text == "true")),
            Expression::Atom(t) if t.kind == "number" => {
                let family = expected.unwrap_or(native::NumFamily::Natural);
                let value = t.integer()?;
                check_literal(family, *t, value)?;
                (Type::Num(family, None), TermKind::Literal(value))
            }
            Expression::Negate(minus, inner) => {
                if let Expression::Atom(t) = &**inner {
                    if t.kind == "number" {
                        let value = t
                            .integer()?
                            .checked_neg()
                            .ok_or_else(|| minus.error("negative literal out of range"))?;
                        check_literal(native::NumFamily::Integer, *minus, value)?;
                        return Ok(Term {
                            site: *minus,
                            ty: Type::Num(native::NumFamily::Integer, None),
                            kind: TermKind::Literal(value),
                        });
                    }
                }
                let operand = self.expr(module, inner, scope, Some(native::NumFamily::Integer))?;
                match operand.ty {
                    Type::Num(native::NumFamily::Integer, _) => (
                        Type::Num(native::NumFamily::Integer, None),
                        TermKind::Negate(Box::new(operand)),
                    ),
                    Type::Num(native::NumFamily::Natural, _) => {
                        return Err(minus.error(
                            "unary negation requires an integer operand; natural cannot be negated",
                        ))
                    }
                    ty if ty.protected() => {
                        return Err(minus.property(
                            "F1301",
                            "confidentiality",
                            "secret values cannot be used in arithmetic",
                        ))
                    }
                    _ => return Err(minus.error("unary negation requires an integer operand")),
                }
            }
            Expression::Atom(t) => {
                if let Some(access) = self.modules[module]
                    .arrays
                    .and_then(|s| s.accesses.get(&t.offset))
                {
                    return self.access(module, *t, access, scope);
                }
                let local = Self::local(*t, scope)?;
                (local.declaration.ty, TermKind::Read(local))
            }
            Expression::Acquire(t, arg) => {
                let arg = self.expr(module, arg, scope, None)?;
                let Type::SecretSource(refinement) = arg.ty else {
                    return Err(t.error("UnseenSource.read requires an owned UnseenSource"));
                };
                (
                    Type::Secret(native::NumFamily::Natural, Some(refinement)),
                    TermKind::Acquire(Box::new(arg)),
                )
            }
            Expression::Borrow(t, kind) => {
                let local = Self::local(*t, scope)?;
                let resource = match local.declaration.ty {
                    Type::SecretSource(_) => return Err(t.error("UnseenSource must be owned")),
                    Type::Resource(r) | Type::Reference(r, _) => r,
                    Type::Secret(..) | Type::SecretBool => {
                        return Err(t.error("secret values cannot be borrowed in this prototype"))
                    }
                    _ => return Err(t.error("borrowing currently requires a linear resource")),
                };
                (
                    Type::Reference(resource, *kind),
                    TermKind::Borrow(local, *kind),
                )
            }
            Expression::Binary(op, a, b) if op.comparison() => {
                let hint = self
                    .infer_family(module, a, scope)
                    .or_else(|| self.infer_family(module, b, scope));
                let lhs = self.expr(module, a, scope, hint)?;
                let rhs = self.expr(module, b, scope, hint)?;
                let comparison = Comparison::resolve(*op)?;
                match (lhs.ty, rhs.ty) {
                    (Type::Num(fa, _) | Type::Secret(fa, _), Type::Num(fb, _) | Type::Secret(fb, _))
                        if fa == fb => {}
                    (Type::Num(fa, _) | Type::Secret(fa, _), Type::Num(fb, _) | Type::Secret(fb, _)) =>
                    {
                        return Err(op.error(format!(
                            "cannot compare '{}' and '{}' without explicit conversion",
                            fa.name(),
                            fb.name()
                        )))
                    }
                    (Type::Bool | Type::SecretBool, Type::Bool | Type::SecretBool)
                        if matches!(comparison, Comparison::Equal | Comparison::Unequal) => (),
                    _ => return Err(op.error("comparison requires compatible scalar types; Booleans support equality and inequality")),
                }
                let ty = if lhs.ty.protected() || rhs.ty.protected() {
                    Type::SecretBool
                } else {
                    Type::Bool
                };
                (
                    ty,
                    TermKind::Compare(comparison, Box::new(lhs), Box::new(rhs)),
                )
            }
            Expression::Binary(op, a, b) => {
                let operation = Arithmetic::resolve(*op)?;
                let hint = expected
                    .or_else(|| self.infer_family(module, a, scope))
                    .or_else(|| self.infer_family(module, b, scope));
                let (fa, left) = self.num_operand(module, a, scope, hint)?;
                let (fb, right) = self.num_operand(module, b, scope, hint)?;
                if fa != fb {
                    return Err(op.error(format!(
                        "cannot mix '{}' and '{}' in arithmetic without explicit conversion",
                        fa.name(),
                        fb.name()
                    )));
                }
                (
                    Type::Num(fa, None),
                    TermKind::Arithmetic(operation, Box::new(left), Box::new(right)),
                )
            }
            Expression::Call(None, t, args) if t.text == "Unseen" => {
                let [operand] = args.as_slice() else {
                    return Err(t.error("Unseen expects one argument"));
                };
                let operand = self.expr(module, operand, scope, expected)?;
                let ty = match operand.ty {
                    Type::Bool => Type::SecretBool,
                    Type::Num(family, domain) => Type::Secret(family, domain),
                    other => {
                        let reason = other
                            .base_mismatch(Type::Num(native::NumFamily::Natural, None))
                            .unwrap_or_else(|| "unsupported secret operand".into());
                        return Err(operand
                            .site
                            .error(format!("cannot wrap as Unseen: {reason}")));
                    }
                };
                (ty, TermKind::Wrap(Box::new(operand)))
            }
            Expression::Call(q, t, args) => {
                let (owner, kind) = match q {
                    Some(alias) => (
                        *self.modules[module]
                            .imports
                            .get(alias.text)
                            .ok_or_else(|| alias.error("module is not imported"))?,
                        CallKind::Imported,
                    ),
                    None => (module, CallKind::Local),
                };
                let f = self.modules[owner]
                    .functions
                    .get(t.text)
                    .ok_or_else(|| t.error("unknown function"))?;
                if q.is_some() && !f.public {
                    return Err(t.error("imported function is private"));
                }
                let target = self.indices[&f.name.offset];
                let contract = &self.contracts[target];
                if args.len() != contract.parameters.len() {
                    return Err(t.error(format!(
                        "expected {} arguments, got {}",
                        contract.parameters.len(),
                        args.len()
                    )));
                }
                let mut arguments = Vec::new();
                for (arg, &(parameter, spelling)) in args.iter().zip(&contract.parameters) {
                    let argument = self.contextual(module, arg, scope, Some(parameter.ty))?;
                    if let Some(reason) = argument.ty.base_mismatch(parameter.ty) {
                        return Err(argument.ty.contract_error(
                            argument.site,
                            parameter.ty,
                            format!(
                                "argument '{}' requires '{}': {reason}",
                                parameter.name.text, spelling
                            ),
                            spelling,
                        ));
                    }
                    arguments.push(argument);
                }
                (
                    contract.result,
                    TermKind::Call {
                        target,
                        kind,
                        arguments,
                    },
                )
            }
        };
        Ok(Term {
            site: expr.site(),
            ty,
            kind,
        })
    }

    fn num_operand(
        &self,
        module: usize,
        operand: &Expression<'a>,
        scope: &Scope<'a>,
        expected: Option<native::NumFamily>,
    ) -> Result<(native::NumFamily, Term<'a>), Diagnostic> {
        let operand = self.expr(module, operand, scope, expected)?;
        match operand.ty {
            Type::Num(family, _) => Ok((family, operand)),
            ty if ty.protected() => Err(operand.site.property(
                "F1301",
                "confidentiality",
                "secret values cannot be used in arithmetic",
            )),
            _ => Err(operand.site.error("arithmetic requires a whole number")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolves_effects_and_authority_against_typed_bindings() {
        let source = "
            type SecretWord = natural where itself <= 65535
            linear resource R
            function probe(permit: show FileRead, owner: lend R) -> natural ! {Disk} {
                if bind file to Disk.open(permit) {
                    Disk.close(file)
                    return 1
                } else { return 0 }
            }
            function protected(input: UnseenSource<SecretWord>) -> natural {
                bind credential to UnseenSource.read(input)
                return 0
            }";
        let program =
            crate::parser::parse(crate::lexer::lex(source).unwrap(), source.len()).unwrap();
        let programs = [program];
        let imports = [HashMap::new()];
        let typed = TypedProject::resolve(&programs, &imports, [0; 32]).unwrap();
        let probe = &typed.functions[0];
        let permit_decl = probe.contract.parameters[0].0;
        assert!(probe.contract.allows(Effect::Disk));
        assert!(!permit_decl.writable);
        assert!(probe.contract.parameters[1].0.writable);
        let End::Open {
            permit,
            result,
            success,
            failure,
            ..
        } = &probe.body.exit
        else {
            panic!("missing open");
        };
        assert_eq!(permit.declaration.name.offset, permit_decl.name.offset);
        assert!(matches!(result.ty, Type::Resource(r) if r == FILE_HANDLE));
        let [Instruction::Close { handle, .. }] = success.statements.as_slice() else {
            panic!("missing close");
        };
        assert_eq!(handle.declaration.name.offset, result.name.offset);
        assert!(failure.statements.is_empty());

        let protected = &typed.functions[1];
        let [Instruction::Bind(
            credential,
            Term {
                kind: TermKind::Acquire(input),
                ..
            },
        )] = protected.body.statements.as_slice()
        else {
            panic!("missing acquisition");
        };
        let TermKind::Read(local) = input.kind else {
            panic!("missing input binding");
        };
        assert_eq!(
            local.declaration.name.offset,
            protected.contract.parameters[0].0.name.offset
        );
        assert!(credential.ty.protected());
    }
}
