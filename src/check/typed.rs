use super::*;

pub(super) struct TypedProject<'a> {
    pub bounds: HashMap<usize, (usize, usize)>,
    pub sites: Vec<(usize, usize, usize)>,
    pub imports: &'a [HashMap<String, usize>],
    pub refinements: Vec<(usize, &'a Refinement<'a>)>,
    pub functions: Vec<TypedFunction<'a>>,
    pub symbols: HashMap<usize, usize>,
    pub calls: HashMap<usize, usize>,
    pub arithmetic: HashMap<usize, native::Arithmetic>,
    pub comparisons: HashMap<usize, native::Comparison>,
    pub types: HashMap<usize, Type<'a>>,
}

type Scope<'a> = HashMap<&'a str, (usize, Type<'a>)>;

impl<'a> TypedProject<'a> {
    pub fn resolve(
        programs: &'a [Program<'a>],
        imports: &'a [HashMap<String, usize>],
    ) -> Result<Self, Diagnostic> {
        let modules = programs
            .iter()
            .zip(imports)
            .map(|(p, i)| collect(p, i))
            .collect::<Result<Vec<_>, _>>()?;
        let mut functions = Vec::new();
        let mut indices = HashMap::new();
        for (i, p) in programs.iter().enumerate() {
            for f in &p.functions {
                indices.insert(f.name.offset, functions.len());
                functions.push(TypedFunction {
                    module: i,
                    syntax: f,
                    result: modules[i].signature_type(f.result)?,
                    parameters: f
                        .parameters
                        .iter()
                        .map(|(_, ty)| modules[i].signature_type(*ty))
                        .collect::<Result<_, _>>()?,
                    entry: i == 0 && f.name.text == "main",
                });
            }
        }
        let mut resolver = Resolver {
            modules: &modules,
            indices: &indices,
            functions: &functions,
            symbols: HashMap::new(),
            calls: HashMap::new(),
            arithmetic: HashMap::new(),
            comparisons: HashMap::new(),
            types: HashMap::new(),
            edges: Vec::new(),
        };
        for (i, p) in programs.iter().enumerate() {
            for f in &p.functions {
                let mut scope = Scope::new();
                for ((name, _), ty) in f
                    .parameters
                    .iter()
                    .zip(&functions[indices[&f.name.offset]].parameters)
                {
                    if scope.insert(name.text, (name.offset, *ty)).is_some() {
                        return Err(name.error("duplicate parameter"));
                    }
                }
                resolver.block(i, f.name.offset, &f.body, scope)?;
            }
        }
        let sites = evidence::check_sites(
            programs,
            imports,
            &functions,
            &resolver.calls,
            &resolver.symbols,
        )?;
        let bounds = check_call_limits(programs, resolver.edges)?;
        let source_edges = sites
            .iter()
            .map(|&(_, caller, callee)| (caller, callee))
            .collect::<Vec<_>>();
        if !valid_call_bounds(&bounds, &source_edges) {
            return Err(Diagnostic(
                0,
                1,
                "call bounds disagree with admitted syntax".into(),
            ));
        }
        Ok(Self {
            bounds,
            sites,
            symbols: resolver.symbols,
            calls: resolver.calls,
            arithmetic: resolver.arithmetic,
            comparisons: resolver.comparisons,
            types: resolver.types,
            imports,
            refinements: programs
                .iter()
                .enumerate()
                .flat_map(|(i, p)| p.types.iter().map(move |ty| (i, ty)))
                .collect(),
            functions,
        })
    }
}

struct Resolver<'a, 'r> {
    modules: &'r [Module<'a>],
    functions: &'r [TypedFunction<'a>],
    indices: &'r HashMap<usize, usize>,
    symbols: HashMap<usize, usize>,
    calls: HashMap<usize, usize>,
    arithmetic: HashMap<usize, native::Arithmetic>,
    comparisons: HashMap<usize, native::Comparison>,
    types: HashMap<usize, Type<'a>>,
    edges: Vec<(usize, usize)>,
}

impl<'a> Resolver<'a, '_> {
    fn local(&mut self, site: Token<'a>, scope: &Scope<'a>) -> Result<Type<'a>, Diagnostic> {
        let &(id, ty) = scope
            .get(site.text)
            .ok_or_else(|| site.error("unknown parameter or local"))?;
        self.symbols.insert(site.offset, id);
        Ok(ty)
    }
    fn block(
        &mut self,
        module: usize,
        caller: usize,
        body: &Block<'a>,
        mut scope: Scope<'a>,
    ) -> Result<(), Diagnostic> {
        for statement in &body.statements {
            match statement {
                Statement::Bind { name, value, .. } => {
                    let ty = self.expr(module, caller, value, &scope)?;
                    if scope.insert(name.text, (name.offset, ty)).is_some() {
                        return Err(name.error("duplicate local or parameter"));
                    }
                }
                Statement::Close(_, name) => {
                    if !matches!(self.local(*name,&scope)?,Type::Resource(r) if r==FILE_HANDLE) {
                        return Err(name.property(
                            "F1203",
                            "ownership",
                            "Disk.close requires an owned FileHandle",
                        ));
                    }
                }
            }
        }
        match &body.exit {
            Exit::Return(value) | Exit::Shadow(_, value) => {
                let actual = self.expr(module, caller, value, &scope)?;
                let f = &self.functions[self.indices[&caller]];
                if let Some(reason) = actual.base_mismatch(f.result) {
                    return Err(actual.contract_error(
                        value.site(),
                        f.result,
                        format!("cannot return '{}': {reason}", f.syntax.result),
                        f.syntax.result,
                    ));
                }
            }
            Exit::When { condition, yes, no } => {
                match self.expr(module, caller, condition, &scope)? {
                    Type::Bool => (),
                    Type::SecretBool | Type::Secret => {
                        return Err(condition.site().property(
                            "F1301",
                            "confidentiality",
                            "secret values cannot control a branch",
                        ))
                    }
                    _ => return Err(condition.site().error("guard requires a public bool")),
                };
                self.block(module, caller, yes, scope.clone())?;
                self.block(module, caller, no, scope)?;
            }
            Exit::If {
                name, op, yes, no, ..
            } => {
                self.comparisons
                    .insert(op.offset, native::Comparison::resolve(*op)?);
                match self.local(*name, &scope)? {
                    Type::Integer(_) => (),
                    Type::Secret | Type::SecretBool => {
                        return Err(name.property(
                            "F1301",
                            "confidentiality",
                            "secret values cannot control a branch",
                        ))
                    }
                    _ => return Err(name.error("guard requires an integer")),
                }
                self.block(module, caller, yes, scope.clone())?;
                self.block(module, caller, no, scope)?;
            }
            Exit::Open {
                name,
                permit,
                success,
                failure,
                ..
            } => {
                if !matches!(self.local(*permit,&scope)?,Type::Reference(r,BorrowKind::Shared) if r==FILE_READ)
                {
                    return Err(permit.property(
                        "F1402",
                        "authority",
                        "Disk.open requires a shared FileRead authority for the target file",
                    ));
                }
                let mut opened = scope.clone();
                if opened
                    .insert(name.text, (name.offset, Type::Resource(FILE_HANDLE)))
                    .is_some()
                {
                    return Err(name.error("duplicate local or parameter"));
                }
                self.block(module, caller, success, opened)?;
                self.block(module, caller, failure, scope)?;
            }
        }
        Ok(())
    }
    fn expr(
        &mut self,
        module: usize,
        caller: usize,
        expr: &Expression<'a>,
        scope: &Scope<'a>,
    ) -> Result<Type<'a>, Diagnostic> {
        let ty = match expr {
            Expression::Atom(t) if t.boolean() => Type::Bool,
            Expression::Atom(t) if t.kind == "number" => {
                check_literal(expr)?;
                Type::Integer(None)
            }
            Expression::Atom(t) => self.local(*t, scope)?,
            Expression::Acquire(t, arg) => {
                let ty = self.expr(module, caller, arg, scope)?;
                if !matches!(ty,Type::Resource(r) if r==UNSEEN_WORD_SOURCE) {
                    return Err(t.error("UnseenSource.read requires an owned UnseenSource<u16>"));
                }
                Type::Secret
            }
            Expression::Borrow(t, k) => match self.local(*t, scope)? {
                Type::Resource(r) if r == UNSEEN_WORD_SOURCE => {
                    return Err(t.error("UnseenSource must be owned"))
                }
                Type::Resource(r) | Type::Reference(r, _) => Type::Reference(r, *k),
                Type::Secret | Type::SecretBool => {
                    return Err(t.error("secret values cannot be borrowed in this prototype"))
                }
                _ => return Err(t.error("borrowing currently requires a linear resource")),
            },
            Expression::Binary(op, a, b) if op.comparison() => {
                let lhs = self.expr(module, caller, a, scope)?;
                let rhs = self.expr(module, caller, b, scope)?;
                match (lhs,rhs) {
                    (Type::Integer(_) | Type::Secret,Type::Integer(_) | Type::Secret) => (),
                    (Type::Bool | Type::SecretBool, Type::Bool | Type::SecretBool) if matches!(op.text,"==" | "!=") => (),
                    _=>return Err(op.error("comparison requires compatible scalar types; Booleans support equality and inequality")),
                }
                self.comparisons
                    .insert(op.offset, native::Comparison::resolve(*op)?);
                if matches!(lhs, Type::Secret | Type::SecretBool)
                    || matches!(rhs, Type::Secret | Type::SecretBool)
                {
                    Type::SecretBool
                } else {
                    Type::Bool
                }
            }
            Expression::Binary(op, a, b) => {
                self.arithmetic
                    .insert(op.offset, native::Arithmetic::resolve(*op)?);
                for operand in [a, b] {
                    match self.expr(module, caller, operand, scope)? {
                        Type::Integer(_) => (),
                        Type::Secret | Type::SecretBool => {
                            return Err(operand.site().property(
                                "F1301",
                                "confidentiality",
                                "secret values cannot be used in arithmetic",
                            ))
                        }
                        _ => return Err(operand.site().error("arithmetic requires an integer")),
                    }
                }
                Type::Integer(None)
            }
            Expression::Call(None, t, args) if t.text == "Unseen" => {
                let [operand] = args.as_slice() else {
                    return Err(t.error("Unseen expects one u16 argument"));
                };
                let actual = self.expr(module, caller, operand, scope)?;
                if matches!(actual, Type::Bool) {
                    Type::SecretBool
                } else {
                    if let Some(reason) = actual.base_mismatch(Type::Integer(None)) {
                        return Err(operand
                            .site()
                            .error(format!("cannot wrap as Unseen<u16>: {reason}")));
                    }
                    Type::Secret
                }
            }
            Expression::Call(q, t, args) => {
                let m = match q {
                    Some(alias) => *self.modules[module]
                        .imports
                        .get(alias.text)
                        .ok_or_else(|| alias.error("module is not imported"))?,
                    None => module,
                };
                let f = self.modules[m]
                    .functions
                    .get(t.text)
                    .ok_or_else(|| t.error("unknown function"))?;
                if q.is_some() && !f.public {
                    return Err(t.error("imported function is private"));
                }
                let idx = self.indices[&f.name.offset];
                self.calls.insert(t.offset, idx);
                self.symbols.insert(t.offset, f.name.offset);
                self.edges.push((caller, f.name.offset));
                if args.len() != f.parameters.len() {
                    return Err(t.error(format!(
                        "expected {} arguments, got {}",
                        f.parameters.len(),
                        args.len()
                    )));
                }
                for (i, arg) in args.iter().enumerate() {
                    let actual = self.expr(module, caller, arg, scope)?;
                    if let Some(reason) = actual.base_mismatch(self.functions[idx].parameters[i]) {
                        let (name, ty) = f.parameters[i];
                        return Err(actual.contract_error(
                            arg.site(),
                            self.functions[idx].parameters[i],
                            format!("argument '{}' requires '{}': {reason}", name.text, ty),
                            ty,
                        ));
                    }
                }
                self.functions[idx].result
            }
        };
        self.types.insert(expr.site().offset, ty);
        Ok(ty)
    }
}
