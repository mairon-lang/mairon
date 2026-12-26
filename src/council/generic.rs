//! Validate typed assignments against original declarations without invoking
//! Forge's type inference, planner or specialization work list.
use crate::instance::{Concrete, ConcreteType, GenericEvidence};
use crate::{
    budget, lexer,
    parser::{self, Block, Exit, Expression as E, Statement as S},
};
use std::collections::{BTreeMap as Map, BTreeSet as Set};
pub(crate) mod arrays;
type Result<T> = std::result::Result<T, String>;

// Follow the original type tree and the claimed concrete DAG in lockstep.
// Parameter leaves refer to the current declaration only.
struct Replay<'a, 'p> {
    syntax: &'p parser::Templates<'a>,
    g: &'a GenericEvidence,
    names: Map<&'a str, usize>,
    types: &'p Map<usize, &'a str>,
    used: Set<usize>,
}
impl Replay<'_, '_> {
    fn verify(
        &mut self,
        t: lexer::Token,
        actual: ConcreteType,
        subst: &Map<&str, ConcreteType>,
        limit: usize,
    ) -> Result<()> {
        let xs = self
            .syntax
            .arguments
            .get(&t.offset)
            .map_or(&[][..], Vec::as_slice);
        if let ConcreteType::Composite(i) = actual {
            if i >= limit {
                return Err("invalid nominal dependency".into());
            }
            self.used.insert(i);
        }
        if let Some(&v) = subst.get(t.text) {
            if xs.is_empty() && actual == v {
                return Ok(());
            }
        } else if let ConcreteType::Composite(i) = actual {
            let n = &self.g.nominals[i];
            if self.names.get(t.text) == Some(&n.declaration) && xs.len() == n.arguments.len() {
                for (&arg, &value) in xs.iter().zip(&n.arguments) {
                    self.verify(arg, value, subst, limit)?;
                }
                return Ok(());
            }
        } else if xs.is_empty() && actual.name(self.types, &self.g.nominals)? == t.text {
            return Ok(());
        }
        Err("invalid type substitution".into())
    }
    fn contains(&self, t: lexer::Token, p: &str) -> bool {
        t.text == p
            || self
                .syntax
                .arguments
                .get(&t.offset)
                .is_some_and(|args| args.iter().any(|&a| self.contains(a, p)))
    }
}

#[cfg(test)]
pub(crate) fn check<'a>(
    g: &'a GenericEvidence,
    start: usize,
    ops: &[crate::structural::Op],
) -> Result<Concrete<'a>> {
    let mut work = budget::GENERIC_WORK;
    check_module(g, start, ops, &mut work)
}

pub(crate) fn check_module<'a>(
    g: &'a GenericEvidence,
    start: usize,
    ops: &[crate::structural::Op],
    work: &mut usize,
) -> Result<Concrete<'a>> {
    if g.source.len() > budget::SOURCE_BYTES {
        return Err("oversized template".into());
    }
    let source = lexer::lex(&g.source).map_err(|e| e.2.text)?;
    if source.len() > budget::TOKENS || !parser::has_templates(&source) {
        return Err("invalid template evidence size or syntax".into());
    }
    let (original, syntax) =
        parser::parse_module(source.clone(), g.source.len(), true).map_err(|e| e.2.text)?;
    if !original.imports.is_empty()
        || (!original.resources.is_empty() && !original.composites.is_empty())
    {
        return Err("unsupported generic evidence".into());
    }
    // Validate the inventory before materializing any claimed body. A module
    // supplies the namespace for both declaration and argument identities.
    let mut keys = Set::new();
    let mut count = 0;
    for inst in g.nominals.iter().chain(&g.typed_instances) {
        let arity = syntax.parameters.get(&inst.declaration).map_or(0, Vec::len);
        if inst.arguments.len() != arity
            || !keys.insert((inst.declaration, inst.arguments.as_slice()))
        {
            return Err("invalid or duplicate specialization key".into());
        }
        count += usize::from(arity != 0);
    }
    if count > crate::instance::MAX_SPECIALIZATIONS {
        return Err("generic instance capacity exhausted".into());
    }
    let concrete = g.instantiate(&original, &syntax, &source, start)?;
    super::generic_requirements::check(&original, &syntax, &g.requirements_v1, Some(g), work)
        .map_err(|e| e.2.text)?;
    let instances = &g.typed_instances;
    let concrete_program = &concrete.program;
    let mut defs = Map::new();
    let types: Map<_, _> = original
        .types
        .iter()
        .map(|r| (r.name.offset, r.name.text))
        .chain(original.resources.iter().map(|r| (r.offset, r.text)))
        .collect();
    let resources: Set<_> = original.resources.iter().map(|r| r.offset).collect();
    for inst in g.typed_instances.iter().chain(&g.nominals) {
        for ty in inst
            .arguments
            .iter()
            .chain(inst.types.iter().map(|(_, ty)| ty))
        {
            match ty {
                ConcreteType::Resource(d) if !resources.contains(d) => {
                    return Err("invalid resource identity".into())
                }
                ConcreteType::Refinement(d) if resources.contains(d) => {
                    return Err("resource disguised as refinement".into())
                }
                _ => {}
            }
        }
    }
    let mut names = Set::from([
        "natural",
        "integer",
        "unit",
        "bool",
        "FileRead",
        "FileHandle",
        "Unseen",
        "UnseenSource",
    ]);
    if types.values().any(|&name| !names.insert(name)) {
        return Err("duplicate or reserved template type".into());
    }
    let ranks: Map<_, _> = source
        .iter()
        .enumerate()
        .map(|(i, t)| (t.offset, i))
        .collect();
    let mut local_calls = Map::<_, Map<_, _>>::new();
    for (owner, call) in &syntax.local_calls {
        local_calls
            .entry(owner.offset)
            .or_default()
            .insert(call.offset, call.text);
    }
    let mut uses: Map<usize, Vec<_>> = Map::new();
    for (owner, t) in &syntax.uses {
        uses.entry(owner.offset).or_default().push(*t);
    }
    let mut replay = Replay {
        syntax: &syntax,
        g,
        names: Map::new(),
        types: &types,
        used: Set::new(),
    };
    for d in &original.composites {
        if !names.insert(d.name.text) {
            return Err("duplicate nominal declaration".into());
        }
        replay.names.insert(d.name.text, d.name.offset);
    }
    for (i, n) in g.nominals.iter().enumerate() {
        let d = n.declaration;
        let params = syntax.parameters.get(&d).map_or(&[][..], Vec::as_slice);
        let subst: Map<_, _> = params
            .iter()
            .map(|t| t.text)
            .zip(n.arguments.iter().copied())
            .collect();
        let fields = uses.get(&d).map_or(&[][..], Vec::as_slice);
        if params.len() != n.arguments.len()
            || subst.len() != params.len()
            || fields.len() != n.types.len()
            || (params.is_empty() && replay.names.get(n.symbol.as_str()) != Some(&d))
            || (!params.is_empty() && n.symbol != format!("#T{i}"))
        {
            return Err("invalid nominal instance".into());
        }
        for &arg in &n.arguments {
            arg.name(&types, &g.nominals)?;
            if let ConcreteType::Composite(j) = arg {
                if j >= i {
                    return Err("cyclic nominal argument".into());
                }
                replay.used.insert(j);
            }
        }
        for (&t, &(site, ty)) in fields.iter().zip(&n.types) {
            if site != t.offset {
                return Err("wrong nominal field site".into());
            }
            replay.verify(t, ty, &subst, i)?;
        }
    }
    if original.composites.iter().any(|c| {
        !syntax.parameters.contains_key(&c.name.offset) && !keys.contains(&(c.name.offset, &[]))
    }) {
        return Err("missing composite instance".into());
    }
    let mut seen = Set::new();
    for f in &original.functions {
        if f.public || !f.effects.is_empty() || !seen.insert(f.name.text) {
            return Err("ambiguous or nonpublic template".into());
        }
        defs.insert(f.name.offset, f);
    }

    let mut covered = Set::new();
    let mut strict = Map::new();
    let mut edges = Map::new();
    if instances.len() != concrete_program.functions.len() {
        return Err("incomplete concrete function inventory".into());
    }
    for (idx, (instance, f)) in instances
        .iter()
        .zip(&concrete_program.functions)
        .enumerate()
    {
        let d = instance.declaration;
        let src = defs.get(&d).ok_or("unknown generic declaration")?;
        let params = syntax.parameters.get(&d).map_or(&[][..], Vec::as_slice);
        if params.len() != instance.arguments.len()
            || params.iter().map(|t| t.text).collect::<Set<_>>().len() != params.len()
            || (!params.is_empty()
                && f.name.text
                    != if original.composites.is_empty() {
                        format!("@{idx}")
                    } else {
                        format!("#F{idx}")
                    })
            || (params.is_empty() && src.name.text != f.name.text)
            || (!params.is_empty() && (seen.contains(f.name.text) || src.name.text == "main"))
        {
            return Err("invalid generic identity or substitution".into());
        }
        let mut substitutions = Map::new();
        for (p, a) in params.iter().zip(&instance.arguments) {
            substitutions.insert(p.text, *a);
        }
        let expected = uses.get(&d).map_or(&[][..], Vec::as_slice);
        if expected.len() != instance.types.len()
            || instance.types.windows(2).any(|w| w[0].0 >= w[1].0)
            || instance.calls.windows(2).any(|w| w[0].0 >= w[1].0)
        {
            return Err("noncanonical instance assignments".into());
        }
        for t in expected {
            let i = instance
                .types
                .binary_search_by_key(&t.offset, |p| p.0)
                .map_err(|_| "missing type site")?;
            replay.verify(*t, instance.types[i].1, &substitutions, g.nominals.len())?;
        }
        // Reconstruct call sites from the original owner and token order.
        // The adapter's origin table and private spellings are not witnesses
        // for either endpoint of an edge.
        let sites = local_calls.get(&d);
        if instance.calls.len() != sites.map_or(0, Map::len) {
            return Err("incomplete specialization edges".into());
        }
        for &(site, index) in &instance.calls {
            let target = instances.get(index).ok_or("missing instance target")?;
            let decl = defs
                .get(&target.declaration)
                .ok_or("unknown target declaration")?;
            if sites.and_then(|s| s.get(&site)) != Some(&decl.name.text) {
                return Err("redirected instance edge".into());
            }
            let offset = f.name.offset + (ranks[&site] - ranks[&d]);
            let callee = concrete_program.functions[index].name.offset;
            if edges.insert((f.name.offset, offset), callee).is_some() {
                return Err("duplicate concrete call site".into());
            }
        }
        // Check the boundary used by scalar and structural correspondence
        // against the independently validated source substitution.
        if src.parameters.len() != f.parameters.len() {
            return Err("incorrect concrete signature arity".into());
        }
        for (formal, actual) in src
            .parameters
            .iter()
            .map(|(_, ty)| ty)
            .chain([&src.result])
            .zip(f.parameters.iter().map(|(_, ty)| ty).chain([&f.result]))
        {
            let i = instance
                .types
                .binary_search_by_key(&formal.name.offset, |p| p.0)
                .map_err(|_| "missing signature substitution")?;
            if actual.name.text != instance.types[i].1.name(&types, &g.nominals)?
                || actual.name.offset != f.name.offset + (ranks[&formal.name.offset] - ranks[&d])
                || actual.borrow != formal.borrow
            {
                return Err("incorrect concrete signature substitution".into());
            }
        }
        covered.insert(d);
        let mut positions = vec![];
        for (p, claimed) in params.iter().zip(&instance.arguments) {
            let inputs: Vec<_> = src
                .parameters
                .iter()
                .enumerate()
                .filter_map(|(i, (_, ty))| (ty.name.text == p.text).then_some(i))
                .collect();
            let nested_input = src
                .parameters
                .iter()
                .any(|(_, ty)| ty.name.text != p.text && replay.contains(ty.name, p.text));
            let nested_output =
                src.result.name.text != p.text && replay.contains(src.result.name, p.text);
            let output = src.result.name.text == p.text;
            if nested_input || nested_output {
                positions.push(Parameter {
                    inputs,
                    output,
                    claimed: claimed.name(&types, &g.nominals)?,
                    nested: Some(nested_input),
                });
                continue;
            }
            if inputs.is_empty() && !output {
                return Err("uninferable parameter".into());
            }
            positions.push(Parameter {
                inputs,
                output,
                claimed: claimed.name(&types, &g.nominals)?,
                nested: None,
            });
        }
        if !params.is_empty() {
            strict.insert(f.name.text, positions);
        }
    }
    if defs
        .keys()
        .any(|d| !syntax.parameters.contains_key(d) && !covered.contains(d))
    {
        return Err("missing generic declaration".into());
    }
    if g.nominals
        .iter()
        .enumerate()
        .any(|(i, n)| !n.arguments.is_empty() && !replay.used.contains(&i))
    {
        return Err("unused nominal instance".into());
    }
    // Structural correspondence checks each of these sites against the
    // selected variant and its original field before admission.
    let mut projections = Map::new();
    let mut paths = Map::new();
    for op in ops {
        match op {
            crate::structural::Op::Project(site, id) => {
                projections.insert(*site, *id);
            }
            crate::structural::Op::Path(site, ids) => {
                paths.insert(*site, ids.as_slice());
            }
            _ => (),
        }
    }
    let mut calls = Calls {
        edges,
        owner: 0,
        start,
        projections,
        paths,
        composites: concrete_program
            .composites
            .iter()
            .map(|d| (d.name.text, d))
            .collect(),
        result: "unit",
        families: concrete_program
            .types
            .iter()
            .map(|r| (r.name.text, r.base.text))
            .collect(),
        functions: concrete_program
            .functions
            .iter()
            .map(|f| (f.name.text, f))
            .collect(),
        strict,
        used: Set::new(),
    };
    for f in &concrete_program.functions {
        calls.owner = f.name.offset;
        calls.result = f.result.name.text;
        let env = f
            .parameters
            .iter()
            .map(|(n, ty)| (n.text, ty.name.text))
            .collect();
        calls.block(&f.body, env)?;
    }
    if !calls.edges.is_empty() {
        return Err("unmatched concrete call site".into());
    }
    if calls.strict.keys().any(|n| !calls.used.contains(n)) {
        return Err("unjustified specialization".into());
    }
    Ok(concrete)
}

type Env<'a> = Map<&'a str, &'a str>;
struct Parameter<'a> {
    inputs: Vec<usize>,
    output: bool,
    claimed: &'a str,
    nested: Option<bool>,
}
struct Calls<'a, 'p> {
    owner: usize,
    edges: Map<(usize, usize), usize>,
    start: usize,
    projections: Map<usize, usize>,
    paths: Map<usize, &'p [usize]>,
    result: &'a str,
    families: Env<'a>,
    composites: Map<&'a str, &'p parser::Composite<'a>>,
    functions: Map<&'a str, &'p parser::Function<'a>>,
    strict: Map<&'a str, Vec<Parameter<'a>>>,
    used: Set<&'a str>,
}
impl<'a> Calls<'a, '_> {
    fn field(
        &self,
        name: &str,
        tag: Option<&str>,
        key: lexer::Token,
        selected: Option<usize>,
    ) -> Result<&'a str> {
        let d = self.composites.get(name).ok_or("unknown composite")?;
        let mut ty = None;
        for (k, t) in d.fields.iter().chain(
            d.variants
                .iter()
                .filter(|(v, _)| tag.is_none_or(|s| s == v.text))
                .flat_map(|(_, fs)| fs),
        ) {
            if k.text == key.text
                && selected.is_none_or(|id| k.offset - self.start == id)
                && ty.replace(t.text).is_some_and(|prior| prior != t.text)
            {
                return Err("ambiguous field".into());
            }
        }
        ty.ok_or("unknown field".into())
    }
    fn projected(&self, e: &E<'a>, env: &Env<'a>) -> Result<&'a str> {
        match e {
            E::Atom(n) if self.composites.contains_key(n.text) => Ok(n.text),
            E::Atom(n) => env
                .get(n.text)
                .copied()
                .ok_or("unknown projection root".into()),
            E::Call(None, f, _) => Ok(self
                .functions
                .get(f.text)
                .ok_or("missing function")?
                .result
                .name
                .text),
            E::Construct(base, _) => self.projected(base, env),
            E::Field(base, k) => {
                if let E::Atom(n) = &**base {
                    if self.composites.contains_key(n.text) {
                        return Ok(n.text);
                    }
                }
                self.field(
                    self.projected(base, env)?,
                    None,
                    *k,
                    self.projections.get(&(k.offset - self.start)).copied(),
                )
            }
            _ => Err("invalid projection".into()),
        }
    }
    // Trace an equality class back to independent evidence. In particular a
    // concrete_program generic result cannot justify its own choice of family.
    fn justified(
        &self,
        mut pending: Vec<(&E<'a>, bool)>,
        env: &Env<'a>,
        expected: Option<&'a str>,
    ) -> Result<&'a str> {
        let family = |n: &'a str| self.families.get(n).copied().unwrap_or(n);
        let mut anchors = Set::new();
        let mut default = None;
        let mut computed = false;
        while let Some((e, arithmetic)) = pending.pop() {
            computed |= arithmetic;
            let ty = match e {
                E::Construct(..) | E::Field(..) => self.projected(e, env)?,
                E::Atom(t) if t.kind == "number" => {
                    default.get_or_insert("natural");
                    continue;
                }
                E::Atom(t) if t.boolean() => "bool",
                E::Atom(t) | E::Borrow(t, _) => {
                    *env.get(t.text).ok_or("unknown specialization operand")?
                }
                E::Negate(_, x) if matches!(&**x,E::Atom(t) if t.kind=="number") => {
                    default = Some("integer");
                    continue;
                }
                E::Negate(..) => "integer",
                E::Binary(op, ..) if op.comparison() => "bool",
                E::Binary(_, a, b) => {
                    pending.push((a, true));
                    pending.push((b, true));
                    continue;
                }
                E::Call(None, t, args) => {
                    if let Some(output) = self
                        .strict
                        .get(t.text)
                        .and_then(|params| params.iter().find(|p| p.output && p.nested.is_none()))
                    {
                        for &i in &output.inputs {
                            pending
                                .push((args.get(i).ok_or("missing generic argument")?, arithmetic));
                        }
                        continue;
                    }
                    self.functions
                        .get(t.text)
                        .ok_or("unknown call target")?
                        .result
                        .name
                        .text
                }
                _ => return Err("unsupported generic operand".into()),
            };
            anchors.insert(if arithmetic { family(ty) } else { ty });
        }
        if anchors.len() > 1 {
            return Err("generic operand identity mismatch".into());
        }
        anchors
            .first()
            .copied()
            .or_else(|| expected.map(|n| if computed { family(n) } else { n }))
            .or(default)
            .ok_or("unjustified generic parameter".into())
    }
    fn expr(&mut self, e: &E<'a>, env: &Env<'a>, expected: Option<&'a str>) -> Result<&'a str> {
        match e {
            E::Construct(base, fields) => {
                let name = self.projected(base, env)?;
                let tag = if let E::Field(_, k) = &**base {
                    Some(k.text)
                } else {
                    None
                };
                for (k, x) in fields {
                    let ty = self.field(name, tag, *k, None)?;
                    self.expr(x, env, Some(ty))?;
                }
                Ok(name)
            }
            E::Field(base, k) => {
                if let E::Atom(n) = &**base {
                    if self.composites.contains_key(n.text) {
                        return Ok(n.text);
                    }
                }
                let name = self.expr(base, env, None)?;
                self.field(
                    name,
                    None,
                    *k,
                    self.projections.get(&(k.offset - self.start)).copied(),
                )
            }
            E::Atom(t) if t.kind == "number" => Ok("natural"),
            E::Atom(t) if t.boolean() => Ok("bool"),
            E::Atom(t) | E::Borrow(t, _) => env
                .get(t.text)
                .copied()
                .ok_or("unknown specialization operand".into()),
            E::Negate(_, x) => {
                self.expr(x, env, Some("integer"))?;
                Ok("integer")
            }
            E::Binary(op, x, y) => {
                let ty = self.justified(
                    vec![(&**x, true), (&**y, true)],
                    env,
                    expected.filter(|_| !op.comparison()),
                )?;
                self.expr(x, env, Some(ty))?;
                self.expr(y, env, Some(ty))?;
                Ok(if op.comparison() { "bool" } else { ty })
            }
            E::Call(None, t, args) => {
                let &f = self
                    .functions
                    .get(t.text)
                    .ok_or("unknown specialized callee")?;
                if self.edges.remove(&(self.owner, t.offset)) != Some(f.name.offset) {
                    return Err("concrete call does not match specialization edge".into());
                }
                if args.len() != f.parameters.len() {
                    return Err("missing specialized operands".into());
                }
                self.used.insert(t.text);
                let mut exact = vec![false; args.len()];
                for p in self.strict.get(t.text).into_iter().flatten() {
                    for &i in &p.inputs {
                        exact[i] = true;
                    }
                    if let Some(from_input) = p.nested {
                        if from_input || expected == Some(f.result.name.text) {
                            continue;
                        }
                        if p.inputs.is_empty() {
                            return Err("unjustified nested result".into());
                        }
                    }
                    let roots = p.inputs.iter().map(|&i| (&args[i], false)).collect();
                    if self.justified(roots, env, expected.filter(|_| p.output))? != p.claimed {
                        return Err("unjustified contextual substitution".into());
                    }
                }
                for (i, (arg, (_, ty))) in args.iter().zip(&f.parameters).enumerate() {
                    let actual = self.expr(arg, env, Some(ty.name.text))?;
                    if (exact[i] || self.composites.contains_key(ty.name.text))
                        && actual != ty.name.text
                        && !matches!(arg,E::Atom(t) if t.kind=="number")
                        && !matches!(arg,E::Negate(_,x) if matches!(&**x,E::Atom(t) if t.kind=="number"))
                    {
                        return Err("generic operand identity mismatch".into());
                    }
                }
                Ok(f.result.name.text)
            }
            _ => Err("unsupported specialized expression".into()),
        }
    }
    fn exit(&mut self, end: &Exit<'a>, env: &Env<'a>) -> Result<()> {
        match end {
            Exit::Return(x) => {
                self.expr(x, env, Some(self.result))?;
            }
            Exit::When { condition: x, .. } => {
                self.expr(x, env, Some("bool"))?;
            }
            Exit::Open { .. } | Exit::Shadow(..) => {
                return Err("invalid specialized authority".into())
            }
            _ => {}
        }
        if let Some(arms) = end.arms() {
            for b in arms {
                self.block(b, env.clone())?
            }
        }
        Ok(())
    }
    fn block(&mut self, b: &Block<'a>, mut env: Env<'a>) -> Result<()> {
        for stmt in &b.statements {
            match stmt {
                S::Bind {
                    name,
                    annotation,
                    value,
                    ..
                } => {
                    let actual = self.expr(value, &env, annotation.map(|ty| ty.name.text))?;
                    env.insert(name.text, annotation.map_or(actual, |ty| ty.name.text));
                }
                S::FieldSet(name, path, value) => {
                    let mut ty = *env.get(name.text).ok_or("unknown mutable root")?;
                    let ids = self
                        .paths
                        .get(&(name.offset - self.start))
                        .ok_or("missing field path")?;
                    if path.len() != ids.len() {
                        return Err("invalid field path".into());
                    }
                    for (k, &id) in path.iter().zip(*ids) {
                        ty = self.field(ty, None, *k, Some(id))?;
                    }
                    self.expr(value, &env, Some(ty))?;
                }
                S::Set { value, name } => {
                    self.expr(value, &env, env.get(name.text).copied())?;
                }
                S::Branch { branch, .. } => self.exit(branch, &env)?,
                S::While {
                    condition, body, ..
                } => {
                    self.expr(condition, &env, Some("bool"))?;
                    self.block(body, env.clone())?;
                }
                _ => return Err("unsupported specialized instruction".into()),
            }
        }
        self.exit(&b.exit, &env)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn plan(source: &str) -> GenericEvidence {
        crate::check::typed::generics::specialize(source)
            .unwrap()
            .unwrap()
    }
    #[test]
    fn generic_resource_and_loan_evidence_is_checked() {
        use crate::instance::Rule;
        let g = plan(
            "linear resource R
            function read<T>(x:show T)->natural{return 1}
            function relay<T>(x:T)->T{bind n to read(show x) return x}
            function entry(x:R)->R{return relay(x)}",
        );
        check(&g, 0, &[]).unwrap();
        let r = g.source.find("R").unwrap();
        for fake in [
            ConcreteType::Resource(r + 1),
            ConcreteType::Refinement(r),
            ConcreteType::Bool,
        ] {
            let mut bad = g.clone();
            bad.typed_instances[1].arguments[0] = fake;
            assert!(check(&bad, 0, &[]).is_err());
        }
        let mut changed = 0;
        for (i, row) in g.requirements_v1.iter().enumerate() {
            for (j, (_, op)) in row.operations.iter().enumerate() {
                let mut bad = g.clone();
                bad.requirements_v1[i].operations[j].1 = match op {
                    Rule::Take(site) => Rule::Copy(*site),
                    Rule::Borrow(site, exclusive) => Rule::Borrow(*site, !exclusive),
                    Rule::Reference(exclusive) => Rule::Reference(!exclusive),
                    _ => continue,
                };
                assert!(check(&bad, 0, &[]).is_err());
                changed += 1;
            }
        }
        assert_eq!(changed, 3);
    }

    #[test]
    fn generic_obligations_require_exact_operand_order_scope_and_edges() {
        use crate::instance::Rule;
        let g = plan(
            "function compare<A,B>(x:A,y:B)->bool{return x==y}
            function forward<T>(v:T)->bool{if true{return compare(v,v)}return false}
            function main()->natural{return 1}",
        );
        assert_eq!(g.typed_instances.len(), 1);
        check(&g, 0, &[]).unwrap();
        for mutate in [
            |g: &mut GenericEvidence| {
                g.requirements_v1.pop();
            },
            |g: &mut GenericEvidence| g.requirements_v1[0].parameters.reverse(),
            |g: &mut GenericEvidence| g.requirements_v1[1].operations.reverse(),
            |g: &mut GenericEvidence| {
                g.requirements_v1[0].operations.remove(2);
            },
            |g: &mut GenericEvidence| {
                let ops = &mut g.requirements_v1[1].operations;
                let Some((_, Rule::Invoke(_, args))) =
                    ops.iter_mut().find(|(_, r)| matches!(r, Rule::Invoke(..)))
                else {
                    panic!()
                };
                args.reverse();
            },
            |g: &mut GenericEvidence| {
                let ops = &mut g.requirements_v1[1].operations;
                for (_, r) in ops {
                    if let Rule::Invoke(d, _) = r {
                        *d = usize::MAX
                    }
                }
            },
            |g: &mut GenericEvidence| g.requirements_v1[0].operations[2].1 = Rule::Copy(0),
        ] {
            let mut bad = g.clone();
            mutate(&mut bad);
            assert!(check(&bad, 0, &[]).is_err());
        }
    }

    #[test]
    fn each_instance_retains_original_sites_and_nominal_arguments() {
        let src="type Age=natural where itself<=150 function id<T>(v:T)->T{bind copy:T to v return copy} function main()->natural{bind age:Age to 35 if id(true){return id(age)} return 0}";
        let g = plan(src);
        let view = check(&g, 120, &[]).unwrap();
        let [_, a, b] = &view.program.functions[..] else {
            panic!()
        };
        assert_ne!(a.name.offset, b.name.offset);
        for f in [a, b] {
            assert_eq!(view.sites[&(f.name.offset - 120)], src.find("id<").unwrap());
            assert_eq!(f.parameters[0].1.name.text, f.result.name.text);
            let S::Bind {
                name,
                annotation: Some(ty),
                ..
            } = &f.body.statements[0]
            else {
                panic!()
            };
            assert_eq!(view.sites[&(name.offset - 120)], src.find("copy").unwrap());
            assert_eq!(ty.name.text, f.result.name.text);
        }
        assert_eq!(b.result.name.text, "Age");
        assert_eq!(
            g.typed_instances[2].arguments,
            [crate::instance::ConcreteType::Refinement(
                src.find("Age").unwrap()
            )]
        );
    }

    #[test]
    fn reject_misdirected_or_incomplete_typed_assignments() {
        let g=plan("function left<T>(x:T)->T{return x} function right<T>(x:T)->T{return x} function main()->natural{return left(1)+right(2)}");
        check(&g, 0, &[]).unwrap();
        for mutate in [
            |g: &mut GenericEvidence| g.typed_instances[0].calls.swap(0, 1),
            |g: &mut GenericEvidence| g.typed_instances[0].calls[0].1 = 2,
            |g: &mut GenericEvidence| g.typed_instances[0].calls.clear(),
            |g: &mut GenericEvidence| {
                g.typed_instances[1].types[0].1 = crate::instance::ConcreteType::Integer
            },
            |g: &mut GenericEvidence| g.typed_instances[1].types.clear(),
            |g: &mut GenericEvidence| g.typed_instances[1].symbol = "main".into(),
            |g: &mut GenericEvidence| g.typed_instances[1].declaration = usize::MAX,
        ] {
            let mut altered = g.clone();
            mutate(&mut altered);
            assert!(check(&altered, 0, &[]).is_err());
        }
    }

    #[test]
    fn nominal_dag_is_exact_and_preserves_field_origins() {
        let src="type A=natural where itself<=99 type B=natural where itself<=99 bundle P<X,Y>{first:X last:Y} function main()->natural{bind p to P<A,B>{first:1 last:2} bind q to P<B,A>{first:3 last:4} bind r to P<A,B>{first:5 last:6} return p.first}";
        let g = plan(src);
        assert_eq!(g.nominals.len(), 2);
        let view = check(&g, 120, &[]).unwrap();
        let ds = &view.program.composites;
        assert_ne!(ds[0].fields[0].0.offset, ds[1].fields[0].0.offset);
        for d in ds {
            assert_eq!(
                view.sites[&(d.fields[0].0.offset - 120)],
                src.find("first:X").unwrap()
            );
        }
        for mutate in [
            |g: &mut GenericEvidence| g.nominals[0].types.swap(0, 1),
            |g: &mut GenericEvidence| g.nominals[1].arguments.swap(0, 1),
            |g: &mut GenericEvidence| g.nominals[0].arguments[0] = ConcreteType::Composite(0),
            |g: &mut GenericEvidence| g.nominals[0].declaration = usize::MAX,
            |g: &mut GenericEvidence| g.nominals[0].types[0].1 = g.nominals[1].types[0].1,
            |g: &mut GenericEvidence| g.nominals.push(g.nominals[0].clone()),
        ] {
            let mut altered = g.clone();
            mutate(&mut altered);
            assert!(check(&altered, 0, &[]).is_err());
        }
    }

    #[test]
    fn nested_claims_cannot_justify_each_other() {
        let mut evidence = plan(
            "function wrap<T>(x:T)->T{return x} function main()->integer{return wrap(wrap(1+2))}",
        );
        check(&evidence, 0, &[]).unwrap();
        let inner = &mut evidence.typed_instances[1];
        inner.arguments[0] = crate::instance::ConcreteType::Natural;
        for (_, ty) in &mut inner.types {
            *ty = crate::instance::ConcreteType::Natural;
        }
        assert!(check(&evidence, 0, &[])
            .err()
            .unwrap()
            .contains("unjustified"));
    }
}
