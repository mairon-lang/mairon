//! Validate typed assignments against original declarations without invoking
//! Forge's type inference, planner or specialization work list.
use crate::instance::{Concrete, GenericEvidence};
use crate::{
    budget, lexer,
    parser::{self, Block, Exit, Expression as E, Statement as S},
};
use std::collections::{BTreeMap as Map, BTreeSet as Set};
type Result<T> = std::result::Result<T, String>;

pub(crate) fn check(g: &GenericEvidence, start: usize) -> Result<Concrete<'_>> {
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
        || !original.resources.is_empty()
        || !original.composites.is_empty()
        || !syntax.arguments.is_empty()
    {
        return Err("unsupported generic evidence".into());
    }
    let concrete = g.instantiate(&original, &syntax, &source, start)?;
    let instances = &g.typed_instances;
    let concrete_program = &concrete.program;
    let mut defs = Map::new();
    let types: Map<_, _> = original
        .types
        .iter()
        .map(|r| (r.name.offset, r.name.text))
        .collect();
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
    let tokens: Map<_, _> = source.iter().map(|t| (t.offset, t.text)).collect();
    let mut uses: Map<usize, Vec<_>> = Map::new();
    for (owner, t) in &syntax.uses {
        uses.entry(owner.offset).or_default().push(*t);
    }
    let mut seen = Set::new();
    for f in &original.functions {
        if f.public
            || !f.effects.is_empty()
            || !seen.insert(f.name.text)
            || f.parameters.iter().any(|(_, ty)| ty.borrow.is_some())
        {
            return Err("ambiguous or nonpublic template".into());
        }
        defs.insert(f.name.offset, f);
    }
    let mut keys = Set::new();

    let mut covered = Set::new();
    let mut strict = Map::new();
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
            || !keys.insert((d, &instance.arguments))
            || (!params.is_empty() && f.name.text != format!("@{idx}"))
            || (params.is_empty() && src.name.text != f.name.text)
            || (!params.is_empty() && (seen.contains(f.name.text) || src.name.text == "main"))
        {
            return Err("invalid generic identity or substitution".into());
        }
        let mut substitutions = Map::new();
        for (p, a) in params.iter().zip(&instance.arguments) {
            substitutions.insert(p.text, a.name(&types)?);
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
            if instance.types[i].1.name(&types)?
                != substitutions.get(t.text).copied().unwrap_or(t.text)
            {
                return Err("invalid type substitution".into());
            }
        }
        for &(site, index) in &instance.calls {
            let target = instances.get(index).ok_or("missing instance target")?;
            let decl = defs
                .get(&target.declaration)
                .ok_or("unknown target declaration")?;
            if tokens.get(&site) != Some(&decl.name.text) {
                return Err("redirected instance edge".into());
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
            let output = src.result.name.text == p.text;
            if inputs.is_empty() && !output {
                return Err("uninferable parameter".into());
            }
            positions.push(Parameter {
                inputs,
                output,
                claimed: claimed.name(&types)?,
            });
        }
        if !params.is_empty() {
            strict.insert(f.name.text, positions);
        }
    }
    if covered.len() != defs.len() {
        return Err("missing generic declaration".into());
    }
    let mut calls = Calls {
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
        calls.result = f.result.name.text;
        let env = f
            .parameters
            .iter()
            .map(|(n, ty)| (n.text, ty.name.text))
            .collect();
        calls.block(&f.body, env)?;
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
}
struct Calls<'a, 'p> {
    result: &'a str,
    families: Env<'a>,
    functions: Map<&'a str, &'p parser::Function<'a>>,
    strict: Map<&'a str, Vec<Parameter<'a>>>,
    used: Set<&'a str>,
}
impl<'a> Calls<'a, '_> {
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
                E::Atom(t) if t.kind == "number" => {
                    default.get_or_insert("natural");
                    continue;
                }
                E::Atom(t) if t.boolean() => "bool",
                E::Atom(t) => *env.get(t.text).ok_or("unknown specialization operand")?,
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
                        .and_then(|params| params.iter().find(|p| p.output))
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
            E::Atom(t) if t.kind == "number" => Ok("natural"),
            E::Atom(t) if t.boolean() => Ok("bool"),
            E::Atom(t) => env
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
                if args.len() != f.parameters.len() {
                    return Err("missing specialized operands".into());
                }
                self.used.insert(t.text);
                let mut exact = vec![false; args.len()];
                for p in self.strict.get(t.text).into_iter().flatten() {
                    for &i in &p.inputs {
                        exact[i] = true;
                    }
                    let roots = p.inputs.iter().map(|&i| (&args[i], false)).collect();
                    if self.justified(roots, env, expected.filter(|_| p.output))? != p.claimed {
                        return Err("unjustified contextual substitution".into());
                    }
                }
                for (i, (arg, (_, ty))) in args.iter().zip(&f.parameters).enumerate() {
                    let actual = self.expr(arg, env, Some(ty.name.text))?;
                    if exact[i]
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
    fn each_instance_retains_original_sites_and_nominal_arguments() {
        let src="type Age=natural where itself<=150 function id<T>(v:T)->T{bind copy:T to v return copy} function main()->natural{bind age:Age to 35 if id(true){return id(age)} return 0}";
        let g = plan(src);
        let view = check(&g, 120).unwrap();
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
            [crate::instance::Scalar::Refinement(
                src.find("Age").unwrap()
            )]
        );
    }

    #[test]
    fn reject_misdirected_or_incomplete_typed_assignments() {
        let g=plan("function left<T>(x:T)->T{return x} function right<T>(x:T)->T{return x} function main()->natural{return left(1)+right(2)}");
        check(&g, 0).unwrap();
        for mutate in [
            |g: &mut GenericEvidence| g.typed_instances[0].calls.swap(0, 1),
            |g: &mut GenericEvidence| g.typed_instances[0].calls[0].1 = 2,
            |g: &mut GenericEvidence| g.typed_instances[0].calls.clear(),
            |g: &mut GenericEvidence| {
                g.typed_instances[1].types[0].1 = crate::instance::Scalar::Integer
            },
            |g: &mut GenericEvidence| g.typed_instances[1].types.clear(),
            |g: &mut GenericEvidence| g.typed_instances[1].symbol = "main".into(),
            |g: &mut GenericEvidence| g.typed_instances[1].declaration = usize::MAX,
        ] {
            let mut altered = g.clone();
            mutate(&mut altered);
            assert!(check(&altered, 0).is_err());
        }
    }

    #[test]
    fn nested_claims_cannot_justify_each_other() {
        let mut evidence = plan(
            "function wrap<T>(x:T)->T{return x} function main()->integer{return wrap(wrap(1+2))}",
        );
        check(&evidence, 0).unwrap();
        let inner = &mut evidence.typed_instances[1];
        inner.arguments[0] = crate::instance::Scalar::Natural;
        for (_, ty) in &mut inner.types {
            *ty = crate::instance::Scalar::Natural;
        }
        assert!(check(&evidence, 0).err().unwrap().contains("unjustified"));
    }
}
