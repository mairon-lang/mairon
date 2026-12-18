//! Validate an untrusted specialization witness against both parsed trees.
//! This checker consumes concrete assignments. It does not search for them.
use super::interface::GenericEvidence;
use crate::{
    budget, lexer,
    parser::{self, Block, Exit, Expression as E, Statement as S},
};
use std::collections::{BTreeMap as Map, BTreeSet as Set};
type Result<T> = std::result::Result<T, String>;

#[cfg(test)]
#[test]
fn nested_claims_cannot_justify_each_other() {
    use super::interface::Instance;
    let source =
        "function wrap<T>(x:T)->T{return x} function main()->integer{return wrap(wrap(1+2))}";
    let mut evidence = GenericEvidence {
        source: source.to_string(),
        instances: vec![
            Instance {
                declaration: source.find("main").unwrap(),
                arguments: vec![],
                name: "main".into(),
            },
            Instance {
                declaration: source.find("wrap").unwrap(),
                arguments: vec!["integer".into()],
                name: "inner".into(),
            },
        ],
    };
    let scalar="function main()->integer{return inner(inner(1+2))} function inner(x:integer)->integer{return x}";
    check(&evidence, scalar).unwrap();
    evidence.instances[1].arguments[0] = "natural".into();
    let altered = scalar.replace("inner(x:integer)->integer", "inner(x:natural)->natural");
    assert!(check(&evidence, &altered)
        .unwrap_err()
        .contains("unjustified"));
}

pub(crate) fn check(g: &GenericEvidence, scalar: &str) -> Result<()> {
    let source = lexer::lex(&g.source).map_err(|e| e.2.text)?;
    let tokens = lexer::lex(scalar).map_err(|e| e.2.text)?;
    if source.len() > budget::TOKENS
        || tokens.len() > budget::TOKENS
        || !parser::has_templates(&source)
    {
        return Err("invalid template evidence size or syntax".into());
    }
    let (original, syntax) =
        parser::parse_module(source.clone(), g.source.len(), true).map_err(|e| e.2.text)?;
    let projected = parser::parse(tokens.clone(), scalar.len()).map_err(|e| e.2.text)?;
    if !original.imports.is_empty()
        || !original.resources.is_empty()
        || !original.composites.is_empty()
        || !syntax.arguments.is_empty()
        || g.instances.len() != projected.functions.len()
    {
        return Err("unsupported generic evidence".into());
    }
    let mut defs = Map::new();
    let mut types = Set::from(["natural", "integer", "unit", "bool"]);
    types.extend(original.types.iter().map(|r| r.name.text));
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
    let mut targets = Map::new();
    let mut covered = Set::new();
    let mut strict = Map::new();
    for (instance, f) in g.instances.iter().zip(&projected.functions) {
        let d = instance.declaration;
        let src = defs.get(&d).ok_or("unknown generic declaration")?;
        let params = syntax.parameters.get(&d).map_or(&[][..], Vec::as_slice);
        if params.len() != instance.arguments.len()
            || params.iter().map(|t| t.text).collect::<Set<_>>().len() != params.len()
            || instance
                .arguments
                .iter()
                .any(|a| !types.contains(a.as_str()))
            || !keys.insert((d, &instance.arguments))
            || f.name.text != instance.name
            || targets.insert(f.name.text, src.name.text).is_some()
            || (params.is_empty() && src.name.text != f.name.text)
            || (!params.is_empty() && (seen.contains(f.name.text) || src.name.text == "main"))
        {
            return Err("invalid generic identity or substitution".into());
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
                claimed: claimed.as_str(),
            });
        }
        if !params.is_empty() {
            strict.insert(f.name.text, positions);
        }
    }
    if covered.len() != defs.len() {
        return Err("missing generic declaration".into());
    }
    let mut cursor = 0;
    let mut sections = Map::new();
    let mut i = 0;
    while i < source.len() {
        let start = i;
        i += 1;
        while i < source.len()
            && !(source[i].kind == "keyword" && matches!(source[i].text, "type" | "function"))
        {
            i += 1;
        }
        if source[start].text == "type" {
            for t in &source[start..i] {
                if !tokens
                    .get(cursor)
                    .is_some_and(|x| x.kind == t.kind && x.text == t.text)
                {
                    return Err("altered refinement in generic evidence".into());
                }
                cursor += 1;
            }
        } else {
            sections.insert(source[start + 1].offset, &source[start..i]);
        }
    }
    let sites: Set<_> = syntax.uses.iter().map(|(_, t)| t.offset).collect();
    for instance in &g.instances {
        let d = instance.declaration;
        let part = sections.get(&d).ok_or("missing template")?;
        let mut bindings = Map::new();
        if let Some(params) = syntax.parameters.get(&d) {
            for (p, a) in params.iter().zip(&instance.arguments) {
                bindings.insert(p.text, a.as_str());
            }
        }
        let mut j = 0;
        while j < part.len() {
            let t = part[j];
            if j == 2 && !bindings.is_empty() {
                while part.get(j).is_some_and(|p| p.text != ">") {
                    j += 1
                }
                j += 1;
                continue;
            }
            let actual = tokens.get(cursor).ok_or("incomplete specialized body")?;
            let correct = if t.offset == d {
                actual.text == instance.name
            } else if sites.contains(&t.offset) {
                actual.text == bindings.get(t.text).copied().unwrap_or(t.text)
            } else if t.kind == "identifier"
                && part.get(j + 1).is_some_and(|x| x.text == "(")
                && seen.contains(t.text)
            {
                targets.get(actual.text) == Some(&t.text)
            } else {
                actual.text == t.text
            };
            if actual.kind != t.kind || !correct {
                return Err(format!(
                    "specialization differs at template site {}",
                    t.offset
                ));
            }
            cursor += 1;
            j += 1;
        }
    }
    if cursor != tokens.len() {
        return Err("extra specialized operations".into());
    }
    let mut calls = Calls {
        result: "unit",
        families: projected
            .types
            .iter()
            .map(|r| (r.name.text, r.base.text))
            .collect(),
        functions: projected
            .functions
            .iter()
            .map(|f| (f.name.text, f))
            .collect(),
        strict,
        used: Set::new(),
    };
    for f in &projected.functions {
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
    Ok(())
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
    // projected generic result cannot justify its own choice of family.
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
