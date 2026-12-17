//! Validate an untrusted specialization witness against both parsed trees.
//! This checker consumes concrete assignments. It does not search for them.
use super::interface::GenericEvidence;
use crate::{
    budget, lexer,
    parser::{self, Block, Exit, Expression as E, Statement as S},
};
use std::collections::{BTreeMap as Map, BTreeSet as Set};
type Result<T> = std::result::Result<T, String>;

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
                let context = expected
                    .filter(|_| !op.comparison())
                    .map(|n| self.families.get(n).copied().unwrap_or(n));
                let a = self.expr(x, env, context)?;
                let b = self.expr(y, env, context)?;
                Ok(if op.comparison() {
                    "bool"
                } else if [a, b]
                    .iter()
                    .any(|n| self.families.get(n).unwrap_or(n) == &"integer")
                {
                    "integer"
                } else {
                    "natural"
                })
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
                let mut actuals = Vec::new();
                let mut generic = Set::new();
                if let Some(params) = self.strict.get(t.text) {
                    for p in params {
                        generic.extend(p.inputs.iter().copied())
                    }
                }
                for (i, arg) in args.iter().enumerate() {
                    actuals.push(self.expr(
                        arg,
                        env,
                        (!generic.contains(&i)).then_some(f.parameters[i].1.name.text),
                    )?);
                }
                for param in self.strict.get(t.text).into_iter().flatten() {
                    let mut fixed = false;
                    let mut literal = None;
                    for &i in &param.inputs {
                        match &args[i] {
                            E::Atom(n) if n.kind == "number" => {
                                literal.get_or_insert("natural");
                            }
                            E::Negate(_, x) if matches!(&**x,E::Atom(t) if t.kind=="number") => {
                                literal = Some("integer")
                            }
                            _ if actuals[i] == param.claimed => fixed = true,
                            _ => return Err("generic operand identity mismatch".into()),
                        }
                    }
                    if !fixed
                        && expected.filter(|_| param.output).or(literal) != Some(param.claimed)
                    {
                        return Err("unjustified contextual substitution".into());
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
