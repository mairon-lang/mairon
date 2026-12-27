//! Declaration resolution before concrete typing. Sites are unique in the
//! admitted project. Interned IDs are local to one table, never wire IDs.
use crate::{
    lexer::Token,
    parser::{Program, Templates},
    Diagnostic,
};
use std::collections::{BTreeMap as Map, BTreeSet as Set};
mod instances;
mod requirements;
#[cfg(test)]
pub(crate) use instances::array_instances;
pub(crate) use instances::array_instances_in_project;
pub(crate) use instances::specialize as specialize_module;
pub(crate) use requirements::discover;

pub(crate) struct Specializations {
    remaining: usize,
    types: usize,
    declarations: usize,
    instances: usize,
}

impl Default for Specializations {
    fn default() -> Self {
        Self {
            remaining: crate::instance::MAX_SPECIALIZATIONS,
            types: crate::budget::GENERIC_WORK,
            declarations: crate::budget::GENERIC_WORK,
            instances: crate::budget::GENERIC_WORK,
        }
    }
}
#[cfg(test)]
pub(crate) fn specialize(source: &str) -> Result<Option<crate::instance::GenericEvidence>> {
    specialize_module(
        source,
        crate::budget::TOKENS,
        &mut Specializations::default(),
    )
}
#[cfg(test)]
mod tests;

type Site = usize;
type Result<T> = std::result::Result<T, Diagnostic>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Id(usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Parameter {
    Type { declaration: Site, index: usize },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Type {
    Array(Id, u128),
    Variable(Parameter),
    Builtin(&'static str, Option<Id>),
    Named(Site, Vec<Id>),
}

const BUILTINS: [&str; 8] = [
    "natural",
    "integer",
    "unit",
    "bool",
    "FileRead",
    "FileHandle",
    "Unseen",
    "UnseenSource",
];

#[derive(Debug)]
pub(crate) struct Table {
    nodes: Vec<Type>,
    keys: Map<Type, Id>,
    uses: Map<Site, Id>,
    arity: Map<Site, usize>,
    fields: Map<Site, Vec<Id>>,
    resources: Set<Site>,
    remaining: usize,
}

fn capacity(t: Token) -> Diagnostic {
    t.property(
        "F1502",
        "resource-limit",
        "generic type expansion budget exhausted",
    )
}

impl Table {
    fn charge(&mut self, t: Token, cost: usize) -> Result<()> {
        self.remaining = self
            .remaining
            .checked_sub(cost)
            .ok_or_else(|| capacity(t))?;
        Ok(())
    }

    fn intern(&mut self, ty: Type) -> Id {
        *self.keys.entry(ty.clone()).or_insert_with(|| {
            let id = Id(self.nodes.len());
            self.nodes.push(ty);
            id
        })
    }

    // Substitution is simultaneous. A replacement belongs to the caller's
    // scope and must never be rebound under the callee's parameter names.
    fn apply(&mut self, site: Token, id: Id, owner: Site, args: &[Id], depth: usize) -> Result<Id> {
        if depth >= 64 {
            return Err(capacity(site));
        }
        if self.arity.get(&owner).copied() != Some(args.len()) {
            return Err(site.error("incomplete generic substitution"));
        }
        let cost = match &self.nodes[id.0] {
            Type::Named(_, xs) => xs.len() + 1,
            _ => 1,
        };
        self.charge(site, cost)?;
        let ty = match self.nodes[id.0].clone() {
            Type::Variable(Parameter::Type { declaration, index }) if declaration == owner => {
                return args
                    .get(index)
                    .copied()
                    .ok_or_else(|| site.error("missing type argument"))
            }
            Type::Named(d, mut xs) => {
                for x in &mut xs {
                    *x = self.apply(site, *x, owner, args, depth + 1)?;
                }
                Type::Named(d, xs)
            }
            Type::Builtin(n, Some(x)) => {
                Type::Builtin(n, Some(self.apply(site, x, owner, args, depth + 1)?))
            }
            Type::Array(x, n) => Type::Array(self.apply(site, x, owner, args, depth + 1)?, n),
            _ => return Ok(id),
        };
        Ok(self.intern(ty))
    }

    // Compute which formal parameters actually occupy storage. Visit the
    // declaration before following its stored arguments, so finite nesting
    // of the same constructor is distinct from a back edge in its definition.
    fn storage(
        &mut self,
        t: Token,
        id: Id,
        visiting: &mut Set<Site>,
        done: &mut Map<Site, Set<usize>>,
        out: &mut Set<usize>,
        depth: usize,
    ) -> Result<()> {
        if depth >= 64 {
            return Err(capacity(t));
        }
        self.charge(t, 1)?;
        match &self.nodes[id.0] {
            Type::Variable(Parameter::Type { index, .. }) => {
                out.insert(*index);
            }
            Type::Array(x, _) | Type::Builtin(_, Some(x)) => {
                self.storage(t, *x, visiting, done, out, depth + 1)?
            }
            Type::Named(d, _) if self.fields.contains_key(d) => {
                let d = *d;
                if !done.contains_key(&d) {
                    if !visiting.insert(d) {
                        return Err(t.error("recursive generic storage requires infinite layout"));
                    }
                    let mut used = Set::new();
                    for i in 0..self.fields[&d].len() {
                        self.storage(t, self.fields[&d][i], visiting, done, &mut used, depth + 1)?;
                    }
                    visiting.remove(&d);
                    done.insert(d, used);
                }
                self.charge(t, done[&d].len())?;
                for i in done[&d].clone() {
                    let Type::Named(_, xs) = &self.nodes[id.0] else {
                        unreachable!()
                    };
                    self.storage(t, xs[i], visiting, done, out, depth + 1)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn layout(&mut self, t: Token, id: Id, depth: usize) -> Result<()> {
        if depth >= 64 {
            return Err(capacity(t));
        }
        self.charge(t, 1)?;
        if let Type::Array(x, _) = self.nodes[id.0] {
            return self.layout(t, x, depth + 1);
        }
        if let Type::Named(d, xs) = &self.nodes[id.0] {
            let d = *d;
            let Some(fields) = self.fields.get(&d) else {
                return Ok(());
            };
            let count = fields.len();
            let n = xs.len();
            self.charge(t, n + count)?;
            let Type::Named(_, args) = self.nodes[id.0].clone() else {
                unreachable!()
            };
            for i in 0..count {
                let field = self.apply(t, self.fields[&d][i], d, &args, 0)?;
                self.layout(t, field, depth + 1)?;
            }
        }
        Ok(())
    }
}

struct Scope<'a, 's> {
    syntax: &'s Templates<'a>,
    names: Map<&'a str, Site>,
    variables: Map<(Site, &'a str), Parameter>,
}

impl<'a> Scope<'a, '_> {
    fn resolve(&self, table: &mut Table, owner: Site, root: Token<'a>) -> Result<Id> {
        let args = self
            .syntax
            .arguments
            .get(&root.offset)
            .map_or(&[][..], Vec::as_slice);
        let mut xs = Vec::new();
        for arg in args {
            xs.push(self.resolve(table, owner, *arg)?)
        }
        let (ty, arity) = if let Some(n) = self.syntax.dimensions.get(&root.offset) {
            (
                Type::Array(xs[0], n.text.parse().map_err(|_| capacity(*n))?),
                1,
            )
        } else if let Some(&v) = self.variables.get(&(owner, root.text)) {
            (Type::Variable(v), 0)
        } else if let Some(&name) = BUILTINS.iter().find(|&&n| n == root.text) {
            (
                Type::Builtin(name, xs.first().copied()),
                usize::from(matches!(name, "Unseen" | "UnseenSource")),
            )
        } else if let Some(&d) = self.names.get(root.text) {
            (Type::Named(d, xs), table.arity[&d])
        } else {
            return Err(root.error(format!("unknown type '{}'", root.text)));
        };
        if args.len() != arity {
            return Err(root.error(format!(
                "'{}' expects {arity} type arguments, found {}",
                root.text,
                args.len()
            )));
        }
        let id = table.intern(ty);
        table.uses.insert(root.offset, id);
        Ok(id)
    }
}

fn resolve<'a>(p: &Program<'a>, syntax: &Templates<'a>, remaining: usize) -> Result<Table> {
    let mut scope = Scope {
        syntax,
        names: Map::new(),
        variables: Map::new(),
    };
    let mut table = Table {
        nodes: vec![],
        keys: Map::new(),
        uses: Map::new(),
        fields: Map::new(),
        resources: p.resources.iter().map(|r| r.offset).collect(),
        arity: Map::new(),
        remaining,
    };
    for t in p
        .types
        .iter()
        .map(|x| x.name)
        .chain(p.resources.iter().copied())
        .chain(p.composites.iter().map(|x| x.name))
    {
        if BUILTINS.contains(&t.text) || scope.names.insert(t.text, t.offset).is_some() {
            return Err(t.error("duplicate or reserved type"));
        }
        table.arity.insert(t.offset, 0);
    }
    for (&declaration, params) in &syntax.parameters {
        table.arity.insert(declaration, params.len());
        for (index, t) in params.iter().enumerate() {
            if scope
                .variables
                .insert(
                    (declaration, t.text),
                    Parameter::Type { declaration, index },
                )
                .is_some()
            {
                return Err(t.error(format!("duplicate type parameter '{}'", t.text)));
            }
        }
    }
    for &(owner, t) in &syntax.uses {
        scope.resolve(&mut table, owner.offset, t)?;
    }
    let mut functions = Set::new();
    for f in &p.functions {
        if !functions.insert(f.name.text) {
            return Err(f.name.error("duplicate function"));
        }
        let Some(params) = syntax.parameters.get(&f.name.offset) else {
            continue;
        };
        let mut seen = Set::new();
        let mut work: Vec<_> = f.parameters.iter().map(|(_, ty)| ty.name).collect();
        work.push(f.result.name);
        while let Some(t) = work.pop() {
            if let Some(v) = scope.variables.get(&(f.name.offset, t.text)) {
                seen.insert(*v);
            }
            if let Some(xs) = syntax.arguments.get(&t.offset) {
                work.extend(xs)
            }
        }
        for (index, t) in params.iter().enumerate() {
            if !seen.contains(&Parameter::Type {
                declaration: f.name.offset,
                index,
            }) {
                return Err(t.error(format!(
                    "cannot infer '{}' in '{}' from arguments or result",
                    t.text, f.name.text
                )));
            }
        }
    }
    for d in &p.composites {
        let mut tags = Set::new();
        let mut fields = vec![];
        for (tag, fs) in std::iter::once((None, &d.fields))
            .chain(d.variants.iter().map(|(tag, fs)| (Some(*tag), fs)))
        {
            if let Some(t) = tag {
                if !tags.insert(t.text) {
                    return Err(t.error("duplicate alternative"));
                }
            }
            let mut names = Set::new();
            for (name, ty) in fs {
                if !names.insert(name.text) {
                    return Err(name.error("duplicate field"));
                }
                fields.push(table.uses[&ty.offset]);
            }
        }
        table.fields.insert(d.name.offset, fields);
    }
    let mut done = Map::new();
    for d in &p.composites {
        let args = (0..table.arity[&d.name.offset])
            .map(|index| {
                table.intern(Type::Variable(Parameter::Type {
                    declaration: d.name.offset,
                    index,
                }))
            })
            .collect();
        let root = table.intern(Type::Named(d.name.offset, args));
        table.storage(d.name, root, &mut Set::new(), &mut done, &mut Set::new(), 0)?;
    }
    for &(_, t) in &syntax.uses {
        table.layout(t, table.uses[&t.offset], 0)?;
    }
    Ok(table)
}
