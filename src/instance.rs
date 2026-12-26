//! Concrete semantic instances. Declaration and use sites refer to the original
//! module. A call target is an index into the instance table, never a spelling.
use crate::{
    budget,
    lexer::Token,
    parser::{self, Block, Exit, Expression as E, Program, Statement as S},
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap as Map;
type Result<T> = std::result::Result<T, String>;
pub(crate) const MAX_SPECIALIZATIONS: usize = 1024;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct ArrayArgument {
    pub dimensions: Vec<u128>,
    pub leaf: ConcreteType,
    pub arguments: Vec<ArrayArgument>,
}

pub(crate) struct ArrayInstance {
    pub declaration: usize,
    pub arguments: Vec<ArrayArgument>,
    pub calls: Map<usize, usize>,
}

// Module-relative original sites. The ordered stream is scoped by If/Else,
// Loop and End. Invoke instantiates the entire target stream at the ordered
// operands, retaining the callee's scopes instead of copying every path.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub(crate) enum Rule {
    Field(usize),
    Contract,
    OwnershipV1,
    Take(usize),
    Copy(usize),
    Borrow(usize, bool),
    Reference(bool),
    Type(usize),
    Literal,
    Negate(usize),
    Equality(String, usize, usize),
    Order(String, usize, usize),
    Arithmetic(String, usize, usize),
    And(usize, usize),
    Invoke(usize, Vec<usize>),
    Construct(Vec<(usize, usize)>),
    Select(usize),
    Bind(usize, bool),
    Replace(usize, Vec<usize>, usize),
    Observe,
    Test(usize, String, i128),
    Else,
    Loop(usize),
    End,
    Break(usize),
    Continue(usize),
    Transfer,
    ReturnUnit,
    Fallthrough,
    Unreachable,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Requirements {
    pub declaration: usize,
    pub parameters: Vec<usize>,
    pub operations: Vec<(usize, Rule)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub(crate) enum ConcreteType {
    Natural,
    Integer,
    Bool,
    Unit,
    Refinement(usize),
    Resource(usize),
    Composite(usize),
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Instance {
    pub declaration: usize,
    pub arguments: Vec<ConcreteType>,
    pub types: Vec<(usize, ConcreteType)>,
    pub calls: Vec<(usize, usize)>,
    // Private symbol for the existing scalar resolver. Never lexed or used
    // as a substitution key. Council checks it against the instance index.
    pub symbol: String,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct GenericEvidence {
    pub source: String,
    pub requirements_v1: Vec<Requirements>,
    #[serde(
        default,
        skip_serializing_if = "Vec::is_empty",
        rename = "nominal_instances_v1"
    )]
    pub nominals: Vec<Instance>,
    #[serde(rename = "typed_instances_v1")]
    pub typed_instances: Vec<Instance>,
}

pub(crate) struct Concrete<'a> {
    pub program: Program<'a>,
    pub sites: Map<usize, usize>,
    pub cost: usize,
    pub span: usize,
}

impl ConcreteType {
    pub fn name<'a>(
        self,
        types: &Map<usize, &'a str>,
        nominals: &'a [Instance],
    ) -> Result<&'a str> {
        Ok(match self {
            Self::Natural => "natural",
            Self::Integer => "integer",
            Self::Unit => "unit",
            Self::Bool => "bool",
            Self::Composite(i) => &nominals.get(i).ok_or("unknown composite identity")?.symbol,
            Self::Refinement(id) => *types.get(&id).ok_or("unknown refinement identity")?,
            Self::Resource(id) => *types.get(&id).ok_or("unknown resource identity")?,
        })
    }
}

// This adapter only clones existing operations and binds their typed slots.
// The planner and Council establish the assignments independently.
impl GenericEvidence {
    pub fn instantiate<'a>(
        &'a self,
        original: &Program<'a>,
        syntax: &parser::Templates<'a>,
        tokens: &[Token<'a>],
        start: usize,
    ) -> Result<Concrete<'a>> {
        if tokens.len() > budget::TOKENS
            || self.source.len() > budget::SOURCE_BYTES
            || start > budget::SOURCE_BYTES
        {
            return Err("generic module exceeds capacity".into());
        }
        let mut program = Program::default();
        let mut sites = Map::new();
        let mut cursor = 0;
        // Charge original syntax and concrete expansion separately. A routine
        // instantiated once should not pay twice for the same body.
        let mut cost = tokens.len()
            - syntax.composite_tokens.values().sum::<usize>()
            - syntax.function_tokens.values().sum::<usize>();
        for (rows, sizes) in [
            (&self.nominals, &syntax.composite_tokens),
            (&self.typed_instances, &syntax.function_tokens),
        ] {
            for inst in rows {
                cost += sizes
                    .get(&inst.declaration)
                    .ok_or("missing instance declaration")?;
                if cost > budget::TOKENS {
                    return Err("generic instance capacity exhausted".into());
                }
            }
        }
        if self
            .nominals
            .iter()
            .chain(&self.typed_instances)
            .filter(|inst| !inst.arguments.is_empty())
            .count()
            > MAX_SPECIALIZATIONS
        {
            return Err("generic instance capacity exhausted".into());
        }
        let mut types = Map::new();
        for &r in &original.resources {
            types.insert(r.offset, r.text);
            sites.insert(cursor, r.offset);
            program.resources.push(Token {
                offset: start + cursor,
                ..r
            });
            cursor += 1;
        }
        for r in &original.types {
            types.insert(r.name.offset, r.name.text);
            let mut r = r.clone();
            for t in std::iter::once(&mut r.name)
                .chain([&mut r.base])
                .chain(r.conditions.iter_mut().map(|(op, _)| op))
            {
                sites.insert(cursor, t.offset);
                t.offset = start + cursor;
                cursor += 1;
            }
            program.types.push(r);
        }
        let functions: Map<_, _> = original
            .functions
            .iter()
            .map(|f| (f.name.offset, f))
            .collect();
        let composites: Map<_, _> = original
            .composites
            .iter()
            .map(|d| (d.name.offset, d))
            .collect();
        for (nominal, inst) in self
            .nominals
            .iter()
            .map(|i| (true, i))
            .chain(self.typed_instances.iter().map(|i| (false, i)))
        {
            let first = tokens.partition_point(|t| t.offset < inst.declaration);
            let sizes = if nominal {
                &syntax.composite_tokens
            } else {
                &syntax.function_tokens
            };
            let size = *sizes
                .get(&inst.declaration)
                .ok_or("missing instance declaration")?;
            let part = tokens
                .get(first..first + size)
                .ok_or("invalid instance span")?;
            let mut offsets = Map::new();
            for t in part {
                sites.insert(cursor, t.offset);
                offsets.insert(t.offset, start + cursor);
                cursor += 1;
            }

            let mut binding = Binding {
                offsets,
                instances: &self.typed_instances,
                nominals: &self.nominals,
                types: &types,
                inst,
                used_types: 0,
                used_calls: 0,
            };
            if nominal {
                let mut d = (*composites[&inst.declaration]).clone();
                binding.site(&mut d.name)?;
                d.name.text = &inst.symbol;
                for (tag, _) in &mut d.variants {
                    binding.site(tag)?;
                }
                for (name, ty) in d
                    .fields
                    .iter_mut()
                    .chain(d.variants.iter_mut().flat_map(|(_, fs)| fs))
                {
                    binding.site(name)?;
                    binding.type_token(ty)?;
                }
                if let Some(e) = &mut d.contract {
                    binding.expr(e)?;
                }
                if !inst.calls.is_empty() || binding.used_types != inst.types.len() {
                    return Err("invalid composite assignments".into());
                }
                program.composites.push(d);
                continue;
            }
            let mut f = (*functions[&inst.declaration]).clone();
            binding.site(&mut f.name)?;
            f.name.text = &inst.symbol;
            for (p, ty) in &mut f.parameters {
                binding.site(p)?;
                binding.ty(ty)?;
            }
            binding.ty(&mut f.result)?;
            binding.block(&mut f.body)?;
            if binding.used_types != inst.types.len() || binding.used_calls != inst.calls.len() {
                return Err("unused instance assignment".into());
            }
            program.functions.push(f);
        }
        Ok(Concrete {
            program,
            sites,
            cost: cost.max(tokens.len()),
            span: cursor.max(self.source.len()),
        })
    }
}

struct Binding<'a, 'b> {
    offsets: Map<usize, usize>,
    instances: &'a [Instance],
    nominals: &'a [Instance],
    types: &'b Map<usize, &'a str>,
    inst: &'a Instance,
    used_types: usize,
    used_calls: usize,
}
impl<'a> Binding<'a, '_> {
    fn site(&self, t: &mut Token) -> Result<()> {
        t.offset = *self
            .offsets
            .get(&t.offset)
            .ok_or("missing instance origin")?;
        Ok(())
    }
    fn ty(&mut self, ty: &mut parser::SignatureType<'a>) -> Result<()> {
        if ty.inner.is_some() {
            return Err("unsupported instance type".into());
        }
        self.type_token(&mut ty.name)
    }
    fn type_token(&mut self, ty: &mut Token<'a>) -> Result<()> {
        let i = self
            .inst
            .types
            .binary_search_by_key(&ty.offset, |p| p.0)
            .map_err(|_| "missing concrete type")?;
        self.used_types += 1;
        ty.text = self.inst.types[i].1.name(self.types, self.nominals)?;
        self.site(ty)
    }
    fn expr(&mut self, e: &mut E<'a>) -> Result<()> {
        match e {
            E::Atom(t)
                if self
                    .inst
                    .types
                    .binary_search_by_key(&t.offset, |p| p.0)
                    .is_ok() =>
            {
                self.type_token(t)?
            }
            E::Atom(t) | E::Borrow(t, _) => self.site(t)?,
            E::Field(base, k) => {
                self.expr(base)?;
                self.site(k)?;
            }
            E::Construct(base, fields) => {
                self.expr(base)?;
                for (k, x) in fields {
                    self.site(k)?;
                    self.expr(x)?;
                }
            }
            E::Negate(op, x) => {
                self.site(op)?;
                self.expr(x)?;
            }
            E::Binary(op, x, y) => {
                self.site(op)?;
                self.expr(x)?;
                self.expr(y)?;
            }
            E::Call(None, t, xs) => {
                let i = self
                    .inst
                    .calls
                    .binary_search_by_key(&t.offset, |p| p.0)
                    .map_err(|_| "missing instance edge")?;
                let target = self
                    .instances
                    .get(self.inst.calls[i].1)
                    .ok_or("invalid instance edge")?;
                self.used_calls += 1;
                t.text = &target.symbol;
                self.site(t)?;
                for x in xs {
                    self.expr(x)?;
                }
            }
            _ => return Err("unsupported instance operation".into()),
        }
        Ok(())
    }
    fn exit(&mut self, e: &mut Exit<'a>) -> Result<()> {
        match e {
            Exit::Fallthrough(t) | Exit::ReturnUnit(t) | Exit::Unreachable(t) => self.site(t)?,
            Exit::Break { site, header } | Exit::Continue { site, header } => {
                self.site(site)?;
                self.site(header)?;
            }
            Exit::Return(x) => self.expr(x)?,
            Exit::If {
                name, op, yes, no, ..
            } => {
                self.site(name)?;
                self.site(op)?;
                self.block(yes)?;
                self.block(no)?;
            }
            Exit::When { condition, yes, no } => {
                self.expr(condition)?;
                self.block(yes)?;
                self.block(no)?;
            }
            _ => return Err("unsupported instance authority".into()),
        }
        Ok(())
    }
    fn block(&mut self, b: &mut Block<'a>) -> Result<()> {
        for s in &mut b.statements {
            match s {
                S::Bind {
                    name,
                    annotation,
                    value,
                    ..
                } => {
                    self.site(name)?;
                    if let Some(ty) = annotation {
                        self.ty(ty)?;
                    }
                    self.expr(value)?;
                }
                S::FieldSet(name, path, value) => {
                    self.site(name)?;
                    for k in path {
                        self.site(k)?;
                    }
                    self.expr(value)?;
                }
                S::Set { name, value } => {
                    self.site(name)?;
                    self.expr(value)?;
                }
                S::Branch { site, branch } => {
                    self.site(site)?;
                    self.exit(branch)?;
                }
                S::While {
                    site,
                    condition,
                    body,
                } => {
                    self.site(site)?;
                    self.expr(condition)?;
                    self.block(body)?;
                }
                _ => return Err("unsupported instance statement".into()),
            }
        }
        self.exit(&mut b.exit)
    }
}
