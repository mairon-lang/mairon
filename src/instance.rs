//! Concrete scalar instances. Declaration and use sites refer to the original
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

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub(crate) enum Scalar {
    Natural,
    Integer,
    Bool,
    Unit,
    Refinement(usize),
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Instance {
    pub declaration: usize,
    pub arguments: Vec<Scalar>,
    pub types: Vec<(usize, Scalar)>,
    pub calls: Vec<(usize, usize)>,
    // Private symbol for the existing scalar resolver. Never lexed or used
    // as a substitution key. Council checks it against the instance index.
    pub symbol: String,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct GenericEvidence {
    pub source: String,
    #[serde(rename = "typed_instances_v1")]
    pub typed_instances: Vec<Instance>,
}

pub(crate) struct Concrete<'a> {
    pub program: Program<'a>,
    pub sites: Map<usize, usize>,
    pub cost: usize,
    pub span: usize,
}

impl Scalar {
    pub fn name<'a>(self, types: &Map<usize, &'a str>) -> Result<&'a str> {
        Ok(match self {
            Self::Natural => "natural",
            Self::Integer => "integer",
            Self::Unit => "unit",
            Self::Bool => "bool",
            Self::Refinement(id) => *types.get(&id).ok_or("unknown refinement identity")?,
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
        let mut cost = tokens.len() - syntax.function_tokens.values().sum::<usize>();
        let mut types = Map::new();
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
        let defs: Map<_, _> = original
            .functions
            .iter()
            .map(|f| (f.name.offset, f))
            .collect();
        let mut count = 0;
        for inst in &self.typed_instances {
            let src = *defs
                .get(&inst.declaration)
                .ok_or("missing instance declaration")?;
            if !inst.arguments.is_empty() {
                count += 1;
            }
            let first = tokens.partition_point(|t| t.offset < inst.declaration);
            let part = &tokens[first..first + syntax.function_tokens[&inst.declaration]];
            let mut offsets = Map::new();
            for t in part {
                cost += 1;
                if cost > budget::TOKENS || count > MAX_SPECIALIZATIONS {
                    return Err("generic instance capacity exhausted".into());
                }
                sites.insert(cursor, t.offset);
                offsets.insert(t.offset, start + cursor);
                cursor += 1;
            }
            let mut f = src.clone();
            let mut binding = Binding {
                offsets,
                instances: &self.typed_instances,
                types: &types,
                inst,
                used_types: 0,
                used_calls: 0,
            };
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
        if ty.inner.is_some() || ty.borrow.is_some() {
            return Err("unsupported instance type".into());
        }
        let i = self
            .inst
            .types
            .binary_search_by_key(&ty.name.offset, |p| p.0)
            .map_err(|_| "missing concrete type")?;
        self.used_types += 1;
        ty.name.text = self.inst.types[i].1.name(self.types)?;
        self.site(&mut ty.name)
    }
    fn expr(&mut self, e: &mut E<'a>) -> Result<()> {
        match e {
            E::Atom(t) => self.site(t)?,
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
