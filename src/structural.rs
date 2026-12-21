//! Public structural witness. All sites and declaration keys are local to
//! one original module. Operations are ordered, including effects on locals.
//! The scalar adapter has no field lookup, contract search or layout policy.
use crate::{
    budget,
    lexer::{self, Token},
    parser::{self, Block, Exit, Expression as E, Program, SignatureType as Sig, Statement as S},
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap as Map;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize, Default)]
pub(crate) enum Term {
    #[default]
    Empty,
    Literal(String),
    Local(usize),
    Unit,
    Read(usize, usize),
    Call(usize, Vec<Term>),
    Import(String, String, Vec<Term>),
    Negative(Box<Term>),
    Binary(String, Box<Term>, Box<Term>),
}
impl From<&str> for Term {
    fn from(x: &str) -> Self {
        Self::Literal(x.into())
    }
}
impl Term {
    pub fn number(n: impl ToString) -> Self {
        Self::Literal(n.to_string())
    }
    pub fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }
    pub fn complex(&self) -> bool {
        match self {
            Self::Local(_) | Self::Literal(_) | Self::Empty => false,
            Self::Negative(x) => x.complex(),
            _ => true,
        }
    }
    pub fn binary(&self, op: &str, r: &Self) -> Self {
        Self::Binary(op.into(), Box::new(self.clone()), Box::new(r.clone()))
    }
    pub fn literal(&self) -> Option<&str> {
        if let Self::Literal(n) = self {
            Some(n)
        } else {
            None
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub(crate) enum Ty {
    Named(String),
    Tag(usize),
    Predicate(usize),
    Relation(String, String),
}
impl From<&str> for Ty {
    fn from(s: &str) -> Self {
        Self::Named(s.into())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) enum Op {
    DeclarationsOnly,
    Refinement(usize, String, Vec<(String, String)>),
    Unit,
    Contract(Ty, String, Vec<(String, String)>),
    Slot(usize, usize, Ty),
    Function(usize, bool, Ty, bool),
    Input(Term, Ty),
    Init(usize, usize),
    Project(usize, usize),
    Variant(usize, usize),
    Path(usize, Vec<usize>),
    At(usize),
    Bind(Term, bool, Option<Ty>, Term),
    Publish(Term, Ty, Term),
    Set(Term, Term),
    If(Term),
    Else,
    Loop(Term),
    End,
    Break,
    Continue,
    Return(Option<Term>),
}

#[derive(Default)]
pub(crate) struct Tape {
    pub ops: Vec<Op>,
    bytes: usize,
    pub exhausted: bool,
}
impl Tape {
    pub fn push(&mut self, op: Op) {
        if self.exhausted {
            return;
        }
        self.bytes += serde_json::to_vec(&op).map_or(budget::SOURCE_BYTES, |b| b.len() + 1);
        if self.bytes >= budget::SOURCE_BYTES || self.ops.len() >= budget::TOKENS {
            self.exhausted = true;
            return;
        }
        self.ops.push(op)
    }
}

// Intern opaque keys only at the boundary with the scalar resolver. The
// strings cannot occur in user identifiers. Nothing decodes their spelling.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Key {
    Local(usize),
    Type(Ty),
    Slot(usize, usize),
    Unit,
}
#[derive(Default)]
pub(crate) struct Symbols(Map<Key, String>);
impl Symbols {
    // Diagnostics are the only boundary where private symbols need a
    // human spelling. Look them up, without interpreting a name pattern.
    pub fn describe(&self, message: &str, origin: Option<&str>) -> String {
        let private: std::collections::BTreeSet<_> = self.0.values().map(String::as_str).collect();
        message
            .split('\'')
            .enumerate()
            .map(|(i, part)| {
                if i % 2 == 1 && private.contains(part) {
                    origin.unwrap_or("composite value")
                } else {
                    part
                }
            })
            .collect::<Vec<_>>()
            .join("'")
    }
    pub fn slot(&self, owner: usize, index: usize) -> Option<&str> {
        self.0.get(&Key::Slot(owner, index)).map(String::as_str)
    }
    pub fn new(ops: &[Op]) -> Self {
        let mut map = Map::new();
        for op in ops {
            let key = match op {
                Op::Bind(Term::Local(i), ..)
                | Op::Input(Term::Local(i), _)
                | Op::Publish(Term::Local(i), ..) => Key::Local(*i),
                Op::Unit => Key::Unit,
                Op::Contract(t, ..) => Key::Type(t.clone()),
                Op::Slot(f, i, _) => Key::Slot(*f, *i),
                _ => continue,
            };
            let n = map.len();
            map.entry(key).or_insert_with(|| format!("@{n}"));
        }
        Self(map)
    }
}
type Result<T> = std::result::Result<T, String>;
pub(crate) struct View<'a> {
    pub program: Program<'a>,
    pub origins: Map<usize, usize>,
    pub cost: usize,
}

struct Adapter<'a, 'b> {
    symbols: &'a Symbols,
    ops: &'a [Op],
    names: Map<usize, &'a str>,
    start: usize,
    next: usize,
    origin: usize,
    origins: Map<usize, usize>,
    remaining: &'b mut usize,
}
impl<'a> Adapter<'a, '_> {
    fn token(&mut self, text: &'a str, kind: &'static str) -> Result<Token<'a>> {
        *self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or("structural coordinate capacity exhausted")?;
        self.origins.insert(self.next, self.origin);
        let offset = self.next + self.start;
        self.next += 1;
        Ok(Token {
            text,
            offset,
            kind,
            width: 1,
        })
    }
    fn symbol(&self, k: Key) -> Result<&'a str> {
        self.symbols
            .0
            .get(&k)
            .map(String::as_str)
            .ok_or("unbound administrative identity".into())
    }
    fn name(&self, id: usize) -> Result<&'a str> {
        self.names
            .get(&id)
            .copied()
            .ok_or("unknown function declaration".into())
    }
    fn ident(&mut self, s: &'a str) -> Result<Token<'a>> {
        self.token(s, "identifier")
    }
    fn local(&mut self, t: &Term) -> Result<Token<'a>> {
        let Term::Local(i) = t else {
            return Err("expected local identity".into());
        };
        self.ident(self.symbol(Key::Local(*i))?)
    }
    fn ty(&mut self, t: &'a Ty) -> Result<Sig<'a>> {
        let name = match t {
            Ty::Named(s) => s.as_str(),
            _ => self.symbol(Key::Type(t.clone()))?,
        };
        Ok(Sig {
            name: self.ident(name)?,
            inner: None,
            borrow: None,
        })
    }
    fn expr(&mut self, t: &'a Term, depth: usize) -> Result<E<'a>> {
        if depth >= 64 {
            return Err("structural expression depth exceeded".into());
        }
        let d = depth + 1;
        Ok(match t {
            Term::Local(_) => E::Atom(self.local(t)?),
            Term::Empty => return Err("empty scalar operand".into()),
            Term::Literal(n) => {
                if let Some(s) = n.strip_prefix('-') {
                    E::Negate(
                        self.token("-", "symbol")?,
                        Box::new(E::Atom(self.token(s, "number")?)),
                    )
                } else {
                    E::Atom(self.token(
                        n,
                        if matches!(n.as_str(), "true" | "false") {
                            "keyword"
                        } else {
                            "number"
                        },
                    )?)
                }
            }
            Term::Negative(x) => E::Negate(self.token("-", "symbol")?, Box::new(self.expr(x, d)?)),
            Term::Binary(op, l, r) => {
                let a = self.expr(l, d)?;
                E::Binary(
                    self.token(op, "symbol")?,
                    Box::new(a),
                    Box::new(self.expr(r, d)?),
                )
            }
            Term::Read(f, i) => E::Call(None, self.ident(self.symbol(Key::Slot(*f, *i))?)?, vec![]),
            Term::Unit => E::Call(None, self.ident(self.symbol(Key::Unit)?)?, vec![]),
            Term::Call(f, args) => E::Call(
                None,
                self.ident(self.name(*f)?)?,
                args.iter()
                    .map(|x| self.expr(x, d))
                    .collect::<Result<_>>()?,
            ),
            Term::Import(m, n, args) => E::Call(
                Some(self.ident(m)?),
                self.ident(n)?,
                args.iter()
                    .map(|x| self.expr(x, d))
                    .collect::<Result<_>>()?,
            ),
        })
    }
    fn take(&mut self) -> Result<&'a Op> {
        let (op, rest) = self.ops.split_first().ok_or("truncated operation block")?;
        self.ops = rest;
        Ok(op)
    }
    fn block(&mut self, depth: usize, header: Option<Token<'a>>) -> Result<Block<'a>> {
        if depth >= 64 {
            return Err("structural block depth exceeded".into());
        }
        let mut statements = vec![];
        let exit = loop {
            match self.take()? {
                Op::At(s)
                | Op::Init(s, _)
                | Op::Path(s, _)
                | Op::Variant(s, _)
                | Op::Project(s, _) => self.origin = *s,
                Op::Bind(t, m, ty, v) => statements.push(S::Bind {
                    name: self.local(t)?,
                    mutable: *m,
                    annotation: ty.as_ref().map(|x| self.ty(x)).transpose()?,
                    value: self.expr(v, 0)?,
                }),
                Op::Publish(t, ty, v) => statements.push(S::Bind {
                    name: self.local(t)?,
                    mutable: false,
                    annotation: Some(self.ty(ty)?),
                    value: self.expr(v, 0)?,
                }),
                Op::Set(t, v) => statements.push(S::Set {
                    name: self.local(t)?,
                    value: self.expr(v, 0)?,
                }),
                Op::Loop(t) => {
                    let site = self.token("while", "keyword")?;
                    let condition = self.expr(t, 0)?;
                    let body = Box::new(self.block(depth + 1, Some(site))?);
                    let diverges = matches!(t,Term::Literal(n) if n=="true")
                        && matches!(body.exit, Exit::Fallthrough(_))
                        && !body.statements.iter().any(
                            |s| matches!(s,S::Branch{branch,..} if branch.transfers_to(site,false)),
                        );
                    statements.push(S::While {
                        site,
                        condition,
                        body,
                    });
                    if diverges && matches!(self.ops.first(), Some(Op::End | Op::Else)) {
                        break Exit::Unreachable(site);
                    }
                }
                Op::If(t) => {
                    let site = self.token("if", "keyword")?;
                    let condition = self.expr(t, 0)?;
                    let yes = Box::new(self.block(depth + 1, header)?);
                    let no = if matches!(self.ops.first(), Some(Op::Else)) {
                        self.take()?;
                        Box::new(self.block(depth + 1, header)?)
                    } else {
                        Box::new(Block {
                            statements: vec![],
                            exit: Exit::Fallthrough(site),
                        })
                    };
                    let terminal = !matches!(yes.exit, Exit::Fallthrough(_))
                        && !matches!(no.exit, Exit::Fallthrough(_));
                    let branch = parser::conditional(condition, yes, no).map_err(|e| e.2.text)?;
                    if terminal && matches!(self.ops.first(), Some(Op::End | Op::Else)) {
                        break branch;
                    }
                    statements.push(S::Branch {
                        site,
                        branch: Box::new(branch),
                    });
                }
                Op::End => {
                    return Ok(Block {
                        statements,
                        exit: Exit::Fallthrough(self.token("}", "symbol")?),
                    })
                }
                Op::Return(Some(x)) => break Exit::Return(self.expr(x, 0)?),
                Op::Return(None) => break Exit::ReturnUnit(self.token("return", "keyword")?),
                Op::Continue => {
                    break Exit::Continue {
                        site: self.token("continue", "keyword")?,
                        header: header.ok_or("missing loop")?,
                    }
                }
                Op::Break => {
                    break Exit::Break {
                        site: self.token("break", "keyword")?,
                        header: header.ok_or("missing loop")?,
                    }
                }
                _ => return Err("unexpected structural operation".into()),
            }
        };
        if !matches!(self.take()?, Op::End) {
            return Err("operations after terminal edge".into());
        }
        Ok(Block { statements, exit })
    }
}
// The resolver sees administrative declarations in a disjoint site range.
// Ordinary operations keep all original tokens, including authority markers.
pub(crate) fn materialize<'a>(
    source: &'a str,
    ops: &'a [Op],
    symbols: &'a Symbols,
    start: usize,
) -> Result<View<'a>> {
    if source.len() > budget::SOURCE_BYTES
        || start > budget::SOURCE_BYTES
        || ops.len() > budget::TOKENS
    {
        return Err("structural capacity exceeded".into());
    }
    let mut tokens = lexer::lex(source).map_err(|e| e.2.text)?;
    let count = tokens.len();
    for t in &mut tokens {
        t.offset += start;
    }
    let program = parser::parse(tokens, start + source.len()).map_err(|e| e.2.text)?;
    adapt(program, source.len(), count, ops, symbols, start)
}
pub(crate) fn adapt<'a>(
    program: parser::Program<'a>,
    span: usize,
    count: usize,
    ops: &'a [Op],
    symbols: &'a Symbols,
    start: usize,
) -> Result<View<'a>> {
    adapt_from(program, span, count, ops, symbols, start, start)
}

pub(crate) fn adapt_from<'a>(
    mut program: parser::Program<'a>,
    span: usize,
    count: usize,
    ops: &'a [Op],
    symbols: &'a Symbols,
    source_start: usize,
    start: usize,
) -> Result<View<'a>> {
    if span > budget::SOURCE_BYTES || start > budget::SOURCE_BYTES || ops.len() > budget::TOKENS {
        return Err("structural capacity exceeded".into());
    }
    let mut remaining = budget::TOKENS
        .checked_sub(count)
        .ok_or("structural syntax capacity exceeded")?;
    program.composites.clear();
    if source_start != start {
        // Only fully lowered local programs may move. Refinements are the
        // only original declarations retained in the resulting scalar view.
        if source_start != 0
            || !program.imports.is_empty()
            || !program.resources.is_empty()
            || !program.products.is_empty()
            || matches!(ops.first(), Some(Op::DeclarationsOnly))
        {
            return Err("invalid structural relocation".into());
        }
        for r in &mut program.types {
            for token in std::iter::once(&mut r.name)
                .chain([&mut r.base])
                .chain(r.conditions.iter_mut().map(|(op, _)| op))
            {
                token.offset += start;
            }
        }
    }
    if matches!(ops.first(), Some(Op::DeclarationsOnly)) {
        return Ok(View {
            program,
            origins: Map::new(),
            cost: count,
        });
    }
    let names = program
        .functions
        .iter()
        .map(|f| (f.name.offset - source_start, f.name.text))
        .collect();
    let mut a = Adapter {
        symbols,
        ops,
        names,
        start,
        next: span,
        origin: 0,
        origins: Map::new(),
        remaining: &mut remaining,
    };
    let mut funcs = vec![];
    let mut slots: Map<usize, Vec<usize>> = Map::new();
    let mut selected = std::collections::BTreeSet::new();
    while !a.ops.is_empty() {
        let op = a.take()?;
        match op {
            Op::Refinement(..) => {}
            Op::Contract(t, base, conditions) => {
                let name = a.ty(t)?.name;
                let base = a.ident(base)?;
                let mut rules = vec![];
                for (cmp, n) in conditions {
                    rules.push((
                        a.token(cmp, "symbol")?,
                        n.parse().map_err(|_| "invalid bound")?,
                    ));
                }
                program.types.push(parser::Refinement {
                    name,
                    base,
                    conditions: rules,
                });
            }
            Op::Unit | Op::Slot(..) => {
                let (name, result, body) = if let Op::Slot(f, i, ty) = op {
                    a.origin = *f;
                    let name = a.ident(a.symbol(Key::Slot(*f, *i))?)?;
                    slots.entry(*f).or_default().push(name.offset);
                    let result = a.ty(ty)?;
                    // Bottom signatures are proof-only. The checked slot table
                    // redirects every read to the preceding completed call.
                    let site = a.token("while", "keyword")?;
                    let body = Block {
                        statements: vec![],
                        exit: Exit::Fallthrough(a.token("}", "symbol")?),
                    };
                    let condition = E::Atom(a.token("true", "keyword")?);
                    (
                        name,
                        result,
                        Block {
                            statements: vec![S::While {
                                site,
                                condition,
                                body: Box::new(body),
                            }],
                            exit: Exit::Unreachable(site),
                        },
                    )
                } else {
                    (
                        a.ident(a.symbol(Key::Unit)?)?,
                        Sig {
                            name: a.ident("unit")?,
                            inner: None,
                            borrow: None,
                        },
                        Block {
                            statements: vec![],
                            exit: Exit::ReturnUnit(a.token("return", "keyword")?),
                        },
                    )
                };
                funcs.push(parser::Function {
                    name,
                    public: false,
                    parameters: vec![],
                    result,
                    effects: vec![],
                    body,
                });
            }
            Op::Function(id, public, ty, product) => {
                a.origin = *id;
                selected.insert(*id);
                let name = a.ident(a.name(*id)?)?;
                let mut parameters = vec![];
                while let Some(Op::Input(t, ty)) = a.ops.first() {
                    parameters.push((a.local(t)?, a.ty(ty)?));
                    a.take()?;
                }
                let result = a.ty(ty)?;
                if *product {
                    program
                        .products
                        .push((name.offset, slots.remove(id).unwrap_or_default()));
                }
                let body = a.block(0, None)?;
                funcs.push(parser::Function {
                    name,
                    public: *public,
                    parameters,
                    result,
                    effects: vec![],
                    body,
                });
            }
            _ => return Err("unexpected structural declaration".into()),
        }
    }
    if !slots.is_empty() {
        return Err("orphan result coordinate".into());
    }
    for f in program.functions {
        if !selected.contains(&(f.name.offset - source_start)) {
            if source_start != start {
                return Err("unlowered function in relocated module".into());
            }
            funcs.push(f);
        }
    }
    program.functions = funcs;
    let origins = a.origins;
    Ok(View {
        program,
        origins,
        cost: budget::TOKENS - remaining,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn repeated_keys_never_alias_the_next_private_symbol() {
        let slot = Op::Slot(7, 0, "natural".into());
        let local = Op::Input(Term::Local(7), "natural".into());
        let first = Symbols::new(std::slice::from_ref(&slot));
        let all = Symbols::new(&[
            slot.clone(),
            slot,
            local.clone(),
            local,
            Op::Unit,
            Op::Unit,
            Op::Slot(7, 1, "natural".into()),
        ]);
        assert_eq!(all.slot(7, 0), first.slot(7, 0));
        assert_eq!(all.0.len(), 4);
        assert_eq!(
            all.0
                .values()
                .collect::<std::collections::BTreeSet<_>>()
                .len(),
            4
        );
    }

    #[test]
    fn structural_limits_are_sticky_and_independent() {
        let mut tape = Tape::default();
        for _ in 0..budget::TOKENS {
            tape.push(Op::End);
        }
        assert!(!tape.exhausted);
        tape.push(Op::End);
        assert!(tape.exhausted);
        assert_eq!(tape.ops.len(), budget::TOKENS);
        let mut tape = Tape::default();
        tape.push(Op::Return(Some(Term::Literal(
            "1".repeat(budget::SOURCE_BYTES),
        ))));
        tape.push(Op::End);
        assert!(tape.exhausted && tape.ops.is_empty());
    }
}
