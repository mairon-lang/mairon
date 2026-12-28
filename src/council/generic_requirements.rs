//! Declaration proof checker. Rebind the original tree and consume each
//! scoped obligation exactly once per context. This code has no access to
//! Forge's type table, work list, resolver or generated instance names.
use crate::{
    check::native::{eval_arithmetic, eval_negate, Arithmetic, Bounds, Comparison, IntRep},
    instance::{
        ArrayArgument, ArrayInstance, ConcreteType, GenericEvidence, Requirements, Rule as R,
    },
    lexer::Token,
    parser::{
        Block, BorrowKind, Composite, Exit, Expression as E, Function, Program, Statement as S,
        Templates,
    },
    Diagnostic,
};
use std::collections::{BTreeMap as Map, BTreeSet as Set, VecDeque};

type Result<T> = std::result::Result<T, Diagnostic>;
type Site = usize;
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Ty {
    Formal(Site),
    Resource(Site),
    Loan(usize, bool),
    Number(bool, Option<Site>),
    // A nonnegative result can still require integer because of an operand.
    Literal(i128, u8),
    Numeric,
    Bool,
    Unit,
    // Original declaration and interned vector of ordered arguments.
    App(Site, usize),
    Array(u128, usize),
    // A dependent projection needs a concrete shape. It remains mandatory
    // in the operation stream and the concrete correspondence pass.
    Dependent,
}
const NAT: u8 = 1;
const INT: u8 = 16;
const NUM: u8 = NAT | INT;
const BOOL: u8 = 2;
const UNIT: u8 = 4;
const PRODUCT: u8 = 8;
const RESOURCE: u8 = 32;
const LOAN: u8 = 64;
const PUBLIC: u8 = NUM | BOOL | UNIT | PRODUCT;
impl Ty {
    fn constant(t: Token, value: Option<i128>, families: u8) -> Result<Self> {
        let n = value.ok_or_else(|| {
            t.property(
                "F1502",
                "resource-limit",
                "constant arithmetic exceeds compiler evaluation capacity",
            )
        })?;
        if IntRep::for_bounds(Bounds::singleton(n)).is_none() {
            return Err(t.error("constant exceeds supported 64-bit native integer representation"));
        }
        if n < 0 && families == NAT {
            return Err(t.error("constant arithmetic is below zero for natural"));
        }
        Ok(Self::Literal(n, if n < 0 { INT } else { families }))
    }

    fn without_value(self) -> Self {
        match self {
            Self::Literal(_, INT) => Self::Number(true, None),
            Self::Literal(_, NAT) => Self::Number(false, None),
            Self::Literal(..) => Self::Numeric,
            other => other,
        }
    }

    fn class(self) -> u8 {
        match self {
            Self::Number(false, _) => NAT,
            Self::Number(true, _) => INT,
            Self::Literal(_, families) => families,
            Self::Numeric => NUM,
            Self::Bool => BOOL,
            Self::Unit => UNIT,
            Self::App(..) | Self::Array(..) => PRODUCT,
            Self::Resource(_) => RESOURCE,
            Self::Loan(..) => LOAN,
            Self::Formal(_) | Self::Dependent => PUBLIC | RESOURCE,
        }
    }
}
#[derive(Clone, Copy)]
struct Binding {
    site: Site,
    ty: Ty,
    constant: Option<i128>,
    mutable: bool,
}
type Scope<'a> = Map<&'a str, Binding>;

// Substitution uses the declared type. Arithmetic can independently use a
// proven value, even before a formal parameter's numerical family is known.
#[derive(Clone, Copy)]
struct Value {
    ty: Ty,
    constant: Option<i128>,
}
impl From<Ty> for Value {
    fn from(ty: Ty) -> Self {
        let constant = match ty {
            Ty::Literal(n, _) => Some(n),
            _ => None,
        };
        Self { ty, constant }
    }
}
impl Value {
    // Folding a typed operand supplies a value, not a polymorphic literal.
    // In particular a caller's input must never enter a substitution key.
    fn folded(ty: Ty, literal: Ty) -> Self {
        let mut result = Self::from(literal);
        if !matches!(ty, Ty::Literal(..)) {
            result.ty = ty;
        }
        result
    }
}
struct Context<'a> {
    owner: Token<'a>,
    args: Vec<Ty>,
    inputs: Vec<Option<i128>>,
    trace: Vec<Token<'a>>,
}
// Consume operations and ownership effects in source order. A nested call
// whose result still needs context waits for all its siblings' identities.
struct Invocation<'a, 'p> {
    site: Token<'a>,
    function: &'p Function<'a>,
    args: Vec<Option<Ty>>,
    output: Option<usize>,
    values: Vec<Value>,
    pending: Vec<(usize, Self)>,
    entry_path: bool,
}
struct Kernel<'a, 'p> {
    arrays: Option<&'p crate::parser::arrays::Syntax<'a>>,
    syntax: &'p Templates<'a>,
    functions: Map<&'a str, &'p Function<'a>>,
    composites: Map<Site, &'p Composite<'a>>,
    names: Map<&'a str, Site>,
    refinements: Map<Site, &'p crate::parser::Refinement<'a>>,
    resources: Map<&'a str, Site>,
    records: Map<Site, &'p Requirements>,
    vectors: Vec<Vec<Ty>>,
    keys: Map<Vec<Ty>, usize>,
    queue: VecDeque<Context<'a>>,
    active: Vec<Token<'a>>,
    visited: Set<(Site, usize, Vec<Option<i128>>)>,
    restrictions: Map<Site, u8>,
    representatives: Map<Site, Site>,
    resource_identities: Map<Site, Site>,
    depths: Vec<usize>,
    remaining: usize,
}
// The evidence stream is independent of substitution. Concrete variant
// facts may further narrow completion without changing that stream.
#[derive(Clone, Copy)]
struct Continuation {
    structural: bool,
    possible: bool,
}
impl Continuation {
    fn both(live: bool) -> Self {
        Self {
            structural: live,
            possible: live,
        }
    }
    fn sequence(&mut self, next: Self) {
        self.structural &= next.structural;
        self.possible &= next.possible;
    }
}
struct Proof<'a, 'p, 'k> {
    db: &'k mut Kernel<'a, 'p>,
    context: Context<'a>,
    entry_path: bool,
    consumed: Set<Site>,
    loans: Vec<(Site, bool)>,
    rest: &'p [(Site, R)],
    result: Ty,
    paths: Map<Site, Vec<Site>>,
    facts: Map<Vec<Site>, Set<Site>>,
    qualifiers: Map<Site, (Site, Site)>,
    tests: Set<Site>,
}
fn limit(t: Token) -> Diagnostic {
    t.property(
        "F1502",
        "resource-limit",
        "generic requirement replay capacity exhausted",
    )
}
impl<'a, 'p> Kernel<'a, 'p> {
    fn charge(&mut self, t: Token, n: usize) -> Result<()> {
        self.remaining = self.remaining.checked_sub(n).ok_or_else(|| limit(t))?;
        Ok(())
    }
    fn intern(&mut self, t: Token, xs: Vec<Ty>) -> Result<usize> {
        self.charge(t, 1 + xs.len())?;
        let depth = xs
            .iter()
            .filter_map(|ty| {
                if let Ty::App(_, i) | Ty::Array(_, i) = ty {
                    Some(self.depths[*i] + 1)
                } else {
                    None
                }
            })
            .max()
            .unwrap_or(0);
        if depth >= 64 {
            return Err(limit(t));
        }
        Ok(*self.keys.entry(xs.clone()).or_insert_with(|| {
            self.depths.push(depth);
            let i = self.vectors.len();
            self.vectors.push(xs);
            i
        }))
    }
    fn params(&self, d: Site) -> &'p [Token<'a>] {
        self.syntax.parameters.get(&d).map_or(&[], Vec::as_slice)
    }
    fn children(&self, t: Token) -> &'p [Token<'a>] {
        self.syntax
            .arguments
            .get(&t.offset)
            .map_or(&[], Vec::as_slice)
    }
    fn ty(&mut self, t: Token, owner: Site, subst: &[Ty]) -> Result<Ty> {
        self.charge(t, 1)?;
        let children = self.children(t);
        if let Some(n) = self.syntax.dimensions.get(&t.offset) {
            let [element] = children else {
                return Err(t.error("invalid array type"));
            };
            let child = self.ty(*element, owner, subst)?;
            self.require(*element, child, NUM | BOOL | PRODUCT, "array element")?;
            return Ok(Ty::Array(
                n.text.parse().map_err(|_| limit(*n))?,
                self.intern(t, vec![child])?,
            ));
        }
        if children.is_empty() {
            if let Some(i) = self.params(owner).iter().position(|p| p.text == t.text) {
                return subst
                    .get(i)
                    .copied()
                    .ok_or_else(|| t.error("missing type substitution"));
            }
            if let Some(&d) = self.resources.get(t.text) {
                return Ok(Ty::Resource(d));
            }
            match t.text {
                "bool" => return Ok(Ty::Bool),
                "unit" => return Ok(Ty::Unit),
                "natural" | "integer" => return Ok(Ty::Number(t.text == "integer", None)),
                _ => (),
            }
        }
        let d = *self
            .names
            .get(t.text)
            .ok_or_else(|| t.error(format!("unknown or protected type '{}'", t.text)))?;
        if self.params(d).len() != children.len() {
            return Err(t.error("wrong generic argument count"));
        }
        if let Some(r) = self.refinements.get(&d) {
            return Ok(Ty::Number(r.base.text == "integer", Some(d)));
        }
        let mut xs = vec![];
        for &c in children {
            xs.push(self.ty(c, owner, subst)?);
        }
        let key = self.intern(t, xs.clone())?;
        // A type use imports the field and predicate requirements even if
        // its enclosing function has no executable application.
        if !self.active.is_empty() && !xs.is_empty() && !self.visited.contains(&(d, key, vec![])) {
            let chain = self.active.clone();
            self.enqueue(self.composites[&d].name, xs, &chain)?;
        }
        Ok(Ty::App(d, key))
    }
    // Bind concrete contexts using only the supplied identities. Generic
    // replay separately checks these edges and arguments against every call.
    fn aggregate_argument(
        &mut self,
        t: Token<'a>,
        arg: &ArrayArgument,
        depth: usize,
    ) -> Result<Ty> {
        let rank = depth
            .checked_add(arg.dimensions.len())
            .filter(|&n| n < 64)
            .ok_or_else(|| limit(t))?;
        self.charge(t, 1 + arg.dimensions.len())?;
        let mut ty = match arg.leaf {
            ConcreteType::Natural => Ty::Number(false, None),
            ConcreteType::Integer => Ty::Number(true, None),
            ConcreteType::Bool => Ty::Bool,
            ConcreteType::Refinement(d) => {
                let r = self
                    .refinements
                    .get(&d)
                    .ok_or_else(|| t.error("unknown nominal refinement"))?;
                Ty::Number(r.base.text == "integer", Some(d))
            }
            ConcreteType::Composite(d) => {
                let owner = self
                    .composites
                    .get(&d)
                    .ok_or_else(|| t.error("unknown nominal type"))?
                    .name;
                if self.params(d).len() != arg.arguments.len() {
                    return Err(t.error("incorrect nominal argument count"));
                }
                let mut xs = vec![];
                for x in &arg.arguments {
                    xs.push(self.aggregate_argument(t, x, rank + 1)?);
                }
                let key = self.intern(t, xs.clone())?;
                if !xs.is_empty() {
                    self.enqueue(owner, xs, &[])?;
                }
                Ty::App(d, key)
            }
            _ => return Err(t.error("unsupported concrete array argument")),
        };
        if !matches!(ty, Ty::App(..)) && !arg.arguments.is_empty() {
            return Err(t.error("unexpected type arguments"));
        }
        for &n in arg.dimensions.iter().rev() {
            ty = Ty::Array(n, self.intern(t, vec![ty])?);
        }
        Ok(ty)
    }
    fn instances(&mut self, g: &GenericEvidence) -> Result<()> {
        let invalid = || Diagnostic(0, 1, "invalid requirement instance identity".into());
        let refinements = &self.refinements.clone();
        let convert = |xs: &[ConcreteType], nominals: &[Ty]| -> Result<Vec<Ty>> {
            xs.iter()
                .map(|arg| {
                    Ok(match *arg {
                        ConcreteType::Bool => Ty::Bool,
                        ConcreteType::Unit => Ty::Unit,
                        ConcreteType::Resource(d) => Ty::Resource(d),
                        ConcreteType::Natural => Ty::Number(false, None),
                        ConcreteType::Integer => Ty::Number(true, None),
                        ConcreteType::Refinement(d) => Ty::Number(
                            refinements.get(&d).ok_or_else(invalid)?.base.text == "integer",
                            Some(d),
                        ),
                        ConcreteType::Composite(i) => *nominals.get(i).ok_or_else(invalid)?,
                    })
                })
                .collect()
        };
        let mut nominals = vec![];
        for c in &g.nominals {
            let t = self
                .composites
                .get(&c.declaration)
                .ok_or_else(invalid)?
                .name;
            let args = convert(&c.arguments, &nominals)?;
            if self.params(t.offset).len() != args.len() {
                return Err(invalid());
            }
            nominals.push(Ty::App(t.offset, self.intern(t, args.clone())?));
            if !args.is_empty() {
                self.enqueue(t, args, &[])?;
            }
        }
        let names: Map<_, _> = self
            .functions
            .values()
            .map(|f| (f.name.offset, f.name))
            .collect();
        let mut reached = Set::new();
        let mut todo = VecDeque::new();
        for (i, f) in g.typed_instances.iter().enumerate() {
            if self.params(f.declaration).is_empty() {
                reached.insert(i);
                todo.push_back((i, vec![]));
            }
        }
        while let Some((i, mut chain)) = todo.pop_front() {
            let f = g.typed_instances.get(i).ok_or_else(invalid)?;
            let t = *names.get(&f.declaration).ok_or_else(invalid)?;
            let args = convert(&f.arguments, &nominals)?;
            if args.len() != self.params(f.declaration).len() {
                return Err(invalid());
            }
            if !args.is_empty() {
                self.enqueue(t, args, &chain)?;
            }
            if chain.len() < 64 {
                chain.push(t);
            }
            self.charge(t, f.calls.len())?;
            for &(_, target) in &f.calls {
                if reached.insert(target) {
                    todo.push_back((target, chain.clone()));
                }
            }
        }
        if reached.len() != g.typed_instances.len() {
            return Err(invalid());
        }
        Ok(())
    }
    fn enqueue(&mut self, owner: Token<'a>, args: Vec<Ty>, trace: &[Token<'a>]) -> Result<()> {
        self.enqueue_call(owner, args, trace, &[])
    }

    fn enqueue_call(
        &mut self,
        owner: Token<'a>,
        args: Vec<Ty>,
        trace: &[Token<'a>],
        values: &[Value],
    ) -> Result<()> {
        if trace.len() >= 64 {
            return Err(limit(owner));
        }
        if !self.composites.contains_key(&owner.offset)
            && trace.iter().any(|t| t.offset == owner.offset)
        {
            return Err(owner.error("recursive generic call graph"));
        }
        let key = self.intern(owner, args.clone())?;
        let established = values.iter().any(|v| v.constant.is_some());
        if established {
            self.charge(owner, values.len() + args.len())?;
        }
        // Always replay the unrestricted substitution. A call with established
        // arguments adds obligations, never a new type or native instance.
        let mut schedule = |inputs: Vec<Option<i128>>| {
            if !self.visited.insert((owner.offset, key, inputs.clone())) {
                return;
            }
            let mut trace = trace.to_vec();
            trace.push(owner);
            self.queue.push_back(Context {
                owner,
                args: args.clone(),
                inputs,
                trace,
            });
        };
        schedule(vec![]);
        if established {
            schedule(values.iter().map(|v| v.constant).collect());
        }
        Ok(())
    }
    // Compatibility can link different binders through a call or nested
    // application. Intersect their permitted families at the common root.
    fn representative(&mut self, mut id: Site) -> Site {
        while let Some(&next) = self.representatives.get(&id) {
            if let Some(&parent) = self.representatives.get(&next) {
                self.representatives.insert(id, parent);
            }
            id = next;
        }
        id
    }
    fn require(&mut self, t: Token, ty: Ty, classes: u8, operation: &str) -> Result<()> {
        let mut allowed = ty.class() & classes;
        if let Ty::Formal(i) = ty {
            let root = self.representative(i);
            let entry = self.restrictions.entry(root).or_insert(ty.class());
            *entry &= classes;
            allowed = *entry;
        }
        if allowed == 0 {
            return Err(t.property(
                "F1503",
                "generic-requirement",
                format!(
                    "unsatisfied {operation} requirement for {}",
                    match ty {
                        Ty::Number(_, Some(d)) => self.refinements[&d].name.text,
                        Ty::Number(true, _) => "integer",
                        Ty::Number(false, _) => "natural",
                        Ty::Literal(..) | Ty::Numeric => "numerical literal",
                        Ty::Bool => "bool",
                        Ty::Unit => "unit",
                        Ty::Resource(_) => "linear resource",
                        Ty::Loan(..) => "borrowed reference",
                        Ty::App(d, _) => self.composites[&d].name.text,
                        Ty::Array(..) => "array",
                        _ => "type parameter with incompatible requirements",
                    }
                ),
            ));
        }
        Ok(())
    }
    fn identify_resource(&mut self, t: Token, root: Site, declaration: Site) -> Result<()> {
        if *self.resource_identities.entry(root).or_insert(declaration) != declaration {
            return Err(t.error("resource identity mismatch"));
        }
        Ok(())
    }
    // Inference has no target for a numerical conversion. Keep every known
    // coordinate, even when an earlier element contained a formal parameter.
    fn inferred_element(&mut self, t: Token, a: Ty, b: Ty) -> Result<Ty> {
        if a == b {
            return Ok(a);
        }
        match (a, b) {
            (Ty::Number(..), Ty::Number(..)) => Err(t.error("incompatible array element identity")),
            (Ty::Array(m, i), Ty::Array(n, j)) if m == n => {
                let child = self.inferred_element(t, self.vectors[i][0], self.vectors[j][0])?;
                Ok(Ty::Array(m, self.intern(t, vec![child])?))
            }
            (Ty::App(d, i), Ty::App(e, j)) if d == e => {
                let n = self.vectors[i].len();
                self.charge(t, n)?;
                let mut args = Vec::with_capacity(n);
                for k in 0..n {
                    args.push(self.inferred_element(t, self.vectors[i][k], self.vectors[j][k])?);
                }
                Ok(Ty::App(d, self.intern(t, args)?))
            }
            _ => {
                self.compatible(t, a, b)?;
                Ok(match (a, b) {
                    (_, Ty::Dependent) => a,
                    (Ty::Dependent | Ty::Formal(_) | Ty::Numeric, _) => b,
                    _ => a,
                })
            }
        }
    }
    fn compatible(&mut self, t: Token, a: Ty, b: Ty) -> Result<()> {
        if let (Ty::Formal(i), Ty::Formal(j)) = (a, b) {
            let (x, y) = (self.representative(i), self.representative(j));
            if x != y {
                let allowed = self.restrictions.get(&x).copied().unwrap_or(a.class());
                self.require(t, b, allowed, "related parameter")?;
                if let Some(declaration) = self.resource_identities.remove(&x) {
                    self.identify_resource(t, y, declaration)?;
                }
                self.representatives.insert(x, y);
            }
        }
        if matches!((a,b),(Ty::Number(x,_),Ty::Number(y,_)) if x!=y) {
            return Err(t.error("cannot mix numerical families in a generic expression"));
        }
        self.require(t, a, b.class(), "type compatibility")?;
        self.require(t, b, a.class(), "type compatibility")?;
        match (a, b) {
            (Ty::Formal(i), Ty::Resource(d)) | (Ty::Resource(d), Ty::Formal(i)) => {
                let root = self.representative(i);
                self.identify_resource(t, root, d)?;
            }
            (Ty::Resource(x), Ty::Resource(y)) if x != y => {
                return Err(t.error("resource identity mismatch"))
            }
            (Ty::Loan(..), Ty::Loan(..)) if a != b => return Err(t.error("loan identity mismatch")),
            (Ty::Literal(n, _), Ty::Number(s, r)) | (Ty::Number(s, r), Ty::Literal(n, _)) => {
                if !s && n < 0 {
                    return Err(t.error("negative literal cannot satisfy natural"));
                }
                if let Some(d) = r {
                    // A singleton can be checked even against a one-sided contract.
                    let conditions = &self.refinements[&d].conditions;
                    self.charge(t, conditions.len())?;
                    for &(op, bound) in conditions {
                        if super::interval::Range(n, n)
                            .branch(Comparison::resolve(op)?, bound, true)
                            .is_none()
                        {
                            return Err(t.error("literal violates declared refinement"));
                        }
                    }
                }
            }
            (Ty::Array(m, i), Ty::Array(n, j)) => {
                if m != n {
                    return Err(t.error("array length mismatch"));
                }
                let (a, b) = (self.vectors[i][0], self.vectors[j][0]);
                if matches!((a, b), (Ty::Number(..), Ty::Number(..))) && a != b {
                    return Err(t.error("array element identity mismatch"));
                }
                self.compatible(t, a, b)?;
            }
            (Ty::Array(..), Ty::App(..)) | (Ty::App(..), Ty::Array(..)) => {
                return Err(t.error("array and composite types differ"))
            }
            (Ty::App(d, i), Ty::App(e, j)) => {
                if d != e {
                    return Err(t.error("nominal composite type mismatch"));
                }
                if i != j {
                    let n = self.vectors[i].len();
                    self.charge(t, n)?;
                    for k in 0..n {
                        let (x, y) = (self.vectors[i][k], self.vectors[j][k]);
                        if matches!((x, y), (Ty::Number(..), Ty::Number(..))) && x != y {
                            return Err(t.error("nominal type argument mismatch"));
                        }
                        self.compatible(t, x, y)?;
                    }
                }
            }
            _ => (),
        }
        Ok(())
    }
}
impl<'a, 'p> Proof<'a, 'p, '_> {
    fn eat(&mut self, t: Token, rule: R) -> Result<()> {
        self.db.charge(t, 1)?;
        let Some(((site, actual), rest)) = self.rest.split_first() else {
            return Err(t.error("missing generic requirement"));
        };
        if *site != t.offset || *actual != rule {
            return Err(t.error("incorrect generic requirement or dependency"));
        }
        self.rest = rest;
        Ok(())
    }
    fn ty(&mut self, t: Token) -> Result<Ty> {
        self.db.ty(t, self.context.owner.offset, &self.context.args)
    }
    fn lookup(&self, n: Token, env: &Scope) -> Result<Binding> {
        env.get(n.text)
            .copied()
            .ok_or_else(|| n.error("unknown value in generic requirement"))
    }
    // Paths start at a binding or temporary and continue by original field
    // declaration. A missing entry denotes the whole alternative set.
    fn path(&self, e: &E) -> Vec<Site> {
        let s = e.site().offset;
        self.paths.get(&s).cloned().unwrap_or_else(|| vec![s])
    }
    fn copy(&mut self, src: &E, dst: &[Site]) -> Result<()> {
        if self.facts.is_empty() {
            return Ok(());
        }
        let origin = self.path(src);
        self.db.charge(src.site(), self.facts.len())?;
        let mut next = vec![];
        for (path, set) in &self.facts {
            if let Some(tail) = path.strip_prefix(origin.as_slice()) {
                self.db
                    .charge(src.site(), dst.len() + tail.len() + set.len())?;
                next.push(([dst, tail].concat(), set.clone()));
            }
        }
        self.facts.retain(|p, _| !p.starts_with(dst));
        self.facts.extend(next);
        Ok(())
    }
    fn assume(&mut self, e: &E, taken: bool) -> Result<bool> {
        if let E::Binary(op, x, y) = e {
            if op.text == "&&" && taken {
                let live = self.assume(x, true)?;
                return Ok(self.assume(y, true)? && live);
            }
            if matches!(op.text, "==" | "!=") {
                if let Some(&(d, tag)) = self.qualifiers.get(&y.site().offset) {
                    let path = self.path(x);
                    let variants = &self.db.composites[&d].variants;
                    self.db.charge(*op, variants.len())?;
                    let set = self
                        .facts
                        .entry(path)
                        .or_insert_with(|| variants.iter().map(|(n, _)| n.offset).collect());
                    return Ok(super::structure::narrow(
                        set,
                        tag,
                        taken == (op.text == "=="),
                    ));
                }
            }
        }
        Ok(true)
    }
    fn project(&mut self, base: Ty, k: Token, path: &mut Vec<Site>) -> Result<Ty> {
        let tag = if let Ty::App(d, _) = base {
            let vs = &self.db.composites[&d].variants;
            match vs.len() {
                0 => None,
                1 => Some(vs[0].0.offset),
                _ => Some(
                    *self
                        .facts
                        .get(path)
                        .filter(|s| s.len() == 1)
                        .and_then(|s| s.first())
                        .ok_or_else(|| {
                            k.error("payload access requires an established alternative")
                        })?,
                ),
            }
        } else {
            None
        };
        let (ty, field) = self.field(base, k, tag)?;
        path.push(field);
        Ok(ty)
    }
    fn field(&mut self, base: Ty, k: Token, tag: Option<Site>) -> Result<(Ty, Site)> {
        self.db.require(k, base, PRODUCT, "field projection")?;
        let Ty::App(d, i) = base else {
            return Ok((Ty::Dependent, k.offset));
        };
        let c = self.db.composites[&d];
        let fields = if let Some(tag) = tag {
            &c.variants
                .iter()
                .find(|(v, _)| v.offset == tag)
                .ok_or_else(|| k.error("unknown alternative"))?
                .1
        } else {
            &c.fields
        };
        let &(n, t) = fields
            .iter()
            .find(|(n, _)| n.text == k.text)
            .ok_or_else(|| k.error("unknown field in generic declaration"))?;
        self.db.charge(k, self.db.vectors[i].len())?;
        let args = self.db.vectors[i].clone();
        Ok((self.db.ty(t, d, &args)?, n.offset))
    }
    fn qualifier(&mut self, n: Token) -> Result<Ty> {
        let id = *self
            .db
            .names
            .get(n.text)
            .ok_or_else(|| n.error("missing nominal qualifier"))?;
        self.eat(n, R::Type(id))?;
        let ty = self.ty(n)?;
        if !matches!(ty,Ty::App(d,_) if d==id) {
            return Err(n.error("invalid nominal qualifier"));
        }
        Ok(ty)
    }
    fn array_qualifier_tag(&self, site: Site) -> Option<Token<'a>> {
        use crate::parser::arrays::Access;
        let syntax = self.db.arrays?;
        match syntax.accesses.get(&site)? {
            Access::Field(k) | Access::Length(k) if !syntax.suffixes.contains_key(&site) => {
                Some(*k)
            }
            _ => None,
        }
    }
    fn constructor(&mut self, base: &E<'a>) -> Result<(Ty, Option<Site>, usize)> {
        let (root, tag) = if let E::Field(x, k) = base {
            self.eat(*k, R::Select(x.site().offset))?;
            (&**x, Some(*k))
        } else {
            (base, None)
        };
        let E::Atom(n) = root else {
            return Err(base.site().error("invalid constructor"));
        };
        let ty = self.qualifier(*n)?;
        let tag = if let Some(k) = self.array_qualifier_tag(n.offset) {
            self.eat(k, R::Select(n.offset))?;
            Some(k)
        } else {
            tag
        };
        let Ty::App(d, _) = ty else { unreachable!() };
        let c = self.db.composites[&d];
        if let Some(k) = tag {
            let (v, fs) = c
                .variants
                .iter()
                .find(|(v, _)| v.text == k.text)
                .ok_or_else(|| k.error("unknown alternative"))?;
            Ok((ty, Some(v.offset), fs.len()))
        } else if c.variants.is_empty() {
            Ok((ty, None, c.fields.len()))
        } else {
            Err(n.error("expected a qualified alternative"))
        }
    }
    fn match_formal(
        &mut self,
        site: Token,
        owner: Site,
        formal: Token,
        actual: Ty,
        args: &mut [Option<Ty>],
    ) -> Result<()> {
        self.db.charge(site, 1)?;
        if let Some(i) = self
            .db
            .params(owner)
            .iter()
            .position(|p| p.text == formal.text)
        {
            if let Some(prior) = args[i] {
                if actual == Ty::Dependent {
                    return Ok(());
                }
                self.db.compatible(site, prior, actual)?;
                if matches!((prior, actual), (Ty::Number(..), Ty::Number(..))) && prior != actual {
                    return Err(site.error("conflicting types in generic call"));
                }
                if !matches!(prior, Ty::Literal(..) | Ty::Dependent)
                    && !matches!(
                        (prior, actual),
                        (
                            Ty::Formal(_),
                            Ty::Number(..) | Ty::App(..) | Ty::Array(..) | Ty::Bool
                        )
                    )
                {
                    return Ok(());
                }
            }
            args[i] = Some(actual);
        } else if let Ty::App(_, i) | Ty::Array(_, i) = actual {
            let xs = self.db.children(formal);
            if xs.len() == self.db.vectors[i].len() {
                for (j, &child) in xs.iter().enumerate() {
                    self.match_formal(site, owner, child, self.db.vectors[i][j], args)?;
                }
            }
        } else if matches!(actual, Ty::Formal(_) | Ty::Dependent) {
            // Only parameters occurring in this unknown shape depend on
            // substitution. Unrelated result parameters still need context.
            for &child in self.db.children(formal) {
                self.match_formal(site, owner, child, Ty::Dependent, args)?;
            }
        }
        Ok(())
    }
    fn check_value(&mut self, t: Token, actual: Value, expected: Ty) -> Result<()> {
        self.db.compatible(t, actual.ty, expected)?;
        if !matches!(actual.ty, Ty::Literal(..)) && matches!(expected, Ty::Number(_, Some(_))) {
            if let Some(n) = actual.constant {
                self.db
                    .compatible(t, Ty::Literal(n, actual.ty.class() & NUM), expected)?;
            }
        }
        Ok(())
    }

    // Explicit loans last through evaluation of all remaining arguments.
    // Passing a reference by value instead uses the normal transfer rule.
    fn argument(
        &mut self,
        x: &E<'a>,
        env: &Scope<'a>,
        mode: Option<BorrowKind>,
        expected: Option<Ty>,
    ) -> Result<Value> {
        let exclusive = mode == Some(BorrowKind::Exclusive);
        if let E::Borrow(n, kind) = x {
            let origin = self.lookup(*n, env)?;
            self.eat(*n, R::Borrow(origin.site, *kind == BorrowKind::Exclusive))?;
            if Some(*kind) != mode {
                return Err(n.error("borrow mode mismatch"));
            }
            let ty = match origin.ty {
                Ty::Loan(i, writable) => {
                    if exclusive && !writable {
                        return Err(n.error("cannot lend a shared reference"));
                    }
                    self.db.vectors[i][0]
                }
                ty => {
                    if exclusive && !origin.mutable {
                        return Err(n.error("lend requires mutable access"));
                    }
                    self.db.require(*n, ty, RESOURCE, "resource borrow")?;
                    ty
                }
            };
            if self.consumed.contains(&origin.site) && !matches!(origin.ty, Ty::Loan(_, false)) {
                return Err(n.error("borrow after move"));
            }
            self.db.charge(*n, self.loans.len())?;
            if self
                .loans
                .iter()
                .any(|&(root, write)| root == origin.site && (exclusive || write))
            {
                return Err(n.error("conflicting resource loans"));
            }
            self.loans.push((origin.site, exclusive));
            return Ok(ty.into());
        }
        let v = self.initializer(x, env, expected)?;
        match (mode, v.ty) {
            (Some(_), Ty::Loan(i, write)) if write == exclusive => Ok(self.db.vectors[i][0].into()),
            (Some(_), _) | (_, Ty::Loan(..)) => {
                Err(x.site().error("borrow mode mismatch or escaping loan"))
            }
            _ => Ok(v),
        }
    }

    // Unlike a scalar operand, an independently typed initializer cannot
    // borrow the result type of the expression surrounding the array.
    fn initializer(&mut self, x: &E<'a>, env: &Scope<'a>, expected: Option<Ty>) -> Result<Value> {
        if let (None, E::Call(None, name, xs)) = (expected, x) {
            let call = self.collect_call(*name, xs, env)?;
            return self.independent_result(call).map(Value::from);
        }

        self.contextual(x, env, expected)
    }

    fn independent_result(&mut self, call: Invocation<'a, 'p>) -> Result<Ty> {
        if call.args.iter().any(Option::is_none) {
            return Err(call
                .site
                .error("cannot infer generic result without argument or result type"));
        }
        self.finish_call(call, None)
    }

    fn collect_call(
        &mut self,
        t: Token<'a>,
        xs: &[E<'a>],
        env: &Scope<'a>,
    ) -> Result<Invocation<'a, 'p>> {
        let f = *self
            .db
            .functions
            .get(t.text)
            .ok_or_else(|| t.error("missing call declaration"))?;
        let d = f.name.offset;
        self.eat(
            t,
            R::Invoke(d, xs.iter().map(|x| x.site().offset).collect()),
        )?;
        if f.parameters.len() != xs.len() {
            return Err(t.error("wrong argument count"));
        }
        let params = self.db.params(d);
        self.db.charge(t, params.len() + xs.len())?;
        let mut args = vec![None; params.len()];
        let output = params.iter().position(|p| p.text == f.result.name.text);
        let mut values = vec![];
        let mut pending = vec![];
        let mark = self.loans.len();
        for (x, (_, ty)) in xs.iter().zip(&f.parameters) {
            let variable = params.iter().any(|p| p.text == ty.name.text);
            if let (E::Call(None, name, inner), true, None) = (x, variable, ty.borrow) {
                let call = self.collect_call(*name, inner, env)?;
                if let Some(i) = call.output {
                    if matches!(call.args[i], None | Some(Ty::Literal(..) | Ty::Dependent)) {
                        if let Some(hint) = call.args[i] {
                            self.match_formal(t, d, ty.name, hint, &mut args)?;
                        }
                        pending.push((values.len(), call));
                        values.push(Ty::Dependent.into());
                        continue;
                    }
                }
                let result = self.independent_result(call)?;
                self.match_formal(t, d, ty.name, result, &mut args)?;
                values.push(result.into());
                continue;
            }
            // Structural arguments (including array literals) are evidence
            // for substitution, not destinations for a partial substitution.
            let context =
                if matches!(x, E::Call(..)) && !variable && self.db.children(ty.name).is_empty() {
                    Some(self.db.ty(ty.name, d, &[])?)
                } else {
                    None
                };
            let actual = self.argument(x, env, ty.borrow, context)?;
            // Constant folding must not turn a local or computed expression
            // into a literal that can acquire the result's nominal identity.
            let anchor = match (x, actual.ty) {
                (E::Atom(n), Ty::Literal(_, family)) if n.kind != "number" => {
                    Ty::Number(family == INT, None)
                }
                (E::Binary(..), Ty::Literal(..)) => actual.ty.without_value(),
                _ => actual.ty,
            };
            self.match_formal(t, d, ty.name, anchor, &mut args)?;
            values.push(actual);
        }
        self.loans.truncate(mark);
        Ok(Invocation {
            site: t,
            function: f,
            args,
            output,
            values,
            pending,
            entry_path: self.entry_path,
        })
    }

    fn finish_call(&mut self, call: Invocation<'a, 'p>, expected: Option<Ty>) -> Result<Ty> {
        let Invocation {
            site: t,
            function: f,
            mut args,
            output,
            mut values,
            pending,
            entry_path,
        } = call;
        let d = f.name.offset;
        if let Some(result) = expected.filter(|_| !self.db.children(f.result.name).is_empty()) {
            self.match_formal(t, d, f.result.name, result, &mut args)?;
        }
        // A fixed argument determines a bare result parameter. Only a
        // missing or literal argument takes its identity from the result.
        if let (Some(i), Some(result)) = (output, expected) {
            if matches!(args[i], None | Some(Ty::Literal(..) | Ty::Dependent)) {
                args[i] = Some(result);
            }
        }
        let args: Vec<_> = args
            .into_iter()
            .map(|a| match a {
                Some(x) => x.without_value(),
                None => Ty::Dependent,
            })
            .collect();
        for (index, child) in pending {
            let formal = self.db.ty(f.parameters[index].1.name, d, &args)?;
            values[index] = self.finish_call(child, Some(formal))?.into();
        }
        for (&value, (_, ty)) in values.iter().zip(&f.parameters) {
            let formal = self.db.ty(ty.name, d, &args)?;
            self.check_value(t, value, formal)?;
        }
        let out = self.db.ty(f.result.name, d, &args)?;
        if !args.is_empty() {
            let inputs = if entry_path { values.as_slice() } else { &[] };
            self.db
                .enqueue_call(f.name, args, &self.context.trace, inputs)?;
        }
        Ok(out)
    }
    fn access(
        &mut self,
        t: Token<'a>,
        mut ty: Ty,
        path: &mut Vec<Site>,
        env: &Scope<'a>,
        write: bool,
    ) -> Result<Ty> {
        use crate::parser::arrays::Access;
        let Some(s) = self.db.arrays else {
            return Ok(ty);
        };
        for step in s
            .accesses
            .get(&t.offset)
            .into_iter()
            .chain(s.suffixes.get(&t.offset).into_iter().flatten())
        {
            match step {
                Access::Index(k, index) => {
                    self.eat(*k, R::Select(index.site().offset))?;
                    let v = self.expr(index, env)?;
                    self.db.require(*k, v.ty, NUM, "array index")?;
                    ty = match ty {
                        Ty::Array(n, i) => {
                            if v.constant.is_some_and(|x| x < 0 || x as u128 >= n) {
                                return Err(k.error("invalid constant array index"));
                            }
                            self.db.vectors[i][0]
                        }
                        Ty::Formal(_) | Ty::Dependent => {
                            self.db.require(*k, ty, PRODUCT, "indexable array")?;
                            Ty::Dependent
                        }
                        _ => return Err(k.error("expected array")),
                    };
                    // Only stable source coordinates may share tag facts.
                    // Mutable or computed indices remain site-specific.
                    let id = match index {
                        E::Atom(i) if i.kind == "number" => i
                            .text
                            .parse::<usize>()
                            .ok()
                            .and_then(|n| usize::MAX.checked_sub(n))
                            .filter(|&n| n > usize::MAX / 2),
                        E::Atom(i) if !s.accesses.contains_key(&i.offset) => {
                            env.get(i.text).filter(|v| !v.mutable).map(|v| v.site)
                        }
                        _ => None,
                    };
                    path.push(id.unwrap_or(k.offset));
                }
                Access::Length(k) if matches!(ty, Ty::Array(..)) => {
                    self.eat(*k, R::Select(t.offset))?;
                    if write {
                        return Err(k.error("immutable length"));
                    }
                    ty = Ty::Number(false, None);
                }
                Access::Length(k) | Access::Field(k) => {
                    self.eat(*k, R::Select(t.offset))?;
                    if matches!(ty, Ty::Array(..)) {
                        return Err(k.error("unknown array field"));
                    }
                    ty = self.project(ty, *k, path)?;
                }
            }
        }
        Ok(ty)
    }
    fn expr(&mut self, e: &E<'a>, env: &Scope<'a>) -> Result<Value> {
        self.contextual(e, env, None)
    }
    fn contextual(&mut self, e: &E<'a>, env: &Scope<'a>, expected: Option<Ty>) -> Result<Value> {
        let t = e.site();
        match e {
            E::Atom(n) if n.boolean() || n.kind == "number" => {
                self.eat(t, R::Literal)?;
                if n.boolean() {
                    Ok(Ty::Bool.into())
                } else {
                    Ty::constant(t, Some(n.integer()?), NUM).map(Value::from)
                }
            }
            E::Atom(n) => {
                if let Some(items) = self.db.arrays.and_then(|s| s.literals.get(&n.offset)) {
                    self.eat(
                        t,
                        R::Construct(
                            items
                                .iter()
                                .map(|(k, e)| (k.offset, e.site().offset))
                                .collect(),
                        ),
                    )?;
                    let declared = match expected {
                        Some(Ty::Array(_, i)) => Some(self.db.vectors[i][0]),
                        Some(Ty::Formal(_) | Ty::Dependent) => Some(Ty::Dependent),
                        _ => None,
                    };
                    let mut element = declared;
                    for (k, e) in items {
                        let v = self.initializer(e, env, declared)?;
                        self.db
                            .require(*k, v.ty, NUM | BOOL | PRODUCT, "array initializer")?;
                        if let Some(ty) = declared {
                            self.check_value(*k, v, ty)?;
                        } else {
                            let found = match v.ty {
                                Ty::Literal(_, family) => Ty::Number(family == INT, None),
                                Ty::Numeric => Ty::Number(false, None),
                                ty => ty,
                            };
                            element = Some(match element {
                                None => found,
                                Some(prior) => self.db.inferred_element(*k, prior, found)?,
                            });
                        }
                    }
                    let element = element
                        .ok_or_else(|| t.error("empty array requires an explicit Array type"))?;
                    return Ok(
                        Ty::Array(items.len() as u128, self.db.intern(t, vec![element])?).into(),
                    );
                }
                if !env.contains_key(n.text)
                    && self
                        .db
                        .arrays
                        .is_some_and(|s| s.accesses.contains_key(&n.offset))
                {
                    let (ty, tag, arity) = self.constructor(e)?;
                    if arity != 0 && !self.tests.contains(&t.offset) {
                        return Err(t.error("missing alternative payload"));
                    }
                    if let (Ty::App(d, _), Some(v)) = (ty, tag) {
                        self.qualifiers.insert(t.offset, (d, v));
                        self.facts.insert(vec![t.offset], Set::from([v]));
                    }
                    return Ok(ty.into());
                }
                let x = self.lookup(*n, env)?;
                self.db.charge(t, self.loans.len())?;
                if self.loans.iter().any(|&(site, _)| site == x.site)
                    && !matches!(x.ty, Ty::Loan(_, false))
                {
                    return Err(t.error("move during active loan"));
                }
                if self.consumed.insert(x.site) {
                    self.eat(t, R::Take(x.site))?;
                } else {
                    self.eat(t, R::Copy(x.site))?;
                    if !matches!(x.ty, Ty::Loan(_, false)) {
                        self.db.layout(t, x.ty, &mut Set::new(), true)?;
                    }
                }
                let mut path = vec![x.site];
                let ty = self.access(*n, x.ty, &mut path, env, false)?;
                self.paths.insert(t.offset, path);
                if self
                    .db
                    .arrays
                    .is_some_and(|s| s.accesses.contains_key(&n.offset))
                {
                    return Ok(ty.into());
                }
                // A guard may exclude this caller. Leave path-sensitive
                // caller facts to concrete verification after a split.
                if self.entry_path || self.context.inputs.is_empty() {
                    Ok(Value {
                        ty: x.ty,
                        constant: x.constant,
                    })
                } else {
                    Ok(x.ty.into())
                }
            }
            E::Call(None, name, xs) => {
                let call = self.collect_call(*name, xs, env)?;
                self.finish_call(call, expected).map(Value::from)
            }
            E::Construct(base, fields) => {
                self.eat(
                    t,
                    R::Construct(
                        fields
                            .iter()
                            .map(|(k, x)| (k.offset, x.site().offset))
                            .collect(),
                    ),
                )?;
                let (ty, tag, count) = self.constructor(base)?;
                if let Some(v) = tag {
                    self.facts.insert(vec![t.offset], Set::from([v]));
                }
                let mut seen = Set::new();
                if fields.len() != count {
                    return Err(t.error("incomplete generic constructor"));
                }
                for (k, x) in fields {
                    if !seen.insert(k.text) {
                        return Err(k.error("duplicate initializer"));
                    }
                    let (expected, field) = self.field(ty, *k, tag)?;
                    let actual = self.contextual(x, env, Some(expected))?;
                    self.check_value(*k, actual, expected)?;
                    self.copy(x, &[t.offset, field])?;
                }
                Ok(ty.into())
            }
            E::Field(base, k) => {
                if matches!(&**base,E::Atom(n) if !env.contains_key(n.text)&&self.db.names.contains_key(n.text))
                {
                    let (ty, tag, arity) = self.constructor(e)?;
                    if arity != 0 && !self.tests.contains(&t.offset) {
                        return Err(t.error("missing alternative payload"));
                    }
                    if let (Ty::App(d, _), Some(v)) = (ty, tag) {
                        self.qualifiers.insert(t.offset, (d, v));
                        self.facts.insert(vec![t.offset], Set::from([v]));
                    }
                    return Ok(ty.into());
                }
                self.eat(*k, R::Select(base.site().offset))?;
                let ty = self.expr(base, env)?.ty;
                let mut path = self.path(base);
                let result = self.project(ty, *k, &mut path)?;
                self.paths.insert(k.offset, path);
                Ok(result.into())
            }
            E::Negate(_, x) => {
                self.eat(t, R::Negate(x.site().offset))?;
                let Value { ty: a, constant } = self.expr(x, env)?;
                self.db.require(t, a, INT, "negation")?;
                if matches!(a, Ty::Number(false, _)) {
                    return Err(t.error("negation requires integer"));
                }
                if let Some(n) = constant {
                    let folded = Ty::constant(t, eval_negate(n), INT)?;
                    let ty = if matches!(a, Ty::Literal(..)) {
                        folded
                    } else {
                        Ty::Number(true, None)
                    };
                    Ok(Value::folded(ty, folded))
                } else {
                    Ok(Ty::Number(true, None).into())
                }
            }
            E::Binary(op, x, y) => {
                let (l, r) = (x.site().offset, y.site().offset);
                let equality = matches!(op.text, "==" | "!=");
                // Array syntax stores the qualified alternative on the atom.
                if equality
                    && (matches!(&**y, E::Field(..))
                        || matches!(&**y, E::Atom(n) if !env.contains_key(n.text)
                            && self.array_qualifier_tag(r).is_some()))
                {
                    self.tests.insert(r);
                }
                let rule = if equality {
                    R::Equality(op.text.into(), l, r)
                } else if op.comparison() {
                    R::Order(op.text.into(), l, r)
                } else if op.text == "&&" {
                    R::And(l, r)
                } else {
                    R::Arithmetic(op.text.into(), l, r)
                };
                self.eat(t, rule)?;
                let Value {
                    ty: a,
                    constant: left,
                } = self.expr(x, env)?;
                if op.text == "&&" {
                    self.entry_path = false;
                    let saved = self.facts.clone();
                    self.assume(x, true)?;
                    let b = self.expr(y, env)?.ty;
                    self.facts = saved;
                    self.db.require(t, a, BOOL, "conditional observation")?;
                    self.db.require(t, b, BOOL, "conditional observation")?;
                    return Ok(Ty::Bool.into());
                }
                let Value {
                    ty: b,
                    constant: right,
                } = self.expr(y, env)?;
                if equality {
                    self.db.require(t, a, PUBLIC, "comparable public value")?;
                    self.db.require(t, b, PUBLIC, "comparable public value")?;
                } else {
                    let need = if op.comparison() {
                        "ordering"
                    } else {
                        "arithmetic"
                    };
                    self.db.require(t, a, NUM, need)?;
                    self.db.require(t, b, NUM, need)?;
                }
                let family = |v| {
                    if let Ty::Number(s, _) = v {
                        Ty::Number(s, None)
                    } else {
                        v
                    }
                };
                self.db.compatible(t, family(a), family(b))?;
                if op.comparison() {
                    return Ok(Ty::Bool.into());
                }
                let operation = Arithmetic::resolve(*op)?;
                let division = matches!(operation, Arithmetic::Divide | Arithmetic::Remainder);
                if division && right == Some(0) {
                    return Err(t.error("zero divisor in generic declaration"));
                }
                let ty = if matches!(a, Ty::Literal(..)) {
                    family(b)
                } else {
                    family(a)
                };
                if let (Some(x), Some(y)) = (left, right) {
                    // Both quotient and remainder can trap on signed IDIV.
                    if division && x == i128::from(i64::MIN) && y == -1 {
                        return Err(t.error("division overflows signed 64-bit representation"));
                    }
                    let folded = Ty::constant(
                        t,
                        eval_arithmetic(operation, x, y),
                        a.class() & b.class() & NUM,
                    )?;
                    // A folded result must still constrain the operand family
                    // and participate in subsequent substitutions.
                    if let (formal @ Ty::Formal(_), _) | (_, formal @ Ty::Formal(_)) = (a, b) {
                        self.db.require(t, formal, folded.class(), "arithmetic")?;
                    }
                    return Ok(Value::folded(ty, folded));
                }
                Ok(ty.into())
            }
            _ => Err(t.error("unsupported generic operation")),
        }
    }
    fn finish_scope(&mut self, t: Token, env: &Scope, locals: Option<&Set<Site>>) -> Result<()> {
        self.db.charge(t, env.len())?;
        for binding in env.values() {
            if locals.is_some_and(|s| !s.contains(&binding.site))
                || self.consumed.contains(&binding.site)
            {
                continue;
            }
            self.db.require(
                t,
                binding.ty,
                PUBLIC | LOAN,
                "disposal without a resource transfer",
            )?;
        }
        Ok(())
    }

    fn block(&mut self, b: &Block<'a>, mut env: Scope<'a>) -> Result<Continuation> {
        let mut locals = Set::new();
        let mut continues = Continuation::both(true);
        for stmt in &b.statements {
            match stmt {
                S::Bind {
                    name,
                    annotation,
                    value,
                    mutable,
                } => {
                    self.eat(*name, R::Bind(value.site().offset, *mutable))?;
                    let context = annotation.map(|a| self.ty(a.name)).transpose()?;
                    let actual = self.contextual(value, &env, context)?;
                    self.copy(value, &[name.offset])?;
                    let ty = if let Some(expected) = context {
                        self.check_value(*name, actual, expected)?;
                        expected
                    } else if *mutable {
                        actual.ty.without_value()
                    } else {
                        actual.ty
                    };
                    let constant = if *mutable { None } else { actual.constant };
                    locals.insert(name.offset);
                    if env
                        .insert(
                            name.text,
                            Binding {
                                site: name.offset,
                                ty,
                                constant,
                                mutable: *mutable,
                            },
                        )
                        .is_some()
                    {
                        return Err(name.error("duplicate local"));
                    }
                }
                S::Set { name, value } | S::FieldSet(name, _, value) => {
                    let v = self.lookup(*name, &env)?;
                    if !v.mutable {
                        return Err(name.error("immutable assignment target"));
                    }
                    let path = if let S::FieldSet(_, path, _) = stmt {
                        path.as_slice()
                    } else {
                        &[]
                    };
                    self.eat(
                        *name,
                        R::Replace(
                            v.site,
                            path.iter().map(|k| k.offset).collect(),
                            value.site().offset,
                        ),
                    )?;
                    let mut ty = v.ty;
                    let mut dst = vec![v.site];
                    ty = self.access(*name, ty, &mut dst, &env, true)?;
                    if self
                        .db
                        .arrays
                        .is_some_and(|s| s.accesses.contains_key(&name.offset))
                    {
                        self.db.charge(*name, self.facts.len())?;
                        self.facts.retain(|p, _| p.first() != Some(&v.site));
                    }
                    for k in path {
                        ty = self.project(ty, *k, &mut dst)?;
                    }
                    let actual = self.contextual(value, &env, Some(ty))?;
                    self.check_value(*name, actual, ty)?;
                    self.db.require(*name, v.ty, PUBLIC, "replaceable value")?;
                    if path.is_empty() {
                        self.consumed.remove(&v.site);
                    }
                    self.copy(value, &dst)?;
                }
                S::Branch { branch, .. } => {
                    continues.sequence(self.exit(branch, &env)?);
                }
                S::While {
                    site,
                    condition,
                    body,
                } => {
                    self.eat(*site, R::Loop(condition.site().offset))?;
                    self.db.charge(*site, env.len() + self.consumed.len())?;
                    for v in env.values() {
                        if !self.consumed.contains(&v.site) {
                            self.db.require(*site, v.ty, PUBLIC, "loop-carried value")?;
                        }
                        self.consumed.insert(v.site);
                    }
                    let header = self.consumed.clone();
                    let mutable: Set<_> =
                        env.values().filter(|v| v.mutable).map(|v| v.site).collect();
                    self.facts.retain(|p, _| !mutable.contains(&p[0]));
                    let test = self.expr(condition, &env)?;
                    self.db.require(*site, test.ty, BOOL, "loop observation")?;
                    self.entry_path = false;
                    let saved = self.facts.clone();
                    self.assume(condition, true)?;
                    self.block(body, env.clone())?;
                    self.consumed = header;
                    self.facts = saved;
                    self.eat(*site, R::End)?;
                }
                S::Close(t, _) => return Err(t.error("illegal resource requirement")),
            }
        }
        // Consume even unreachable obligations before combining completion.
        continues.sequence(self.exit(&b.exit, &env)?);
        if continues.possible {
            if let Exit::Fallthrough(t) = b.exit {
                self.finish_scope(t, &env, Some(&locals))?;
            }
        }
        Ok(continues)
    }
    fn exit(&mut self, e: &Exit<'a>, env: &Scope<'a>) -> Result<Continuation> {
        let site = match e {
            Exit::Fallthrough(t) => {
                self.eat(*t, R::Fallthrough)?;
                return Ok(Continuation::both(true));
            }
            Exit::Unreachable(t) => {
                self.eat(*t, R::Unreachable)?;
                return Ok(Continuation::both(false));
            }
            Exit::Return(x) => {
                self.eat(x.site(), R::Transfer)?;
                let value = self.contextual(x, env, Some(self.result))?;
                self.check_value(x.site(), value, self.result)?;
                self.finish_scope(x.site(), env, None)?;
                return Ok(Continuation::both(false));
            }
            Exit::ReturnUnit(t) => {
                self.eat(*t, R::ReturnUnit)?;
                self.db.require(*t, self.result, UNIT, "unit return")?;
                self.finish_scope(*t, env, None)?;
                return Ok(Continuation::both(false));
            }
            Exit::Break { site, header } => {
                self.eat(*site, R::Break(header.offset))?;
                self.finish_scope(*site, env, None)?;
                return Ok(Continuation::both(false));
            }
            Exit::Continue { site, header } => {
                self.eat(*site, R::Continue(header.offset))?;
                self.finish_scope(*site, env, None)?;
                return Ok(Continuation::both(false));
            }
            Exit::If {
                name, op, bound, ..
            } => {
                let x = self.lookup(*name, env)?;
                self.eat(*op, R::Test(x.site, op.text.into(), *bound))?;
                self.db.require(*op, x.ty, NUM, "numerical guard")?;
                *op
            }
            Exit::When { condition, .. } => {
                self.eat(condition.site(), R::Observe)?;
                let test = self.expr(condition, env)?;
                self.db
                    .require(condition.site(), test.ty, BOOL, "conditional observation")?;
                condition.site()
            }
            Exit::Open { name: t, .. } | Exit::Shadow(t, _) => {
                return Err(t.error("illegal generic authority"))
            }
        };
        self.entry_path = false;
        let [yes, no] = e.arms().unwrap();
        self.db.charge(site, self.consumed.len() + env.len())?;
        let incoming = self.consumed.clone();
        let before = self.facts.clone();
        let yt = if let Exit::When { condition, .. } = e {
            self.assume(condition, true)?
        } else {
            true
        };
        let left = self.block(yes, env.clone())?;
        let a = left.possible && yt;
        let taken = std::mem::replace(&mut self.consumed, incoming);
        let mut positive = std::mem::replace(&mut self.facts, before);
        self.eat(site, R::Else)?;
        let nt = if let Exit::When { condition, .. } = e {
            self.assume(condition, false)?
        } else {
            true
        };
        let right = self.block(no, env.clone())?;
        let b = right.possible && nt;
        let [yes_continues, no_continues] = e.continuing_arms(left.structural, right.structural);
        if yes_continues && no_continues {
            for v in env.values() {
                if taken.contains(&v.site) != self.consumed.contains(&v.site) {
                    self.db
                        .require(site, v.ty, PUBLIC | LOAN, "consistent ownership at join")?;
                    if matches!(v.ty, Ty::Loan(_, true)) {
                        return Err(site.error("exclusive reference moved on only one edge"));
                    }
                }
            }
        }
        if !no_continues {
            self.consumed.clear();
        }
        if yes_continues {
            self.consumed.extend(taken);
        }
        self.eat(site, R::End)?;
        if a {
            if b {
                positive.retain(|path, tags| {
                    let Some(other) = self.facts.get(path) else {
                        return false;
                    };
                    tags.extend(other);
                    true
                });
            }
            self.facts = positive;
        }
        // Literal guards select a continuation only after replaying both arms.
        Ok(Continuation {
            structural: yes_continues || no_continues,
            possible: e.continuing_arms(a, b).contains(&true),
        })
    }
    fn run(&mut self) -> Result<()> {
        let owner = self.context.owner;
        if let Some(&c) = self.db.composites.get(&owner.offset) {
            for (name, t) in c
                .fields
                .iter()
                .chain(c.variants.iter().flat_map(|(_, fs)| fs))
            {
                self.eat(*name, R::Field(t.offset))?;
                self.ty(*t)?;
            }
            if let Some(e) = &c.contract {
                self.eat(e.site(), R::Contract)?;
                if super::structure::resolve(e, &|path| path.last().map(|t| t.offset)).is_none() {
                    return Err(e.site().error("expected a mathematical field predicate"));
                }
                let ty = Ty::App(
                    owner.offset,
                    self.db.intern(owner, self.context.args.clone())?,
                );
                let test = self.expr(
                    e,
                    &Map::from([(
                        "itself",
                        Binding {
                            ty,
                            site: owner.offset,
                            constant: None,
                            mutable: false,
                        },
                    )]),
                )?;
                self.db
                    .require(e.site(), test.ty, BOOL, "composite contract")?;
            }
        } else {
            let f = self.db.functions[owner.text];
            self.eat(owner, R::OwnershipV1)?;
            let mut env = Map::new();
            for (i, (n, t)) in f.parameters.iter().enumerate() {
                let mut ty = self.ty(t.name)?;
                if let Some(kind) = t.borrow {
                    let exclusive = kind == BorrowKind::Exclusive;
                    self.eat(*n, R::Reference(exclusive))?;
                    self.db.require(*n, ty, RESOURCE, "resource borrow")?;
                    ty = Ty::Loan(self.db.intern(*n, vec![ty])?, exclusive);
                }
                if env
                    .insert(
                        n.text,
                        Binding {
                            site: n.offset,
                            ty,
                            constant: self.context.inputs.get(i).copied().flatten(),
                            mutable: false,
                        },
                    )
                    .is_some()
                {
                    return Err(n.error("duplicate parameter"));
                }
            }
            self.result = self.ty(f.result.name)?;
            if self.block(&f.body, env)?.possible {
                return Err(
                    owner.error("reachable function fallthrough requires an explicit return")
                );
            }
        }
        if !self.rest.is_empty() {
            return Err(owner.error("extraneous generic requirements"));
        }
        Ok(())
    }
}

impl Kernel<'_, '_> {
    // Expand stored fields only. An argument in a phantom position does not
    // cause a recursive layout. Repeated concrete applications on one path do.
    fn layout(&mut self, t: Token, ty: Ty, path: &mut Set<Ty>, copying: bool) -> Result<()> {
        if copying {
            self.require(t, ty, PUBLIC, "copyable value")?;
        }
        if let Ty::Array(_, i) = ty {
            self.charge(t, 1)?;
            return self.layout(t, self.vectors[i][0], path, true);
        }
        let Ty::App(d, i) = ty else { return Ok(()) };
        if path.len() >= 64 {
            return Err(limit(t));
        }
        if !path.insert(ty) {
            return Err(t.error("recursive generic storage"));
        }
        let c = self.composites[&d];
        self.charge(t, self.vectors[i].len() + 1)?;
        let args = self.vectors[i].clone();
        for (_, k) in c
            .fields
            .iter()
            .chain(c.variants.iter().flat_map(|(_, fs)| fs))
        {
            let child = self.ty(*k, d, &args)?;
            self.layout(*k, child, path, copying)?;
        }
        path.remove(&ty);
        Ok(())
    }
}
pub(crate) fn check<'a>(
    p: &Program<'a>,
    s: &Templates<'a>,
    records: &[Requirements],
    instances: Option<&GenericEvidence>,
    remaining: &mut usize,
) -> Result<()> {
    replay(p, s, records, instances, &[], remaining)
}

pub(crate) fn check_arrays<'a>(
    p: &Program<'a>,
    s: &Templates<'a>,
    records: &[Requirements],
    rows: &[ArrayInstance],
    remaining: &mut usize,
) -> Result<()> {
    replay(p, s, records, None, rows, remaining)
}
fn replay<'a>(
    p: &Program<'a>,
    s: &Templates<'a>,
    records: &[Requirements],
    instances: Option<&GenericEvidence>,
    aggregate: &[ArrayInstance],
    remaining: &mut usize,
) -> Result<()> {
    let mut db = Kernel {
        arrays: p.arrays.as_ref(),
        syntax: s,
        functions: p.functions.iter().map(|f| (f.name.text, f)).collect(),
        composites: p.composites.iter().map(|c| (c.name.offset, c)).collect(),
        names: p
            .composites
            .iter()
            .map(|c| (c.name.text, c.name.offset))
            .chain(p.types.iter().map(|r| (r.name.text, r.name.offset)))
            .collect(),
        refinements: p.types.iter().map(|r| (r.name.offset, r)).collect(),
        resources: p.resources.iter().map(|r| (r.text, r.offset)).collect(),
        records: Map::new(),
        vectors: vec![],
        keys: Map::new(),
        queue: VecDeque::new(),
        active: vec![],
        visited: Set::new(),
        restrictions: Map::new(),
        representatives: Map::new(),
        resource_identities: Map::new(),
        depths: vec![],
        remaining: *remaining,
    };
    let mut rows = records.iter();
    for c in &p.composites {
        let mut tags = Set::new();
        for (v, _) in &c.variants {
            if !tags.insert(v.text) {
                return Err(v.error("duplicate alternative"));
            }
        }
        for fields in std::iter::once(&c.fields).chain(c.variants.iter().map(|(_, fs)| fs)) {
            let mut names = Set::new();
            for (k, _) in fields {
                if !names.insert(k.text) {
                    return Err(k.error("duplicate field"));
                }
            }
        }
    }
    for t in p
        .composites
        .iter()
        .map(|c| c.name)
        .chain(p.functions.iter().map(|f| f.name))
    {
        let Some(params) = s.parameters.get(&t.offset) else {
            continue;
        };
        let row = rows
            .next()
            .ok_or_else(|| t.error("missing declaration requirements"))?;
        let mut names = Set::new();
        if row.declaration != t.offset
            || row
                .parameters
                .iter()
                .copied()
                .ne(params.iter().map(|p| p.offset))
            || params.iter().any(|p| !names.insert(p.text))
        {
            return Err(t.error("wrong generic declaration identity"));
        }
        if let Some(f) = db
            .functions
            .get(t.text)
            .filter(|f| f.name.offset == t.offset)
        {
            if t.text == "main" {
                return Err(t.error("entry requires a concrete signature"));
            }
            let mut stack: Vec<_> = f.parameters.iter().map(|(_, ty)| ty.name).collect();
            stack.push(f.result.name);
            while let Some(k) = stack.pop() {
                names.remove(k.text);
                stack.extend_from_slice(db.children(k));
            }
            if !names.is_empty() {
                return Err(t.error("uninferable type parameter"));
            }
        }
        let args: Vec<_> = params.iter().map(|p| Ty::Formal(p.offset)).collect();
        if db.composites.contains_key(&t.offset) {
            let root = Ty::App(t.offset, db.intern(t, args.clone())?);
            db.layout(t, root, &mut Set::new(), false)?;
        }
        db.records.insert(t.offset, row);
        db.enqueue(t, args, &[])?;
    }
    if rows.next().is_some() {
        return Err(Diagnostic(0, 1, "extra declaration requirements".into()));
    }
    // Check declaration recursion independently of context memoization.
    // In particular a cycle can converge on a previously seen substitution.
    // Include ordinary bridges, even when a template has no concrete callers.
    // Read edges from the original syntax, independently of claimed targets.
    let mut incoming: Map<_, _> = p
        .functions
        .iter()
        .map(|f| (f.name.offset, 0usize))
        .collect();
    let mut edges = Map::<_, Vec<_>>::new();
    for (owner, call) in &s.local_calls {
        if incoming.contains_key(&owner.offset) {
            if let Some(target) = db.functions.get(call.text) {
                let d = target.name.offset;
                edges.entry(owner.offset).or_default().push(d);
                *incoming.get_mut(&d).unwrap() += 1;
            }
        }
    }
    let mut ready: Vec<_> = incoming
        .iter()
        .filter_map(|(&k, &n)| (n == 0).then_some(k))
        .collect();
    while let Some(k) = ready.pop() {
        for target in edges.get(&k).into_iter().flatten() {
            let n = incoming.get_mut(target).unwrap();
            *n -= 1;
            if *n == 0 {
                ready.push(*target)
            }
        }
    }
    if let Some(f) = p
        .functions
        .iter()
        .find(|f| incoming.get(&f.name.offset).is_some_and(|&n| n > 0))
    {
        return Err(f.name.error("recursive generic call graph"));
    }
    if let Some(g) = instances {
        db.instances(g)?;
    }
    if !aggregate.is_empty() {
        let owners: Map<_, _> = p
            .functions
            .iter()
            .map(|f| (f.name.offset, f.name))
            .collect();
        for row in aggregate {
            let &t = owners
                .get(&row.declaration)
                .ok_or_else(|| Diagnostic(0, 1, "unknown aggregate owner".into()))?;
            if row.arguments.len() != db.params(t.offset).len() {
                return Err(t.error("invalid aggregate instance arity"));
            }
            if row.arguments.is_empty() {
                continue;
            }
            let mut args = vec![];
            for arg in &row.arguments {
                args.push(db.aggregate_argument(t, arg, 0)?);
            }
            db.enqueue(t, args, &[])?;
        }
    }
    while let Some(context) = db.queue.pop_front() {
        db.active.clone_from(&context.trace);
        let rest = &db.records[&context.owner.offset].operations;
        let mut proof = Proof {
            db: &mut db,
            context,
            entry_path: true,
            consumed: Set::new(),
            loans: vec![],
            rest,
            result: Ty::Unit,
            paths: Map::new(),
            facts: Map::new(),
            qualifiers: Map::new(),
            tests: Set::new(),
        };
        if let Err(mut err) = proof.run() {
            let chain = proof
                .context
                .trace
                .iter()
                .map(|t| t.text)
                .collect::<Vec<_>>();
            err.2.text = format!("{} in {}", err.2.text, chain.join(" -> "));
            let site = err.0;
            return Err(
                err.evidence(serde_json::json!({"requirement_chain":chain,"operation_site":site}))
            );
        }
    }
    *remaining = db.remaining;
    Ok(())
}
