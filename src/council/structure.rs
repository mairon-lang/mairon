//! Transport a declared relation through immutable field copies. Parameter
//! indices are distinct even for equal field names, types and bounds.
//! This rule does not justify evaluating the arithmetic itself.
use crate::{lexer::Token, parser::Expression as E};

#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Proposition {
    Input(usize),
    Literal(i128),
    Negative(Box<Self>),
    Binary(String, Box<Self>, Box<Self>),
}

pub(crate) fn resolve<'a>(
    e: &E<'a>,
    read: &impl Fn(&[Token<'a>]) -> Option<usize>,
) -> Option<Proposition> {
    use Proposition::*;
    Some(match e {
        E::Atom(t) if t.kind == "number" => Literal(t.integer().ok()?),
        E::Field(..) => {
            let mut cursor = e;
            let mut path = vec![];
            while let E::Field(parent, field) = cursor {
                path.push(*field);
                cursor = parent;
            }
            if !matches!(cursor,E::Atom(t) if t.text=="itself") {
                return None;
            }
            path.reverse();
            Input(read(&path)?)
        }
        E::Negate(_, v) => Negative(Box::new(resolve(v, read)?)),
        E::Binary(op, l, r) => {
            let mut left = resolve(l, read)?;
            let mut right = resolve(r, read)?;
            if matches!(op.text, "+" | "*" | "==" | "!=") && left > right {
                std::mem::swap(&mut left, &mut right)
            }
            Binary(op.text.to_owned(), Box::new(left), Box::new(right))
        }
        _ => return None,
    })
}

// Independent source-level replay. Facts are sparse maps keyed by declaration
// offsets. This pass never inspects the elaborator's slot order, tag numbers,
// generated local names, or decisions to eliminate branches.
use crate::parser::{Block, Exit, Program, Statement};
use std::collections::{BTreeMap, BTreeSet};

type Checked<T> = Result<T, &'static str>;
type State<'a> = BTreeMap<&'a str, (bool, Fact)>;

#[derive(Default, Clone)]
struct Fact {
    pending: BTreeSet<usize>,
    moved: bool,
    nominal: Option<usize>,
    alternatives: BTreeSet<usize>,
    children: BTreeMap<usize, Fact>,
}
impl Fact {
    fn obligations(&self) -> Checked<BTreeSet<usize>> {
        let mut ids = self.pending.clone();
        for field in self.children.values() {
            for id in field.obligations()? {
                if !ids.insert(id) {
                    return Err("duplicate outcome owner");
                }
            }
        }
        Ok(ids)
    }

    fn unrestricted(&self) -> Checked<()> {
        if self.obligations()?.is_empty() {
            Ok(())
        } else {
            Err("outstanding outcome would be lost")
        }
    }
    fn merge(&mut self, other: &Self) -> Checked<()> {
        if self.moved != other.moved
            || self.pending != other.pending
            || self.obligations()? != other.obligations()?
        {
            return Err("unequal outcome ownership on continuing edges");
        }
        let before = self.obligations()?;
        if self.nominal != other.nominal {
            return Err("different nominal identities at join");
        }
        self.alternatives.extend(&other.alternatives);
        self.children
            .retain(|id, _| other.children.contains_key(id));
        for (id, child) in &mut self.children {
            child.merge(&other.children[id])?
        }
        if self.obligations()? != before {
            return Err("outcome changed field at join");
        }
        Ok(())
    }
    fn scalar(&self) -> Checked<()> {
        if self.nominal.is_some() {
            Err("unexpected composite operand")
        } else {
            Ok(())
        }
    }
}
pub(super) fn narrow(tags: &mut BTreeSet<usize>, tag: usize, positive: bool) -> bool {
    if positive {
        let reachable = tags.contains(&tag);
        *tags = [tag].into();
        return reachable;
    }
    if tags.len() == 1 && tags.contains(&tag) {
        return false;
    }
    tags.remove(&tag);
    true
}

// A place is a view of a live binding. A temporary already owns its
// inventory, so observing it or dropping its siblings must account for it.
struct Evaluated<'a> {
    root: Option<&'a str>,
    fact: Fact,
}
impl<'a> Evaluated<'a> {
    fn temporary(fact: Fact) -> Self {
        Self { root: None, fact }
    }

    fn observe(self) -> Checked<Fact> {
        if self.root.is_none() {
            self.fact.unrestricted()?;
        }
        Ok(self.fact)
    }

    fn transfer(self, state: &mut State<'a>) -> Checked<Fact> {
        if let Some(name) = self.root {
            let selected = self.fact.obligations()?;
            if !selected.is_empty() {
                let owner = &mut state.get_mut(name).ok_or("missing outcome origin")?.1;
                if owner.obligations()? != selected {
                    return Err("partial outcome move");
                }
                *owner = Fact {
                    nominal: owner.nominal,
                    moved: true,
                    ..Fact::default()
                };
            }
        }
        Ok(self.fact)
    }
}

struct Replay<'a> {
    p: &'a Program<'a>,
    fuel: std::cell::Cell<usize>,
    depth: std::cell::Cell<usize>,
}
impl<'a> Replay<'a> {
    fn charge(&self) -> Checked<()> {
        self.fuel.set(
            self.fuel
                .get()
                .checked_sub(1)
                .ok_or("structural replay capacity exceeded")?,
        );
        Ok(())
    }
    fn unknown(&self, ty: &str) -> Fact {
        let Some(d) = self.p.composites.iter().find(|d| d.name.text == ty) else {
            return Fact::default();
        };
        Fact {
            nominal: Some(d.name.offset),
            alternatives: d.variants.iter().map(|(n, _)| n.offset).collect(),
            children: BTreeMap::new(),
            ..Fact::default()
        }
    }
    fn fields(&self, v: &Fact) -> Checked<&'a [(Token<'a>, Token<'a>)]> {
        let d = self
            .p
            .composites
            .iter()
            .find(|d| Some(d.name.offset) == v.nominal)
            .ok_or("unknown composite declaration")?;
        if d.variants.is_empty() {
            return Ok(&d.fields);
        }
        if v.alternatives.len() != 1 {
            return Err("ambiguous payload projection");
        }
        d.variants
            .iter()
            .find(|(t, _)| v.alternatives.contains(&t.offset))
            .map(|(_, fs)| fs.as_slice())
            .ok_or("unrelated tag")
    }
    fn child<'b>(&self, v: &'b mut Fact, k: Token) -> Checked<&'b mut Fact> {
        let (field, ty) = self
            .fields(v)?
            .iter()
            .find(|(n, _)| n.text == k.text)
            .ok_or("absent payload field")?;
        Ok(v.children
            .entry(field.offset)
            .or_insert_with(|| self.unknown(ty.text)))
    }
    fn tag(&self, e: &E) -> Option<(usize, usize)> {
        let E::Field(base, tag) = e else { return None };
        let E::Atom(n) = **base else { return None };
        let d = self.p.composites.iter().find(|d| d.name.text == n.text)?;
        let (t, _) = d.variants.iter().find(|(t, _)| t.text == tag.text)?;
        Some((d.name.offset, t.offset))
    }
    fn construct(
        &self,
        base: &E<'a>,
        args: &[(Token<'a>, E<'a>)],
        state: &mut State<'a>,
    ) -> Checked<Fact> {
        let mut v = if let Some((id, tag)) = self.tag(base) {
            Fact {
                nominal: Some(id),
                alternatives: [tag].into(),
                ..Fact::default()
            }
        } else {
            let E::Atom(name) = base else {
                return Err("bad constructor");
            };
            let v = self.unknown(name.text);
            if !v.alternatives.is_empty() {
                return Err("missing discriminator");
            }
            v
        };
        let fields = self.fields(&v)?;
        if fields.len() != args.len() {
            return Err("incomplete product");
        }
        for (name, e) in args {
            let (field, ty) = fields
                .iter()
                .find(|(f, _)| f.text == name.text)
                .ok_or("unknown field")?;
            let x = self.value(e, state)?;
            if x.nominal != self.unknown(ty.text).nominal
                || v.children.insert(field.offset, x).is_some()
            {
                return Err("invalid product member");
            }
        }
        // Check before a projection can hide a second owner in a temporary.
        v.obligations()?;
        Ok(v)
    }
    fn value(&self, e: &E<'a>, state: &mut State<'a>) -> Checked<Fact> {
        self.expr(e, state)?.transfer(state)
    }
    fn observe(&self, e: &E<'a>, state: &mut State<'a>) -> Checked<Fact> {
        self.expr(e, state)?.observe()
    }
    fn expr(&self, e: &E<'a>, state: &mut State<'a>) -> Checked<Evaluated<'a>> {
        self.charge()?;
        match e {
            E::Atom(n) if n.kind == "number" || n.boolean() => (),
            E::Atom(n) => {
                let fact = &state.get(n.text).ok_or("unknown structural local")?.1;
                if fact.moved {
                    return Err("use after outcome transfer");
                }
                return Ok(Evaluated {
                    root: Some(n.text),
                    fact: fact.clone(),
                });
            }
            E::Field(..) if self.tag(e).is_some() => {
                return self.construct(e, &[], state).map(Evaluated::temporary)
            }
            E::Field(base, k) => {
                let mut parent = self.expr(base, state)?;
                let fact = self.child(&mut parent.fact, *k)?.clone();
                if parent.root.is_none() && parent.fact.obligations()? != fact.obligations()? {
                    return Err("projection discards a pending outcome");
                }
                return Ok(Evaluated {
                    root: parent.root,
                    fact,
                });
            }
            E::Construct(base, args) => {
                return self.construct(base, args, state).map(Evaluated::temporary)
            }
            E::Negate(_, x) => self.observe(x, state)?.scalar()?,
            E::Binary(op, l, r) => {
                let x = self.observe(l, state)?;
                if op.text == "&&" {
                    x.scalar()?;
                    let mut edge = state.clone();
                    self.assume(l, true, &mut edge)?;
                    self.observe(r, &mut edge)?.scalar()?;
                } else if matches!(op.text, "==" | "!=") {
                    let y = if let Some((d, _)) = self.tag(r) {
                        Some(d)
                    } else {
                        self.observe(r, state)?.nominal
                    };
                    if x.nominal != y {
                        return Err("different nominal types in comparison");
                    }
                } else {
                    x.scalar()?;
                    self.observe(r, state)?.scalar()?;
                }
            }
            E::Call(Some(module), _, args) => {
                if !self.p.imports.iter().any(|m| m.text == module.text) {
                    return Err("unknown structural import");
                }
                for arg in args {
                    let x = self.value(arg, state)?;
                    x.scalar()?;
                    x.unrestricted()?;
                }
            }
            E::Call(None, name, args) => {
                let f = self
                    .p
                    .functions
                    .iter()
                    .find(|f| f.name.text == name.text)
                    .ok_or("unknown structural call")?;
                if args.len() != f.parameters.len() {
                    return Err("wrong argument count");
                }
                let mut scope = State::new();
                for ((n, ty), arg) in f.parameters.iter().zip(args) {
                    let v = self.value(arg, state)?;
                    if v.nominal != self.unknown(ty.name.text).nominal {
                        return Err("nominal argument mismatch");
                    }
                    if scope.insert(n.text, (false, v)).is_some() {
                        return Err("duplicate call parameter");
                    }
                }
                let result = self.unknown(f.result.name.text);
                let mut arguments = Fact::default();
                for (i, (_, v)) in scope.values().enumerate() {
                    arguments.children.insert(i, v.clone());
                }
                let expected = arguments.obligations()?;
                if result.nominal.is_some() {
                    if self.depth.get() >= 16 {
                        return Err("composite call depth exceeded");
                    }
                    self.depth.set(self.depth.get() + 1);
                    let mut summary = None;
                    self.block(&f.body, &mut scope, result.nominal, &mut summary)?;
                    self.depth.set(self.depth.get() - 1);
                    let summary = summary.unwrap_or(result);
                    if summary.obligations()? != expected {
                        return Err("call changed outcome obligations");
                    }
                    return Ok(Evaluated::temporary(summary));
                }
                arguments.unrestricted()?;
            }
            _ => return Err("unsupported structural operation"),
        }
        Ok(Evaluated::temporary(Fact::default()))
    }
    fn place<'b>(&self, e: &E<'a>, state: &'b mut State<'a>) -> Checked<Option<&'b mut Fact>> {
        match e {
            E::Atom(n) => Ok(state.get_mut(n.text).map(|(_, v)| v)),
            E::Field(base, k) => match self.place(base, state)? {
                None => Ok(None),
                Some(v) => Ok(Some(self.child(v, *k)?)),
            },
            _ => Ok(None),
        }
    }
    fn assume(&self, e: &E<'a>, taken: bool, state: &mut State<'a>) -> Checked<bool> {
        if let E::Binary(op, left, right) = e {
            if op.text == "&&" && taken {
                let first = self.assume(left, true, state)?;
                return Ok(self.assume(right, true, state)? && first);
            }
            if matches!(op.text, "==" | "!=") {
                if let Some((nominal, tag)) = self.tag(right) {
                    if let Some(v) = self.place(left, state)? {
                        if v.nominal != Some(nominal) {
                            return Err("tag from another declaration");
                        }
                        return Ok(narrow(&mut v.alternatives, tag, taken == (op.text == "==")));
                    }
                }
            }
        }
        Ok(true)
    }
    fn branch(
        &self,
        exit: &Exit<'a>,
        state: &mut State<'a>,
        ret: Option<usize>,
        returns: &mut Option<Fact>,
        header: Option<&State<'a>>,
    ) -> Checked<bool> {
        let [yes, no] = exit.arms().ok_or("missing conditional arms")?;
        let mut next: Option<State> = None;
        if let Exit::When { condition, .. } = exit {
            self.observe(condition, state)?.scalar()?
        }
        for (arm, taken) in [(yes, true), (no, false)] {
            let mut edge = state.clone();
            if let Exit::When { condition, .. } = exit {
                if !self.assume(condition, taken, &mut edge)? {
                    continue;
                }
            }
            if self.region(arm, &mut edge, ret, returns, header)? {
                for (n, (_, v)) in &edge {
                    if !state.contains_key(n) {
                        v.unrestricted()?
                    }
                }
                edge.retain(|n, _| state.contains_key(n));
                if let Some(ref mut old) = next {
                    for (n, (_, v)) in old {
                        v.merge(&edge[n].1)?
                    }
                } else {
                    next = Some(edge)
                }
            }
        }
        if let Some(edge) = next {
            *state = edge;
            Ok(true)
        } else {
            Ok(false)
        }
    }
    fn block(
        &self,
        b: &Block<'a>,
        state: &mut State<'a>,
        ret: Option<usize>,
        returns: &mut Option<Fact>,
    ) -> Checked<bool> {
        self.region(b, state, ret, returns, None)
    }

    // Explicit transfers may leave a nested arm without reaching its join.
    // Each such edge must preserve the outer owners and leave no local owner.
    fn loop_edge(&self, header: &State<'a>, edge: &State<'a>) -> Checked<()> {
        for (n, (_, v)) in edge {
            self.charge()?;
            if let Some((_, before)) = header.get(n) {
                before.clone().merge(v)?;
            } else {
                v.unrestricted()?;
            }
        }
        Ok(())
    }
    fn region(
        &self,
        b: &Block<'a>,
        state: &mut State<'a>,
        ret: Option<usize>,
        returns: &mut Option<Fact>,
        header: Option<&State<'a>>,
    ) -> Checked<bool> {
        for s in &b.statements {
            self.charge()?;
            match s {
                Statement::Bind {
                    name,
                    mutable,
                    value,
                    annotation,
                } => {
                    let v = self.value(value, state)?;
                    if annotation.is_some_and(|ty| self.unknown(ty.name.text).nominal != v.nominal)
                    {
                        return Err("binding changes nominal identity");
                    }
                    if state.insert(name.text, (*mutable, v)).is_some() {
                        return Err("duplicate binding");
                    }
                }
                Statement::Set { name, value } | Statement::FieldSet(name, _, value) => {
                    let src = self.value(value, state)?;
                    let (true, dest) = state.get_mut(name.text).ok_or("unknown destination")?
                    else {
                        return Err("immutable destination");
                    };
                    let mut cursor = dest;
                    if let Statement::FieldSet(_, path, _) = s {
                        if cursor.moved {
                            return Err("field assignment after outcome transfer");
                        }
                        for k in path {
                            cursor = self.child(cursor, *k)?
                        }
                    }
                    if cursor.nominal != src.nominal {
                        return Err("assignment changes nominal identity");
                    }
                    cursor.unrestricted()?;
                    *cursor = src
                }
                Statement::Branch { branch, .. } => {
                    if !self.branch(branch, state, ret, returns, header)? {
                        return Ok(false);
                    }
                }
                Statement::While {
                    condition, body, ..
                } => {
                    for (w, v) in state.values_mut() {
                        if *w && !v.moved {
                            v.unrestricted()?;
                            if let Some(d) = self
                                .p
                                .composites
                                .iter()
                                .find(|d| Some(d.name.offset) == v.nominal)
                            {
                                *v = self.unknown(d.name.text)
                            }
                        }
                    }
                    self.observe(condition, state)?.scalar()?;
                    let mut edge = state.clone();
                    self.assume(condition, true, &mut edge)?;
                    if self.region(body, &mut edge, ret, returns, Some(state))? {
                        self.loop_edge(state, &edge)?;
                    }
                }
                _ => return Err("nonpublic composite operation"),
            }
        }
        match &b.exit {
            Exit::Fallthrough(_) => return Ok(true),
            Exit::Return(e) => {
                let x = self.value(e, state)?;
                for (_, v) in state.values() {
                    v.unrestricted()?
                }
                if x.nominal != ret {
                    return Err("nominal return mismatch");
                }
                if let Some(old) = returns {
                    old.merge(&x)?
                } else {
                    *returns = Some(x)
                }
            }
            Exit::If { .. } | Exit::When { .. } => {
                return self.branch(&b.exit, state, ret, returns, header)
            }
            Exit::Break { .. } | Exit::Continue { .. } => {
                self.loop_edge(header.ok_or("transfer outside loop")?, state)?
            }
            Exit::Unreachable(_) => (),
            Exit::ReturnUnit(_) if ret.is_none() => {
                for (_, v) in state.values() {
                    v.unrestricted()?
                }
            }
            _ => return Err("unsupported structural exit"),
        }
        Ok(false)
    }
}

pub(crate) fn result_tags(p: &Program, name: &str) -> Option<BTreeSet<usize>> {
    let f = p.functions.iter().find(|f| f.name.text == name)?;
    let d = p
        .composites
        .iter()
        .find(|d| d.name.text == f.result.name.text && !d.variants.is_empty())?;
    let replay = Replay {
        p,
        fuel: std::cell::Cell::new(crate::budget::TOKENS),
        depth: std::cell::Cell::new(0),
    };
    let mut state = f
        .parameters
        .iter()
        .map(|(n, t)| (n.text, (false, replay.unknown(t.name.text))))
        .collect();
    let mut summary = None;
    replay
        .block(&f.body, &mut state, Some(d.name.offset), &mut summary)
        .ok()?;
    let tags = summary?.alternatives;
    Some(
        d.variants
            .iter()
            .enumerate()
            .filter_map(|(i, (n, _))| tags.contains(&n.offset).then_some(i))
            .collect(),
    )
}

pub(crate) fn verify(p: &Program) -> Checked<()> {
    let replay = Replay {
        p,
        fuel: std::cell::Cell::new(crate::budget::TOKENS),
        depth: std::cell::Cell::new(0),
    };
    for f in &p.functions {
        let mut state = f
            .parameters
            .iter()
            .map(|(n, t)| (n.text, (false, replay.unknown(t.name.text))))
            .collect();
        replay.block(
            &f.body,
            &mut state,
            replay.unknown(f.result.name.text).nominal,
            &mut None,
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn generic_pending_outcomes_follow_specialized_operations() {
        fn run(body: &str) -> Checked<BTreeSet<usize>> {
            let source = format!(
                "either Outcome{{Ok Failed}}
                bundle Box<T>{{item:T}}
                either Choice<T>{{Empty Full{{payload:T}}}}
                bundle Pair<T>{{first:T second:T}}
                bundle Container<T>{{outcome:T marker:bool}}
                function relay<T>(value:T)->T{{return value}}
                function before<T>(observed:bool,v:T)->T{{return v}}
                function after<T>(v:T,observed:bool)->T{{return v}}
                function container<T>(v:T)->Container<T>{{return Container<T>{{outcome:v marker:true}}}}
                function example<T>(value:T)->T{{
                    bind marker to Container<T>{{outcome:relay(value) marker:true}}.marker
                    return value
                }}
                function wrap<T>(v:T)->Choice<Box<T>>{{
                    return Choice<Box<T>>.Full{{payload:Box<T>{{item:relay(v)}}}}
                }}
                function route<T>(x:T,b:bool)->T{{{body}}}
                function entry(x:Outcome,b:bool)->Outcome{{return route(x,b)}}"
            );
            let g = crate::check::typed::generics::specialize(&source)
                .unwrap()
                .unwrap();
            let tokens = crate::lexer::lex(&source).unwrap();
            let (original, syntax) =
                crate::parser::parse_module(tokens.clone(), source.len(), true).unwrap();
            let view = g.instantiate(&original, &syntax, &tokens, 0).unwrap();
            let expansion = crate::check::composite::specialized(&view.program).unwrap();
            let concrete = crate::council::generic::check(&g, 0, &expansion.ops).unwrap();
            let p = &concrete.program;
            let entry = p.functions.iter().find(|f| f.name.text == "entry").unwrap();
            let replay = Replay {
                p,
                fuel: std::cell::Cell::new(1000),
                depth: std::cell::Cell::new(0),
            };
            let mut x = replay.unknown(entry.parameters[0].1.name.text);
            let result = x.nominal;
            x.pending.insert(73);
            let mut state = State::from([("x", (false, x)), ("b", (false, Fact::default()))]);
            let mut summary = None;
            replay.block(&entry.body, &mut state, result, &mut summary)?;
            summary.ok_or("no return")?.obligations()
        }
        for body in [
            "return relay(x)",
            "return relay(relay(x))",
            "return before(x==x,relay(x))",
            "return container(relay(x)).outcome",
            "return Box<Container<T>>{item:container(x)}.item.outcome",
            "bind c to container(x) bind marker to c.marker return c.outcome",
            "bind c to container(x) if c.marker && c.outcome==c.outcome{return c.outcome} return c.outcome",
            "bind c to container(x) bind snapshot to c return snapshot.outcome",
            "start c at container(x) set c to container(relay(c.outcome)) return c.outcome",
            "if b{bind same to x==x} return x",
            "return Container<T>{marker:x==x outcome:x}.outcome",
            "if b{return x} return relay(x)",
            "bind w to wrap(x) if w==Choice<Box<T>>.Full{return relay(w.payload.item)} return x",
            "start w at Choice<Box<T>>.Empty if b{set w to wrap(x)}else{set w to wrap(relay(x))} if w==Choice<Box<T>>.Full{return w.payload.item} return x",
        ] {
            assert_eq!(run(body), Ok([73].into()), "{body}");
        }
        assert_eq!(
            run("return example(x)"),
            Err("projection discards a pending outcome")
        );
        for body in [
            "bind marker to container(x).marker return x",
            "bind marker to Box<Container<T>>{item:container(x)}.item.marker return x",
            "bind same to relay(x)==x return x",
            "bind same to x==relay(x) return x",
            "if relay(x)==Outcome.Ok{return x} return x",
            "if b && container(x).marker{return x} return x",
            "if b{bind marker to container(x).marker} return x",
            "return after(x,x==x)",
            "return after(relay(x),x==x)",
            "return Container<T>{outcome:x marker:x==x}.outcome",
            "bind c to container(x) bind snapshot to relay(c) return c.outcome",
            "start c at container(x) bind moved to c set c.marker to true return moved.outcome",
            "start c at container(x) set c to container(Outcome.Ok) return c.outcome",
            "bind c to container(x) bind moved to c.outcome bind m to c.marker return moved",
            "bind w to wrap(x) return x",
            "bind w to Pair<T>{first:x second:x} return w.first",
            "return Pair<T>{first:x second:x}.first",
            "if b{bind w to wrap(x)} return x",
            "start w at Choice<Box<T>>.Empty if b{set w to wrap(x)} return x",
        ] {
            assert!(run(body).is_err(), "{body}");
        }
    }
    #[test]
    fn pending_siblings_retain_distinct_identities() {
        fn run(body: &str) -> Checked<BTreeSet<usize>> {
            let text = format!(
                "either T{{A B}} bundle Pair{{left:T right:T}}
                function pair(a:T,b:T)->Pair{{return Pair{{left:a right:b}}}}
                function entry(x:T,y:T)->Pair{{{body}}}"
            );
            let p = crate::parser::parse(crate::lexer::lex(&text).unwrap(), text.len()).unwrap();
            let replay = Replay {
                p: &p,
                fuel: std::cell::Cell::new(500),
                depth: std::cell::Cell::new(0),
            };
            let mut x = replay.unknown("T");
            let mut y = x.clone();
            x.pending.insert(73);
            y.pending.insert(74);
            let mut state = State::from([("x", (false, x)), ("y", (false, y))]);
            let mut summary = None;
            replay.block(
                &p.functions[1].body,
                &mut state,
                replay.unknown("Pair").nominal,
                &mut summary,
            )?;
            summary.ok_or("no return")?.obligations()
        }
        for body in [
            "return pair(y,x)",
            "bind p to pair(x,y) bind seen to p.left==p.right return p",
            "start p at pair(x,y) bind snapshot to p set p to pair(T.A,T.B) return snapshot",
        ] {
            assert_eq!(run(body), Ok([73, 74].into()), "{body}");
        }
        for body in [
            "bind p to pair(x,y) return pair(p.left,p.right)",
            "return pair(pair(x,y).left,y)",
            "return pair(x,pair(x,y).right)",
            "start p at pair(x,y) set p.left to T.A return p",
            "start p at pair(x,y) set p to pair(T.A,T.B) return p",
        ] {
            assert!(run(body).is_err(), "{body}");
        }
    }

    #[test]
    fn outcome_edges_are_checked_on_mairon_operations() {
        let run = |body: &str| -> Checked<BTreeSet<usize>> {
            let text=format!("either T{{A B}} bundle W{{item:T}} function relay(x:T)->T{{return x}} function f(t:T,b:bool)->T{{{body}}}");
            let p = crate::parser::parse(crate::lexer::lex(&text).unwrap(), text.len()).unwrap();
            let replay = Replay {
                p: &p,
                fuel: std::cell::Cell::new(500),
                depth: std::cell::Cell::new(0),
            };
            let mut t = replay.unknown("T");
            let ret = t.nominal;
            t.pending.insert(73);
            let mut state = State::from([("t", (false, t)), ("b", (false, Fact::default()))]);
            let mut summary = None;
            replay.block(&p.functions[1].body, &mut state, ret, &mut summary)?;
            summary.ok_or("no return")?.obligations()
        };
        for body in [
            "bind w to W{item:relay(t)} return w.item",
            "if t==T.A{return t} return relay(t)",
            "start w at W{item:T.A} if b{set w.item to t}else{set w to W{item:t}} return w.item",
            "while b{break} return t",
            "while b{if b{bind same to t==t break}} return t",
        ] {
            assert_eq!(run(body), Ok([73].into()), "{body}")
        }
        for body in [
            "return T.A",
            "bind x to t return t",
            "start w at W{item:t} set w.item to T.A return w.item",
            "if b{bind x to t} return t",
            "if b{return T.A} return t",
            "while b{bind x to t break} return t",
            "while b{if b{bind x to relay(t) break}} return t",
            "while b{if b{bind x to relay(t) continue}} return t",
        ] {
            assert!(run(body).is_err(), "{body}")
        }
    }
    #[test]
    fn replay_does_not_depend_on_elaborator_rejection() {
        for source in [
            "bundle A{x:natural} bundle B{x:natural} function f()->A{return B{x:0}}",
            "bundle A{x:natural y:natural} function f()->A{return A{x:0 x:1}}",
            "either T{A B{x:natural}} function f(t:T)->natural{return t.x}",
            "either T{A B{x:natural}} function f()->natural{start t at T.B{x:2} set t to T.A return t.x}",
            "either T{A B{x:natural}} function f(b:bool)->natural{start t at T.B{x:2} if b{set t to T.A} return t.x}",
            "either T{A B{x:natural}} function f()->T{return T.B}",
        ]{
            let p=crate::parser::parse(crate::lexer::lex(source).unwrap(),source.len()).unwrap();
            assert!(verify(&p).is_err(),"{source}");
        }
    }
}
