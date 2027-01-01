use super::*;
use typed::records::{members, Operation, Step};

impl State<'_> {
    pub(super) fn check_index(
        &self,
        site: Token<'_>,
        owner: usize,
        at: Token<'_>,
        i: &str,
        length: u128,
    ) -> Result<(), Diagnostic> {
        let query=crate::budget::smt(format_args!("{}(define-fun position () Int {i})\n(assert (or (< position 0) (>= position {length})))",self.facts))
            .map_err(|e|at.property("F1502","resource-limit",e))?;
        if let Some(model) = solver::model(&self.budget, &query, &["position"])
            .map_err(|e| at.property("F1103", "solver", e))?
        {
            let n = model[0];
            let reason = if n < 0 {
                format!("array index {n} must be nonnegative")
            } else {
                format!("array index {n} outside length {length}")
            };
            self.facts.calls.check_model(
                at,
                &[i],
                Obligation::Index {
                    array: site,
                    owner,
                    length,
                },
            )?;
            return Err(at.property("F1102","bounds",format!("invalid access to '{}' ({reason})",site.text)).evidence(serde_json::json!({
                "owner":owner,"access":site.offset,"index":n.to_string(),"length":length.to_string()
            })));
        }
        Ok(())
    }
}

impl Value<'_> {
    fn public(&self, site: Token<'_>, facts: &Facts) -> Result<(String, bool, bool), Diagnostic> {
        match self {
            Self::Array(_, id) | Self::Record(_, id) => Ok((
                format!("arr{id}"),
                facts.calls.arrays.contains(id),
                facts.calls.loop_arrays.contains(id),
            )),
            Self::Num(_, s) | Self::Bool(s) => Ok((
                s.clone(),
                facts.calls.depends(&[s]),
                facts.calls.depends_on_loop(&[s]),
            )),
            _ => Err(site.error("expected public aggregate component")),
        }
    }
}

impl<'a> Checker<'a, '_> {
    fn predicate(
        d: &crate::parser::Composite<'_>,
        root: &str,
    ) -> Result<Option<String>, Diagnostic> {
        fn smt(
            e: &Expression<'_>,
            d: &crate::parser::Composite<'_>,
            root: &str,
        ) -> Result<String, Diagnostic> {
            match e {
                Expression::Atom(n) if n.kind == "number" => Ok(solver::smt_int(n.integer()?)),
                Expression::Field(_, k) => {
                    let (f, _) = d
                        .fields
                        .iter()
                        .find(|(f, _)| f.text == k.text)
                        .ok_or_else(|| k.error("missing predicate field"))?;
                    Ok(format!("(select field{} {root})", f.offset))
                }
                Expression::Binary(op, l, r) => {
                    let name = match op.text {
                        "==" => "=",
                        "!=" => "distinct",
                        "&&" => "and",
                        x => x,
                    };
                    Ok(format!(
                        "({name} {} {})",
                        smt(l, d, root)?,
                        smt(r, d, root)?
                    ))
                }
                _ => Err(e.site().error("invalid composite predicate")),
            }
        }
        d.contract.as_ref().map(|e| smt(e, d, root)).transpose()
    }
    // Only project from admitted inputs, completed calls or preceding versions.
    // Fresh roots must instead discharge their predicate after all fields are set.
    fn established(
        state: &mut State<'_>,
        d: &crate::parser::Composite<'_>,
        root: &str,
    ) -> Result<(), Diagnostic> {
        if let Some(claim) = Self::predicate(d, root)? {
            state.facts.assume(claim);
        }
        if !d.variants.is_empty() {
            let tag = format!("(select tag{} {root})", d.name.offset);
            state
                .facts
                .assume(format!("(and (<= 0 {tag}) (< {tag} {}))", d.variants.len()));
        }
        Ok(())
    }
    fn check_record(
        state: &State<'_>,
        site: Token<'_>,
        d: &crate::parser::Composite<'_>,
        root: &str,
    ) -> Result<(), Diagnostic> {
        if let Some(claim) = Self::predicate(d, root)? {
            Self::require_projection(state, site, &claim, "bundle predicate")?;
        }
        Ok(())
    }
    pub(super) fn record(
        &self,
        f: &Contract<'a>,
        expr: &Term<'a>,
        op: &Operation<'a>,
        state: &mut State<'a>,
    ) -> Result<Value<'a>, Diagnostic> {
        let site = expr.site;
        let result = state.fresh(site, expr.ty, None);
        let (out, _, _) = result.public(site, &state.facts)?;
        let mut dependent = state.facts.calls.path;
        let mut cyclic = state.facts.calls.loop_path;
        match op {
            Operation::Build {
                declaration,
                variant,
                fields,
            } => {
                if let Some(i) = variant {
                    state.facts.assume(format!(
                        "(= (select tag{} {out}) {i})",
                        declaration.name.offset
                    ))
                }
                for (at, k, child) in fields {
                    let value = self.eval(f, child, state)?;
                    self.binding_contract(
                        state,
                        *at,
                        self.typed.records.fields[&k.offset],
                        child.site,
                        &value,
                    )?;
                    let (v, a, b) = value.public(*at, &state.facts)?;
                    dependent |= a;
                    cyclic |= b;
                    state
                        .facts
                        .assume(format!("(= (select field{} {out}) {v})", k.offset));
                }
                Self::check_record(state, site, declaration, &out)?;
            }
            Operation::Test {
                input,
                variant,
                equal,
            } => {
                let Value::Record(d, id) = self.eval(f, input, state)? else {
                    return Err(site.error("invalid variant test"));
                };
                dependent |= state.facts.calls.arrays.contains(&id);
                cyclic |= state.facts.calls.loop_arrays.contains(&id);
                let cmp = if *equal { "=" } else { "distinct" };
                Self::established(state, d, &format!("arr{id}"))?;
                state.facts.assume(format!(
                    "(= {out} ({cmp} (select tag{} arr{id}) {variant}))",
                    d.name.offset
                ))
            }
            Operation::Path {
                owner,
                steps,
                value,
            } => {
                let source = state.take(**owner)?;
                let (mut path, a, b) = source.public(site, &state.facts)?;
                dependent |= a;
                cyclic |= b;
                let mut ty = owner.declaration.ty;
                let mut parents = vec![];
                for step in steps {
                    match (step, ty) {
                        (Step::Field(at, k), Type::Record(d)) => {
                            Self::established(state, d, &path)?;
                            if let Some((Some(tag), _, _)) =
                                members(d).find(|(_, name, _)| name == k)
                            {
                                let claim =
                                    format!("(= (select tag{} {path}) {tag})", d.name.offset);
                                Self::require_projection(state, *at, &claim, "active alternative")?;
                            }
                            let next = format!("(select field{} {path})", k.offset);
                            parents.push((path, Some((d, *k)), String::new()));
                            path = next;
                            ty = self.typed.records.fields[&k.offset];
                        }
                        (Step::Index(_, index, _), Type::Array(shape)) => {
                            let v = self.eval(f, index, state)?;
                            let (_, i) = v.number(index.site)?;
                            dependent |= state.facts.calls.depends(&[i]);
                            cyclic |= state.facts.calls.depends_on_loop(&[i]);
                            state.check_index(site, owner.version, index.site, i, shape.count)?;
                            let next = format!("(select {path} {i})");
                            if let (Value::Record(_, id), [Step::Field(_, k), Step::Index(..)]) =
                                (&source, steps.as_slice())
                            {
                                state.facts.observe_region(*id, Some(k.offset), i, &next);
                            }
                            parents.push((path, None, i.to_string()));
                            path = next;
                            ty = shape.element.ty();
                        }
                        (Step::Length(_), Type::Array(shape)) => path = shape.count.to_string(),
                        _ => return Err(site.error("invalid projection")),
                    }
                }
                if let Some(v) = value {
                    let replacement = self.eval(f, v, state)?;
                    self.binding_contract(state, site, ty, v.site, &replacement)?;
                    let (mut next, a, b) = replacement.public(site, &state.facts)?;
                    dependent |= a;
                    cyclic |= b;
                    for (parent, field, index) in parents.into_iter().rev() {
                        if let Some((d, k)) = field {
                            let key = format!("updated{}_{}", k.offset, site.offset);
                            state.facts.declare(&key, "Int");
                            if !d.variants.is_empty() {
                                let tag = d.name.offset;
                                state.facts.assume(format!(
                                    "(= (select tag{tag} {key}) (select tag{tag} {parent}))"
                                ))
                            }
                            for (_, other, _) in members(d) {
                                let name = other.offset;
                                let value = if other == k {
                                    next.clone()
                                } else {
                                    let prior = format!("(select field{name} {parent})");
                                    // Constrain the preceding value only. The new record
                                    // must still prove its predicate after the update.
                                    if let Some(Some(range)) = self.projections.and_then(|m| {
                                        m.preserved_fields.get(&(site.offset, k.offset, name))
                                    }) {
                                        state.facts.assume(format!(
                                            "(and (<= {} {prior}) (<= {prior} {}))",
                                            solver::smt_int(range.0),
                                            solver::smt_int(range.1)
                                        ));
                                    }
                                    prior
                                };
                                state
                                    .facts
                                    .assume(format!("(= (select field{name} {key}) {value})"));
                            }
                            Self::check_record(state, site, d, &key)?;
                            next = key;
                        } else {
                            next = format!("(store {parent} {index} {next})")
                        }
                    }
                    path = next;
                }
                state.facts.assume(format!("(= {out} {path})"));
            }
        }
        if dependent {
            if matches!(result, Value::Array(..) | Value::Record(..)) {
                state
                    .facts
                    .tags(site.offset, "((as const (Array Int Bool)) true)".into());
                if cyclic {
                    state.facts.calls.loop_arrays.insert(site.offset);
                }
            } else {
                self.constrain_projection(state, expr, &out);
                if cyclic {
                    state.facts.calls.loop_terms.insert(out.clone());
                }
                state.facts.calls.terms.insert(out);
            }
        }
        Ok(result)
    }

    fn require_projection(
        state: &State<'_>,
        site: Token<'_>,
        claim: &str,
        what: &str,
    ) -> Result<(), Diagnostic> {
        let query = crate::budget::smt(format_args!(
            "{}(declare-const witness Int)\n(assert (not {claim}))",
            state.facts
        ))
        .map_err(|e| site.property("F1502", "resource-limit", e))?;
        if solver::model(&state.budget, &query, &["witness"])
            .map_err(|e| site.property("F1103", "solver", e))?
            .is_some()
        {
            return Err(site.property(
                "F1105",
                "bounds",
                format!("cannot establish aggregate {what}"),
            ));
        }
        Ok(())
    }
}
