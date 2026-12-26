use super::*;

// Compare actual IR call operands against independently resolved syntax.
pub(super) fn check_sites(
    programs: &[Program<'_>],
    imports: &[HashMap<String, usize>],
    functions: &[typed::TypedFunction<'_>],
) -> Result<Vec<(usize, usize, usize)>, Diagnostic> {
    let sites = source_sites(programs, imports)?;
    verify_sites(&sites, &typed::call_sites(functions))?;
    Ok(sites)
}

fn verify_sites(
    sites: &[(usize, usize, usize)],
    resolved: &HashMap<usize, (usize, usize)>,
) -> Result<(), Diagnostic> {
    for &(site, caller, target) in sites {
        if resolved.get(&site) != Some(&(caller, target)) {
            return Err(Diagnostic(
                site,
                1,
                "call resolution disagrees with admitted syntax".into(),
            ));
        }
    }
    if sites.len() != resolved.len() {
        return Err(Diagnostic(
            0,
            1,
            "call evidence contains extraneous sites".into(),
        ));
    }
    Ok(())
}

fn source_sites(
    programs: &[Program<'_>],
    imports: &[HashMap<String, usize>],
) -> Result<Vec<(usize, usize, usize)>, Diagnostic> {
    let declarations: Vec<HashMap<_, _>> = programs
        .iter()
        .map(|p| p.functions.iter().map(|f| (f.name.text, f)).collect())
        .collect();
    let mut sites = Vec::new();
    for (module, p) in programs.iter().enumerate() {
        if declarations[module].len() != p.functions.len() {
            return Err(Diagnostic(0, 1, "ambiguous function declaration".into()));
        }
        for f in &p.functions {
            if f.name.text == "UnseenSource" {
                return Err(f.name.error("UnseenSource is a host-issued capability"));
            }
            if f.name.text == "Unseen" {
                return Err(f.name.error("Unseen is a built-in constructor"));
            }
            let mut blocks = vec![&f.body];
            let mut expressions = Vec::new();
            while let Some(block) = blocks.pop() {
                for stmt in &block.statements {
                    match stmt {
                        Statement::FieldSet(t, ..) => {
                            return Err(t.error("unresolved field assignment"))
                        }
                        Statement::Set { name, value } => {
                            expressions.push(value);
                            if let Some(s) = &p.arrays {
                                expressions.extend(s.extra_indices(name.offset));
                            }
                            if let Some(crate::parser::arrays::Access::Index(_, index)) =
                                p.arrays.as_ref().and_then(|s| s.accesses.get(&name.offset))
                            {
                                expressions.push(index);
                            }
                        }
                        Statement::Bind { value, .. } => expressions.push(value),
                        Statement::Close(..) => (),
                        Statement::Branch { branch, .. } => {
                            if let Exit::When { condition, .. } = branch.as_ref() {
                                expressions.push(condition);
                            }
                            blocks.extend(
                                branch
                                    .arms()
                                    .ok_or_else(|| f.name.error("invalid conditional syntax"))?,
                            );
                        }
                        Statement::While {
                            condition, body, ..
                        } => {
                            expressions.push(condition);
                            blocks.push(body);
                        }
                    }
                }
                match &block.exit {
                    Exit::Return(value) | Exit::Shadow(_, value) => expressions.push(value),
                    Exit::When { condition, yes, no } => {
                        expressions.push(condition);
                        blocks.extend([yes.as_ref(), no.as_ref()]);
                    }
                    Exit::If { yes, no, .. } => blocks.extend([yes.as_ref(), no.as_ref()]),
                    Exit::Open {
                        success, failure, ..
                    } => blocks.extend([success.as_ref(), failure.as_ref()]),
                    Exit::Unreachable(_)
                    | Exit::Fallthrough(_)
                    | Exit::ReturnUnit(_)
                    | Exit::Break { .. }
                    | Exit::Continue { .. } => (),
                }
            }
            while let Some(expr) = expressions.pop() {
                match expr {
                    Expression::Construct(_, fields) if p.arrays.is_some() => {
                        expressions.extend(fields.iter().map(|(_, v)| v))
                    }
                    Expression::Field(..) | Expression::Construct(..) => {
                        return Err(expr.site().error("unresolved composite expression"))
                    }
                    Expression::Atom(t) => {
                        if let Some(s) = &p.arrays {
                            expressions.extend(s.extra_indices(t.offset));
                            if let Some(items) = s.literals.get(&t.offset) {
                                expressions.extend(items.iter().map(|(_, e)| e))
                            }
                            if let Some(crate::parser::arrays::Access::Index(_, index)) =
                                s.accesses.get(&t.offset)
                            {
                                expressions.push(index)
                            }
                        }
                    }
                    Expression::Borrow(..) => (),
                    Expression::Acquire(_, source) | Expression::Negate(_, source) => {
                        expressions.push(source)
                    }
                    Expression::Binary(_, left, right) => {
                        expressions.extend([left.as_ref(), right.as_ref()])
                    }
                    Expression::Call(alias, name, args) => {
                        expressions.extend(args);
                        if alias.is_none() && name.text == "Unseen" {
                            continue;
                        }
                        let error = || name.error("call resolution disagrees with admitted syntax");
                        let target_module = match alias {
                            Some(q) => *imports[module].get(q.text).ok_or_else(error)?,
                            None => module,
                        };
                        let target = declarations[target_module]
                            .get(name.text)
                            .ok_or_else(error)?;
                        let id = target.name.offset;
                        if alias.is_some() && !target.public {
                            return Err(error());
                        }
                        sites.push((name.offset, f.name.offset, id));
                    }
                }
            }
        }
    }
    sites.sort_unstable();
    Ok(sites)
}

pub(super) fn contains_repetition(programs: &[Program]) -> bool {
    let mut pending: Vec<_> = programs
        .iter()
        .flat_map(|p| p.functions.iter().map(|f| &f.body))
        .collect();
    while let Some(block) = pending.pop() {
        for statement in &block.statements {
            match statement {
                Statement::While { .. } => return true,
                Statement::Branch { branch, .. } => {
                    pending.extend(branch.arms().into_iter().flatten())
                }
                _ => (),
            }
        }
        if matches!(block.exit, Exit::Unreachable(_)) {
            return true;
        }
        pending.extend(block.exit.arms().into_iter().flatten());
    }
    false
}

pub(crate) fn verify_call_record(
    programs: &[Program<'_>],
    imports: &[HashMap<String, usize>],
    record: &serde_json::Value,
) -> Result<bool, String> {
    let repeated = contains_repetition(programs);
    if repeated && record["cost_scope"] != "static-call-sites"
        || !repeated && record.get("cost_scope").is_some()
    {
        return Err("call certificate scope differs from source control flow".into());
    }
    let sites =
        source_sites(programs, imports).map_err(|_| "cannot reconstruct source call sites")?;
    if record["sites"] != serde_json::json!(sites) {
        return Err("certificate call sites differ from source".into());
    }
    let entries = record["bounds"].as_object().ok_or("missing call bounds")?;
    let mut bounds = HashMap::new();
    for f in programs.iter().flat_map(|p| &p.functions) {
        let id = f.name.offset;
        let pair = entries
            .get(&id.to_string())
            .and_then(|v| v.as_array())
            .ok_or("missing function bound")?;
        let [rank, cost] = pair.as_slice() else {
            return Err("invalid call bound".into());
        };
        let integer = |v: &serde_json::Value| {
            v.as_u64()
                .and_then(|n| usize::try_from(n).ok())
                .ok_or("invalid bound integer")
        };
        bounds.insert(id, (integer(rank)?, integer(cost)?));
    }
    let edges = sites
        .into_iter()
        .map(|(_, a, b)| (a, b))
        .collect::<Vec<_>>();
    if bounds.len() != entries.len() || !valid_call_bounds(&bounds, &edges) {
        return Err("invalid source call-bound certificate".into());
    }
    Ok(repeated)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cyclic_call_bounds_require_static_scope() {
        let source =
            "function main()->natural{start i at 0 while i < 10 {set i to i + 1} return i}";
        let programs =
            [crate::parser::parse(crate::lexer::lex(source).unwrap(), source.len()).unwrap()];
        let imports = [HashMap::new()];
        let mut record = serde_json::json!({"sites":[], "bounds":{(source.find("main").unwrap().to_string()):[1,1]}});
        assert!(verify_call_record(&programs, &imports, &record).is_err());
        record["cost_scope"] = "static-call-sites".into();
        assert_eq!(verify_call_record(&programs, &imports, &record), Ok(true));
        record["cost_scope"] = "runtime".into();
        assert!(verify_call_record(&programs, &imports, &record).is_err());
    }

    #[test]
    fn admitted_syntax_rejects_missing_extra_and_redirected_calls() {
        let source = "function f()->natural{return 1} function g()->natural{return f()}";
        let programs =
            [crate::parser::parse(crate::lexer::lex(source).unwrap(), source.len()).unwrap()];
        let imports = [HashMap::new()];
        let typed = typed::TypedProject::resolve(&programs, &imports, [0; 32]).unwrap();
        let site = source.rfind("f()").unwrap();
        let resolved = typed::call_sites(&typed.functions);
        let sites = source_sites(&programs, &imports).unwrap();
        assert!(verify_sites(&sites, &resolved).is_ok());
        assert!(verify_sites(&sites, &HashMap::new()).is_err());
        let mut extra = resolved.clone();
        extra.insert(0, (0, 0));
        assert!(verify_sites(&sites, &extra).is_err());
        let mut redirected = resolved;
        redirected.get_mut(&site).unwrap().1 = site;
        assert!(verify_sites(&sites, &redirected).is_err());
    }
}
