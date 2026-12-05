use super::*;

// Resolve calls again from module declarations, independently of the resolver's
// symbol tables. Offsets refer to the admitted snapshot across all modules.
pub(super) fn check_sites(
    programs: &[Program<'_>],
    imports: &[HashMap<String, usize>],
    functions: &[TypedFunction<'_>],
    calls: &HashMap<usize, usize>,
    symbols: &HashMap<usize, usize>,
) -> Result<Vec<(usize, usize, usize)>, Diagnostic> {
    let sites = source_sites(programs, imports)?;
    for &(site, _, target) in &sites {
        if calls
            .get(&site)
            .and_then(|i| functions.get(*i))
            .map(|f| f.syntax.name.offset)
            != Some(target)
            || symbols.get(&site) != Some(&target)
        {
            return Err(Diagnostic(
                site,
                1,
                "call resolution disagrees with admitted syntax".into(),
            ));
        }
    }
    if sites.len() != calls.len() {
        return Err(Diagnostic(
            0,
            1,
            "call evidence contains extraneous sites".into(),
        ));
    }
    Ok(sites)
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
                        Statement::Bind { value, .. } => expressions.push(value),
                        Statement::Close(..) => (),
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
                }
            }
            while let Some(expr) = expressions.pop() {
                match expr {
                    Expression::Atom(_) | Expression::Borrow(..) => (),
                    Expression::Acquire(_, source) => expressions.push(source),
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

pub(crate) fn verify_call_record(
    programs: &[Program<'_>],
    imports: &[HashMap<String, usize>],
    record: &serde_json::Value,
) -> Result<(), String> {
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
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn admitted_syntax_rejects_missing_extra_and_redirected_calls() {
        let source = "function f()->u16{return 1} function g()->u16{return f()}";
        let programs =
            [crate::parser::parse(crate::lexer::lex(source).unwrap(), source.len()).unwrap()];
        let imports = [HashMap::new()];
        let typed = typed::TypedProject::resolve(&programs, &imports).unwrap();
        let site = source.rfind("f()").unwrap();
        let check = |calls: &HashMap<usize, usize>, symbols: &HashMap<usize, usize>| {
            check_sites(&programs, &imports, &typed.functions, calls, symbols)
        };
        assert!(check(&HashMap::new(), &typed.symbols).is_err());
        assert!(check(&HashMap::from([(site, 0), (0, 0)]), &typed.symbols).is_err());
        assert!(check(&HashMap::from([(site, 1)]), &typed.symbols).is_err());
        assert!(check(&typed.calls, &HashMap::from([(site, site)])).is_err());
    }
}
