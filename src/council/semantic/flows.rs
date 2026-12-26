//! Check return origins by walking dependencies backwards from observable
//! return values and branch selectors. The structural replay must pass first.
use crate::{
    check::{
        typed::{Body, End, Instruction, Term, TermKind, TypedFunction, TypedProject},
        Origins,
    },
    Diagnostic,
};
use std::collections::{HashMap, HashSet};

pub(crate) fn verify(
    ir: &TypedProject<'_>,
    claims: &HashMap<usize, Origins>,
) -> Result<(), Diagnostic> {
    if claims.len() != ir.functions.len() {
        return Err(Diagnostic(
            0,
            1,
            "Council provenance replay: incomplete summary table".into(),
        ));
    }
    let mut order: Vec<_> = ir.functions.iter().collect();
    order.sort_unstable_by_key(|f| std::cmp::Reverse(ir.bounds[&f.contract.name.offset].0));
    let mut verified = HashMap::new();
    for f in order {
        let expected = trace(f, &ir.functions, &verified)?;
        let name = f.contract.name;
        if claims.get(&name.offset) != Some(&expected) {
            return Err(name.error(
                "Council provenance replay: return summary disagrees with its dependencies",
            ));
        }
        verified.insert(name.offset, expected);
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum Definition<'a, 'r> {
    Parameter,
    Expression(&'r Term<'a>),
    File(usize),
    Join([Option<usize>; 2]),
}

enum Dependency<'a, 'r> {
    Local(usize),
    Expression(&'r Term<'a>),
}

// Collect definitions and conservatively include every selector in the
// function's observable origins, including selectors before a shared return.
fn index<'a, 'r>(
    mut pending: Vec<&'r Body<'a>>,
    definitions: &mut HashMap<usize, Definition<'a, 'r>>,
    work: &mut Vec<Dependency<'a, 'r>>,
    origins: &mut Origins,
) {
    while let Some(body) = pending.pop() {
        let mut exits = vec![&body.exit];
        for statement in &body.statements {
            let (version, value) = match statement {
                Instruction::Bind(binding, value) => (binding.name.offset, value),
                Instruction::Set(target, value) => (target.site.offset, value),
                Instruction::Loop {
                    condition,
                    body,
                    carried,
                    ..
                } => {
                    work.push(Dependency::Expression(condition));
                    for edge in carried {
                        work.extend([
                            Dependency::Local(edge.input),
                            Dependency::Local(edge.output),
                        ]);
                    }
                    pending.push(body);
                    continue;
                }
                Instruction::Close { .. } => continue,
                Instruction::Branch { branch, joins, .. } => {
                    exits.push(branch);
                    for join in joins {
                        definitions.insert(join.version, Definition::Join(join.incoming));
                    }
                    continue;
                }
            };
            definitions.insert(version, Definition::Expression(value));
        }
        for exit in exits {
            match exit {
                End::Unreachable(_) | End::Fallthrough { .. } => (),
                End::Transfer { versions, .. } => {
                    work.extend(versions.values().copied().map(Dependency::Local))
                }
                End::Return { value, trusted } => {
                    origins.assumption |= trusted.is_some();
                    work.push(Dependency::Expression(value));
                }
                End::When { condition, yes, no } => {
                    work.push(Dependency::Expression(condition));
                    pending.extend([yes.as_ref(), no]);
                }
                End::If { local, yes, no, .. } => {
                    work.push(Dependency::Local(local.version));
                    pending.extend([yes.as_ref(), no]);
                }
                End::Open {
                    result,
                    permit,
                    success,
                    failure,
                    ..
                } => {
                    let permit_id = permit.declaration.name.offset;
                    definitions.insert(result.name.offset, Definition::File(permit_id));
                    origins.external = true;
                    work.push(Dependency::Local(permit_id));
                    pending.extend([success.as_ref(), failure]);
                }
            }
        }
    }
}

fn trace(
    f: &TypedFunction<'_>,
    functions: &[TypedFunction<'_>],
    verified: &HashMap<usize, Origins>,
) -> Result<Origins, Diagnostic> {
    let mut definitions = f
        .contract
        .parameters
        .iter()
        .map(|(binding, _)| (binding.name.offset, Definition::Parameter))
        .collect();
    let mut origins = Origins::default();
    let mut work = Vec::new();
    index(vec![&f.body], &mut definitions, &mut work, &mut origins);
    // Shared local definitions are visited once. The explicit worklist also
    // handles long chains of shallow bindings without native recursion.
    let mut seen = HashSet::new();
    while let Some(dependency) = work.pop() {
        let term = match dependency {
            Dependency::Expression(term) => term,
            Dependency::Local(id) => {
                if seen.insert(id) {
                    match definitions.get(&id) {
                        Some(Definition::Parameter) => origins.arguments = true,
                        Some(Definition::Expression(value)) => {
                            work.push(Dependency::Expression(value))
                        }
                        Some(Definition::File(permit)) => {
                            origins.external = true;
                            work.push(Dependency::Local(*permit));
                        }
                        Some(Definition::Join(incoming)) => {
                            work.extend(incoming.iter().flatten().map(|&id| Dependency::Local(id)));
                        }
                        None => {
                            return Err(f
                                .contract
                                .name
                                .error("Council provenance replay: unknown origin binding"))
                        }
                    }
                }
                continue;
            }
        };
        match &term.kind {
            TermKind::Array(items) => {
                work.extend(items.iter().map(|(_, v)| Dependency::Expression(v)))
            }
            TermKind::Length(..) => (),
            TermKind::Update(w) => {
                work.push(Dependency::Local(w.position.owner.version));
                work.extend(w.position.indices().map(Dependency::Expression));
                work.push(Dependency::Expression(&w.value));
            }
            TermKind::Select(r) => {
                work.push(Dependency::Local(r.owner.version));
                work.extend(r.indices().map(Dependency::Expression));
            }
            TermKind::Record(op) => {
                if let crate::check::typed::records::Operation::Path { owner, .. } = op.as_ref() {
                    work.push(Dependency::Local(owner.version));
                }
                work.extend(op.operands().into_iter().map(Dependency::Expression));
            }
            TermKind::Literal(_) | TermKind::Bool(_) | TermKind::Unit => (),
            TermKind::Negate(arg) | TermKind::Wrap(arg) => work.push(Dependency::Expression(arg)),
            TermKind::Read(local) | TermKind::Borrow(local, _) => {
                work.push(Dependency::Local(local.version))
            }
            TermKind::Acquire(arg) => {
                origins.external = true;
                work.push(Dependency::Expression(arg));
            }
            TermKind::Compare(_, left, right) | TermKind::Arithmetic(_, left, right) => {
                work.extend([Dependency::Expression(left), Dependency::Expression(right)]);
            }
            TermKind::Call {
                target, arguments, ..
            } => {
                let callee = functions
                    .get(*target)
                    .and_then(|f| verified.get(&f.contract.name.offset))
                    .ok_or_else(|| {
                        term.site
                            .error("Council provenance replay: missing verified callee summary")
                    })?;
                origins.external |= callee.external;
                origins.assumption |= callee.assumption;
                if callee.arguments {
                    work.extend(arguments.iter().map(Dependency::Expression));
                }
            }
        }
    }
    Ok(origins)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::project::AdmittedProject;

    #[test]
    fn checks_argument_and_external_origins_through_calls_and_guards() {
        let text = "
            type SecretWord = natural where itself <= 65535
            function choose(s:UnseenSource<SecretWord>, flag:bool) -> Unseen<natural> {
                bind credential to UnseenSource.read(s)
                if flag { return credential } else { return Unseen(0) }
            }
            function ignore(s:UnseenSource<SecretWord>) -> natural {
                bind ignored to choose(s, true)
                return 7
            }
            function relay(s:UnseenSource<SecretWord>) -> Unseen<natural> {
                return choose(s, true)
            }
            function probe(permit:show FileRead) -> natural ! {Disk} {
                if bind handle to Disk.open(permit) {
                    Disk.close(handle)
                    return 7
                } else { return 7 }
            }";
        let parsed = [crate::parser::parse(crate::lexer::lex(text).unwrap(), text.len()).unwrap()];
        let imports = [HashMap::new()];
        let project = AdmittedProject::untrusted_fixture(&parsed, &imports).unwrap();
        let ir = TypedProject::resolve(&parsed, &imports, project.source_digest()).unwrap();
        super::super::replay(&ir, &project, &[]).unwrap_or_else(|e| panic!("{}", e.2.text));
        // A discarded call contributes no return provenance. The file-open
        // selector and the acquisition that reaches a return do.
        let id = |i: usize| ir.functions[i].contract.name.offset;
        let input_and_host = Origins {
            arguments: true,
            external: true,
            assumption: false,
        };
        let claims = HashMap::from([
            (id(0), input_and_host),
            (id(1), Origins::default()),
            (id(2), input_and_host),
            (id(3), input_and_host),
        ]);
        verify(&ir, &claims).unwrap_or_else(|e| panic!("{}", e.2.text));
        for (f, field) in [(2, "external"), (3, "arguments"), (1, "external")] {
            let mut changed = claims.clone();
            let claim = changed.get_mut(&id(f)).unwrap();
            match field {
                "external" => claim.external = !claim.external,
                _ => claim.arguments = !claim.arguments,
            }
            let failure = verify(&ir, &changed).unwrap_err();
            assert_eq!(failure.0, id(f));
        }
    }

    #[test]
    fn retains_assumption_origin_through_a_call_with_constant_arguments() {
        // This fixture tests the provenance relation. Normal admission checks
        // the trusted source snapshot before using the replay.
        let text = "
            type Word = natural where itself <= 65535
            type Positive = natural where itself > 0 && itself <= 65535
            function assume(x:Word) -> Positive ! {Shadow} { shadow { return x } }
            function relay() -> natural ! {Shadow} { return assume(1) }";
        let parsed = [crate::parser::parse(crate::lexer::lex(text).unwrap(), text.len()).unwrap()];
        let imports = [HashMap::new()];
        let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
        let assume = ir.functions[0].contract.name.offset;
        let id = ir.functions[1].contract.name.offset;
        let mut claims = HashMap::from([
            (
                assume,
                Origins {
                    arguments: true,
                    assumption: true,
                    ..Origins::default()
                },
            ),
            (
                id,
                Origins {
                    assumption: true,
                    ..Origins::default()
                },
            ),
        ]);
        verify(&ir, &claims).unwrap_or_else(|e| panic!("{}", e.2.text));
        let relay = claims.get_mut(&id).unwrap();
        relay.assumption = false;
        assert_eq!(verify(&ir, &claims).unwrap_err().0, id);
    }
}
