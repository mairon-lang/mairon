//! Mutate the resolved subject, leaving the admitted syntax unchanged.
use crate::{
    check::{
        native::Comparison,
        typed::{End, Instruction, TermKind, TypedProject},
        Type,
    },
    lexer,
    parser::arrays,
    project::AdmittedProject,
};
use std::collections::HashMap;

fn mutate(text: &str, change: impl FnOnce(&mut TypedProject<'_>)) {
    let tokens = lexer::lex(text).unwrap();
    let parsed = [arrays::parse(&tokens, text.len()).unwrap()];
    let imports = [HashMap::new()];
    let project = AdmittedProject::untrusted_fixture(&parsed, &imports).unwrap();
    let mut ir = TypedProject::resolve(&parsed, &imports, project.source_digest()).unwrap();
    super::semantic::replay(&ir, &project, &[]).unwrap();
    let mut replay = super::semantic::numeric::check(&ir).unwrap();
    replay.require_complete().unwrap();
    replay.require_binding_proofs().unwrap();
    change(&mut ir);
    assert!(super::semantic::replay(&ir, &project, &[]).is_err());
}

#[test]
fn nested_paths_replay_each_coordinate_and_version() {
    let text="function f()->natural {start a at [[1,2],[3,4]] bind old to a set a[0][1] to 3 return a[0][1]}";
    for change in 0..7 {
        mutate(text, |ir| {
            let body = &mut ir.functions[0].body;
            let Instruction::Bind(old, _) = body.statements[1] else {
                panic!()
            };
            let Instruction::Set(_, term) = &mut body.statements[2] else {
                panic!()
            };
            let TermKind::Update(update) = &mut term.kind else {
                panic!()
            };
            let End::Return { value, .. } = &mut body.exit else {
                panic!()
            };
            let TermKind::Select(read) = &mut value.kind else {
                panic!()
            };
            match change {
                0 => read.required.1 += 1,
                1 => read.tail[0].2 += 1,
                2 => std::mem::swap(&mut read.index, &mut read.tail[0].1),
                3 => read.tail.clear(),
                4 => update.position.owner.version = old.name.offset,
                5 => read.owner.version = update.position.owner.version,
                _ => {
                    read.owner.declaration = old;
                    read.owner.version = old.name.offset;
                }
            }
        })
    }
}

#[test]
fn nominal_predicates_and_aggregate_targets_are_source_bound() {
    let text = "type S=natural where itself<=10 bundle P{x:S}where itself.x<=5 bundle Q{x:S}
        function a()->Array<P,1>{return [P{x:1}]} function b()->Array<P,1>{return [P{x:2}]}
        function f()->Array<P,1>{return a()}";
    for change in 0..4 {
        mutate(text, |ir| {
            let q = *ir.records.declarations.values().last().unwrap();
            match change {
                0 => {
                    let p = *ir.records.declarations.keys().next().unwrap();
                    ir.records.declarations.insert(p, q);
                }
                1 => {
                    let End::Return { value, .. } = &mut ir.functions[2].body.exit else {
                        panic!()
                    };
                    let TermKind::Call { target, .. } = &mut value.kind else {
                        panic!()
                    };
                    *target = 1;
                }
                3 => {
                    ir.records.declarations.pop_first();
                }
                _ => {
                    let End::Return { value, .. } = &mut ir.functions[2].body.exit else {
                        panic!()
                    };
                    let Type::Array(shape) = &mut value.ty else {
                        panic!()
                    };
                    shape.element = crate::check::typed::arrays::Element::Record(q);
                }
            }
        })
    }
}

#[test]
fn aggregate_replay_requires_predicates_and_active_payloads() {
    for text in [
        "bundle P{x:natural}where itself.x<=5 function f()->natural{start a at [P{x:1}] set a[0].x to 6 return 0}",
        "either E{Empty Some{x:natural}} function f()->natural{bind a to [E.Empty] return a[0].x}",
    ]{
        let tokens=lexer::lex(text).unwrap();
        let parsed=[arrays::parse(&tokens,text.len()).unwrap()];
        let imports=[HashMap::new()];
        let ir=TypedProject::resolve(&parsed,&imports,[0;32]).unwrap();
        assert!(super::semantic::numeric::check(&ir).unwrap().require_complete().is_err());
    }
}

#[test]
fn aggregate_requirements_are_ordered_and_share_replay_work() {
    use crate::check::typed::generics::discover;
    let text = "function head<T>(a:Array<T,2>)->T{return a[0]}
        function relay<U>(x:Array<U,2>)->U{return head(x)}
        function main()->natural{return 1}";
    let tokens = lexer::lex(text).unwrap();
    let (p, s) = arrays::parse_templates(&tokens, text.len()).unwrap();
    let evidence = discover(&p, &s).unwrap();
    let check = |proof: &[crate::instance::Requirements], fuel: &mut usize| {
        super::generic_requirements::check(&p, &s, proof, None, fuel)
    };
    let mut fuel = 524288;
    check(&evidence, &mut fuel).unwrap();
    let cost = 524288 - fuel;
    check(&evidence, &mut { cost }).unwrap();
    let error = check(&evidence, &mut { cost - 1 }).unwrap_err();
    assert!(error.2.text.contains("capacity exhausted"));
    for change in 0..4 {
        let mut bad = evidence.clone();
        match change {
            0 => {
                bad[0].operations.pop();
            }
            1 => bad[0].operations[0].0 += 1,
            2 => bad[0].operations[0].1 = crate::instance::Rule::Literal,
            _ => bad.swap(0, 1),
        }
        assert!(check(&bad, &mut 524288).is_err());
    }
}

#[test]
fn ordered_nested_aggregate_edges_follow_original_owners() {
    let text = "type A=natural where itself<=10 type B=natural where itself<=10
        bundle Box<T>{v:T}
        function inner<X,Y>(x:Array<Box<X>,1>,y:Array<Box<Y>,1>)->bool{return true}
        function outer<T,U>(a:Array<Box<T>,1>,b:Array<Box<U>,1>)->bool{return inner(a,b)}
        function f(a:Array<Box<A>,1>,b:Array<Box<B>,1>)->bool{
            bind first to outer(a,b) return outer(b,a)}";
    let tokens = lexer::lex(text).unwrap();
    let (p, s) = arrays::parse_templates(&tokens, text.len()).unwrap();
    for change in 0..4 {
        let mut rows =
            crate::check::typed::generics::array_instances(&p, &s, tokens.len()).unwrap();
        super::generic::arrays::expand(&tokens, &p, &s, &rows).unwrap();
        let (root, rest) = rows.split_first_mut().unwrap();
        let (first, second) = rest.split_at_mut(1);
        match change {
            0 => first[0].arguments.swap(0, 1),
            1 => std::mem::swap(&mut first[0].calls, &mut second[0].calls),
            2 => std::mem::swap(&mut first[0].calls, &mut root.calls),
            _ => {
                let (site, target) = root.calls.pop_first().unwrap();
                root.calls.insert(site + 1, target);
            }
        }
        assert!(super::generic::arrays::expand(&tokens, &p, &s, &rows).is_err());
    }
}

#[test]
fn result_context_selects_the_original_nominal_instance() {
    for (params, arg) in [("", ""), ("x:T", "1")] {
        for reversed in [false, true] {
            let template = format!("function make<T>({params})->T{{return 1}}");
            let root=format!("function f()->natural{{bind m to [true] bind a:A to make({arg}) bind b:B to make({arg}) return a+b}}");
            let body = if reversed {
                format!("{root} {template}")
            } else {
                format!("{template} {root}")
            };
            let text =
                format!("type A=natural where itself<=10 type B=natural where itself<=10 {body}");
            let tokens = lexer::lex(&text).unwrap();
            let (p, s) = arrays::parse_templates(&tokens, text.len()).unwrap();
            let mut rows =
                crate::check::typed::generics::array_instances(&p, &s, tokens.len()).unwrap();
            for redirect in [false, true] {
                if redirect {
                    let mut calls = rows[0].calls.values_mut();
                    std::mem::swap(calls.next().unwrap(), calls.next().unwrap());
                }
                let valid = (|| {
                    let expanded = super::generic::arrays::expand(&tokens, &p, &s, &rows)?;
                    let parsed = [expanded.parse()?];
                    let imports = [HashMap::new()];
                    let project = AdmittedProject::untrusted_fixture(&parsed, &imports).unwrap();
                    let ir = TypedProject::resolve(&parsed, &imports, project.source_digest())?;
                    super::semantic::replay(&ir, &project, &[]).map(drop)
                })();
                assert_eq!(valid.is_err(), redirect, "{text}: {valid:?}");
            }
        }
    }
}

#[test]
fn replay_checks_inferred_arguments_even_with_equal_refinement_domains() {
    let text = "type A=natural where itself<=10 type B=natural where itself<=10
        function id<T>(x:T)->T{return x}
        function f(a:Array<A,1>,b:Array<B,1>)->natural{return id(a[0])+id(b[0])}";
    let tokens = lexer::lex(text).unwrap();
    let (p, s) = arrays::parse_templates(&tokens, text.len()).unwrap();
    let mut rows = crate::check::typed::generics::array_instances(&p, &s, tokens.len()).unwrap();
    for redirect in [false, true] {
        if redirect {
            let mut calls = rows[0].calls.values_mut();
            std::mem::swap(calls.next().unwrap(), calls.next().unwrap());
        }
        let expansion = super::generic::arrays::expand(&tokens, &p, &s, &rows);
        if redirect {
            assert!(expansion.is_err());
            continue;
        }
        let expanded = expansion.unwrap();
        let parsed = [expanded.parse().unwrap()];
        let imports = [HashMap::new()];
        let project = AdmittedProject::untrusted_fixture(&parsed, &imports).unwrap();
        let ir = TypedProject::resolve(&parsed, &imports, project.source_digest()).unwrap();
        assert_eq!(
            super::semantic::replay(&ir, &project, &[]).is_err(),
            redirect
        );
    }
}

#[test]
fn array_inventory_rejects_redirected_calls_and_concealed_types() {
    let text = "type S=natural where itself<=10 function id<T>(a:T)->T{return a}
        function other(a:Array<S,1>)->Array<S,1>{return a}
        function f(a:Array<S,1>)->Array<S,1>{return id(a)}";
    let tokens = lexer::lex(text).unwrap();
    let (p, s) = arrays::parse_templates(&tokens, text.len()).unwrap();
    for change in 0..3 {
        let mut rows =
            crate::check::typed::generics::array_instances(&p, &s, tokens.len()).unwrap();
        let expand = |rows: &[crate::instance::ArrayInstance]| {
            super::generic::arrays::expand(&tokens, &p, &s, rows)
        };
        expand(&rows).unwrap();
        match change {
            0 => *rows[1].calls.values_mut().next().unwrap() = 0,
            1 => rows[2].arguments[0].leaf = crate::instance::ConcreteType::Resource(0),
            _ => rows[2].arguments[0].dimensions = vec![1; 65],
        }
        assert!(expand(&rows).is_err());
    }
}

#[test]
fn replay_binds_traversals_to_source_and_each_incoming_version() {
    let text = "type T=natural where itself==7
        function f(flag:bool)->T {
            start a at [7,7] start b at [7,7] bind old to a start i at 0
            while i<a.length {
                set a[i] to old[i]
                set i to i+1
                if flag {continue}
                if i==2 {break}
            }
            return old[0]
        }";
    for change in 0..15 {
        mutate(text, |ir| {
            let body = &mut ir.functions[0].body;
            let Instruction::Bind(other, _) = body.statements[1] else {
                panic!()
            };
            let Instruction::Loop {
                site,
                condition,
                carried,
                body,
                ..
            } = &mut body.statements[4]
            else {
                panic!()
            };
            match change {
                0 => site.offset += 1,
                1 => carried[0].input = other.name.offset,
                2 => carried[1].output += 1,
                3 => carried.clear(),
                4 => carried.push(carried[0]),
                5 => {
                    let TermKind::Compare(op, _, _) = &mut condition.kind else {
                        panic!()
                    };
                    *op = Comparison::LessEqual;
                }
                6 => body.statements.swap(0, 1),
                7 => {
                    body.statements.remove(0);
                }
                8..=10 => {
                    let Instruction::Branch { branch, .. } =
                        &mut body.statements[if change == 10 { 3 } else { 2 }]
                    else {
                        panic!()
                    };
                    let End::When { yes, .. } = branch.as_mut() else {
                        panic!()
                    };
                    let End::Transfer {
                        leaves, versions, ..
                    } = &mut yes.exit
                    else {
                        panic!()
                    };
                    if change == 9 {
                        versions.clear()
                    } else {
                        *leaves = !*leaves
                    }
                }
                _ => {
                    let Instruction::Set(_, v) = &mut body.statements[0] else {
                        panic!()
                    };
                    let TermKind::Update(write) = &mut v.kind else {
                        panic!()
                    };
                    let TermKind::Select(read) = &mut write.value.kind else {
                        panic!()
                    };
                    match change {
                        11 => read.owner.version = carried[0].input,
                        12 => write.position.owner.declaration = other,
                        13 => write.position.index.kind = TermKind::Literal(0),
                        _ => read.index.kind = TermKind::Literal(1),
                    }
                }
            }
        });
    }
}

#[test]
fn numerical_traversal_rejects_unproved_edges_without_solver() {
    for (guard, actions, result) in [
        ("i<3", "set a[i] to 7 set i to i+1", "a[0]"),
        ("i<1", "set a[i] to 7 set i to i+1", "a[1]"),
        ("i<2", "set a[i] to 7 set i to i+1", "old[1]"),
        ("i<2", "if flag {break} set a[i] to 7 set i to i+1", "a[0]"),
        ("i<2", "if flag {continue} set a[i] to 7 set i to i+1", "7"),
        ("i<2", "set a[i] to 7 set i to i+1", "i"),
        (
            "true",
            "bind x to a[i] set i to i+1 if i==2 {set i to 1+2}",
            "7",
        ),
    ] {
        let text=format!("type T=natural where itself==7 function f(flag:bool)->T {{start a at [0,0] bind old to a start i at 0 while {guard} {{{actions}}} return {result}}}");
        let tokens = lexer::lex(&text).unwrap();
        let parsed = [arrays::parse(&tokens, text.len()).unwrap()];
        let imports = [HashMap::new()];
        let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
        let mut replay = super::semantic::numeric::check(&ir).unwrap();
        assert!(
            replay
                .require_complete()
                .and_then(|_| replay.require_binding_proofs())
                .is_err(),
            "{text}"
        );
    }
}

#[test]
fn replay_binds_equal_values_to_their_positions_and_owners() {
    let text="type P = natural where itself <= 100 type Q = natural where itself <= 100 function f()->natural {bind a:Array<P,2> to [7,7] bind b:Array<P,2> to [7,7] bind n to a.length return a[0]}";
    for change in 0..13 {
        mutate(text, |ir| {
            let body = &mut ir.functions[0].body;
            let End::Return { value, .. } = &mut body.exit else {
                panic!()
            };
            let TermKind::Select(r) = &mut value.kind else {
                panic!()
            };
            let Instruction::Bind(other, _) = body.statements[1] else {
                panic!()
            };
            match change {
                0 => r.owner.declaration = other,
                1 => r.owner.version = other.name.offset,
                2 => r.index.kind = TermKind::Literal(1),
                3 => r.index.site.offset += 1,
                4 => r.open.offset += 1,
                5 => value.site.offset += 1,
                6 => r.required.1 += 1,
                7 => r.required.0 = -1,
                8 => {
                    value.ty = Type::Num(
                        crate::check::native::NumFamily::Natural,
                        Some(ir.refinements[1].1),
                    )
                }
                9 => body.statements.swap(0, 1),
                10 | 11 => {
                    let Instruction::Bind(_, term) = &mut body.statements[0] else {
                        panic!()
                    };
                    let TermKind::Array(items) = &mut term.kind else {
                        panic!()
                    };
                    if change == 10 {
                        items.swap(0, 1)
                    } else {
                        items.pop();
                    }
                }
                _ => {
                    let Instruction::Bind(_, term) = &mut body.statements[2] else {
                        panic!()
                    };
                    let TermKind::Length(_, field) = &mut term.kind else {
                        panic!()
                    };
                    field.offset += 1;
                }
            }
        });
    }
}

#[test]
fn replay_rejects_stale_or_redirected_guarded_reads() {
    let text = "type P = natural where itself <= 255 type I = natural where itself <= 9
    function f(a:Array<P,4>, b:Array<P,4>, i:I, j:I)->P{
        if i < a.length { bind x to a[i+0] bind y to a[i+0] return y } else { return 0 }
    }
    function g(a:Array<P,4>, b:Array<P,4>, i:I)->P{return f(a,b,i,i)}";
    for change in 0..13 {
        mutate(text, |ir| {
            if change == 12 {
                let End::When { yes, .. } = &mut ir.functions[0].body.exit else {
                    panic!()
                };
                let (first, rest) = yes.statements.split_at_mut(1);
                let Instruction::Bind(_, x) = &first[0] else {
                    panic!()
                };
                let Instruction::Bind(_, y) = &mut rest[0] else {
                    panic!()
                };
                y.site = x.site;
                let (TermKind::Select(a), TermKind::Select(b)) = (&x.kind, &mut y.kind) else {
                    panic!()
                };
                b.open = a.open;
                b.index.site = a.index.site;
                return;
            }
            if change >= 10 {
                let End::Return { value, .. } = &mut ir.functions[1].body.exit else {
                    panic!()
                };
                let TermKind::Call { arguments, .. } = &mut value.kind else {
                    panic!()
                };
                if change == 10 {
                    arguments.swap(0, 1)
                } else {
                    arguments.pop();
                }
                return;
            }
            let f = &mut ir.functions[0];
            let j = f.contract.parameters[3].0;
            let End::When { condition, yes, no } = &mut f.body.exit else {
                panic!()
            };
            let TermKind::Compare(op, _, _) = &mut condition.kind else {
                panic!()
            };
            match change {
                0 => *op = Comparison::Greater,
                1 => *op = Comparison::LessEqual,
                2 => std::mem::swap(yes, no),
                3 => {
                    yes.statements.remove(0);
                }
                4 => yes.statements.swap(0, 1),
                5 => {
                    let Type::Array(a) = &mut f.contract.parameters[0].0.ty else {
                        panic!()
                    };
                    a.count += 1;
                }
                _ => {
                    let (first, rest) = yes.statements.split_at_mut(1);
                    let Instruction::Bind(_, x) = &mut first[0] else {
                        panic!()
                    };
                    let Instruction::Bind(_, y) = &mut rest[0] else {
                        panic!()
                    };
                    if change == 6 {
                        std::mem::swap(x, y);
                        return;
                    }
                    let TermKind::Select(r) = &mut x.kind else {
                        panic!()
                    };
                    let TermKind::Arithmetic(_, a, b) = &mut r.index.kind else {
                        panic!()
                    };
                    let TermKind::Read(local) = &mut a.kind else {
                        panic!()
                    };
                    match change {
                        7 => {
                            local.declaration = j;
                            local.version = j.name.offset;
                        }
                        8 => b.kind = TermKind::Literal(1),
                        _ => {
                            r.owner.version += 1;
                        }
                    }
                }
            }
        })
    }
}

#[test]
fn numeric_replay_requires_both_bounds_even_without_solver() {
    for guard in ["i >= 0", "i < 4", "i < 5"] {
        let text=format!("type I = integer where itself >= -1 && itself <= 4 function f(a:Array<bool,4>,i:I)->bool{{if {guard} {{return a[i]}} return false}}");
        let tokens = lexer::lex(&text).unwrap();
        let parsed = [arrays::parse(&tokens, text.len()).unwrap()];
        let imports = [HashMap::new()];
        let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
        assert!(super::semantic::numeric::check(&ir)
            .unwrap()
            .require_complete()
            .is_err());
    }
}

#[test]
fn assignments_and_snapshots_replay_even_when_all_values_match() {
    let source = "type P=natural where itself<=99 type Q=natural where itself<=99
        function f(flag:bool)->P {
            start a:Array<P,2> at [7,7]
            start b:Array<P,2> at [7,7]
            bind old to a
            set a[0] to b[0]
            set a[0] to b[0]
            set b to old
            if flag {set a[0] to 7} else {set a[0] to 7}
            return get(a,old)
        }
        function get(a:Array<P,2>,b:Array<P,2>)->P {return a[0]}";
    for change in 0..25 {
        mutate(source, |ir| {
            let body = &mut ir.functions[0].body;
            let statements = &mut body.statements;
            let Instruction::Bind(a, _) = statements[0] else {
                panic!()
            };
            let Instruction::Bind(b, _) = statements[1] else {
                panic!()
            };
            let Instruction::Set(first, _) = statements[3] else {
                panic!()
            };
            match change {
                0 => statements.swap(3, 4),
                1 => {
                    statements.remove(3);
                }
                2 => {
                    let Instruction::Bind(decl, _) = &mut statements[0] else {
                        panic!()
                    };
                    decl.writable = false;
                }
                3 | 4 => {
                    let Instruction::Bind(_, term) = &mut statements[2] else {
                        panic!()
                    };
                    let TermKind::Read(local) = &mut term.kind else {
                        panic!()
                    };
                    if change == 3 {
                        local.version = first.site.offset;
                    } else {
                        local.declaration = b;
                        local.version = b.name.offset;
                    }
                }
                5 => {
                    let Instruction::Set(_, value) = &mut statements[5] else {
                        panic!()
                    };
                    let TermKind::Read(local) = &mut value.kind else {
                        panic!()
                    };
                    local.declaration = a;
                    local.version = first.site.offset;
                }
                6..=11 => {
                    let Instruction::Branch { joins, branch, .. } = &mut statements[6] else {
                        panic!()
                    };
                    match change {
                        6 => joins[0].incoming.swap(0, 1),
                        7 => joins.clear(),
                        8 => joins[0].binding = b.name.offset,
                        9 => joins[0].version += 1,
                        10 => joins[0].incoming[0] = None,
                        _ => {
                            let End::When { yes, no, .. } = branch.as_mut() else {
                                panic!()
                            };
                            std::mem::swap(yes, no);
                        }
                    }
                }
                12 | 13 => {
                    let End::Return { value, .. } = &mut body.exit else {
                        panic!()
                    };
                    let TermKind::Call { arguments, .. } = &mut value.kind else {
                        panic!()
                    };
                    if change == 12 {
                        arguments.swap(0, 1)
                    } else {
                        let TermKind::Read(local) = &mut arguments[0].kind else {
                            panic!()
                        };
                        local.version = first.site.offset;
                    }
                }
                _ => {
                    let Instruction::Set(target, term) = &mut statements[4] else {
                        panic!()
                    };
                    let TermKind::Update(w) = &mut term.kind else {
                        panic!()
                    };
                    match change {
                        14 => target.declaration = b,
                        15 => target.version = a.name.offset,
                        16 => target.site.offset += 1,
                        17 => w.position.index.kind = TermKind::Literal(1),
                        18 => w.position.required.1 += 1,
                        19 => w.position.owner.version = a.name.offset,
                        20 => {
                            let TermKind::Select(r) = &mut w.value.kind else {
                                panic!()
                            };
                            r.owner.declaration = a;
                            r.owner.version = first.site.offset;
                        }
                        21 => w.set.offset += 1,
                        22 => {
                            let Type::Array(shape) = &mut term.ty else {
                                panic!()
                            };
                            shape.element = crate::check::typed::arrays::Element::Number(
                                crate::check::native::NumFamily::Natural,
                                Some(ir.refinements[1].1),
                            );
                        }
                        23 => w.start.offset += 1,
                        _ => {
                            // Duplicate the earlier assignment and its incoming identity.
                            *target = first;
                            term.site = first.site;
                            w.position.owner = first;
                        }
                    }
                }
            }
        });
    }
}

#[test]
fn replay_rejects_bad_writes_and_stale_selection_without_solver() {
    for s in [
        "set a[i] to 7",
        "set a[0] to 100",
        "set a[0] to 1 bind z:Z to a[0]",
        "bind old to a set a[0] to 1 bind z:Z to old[0]",
        "if flag {set a[0] to 0} bind z:Z to a[0]",
        "set a[0] to 0 set a[1] to 1 bind z:Z to a[1]",
    ] {
        let text=format!("type Z=natural where itself==0 type P=natural where itself<=99 function f(flag:bool,i:P)->P {{start a:Array<P,2> at [7,7] {s} return 0}}");
        let tokens = lexer::lex(&text).unwrap();
        let parsed = [arrays::parse(&tokens, text.len()).unwrap()];
        let imports = [HashMap::new()];
        let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
        assert!(
            super::semantic::numeric::check(&ir)
                .unwrap()
                .require_complete()
                .is_err(),
            "{s}"
        );
    }
}
