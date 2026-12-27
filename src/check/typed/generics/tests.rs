use super::*;
use crate::{lexer, parser};

fn module(source: &str) -> (Program<'_>, Templates<'_>) {
    parser::parse_module(lexer::lex(source).unwrap(), source.len(), true).unwrap()
}

fn check(source: &str) -> Result<Table> {
    let (p, s) = module(source);
    resolve(&p, &s, crate::budget::GENERIC_WORK)
}

#[test]
fn ordinary_nominals_do_not_spend_specialization_slots() {
    let mut src = String::from("bundle Box<T>{item:T}");
    for i in 0..525 {
        src.push_str(&format!(" type N{i}=natural where itself<=99"));
    }
    for i in 0..500 {
        src.push_str(&format!(" bundle Root{i}{{item:Box<N{i}>"));
        if i < 25 {
            src.push_str(&format!(" other:Box<N{}>", i + 500));
        }
        src.push('}');
    }
    let mut budget = Specializations::default();
    let g = specialize_module(&src, crate::budget::TOKENS, &mut budget)
        .unwrap()
        .unwrap();
    assert_eq!(g.nominals.len(), 1025);
    assert_eq!(budget.remaining, crate::instance::MAX_SPECIALIZATIONS - 525);
    let c = crate::council::generic::check(&g, 0, &[]).unwrap();
    assert_eq!(c.program.composites.len(), 1025);
}

#[test]
fn finite_inventory_counts_fresh_keys_across_modules_and_kinds() {
    let mut src = String::from("bundle Box<T>{item:T} function id<T>(v:T)->T{return v}");
    for n in 0..crate::instance::MAX_SPECIALIZATIONS / 2 {
        src.push_str(&format!(
            " type N{n}=natural where itself<=99
            function f{n}(x:Box<N{n}>)->Box<N{n}>{{return id(id(x))}}"
        ));
    }
    let mut remaining = Specializations::default();
    let g = specialize_module(&src, crate::budget::TOKENS, &mut remaining)
        .unwrap()
        .unwrap();
    assert_eq!(remaining.remaining, 0);
    for work in [remaining.types, remaining.declarations, remaining.instances] {
        assert!(work < crate::budget::GENERIC_WORK);
    }
    assert_eq!(g.nominals.len(), 512);
    assert_eq!(g.typed_instances.len(), 1024);
    let next = "function f<T>(x:T)->T{return x} function another()->bool{return f(true)}";
    let err = specialize_module(next, crate::budget::TOKENS, &mut remaining)
        .err()
        .unwrap();
    assert!(err.2.text.contains("specialization count"));
    src.push_str(" function extra()->bool{return id(true)}");
    let err = specialize(&src).err().unwrap();
    assert!(err.2.text.contains("specialization count"));
}

#[test]
fn finite_expansion_preflights_body_cost_and_replay_keys() {
    let src = "function id<T>(x:T)->T{return x}
        function main()->natural{if id(true){return id(1)} return id(2)}";
    let mut remaining = Specializations::default();
    let err = specialize_module(src, lexer::lex(src).unwrap().len(), &mut remaining)
        .err()
        .unwrap();
    assert!(err.2.text.contains("specialization token budget"));
    let mut g = specialize(src).unwrap().unwrap();
    assert_eq!(g.typed_instances.len(), 3);
    crate::council::generic::check(&g, 0, &[]).unwrap();
    g.typed_instances.push(g.typed_instances[1].clone());
    assert!(
        matches!(crate::council::generic::check(&g,0,&[]), Err(e) if e.contains("duplicate specialization"))
    );
}

#[test]
fn finite_discovery_rejects_cycles_before_requesting_instances() {
    for body in [
        "function grow<T>(x:T)->bool{return grow(Box<T>{item:x})}",
        "function grow<T>(x:T)->bool{return step(Box<T>{item:x})}
         function step<T>(x:T)->bool{return grow(x)}",
        "function grow<T>(x:T)->bool{return bridge()}
         function bridge()->bool{return grow(true)}",
        "function grow<T>(x:T)->bool{return grow(x)}",
    ] {
        let src = format!("bundle Box<T>{{item:T}} {body}");
        let mut remaining = Specializations {
            remaining: 0,
            ..Default::default()
        };
        let err = specialize_module(&src, crate::budget::TOKENS, &mut remaining)
            .err()
            .unwrap();
        assert!(
            err.2.text.contains("recursive generic call graph"),
            "{err:?}"
        );
    }
}

#[test]
fn generic_variant_transfers_exclude_noncontinuing_versions() {
    use crate::instance::ConcreteType;
    for transfer in ["continue", "break", "return 0"] {
        let src = format!(
            "either E<X,Y>{{A{{item:X}} B{{item:Y}}}}
            function id<T>(v:T)->T{{return v}}
            function f(flag:bool)->natural{{
                start e at E<natural,bool>.B{{item:true}}
                while e==E<natural,bool>.B{{
                    if flag{{{transfer}}}else{{set e to E<natural,bool>.A{{item:7}}}}
                    bind after to id(e.item)
                }}
                return 0
            }}"
        );
        let g = specialize(&src).unwrap().unwrap();
        assert_eq!(g.typed_instances[1].arguments, [ConcreteType::Natural]);
    }
}

#[test]
fn generic_variant_guard_requires_exact_application() {
    for rhs in [
        "Other<natural,bool>.A",
        "E<bool,natural>.A",
        "E<natural,bool>.Missing",
    ] {
        let src = format!(
            "either E<X,Y>{{A{{item:X}} B{{item:Y}}}}
            either Other<X,Y>{{A{{item:X}} B{{item:Y}}}}
            function f(e:E<natural,bool>,other:Other<natural,bool>)->natural{{
                if e=={rhs}{{return e.item}} return 0
            }}"
        );
        assert!(specialize(&src).is_err());
    }
}

#[test]
fn simultaneous_substitution_preserves_owner_and_order() {
    let source = "bundle Product<T,U>{ left:T right:U }
        type A = natural where itself <= 8
        type B = natural where itself <= 8
        function flip<T,U>(x:Product<T,U>)->Product<U,T>{
            return Product<U,T>{left:x.right right:x.left}
        }
        function sample(x:Product<A,B>)->Product<B,A>{return flip(x)}";
    let (p, s) = module(source);
    let mut table = resolve(&p, &s, crate::budget::GENERIC_WORK).unwrap();
    let f = &p.functions[0];
    let actual = &p.functions[1];
    let input = table.uses[&actual.parameters[0].1.name.offset];
    let expected = table.uses[&actual.result.name.offset];
    assert_ne!(input, expected);
    let Type::Named(_, args) = table.nodes[input.0].clone() else {
        panic!()
    };
    let template = table.uses[&f.result.name.offset];
    assert_eq!(
        table
            .apply(f.name, template, f.name.offset, &args, 0)
            .unwrap(),
        expected
    );
    let other = p.composites[0].name.offset;
    assert_eq!(
        table.apply(f.name, template, other, &args, 0).unwrap(),
        template
    );
    assert!(table
        .apply(f.name, template, f.name.offset, &args[..1], 0)
        .is_err());
    let reversed = table.apply(f.name, expected, other, &args, 0).unwrap();
    assert_eq!(expected, reversed);
}

#[test]
fn finite_nesting_and_expanding_cycles_differ() {
    check("bundle Cell<X>{v:X} bundle Outer<T>{x:Cell<Cell<T>>}").unwrap();
    check("bundle Empty<X>{} bundle Finite<T>{x:Empty<Finite<T>>}").unwrap();
    for source in [
        "bundle A<T>{x:A<T>}",
        "bundle A<T>{x:B<T>} either B<V>{ End More{x:A<V>} }",
        "bundle A<T>{x:A<A<T>>}",
        "bundle A<T>{x:B<A<T>>} bundle B<U>{x:U}",
    ] {
        assert!(
            check(source).unwrap_err().2.text.contains("infinite"),
            "{source}"
        );
    }
}

#[test]
fn unused_signatures_and_fields_are_checked() {
    for (source, reason) in [
        ("function f<X,X>(x:X)->X{return x}", "duplicate"),
        ("function f<X,Y>(x:X)->X{return x}", "cannot infer 'Y'"),
        ("bundle B<X>{x:Missing}", "unknown type"),
        ("bundle B<X>{x:X x:bool}", "duplicate field"),
        (
            "bundle B<X>{x:X} function f(x:B)->bool{return true}",
            "expects 1",
        ),
        (
            "bundle B<X>{x:X} function f(x:B<bool,unit>)->bool{return true}",
            "expects 1",
        ),
        ("either E<T>{A A{x:T}}", "duplicate alternative"),
    ] {
        assert!(
            check(source).unwrap_err().2.text.contains(reason),
            "{source}"
        );
    }
}

#[test]
fn application_syntax_stays_out_of_concrete_parser() {
    let source = "either Choice<Item>{Some{x:Item} None}
      function empty<Item>()->Choice<Item>{return Choice<Item>.None}
      function id<T>(x:T)->T{return x}
      function main()->natural{bind a:Choice<bool> to empty() if 1 < 2 {return id(42)} return 0}";
    check(source).unwrap();
    assert!(parser::parse(lexer::lex(source).unwrap(), source.len()).is_err());
    let bad = source.replace("id(42)", "id<natural>(42)");
    assert!(
        parser::parse_module(lexer::lex(&bad).unwrap(), bad.len(), true)
            .unwrap_err()
            .2
            .text
            .contains("ordinary call")
    );
}

#[test]
fn nesting_capacity_is_not_a_cycle() {
    let source = format!(
        "bundle Wrap<T>{{x:T}} function f(x:{}bool{})->bool{{return true}}",
        "Wrap<".repeat(65),
        ">".repeat(65)
    );
    assert_eq!(
        parser::parse_module(lexer::lex(&source).unwrap(), source.len(), true)
            .unwrap_err()
            .2
            .code,
        "F1502"
    );
}

#[test]
fn generated_permutations_preserve_distinct_ordered_applications() {
    for n in 2..=12 {
        let names = (0..n).map(|i| format!("Element{i}")).collect::<Vec<_>>();
        let mut source = format!("bundle Tuple<{}>{{}} ", names.join(","));
        for i in 0..n {
            source += &format!("type N{i} = natural where itself <= 50 ");
        }
        for i in 0..n {
            let args = (0..n)
                .map(|j| format!("N{}", (i + j) % n))
                .collect::<Vec<_>>()
                .join(",");
            source += &format!("function f{i}(x:Tuple<{args}>)->Tuple<{args}>{{return x}} ");
        }
        let (p, s) = module(&source);
        let table = resolve(&p, &s, crate::budget::GENERIC_WORK).unwrap();
        let mut seen = Set::new();
        for f in p.functions {
            let id = table.uses[&f.result.name.offset];
            assert_eq!(table.uses[&f.parameters[0].1.name.offset], id);
            assert!(seen.insert(id));
        }
    }
}

#[test]
fn project_wide_array_specialization_boundary_and_deduplication() {
    let make_mod = |prefix: &str, count: usize, dup_first: bool| -> String {
        let mut s = String::new();
        for i in 0..count {
            s.push_str(&format!("type {prefix}{i}=natural where itself<=10\n"));
        }
        s.push_str("function id<T>(x:T)->T{return x}\nfunction main()->natural{\n");
        for i in 0..count {
            s.push_str(&format!("bind v{i}:{prefix}{i} to id(1)\n"));
        }
        if dup_first && count > 0 {
            // Repeated canonical request must reuse the existing specialization slot.
            s.push_str(&format!("bind dup:{prefix}0 to id(1)\n"));
        }
        s.push_str("bind a to [1]\nreturn a[0]\n}\n");
        s
    };

    let run_two_modules = |c1: usize,
                           c2: usize,
                           dup: bool|
     -> std::result::Result<usize, crate::Diagnostic> {
        let s1 = make_mod("A", c1, dup);
        let s2 = make_mod("B", c2, dup);
        let t1 = lexer::lex(&s1)?;
        let mut t2 = lexer::lex(&s2)?;
        let start2 = s1.len() + 1;
        for tok in &mut t2 {
            tok.offset += start2;
        }
        let (p1, tpl1) = parser::arrays::parse_templates(&t1, s1.len())?;
        let (p2, tpl2) = parser::arrays::parse_templates(&t2, start2 + s2.len())?;
        let mut budget = Specializations::default();
        let mut remaining_tokens = crate::budget::TOKENS - t1.len() - t2.len();
        let r1 =
            array_instances_in_project(&p1, &tpl1, t1.len(), &mut remaining_tokens, &mut budget)?;
        let r2 =
            array_instances_in_project(&p2, &tpl2, t2.len(), &mut remaining_tokens, &mut budget)?;
        let mut slots = crate::instance::MAX_SPECIALIZATIONS;
        let mut fuel = crate::budget::GENERIC_WORK;
        let mut exp_tokens = crate::budget::TOKENS;
        let mut exp_bytes = crate::budget::SOURCE_BYTES;
        let _ = crate::council::generic::arrays::expand_in_project(
            &t1,
            &p1,
            &tpl1,
            &r1,
            &mut slots,
            &mut fuel,
            &mut exp_tokens,
            &mut exp_bytes,
        )?;
        let _ = crate::council::generic::arrays::expand_in_project(
            &t2,
            &p2,
            &tpl2,
            &r2,
            &mut slots,
            &mut fuel,
            &mut exp_tokens,
            &mut exp_bytes,
        )?;
        Ok(slots)
    };

    // Exactly 1,024 unique specializations across two modules (512 + 512) with repeated
    // canonical requests must succeed and leave 0 remaining specialization slots!
    assert_eq!(run_two_modules(512, 512, true).unwrap(), 0);

    // 1,025 unique specializations across two modules (512 + 513), each individually below 1,024,
    // must fail specifically on the project-wide specialization limit.
    let err = run_two_modules(512, 513, false).unwrap_err();
    assert_eq!(err.2.code, "F1502");
    assert!(
        err.2.text.contains("specialization"),
        "expected specialization limit diagnostic, got: {}",
        err.2.text
    );

    // Independently exercise Council's own specialization slot enforcement by giving each
    // module's producer pass its own fresh budget so both producer calls succeed, then
    // sharing one project-wide `slots` counter across Council's `expand_in_project`.
    let run_council_only =
        |c1: usize, c2: usize, dup: bool| -> std::result::Result<usize, crate::Diagnostic> {
            let s1 = make_mod("A", c1, dup);
            let s2 = make_mod("B", c2, dup);
            let t1 = lexer::lex(&s1).unwrap();
            let mut t2 = lexer::lex(&s2).unwrap();
            let start2 = s1.len() + 1;
            for tok in &mut t2 {
                tok.offset += start2;
            }
            let (p1, tpl1) = parser::arrays::parse_templates(&t1, s1.len()).unwrap();
            let (p2, tpl2) = parser::arrays::parse_templates(&t2, start2 + s2.len()).unwrap();
            // Both producer passes succeed independently (each module has <= 513 specializations).
            let mut rem1 = crate::budget::TOKENS - t1.len();
            let r1 = array_instances_in_project(
                &p1,
                &tpl1,
                t1.len(),
                &mut rem1,
                &mut Specializations::default(),
            )
            .expect("producer must accept 512-specialization module");
            let mut rem2 = crate::budget::TOKENS - t2.len();
            let r2 = array_instances_in_project(
                &p2,
                &tpl2,
                t2.len(),
                &mut rem2,
                &mut Specializations::default(),
            )
            .expect("producer must accept <=513-specialization module");

            let mut slots = crate::instance::MAX_SPECIALIZATIONS;
            let mut fuel = crate::budget::GENERIC_WORK;
            let mut exp_tokens = crate::budget::TOKENS;
            let mut exp_bytes = crate::budget::SOURCE_BYTES;
            let _ = crate::council::generic::arrays::expand_in_project(
                &t1,
                &p1,
                &tpl1,
                &r1,
                &mut slots,
                &mut fuel,
                &mut exp_tokens,
                &mut exp_bytes,
            )?;
            let _ = crate::council::generic::arrays::expand_in_project(
                &t2,
                &p2,
                &tpl2,
                &r2,
                &mut slots,
                &mut fuel,
                &mut exp_tokens,
                &mut exp_bytes,
            )?;
            Ok(slots)
        };

    // Below limit (1,023 = 511 + 512) leaves 1 slot remaining.
    assert_eq!(run_council_only(511, 512, false).unwrap(), 1);
    // Exact limit (1,024 = 512 + 512 with duplicate calls) succeeds with 0 slots remaining.
    assert_eq!(run_council_only(512, 512, true).unwrap(), 0);
    // Over limit (1,025 = 512 + 513) reaches Council and fails specifically on Council's
    // project-wide specialization slot counter.
    let council_err = run_council_only(512, 513, false).unwrap_err();
    assert_eq!(council_err.2.code, "F1502");
    assert!(
        council_err.2.text.contains("specialization"),
        "expected Council specialization limit diagnostic, got: {}",
        council_err.2.text
    );
}
