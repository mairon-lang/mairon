//! Check the scalar proof subject against the original array syntax.
//! Scalar source replay then links that subject to the resolved terms, and
//! numeric replay must cover every obligation (including intermediates).
use crate::{
    check::{
        native::NumFamily,
        typed::{
            arrays::{Identity, Value},
            Instruction, Term, TermKind, TypedProject,
        },
        Type,
    },
    lexer::Token,
    parser::{
        arrays::{Access, Initializer, Source, Spelling},
        Exit, Expression as E, Program, SignatureType, Statement,
    },
    Diagnostic,
};
use std::collections::{HashMap, HashSet};

fn mismatch(t: Token<'_>) -> Diagnostic {
    t.error("Council array replay: declaration, element or access differs from source")
}

fn signature(name: Token<'_>) -> SignatureType<'_> {
    SignatureType {
        name,
        inner: None,
        borrow: None,
    }
}

type Scope<'a> = HashMap<&'a str, &'a Value>;

fn expression(
    source: &Source<'_>,
    scope: &Scope<'_>,
    a: &E<'_>,
    b: &E<'_>,
) -> Result<(), Diagnostic> {
    match (a, b) {
        (E::Atom(site), E::Atom(actual)) => {
            if let Some(access) = source.accesses.get(&site.offset) {
                let owner = scope.get(site.text).ok_or_else(|| mismatch(*site))?;
                let expected = match access {
                    Access::Length(field) if field.text == "length" => owner.owner,
                    Access::Index(open, index) if open.text == "[" => {
                        let n = index.text.parse::<usize>().map_err(|_| mismatch(*index))?;
                        *owner.elements.get(n).ok_or_else(|| mismatch(*index))?
                    }
                    _ => return Err(mismatch(*site)),
                };
                if actual.offset == site.offset
                    && actual.width == site.width
                    && actual.kind == "identifier"
                    && actual.text == format!("#{expected}")
                {
                    return Ok(());
                }
            } else if site == actual
                && (site.kind != "identifier" || !scope.contains_key(site.text))
            {
                return Ok(());
            }
        }
        (E::Binary(op, x, y), E::Binary(other, u, v)) if op == other => {
            expression(source, scope, x, u)?;
            return expression(source, scope, y, v);
        }
        (E::Negate(op, x), E::Negate(other, y)) if op == other => {
            return expression(source, scope, x, y)
        }
        _ => {}
    }
    Err(mismatch(a.site()))
}

fn resolved(ty: Type<'_>, site: Token<'_>) -> Result<Identity, Diagnostic> {
    match ty {
        Type::Num(f, d) => Ok(Identity::Number(f, d.map(|r| r.name.offset))),
        Type::Bool => Ok(Identity::Boolean),
        _ => Err(mismatch(site)),
    }
}

// Scalar semantic replay checks family agreement throughout arithmetic.
// In the absence of an expected family, a signed computation must actually
// have a signed source (a minus sign or an established signed operand).
fn signed_source(e: &E<'_>) -> bool {
    match e {
        E::Negate(..) => true,
        E::Atom(t) => t.kind == "identifier",
        E::Binary(_, x, y) => signed_source(x) || signed_source(y),
        _ => false,
    }
}

fn literals(term: &Term<'_>) -> Result<(), Diagnostic> {
    match &term.kind {
        TermKind::Literal(n) if i64::try_from(*n).is_err() && u64::try_from(*n).is_err() => {
            Err(mismatch(term.site))
        }
        TermKind::Arithmetic(_, x, y) | TermKind::Compare(_, x, y) => {
            literals(x)?;
            literals(y)
        }
        TermKind::Negate(x) => literals(x),
        TermKind::Literal(_) | TermKind::Read(_) | TermKind::Bool(_) => Ok(()),
        _ => Err(mismatch(term.site)),
    }
}

pub(crate) fn replay(
    source: &Source<'_>,
    proof: &Program<'_>,
    ir: &TypedProject<'_>,
    values: &[Value],
) -> Result<(), Diagnostic> {
    let error = || mismatch(source.function);
    let [f] = proof.functions.as_slice() else {
        return Err(error());
    };
    let [typed] = ir.functions.as_slice() else {
        return Err(error());
    };
    if f.name != source.function
        || f.result != signature(source.result)
        || f.public
        || !f.parameters.is_empty()
        || !f.effects.is_empty()
        || proof.types != source.types
        || !proof.resources.is_empty()
        || !proof.composites.is_empty()
        || !proof.imports.is_empty()
        || !proof.products.is_empty()
        || proof.structure.is_some()
    {
        return Err(error());
    }
    let mut scope = Scope::new();
    let mut names = HashSet::new();
    let mut declarations = values.iter();
    let mut statements = f.body.statements.iter();
    let mut instructions = typed.body.statements.iter();
    let refinements: HashMap<_, _> = source.types.iter().map(|r| (r.name.text, r)).collect();
    for b in &source.bindings {
        if !names.insert(b.name.text) {
            return Err(mismatch(b.name));
        }
        let mut next = |site: Token<'_>, hidden: bool, annotation: Option<Token<'_>>| {
            let Some(Statement::Bind {
                name,
                annotation: ann,
                value,
                mutable: false,
            }) = statements.next()
            else {
                return Err(mismatch(site));
            };
            let Some(Instruction::Bind(d, term)) = instructions.next() else {
                return Err(mismatch(site));
            };
            literals(term)?;
            if annotation.is_none()
                && matches!(d.ty, Type::Num(NumFamily::Integer, _))
                && !signed_source(value)
            {
                return Err(mismatch(site));
            }
            if *ann != annotation.map(signature)
                || d.name != *name
                || name.offset != site.offset
                || name.width != site.width
                || name.kind != "identifier"
                || (if hidden {
                    name.text != format!("#{}", site.offset)
                } else {
                    *name != site
                })
            {
                return Err(mismatch(site));
            }
            Ok((value, resolved(d.ty, site)?))
        };
        match &b.value {
            Initializer::Scalar(e) => {
                let ann = match b.annotation {
                    None => None,
                    Some(Spelling::Name(t)) => Some(t),
                    _ => return Err(mismatch(b.name)),
                };
                let (actual, _) = next(b.name, false, ann)?;
                expression(source, &scope, e, actual)?;
            }
            Initializer::Literal(open, items) => {
                let value = declarations.next().ok_or_else(error)?;
                let Identity::Array(element, count) = &value.ty else {
                    return Err(mismatch(*open));
                };
                if value.owner != b.name.offset
                    || value.literal != open.offset
                    || *count != items.len() as u128
                    || !value
                        .elements
                        .iter()
                        .copied()
                        .eq(items.iter().map(|(site, _)| site.offset))
                {
                    return Err(mismatch(*open));
                }
                let annotation = match &b.annotation {
                    None if !items.is_empty() => None,
                    Some(Spelling::Array(root, inner, n))
                        if root.text == "Array" && n.text.parse::<usize>() == Ok(items.len()) =>
                    {
                        let Spelling::Name(t) = **inner else {
                            return Err(mismatch(*root));
                        };
                        let required = match t.text {
                            "natural" => Identity::Number(NumFamily::Natural, None),
                            "integer" => Identity::Number(NumFamily::Integer, None),
                            "bool" => Identity::Boolean,
                            name => {
                                let r = refinements.get(name).ok_or_else(|| mismatch(t))?;
                                let family =
                                    NumFamily::from_name(r.base.text).ok_or_else(|| mismatch(t))?;
                                Identity::Number(family, Some(r.name.offset))
                            }
                        };
                        if **element != required {
                            return Err(mismatch(t));
                        }
                        Some(t)
                    }
                    _ => return Err(mismatch(*open)),
                };
                for (site, e) in items {
                    let (actual, ty) = next(*site, true, annotation)?;
                    if ty != **element {
                        return Err(mismatch(*site));
                    }
                    expression(source, &scope, e, actual)?;
                }
                let (length, ty) = next(b.name, true, None)?;
                if ty != Identity::Number(NumFamily::Natural, None)
                    || !matches!(length,E::Atom(t) if t.kind=="number" && t.offset==open.offset && t.width==open.width && t.text==items.len().to_string())
                {
                    return Err(mismatch(*open));
                }
                scope.insert(b.name.text, value);
            }
        }
    }
    if declarations.next().is_some() || statements.next().is_some() || instructions.next().is_some()
    {
        return Err(error());
    }
    let Exit::Return(actual) = &f.body.exit else {
        return Err(error());
    };
    let crate::check::typed::End::Return {
        value,
        trusted: None,
    } = &typed.body.exit
    else {
        return Err(error());
    };
    literals(value)?;
    expression(source, &scope, &source.returned, actual)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        check::typed::arrays::{project, resolve, Symbols},
        lexer,
        parser::arrays::parse,
    };

    #[test]
    fn replay_binds_equal_values_to_their_positions_and_owners() {
        let text="type P = natural where itself <= 100 type Q = natural where itself <= 100 function f()->natural {bind a:Array<P,2> to [7,7] bind b:Array<Q,2> to [7,7] bind n to a.length return a[0]}";
        let tokens = lexer::lex(text).unwrap();
        let source = parse(&tokens, text.len()).unwrap();
        let symbols = Symbols::new(&source);
        let programs = [project(&source, &symbols).unwrap()];
        let imports = [HashMap::new()];
        let ir = TypedProject::resolve(&programs, &imports, [0; 32]).unwrap();
        let proof = &programs[0];
        let fresh = || resolve(&source, proof, &ir).unwrap();
        replay(&source, proof, &ir, &fresh()).unwrap();
        for change in 0..6 {
            let mut values = fresh();
            match change {
                0 => values[0].elements.swap(0, 1),
                1 => values[0].owner = values[1].owner,
                2 => values[0].ty = values[1].ty.clone(),
                3 => values[0].literal += 1,
                4 => {
                    let Identity::Array(_, n) = &mut values[0].ty else {
                        panic!()
                    };
                    *n = 3;
                }
                _ => {
                    values[0].elements.pop();
                }
            }
            assert!(replay(&source, proof, &ir, &values).is_err());
        }
        for change in 0..5 {
            let mut forged = project(&source, &symbols).unwrap();
            let body = &mut forged.functions[0].body;
            let Exit::Return(E::Atom(read)) = &mut body.exit else {
                panic!()
            };
            match change {
                0 | 1 => {
                    let Statement::Bind { name, .. } =
                        body.statements[if change == 0 { 1 } else { 3 }]
                    else {
                        panic!()
                    };
                    read.text = name.text;
                }
                2 => read.offset += 1,
                3 => body.statements.swap(0, 1),
                _ => {
                    let Statement::Bind {
                        value: E::Atom(t), ..
                    } = &mut body.statements[2]
                    else {
                        panic!()
                    };
                    t.text = "1";
                }
            }
            assert!(replay(&source, &forged, &ir, &fresh()).is_err());
        }
    }
}
