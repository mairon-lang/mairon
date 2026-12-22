//! Source-only array syntax. Accesses are keyed by the original atom site,
//! so the ordinary precedence parser still owns every scalar subexpression.
use super::*;
use std::collections::BTreeMap;

#[derive(Debug)]
pub(crate) enum Spelling<'a> {
    Name(Token<'a>),
    Array(Token<'a>, Box<Self>, Token<'a>),
}

#[derive(Debug, Copy, Clone)]
pub(crate) enum Access<'a> {
    Length(Token<'a>),
    Index(Token<'a>, Token<'a>),
}

#[derive(Debug)]
pub(crate) enum Initializer<'a> {
    Scalar(Expression<'a>),
    Literal(Token<'a>, Vec<(Token<'a>, Expression<'a>)>),
}

#[derive(Debug)]
pub(crate) struct Binding<'a> {
    pub name: Token<'a>,
    pub annotation: Option<Spelling<'a>>,
    pub value: Initializer<'a>,
}

#[derive(Debug)]
pub(crate) struct Source<'a> {
    pub types: Vec<Refinement<'a>>,
    pub function: Token<'a>,
    pub result: Token<'a>,
    pub bindings: Vec<Binding<'a>>,
    pub returned: Expression<'a>,
    pub accesses: BTreeMap<usize, Access<'a>>,
}

impl<'a> Parser<'a, '_> {
    fn array_spelling(&mut self, depth: usize) -> Result<Spelling<'a>, Diagnostic> {
        let name = self.name()?;
        if name.text != "Array" || !self.take_if("<") {
            return Ok(Spelling::Name(name));
        }
        if depth >= 64 {
            return Err(name.property(
                "F1502",
                "resource-limit",
                "array type nesting exceeds 64 levels",
            ));
        }
        let element = self.array_spelling(depth + 1)?;
        self.symbol(",")?;
        let length = self.expect("decimal array length", |t| {
            t.kind == "number" && t.text.bytes().all(|b| b.is_ascii_digit())
        })?;
        self.symbol(">")?;
        Ok(Spelling::Array(name, Box::new(element), length))
    }

    pub(super) fn array_access(&mut self, owner: Token<'a>) -> Result<(), Diagnostic> {
        let access = if let Some(open) = self.tokens.next_if(|t| t.text == "[") {
            if let Some(minus) = self.tokens.next_if(|t| t.text == "-") {
                return Err(minus.error("array index requires a nonnegative literal"));
            }
            let index = self.expect("decimal literal array index", |t| {
                t.kind == "number" && t.text.bytes().all(|b| b.is_ascii_digit())
            })?;
            self.symbol("]")?;
            Access::Index(open, index)
        } else if self.take_if(".") {
            Access::Length(self.contextual("length")?)
        } else {
            return Ok(());
        };
        if let Some(map) = &mut self.accesses {
            map.insert(owner.offset, access);
        }
        Ok(())
    }
}

pub(crate) fn parse<'a>(tokens: &[Token<'a>], end: usize) -> Result<Source<'a>, Diagnostic> {
    if tokens.len() > crate::budget::TOKENS {
        return Err(Diagnostic(0, 1, "project token budget exhausted".into()));
    }
    let mut p = Parser {
        accesses: Some(BTreeMap::new()),
        templates: None,
        owner: None,
        tokens: tokens.iter().copied().peekable(),
        end,
        structural: false,
        qualified_calls: Default::default(),
        constructors: Default::default(),
        predicate: false,
        enclosing_loop: None,
    };
    let mut types = vec![];
    while p.take_if("type") {
        types.push(p.refinement()?);
    }
    p.symbol("function")?;
    let function = p.name()?;
    p.symbol("(")?;
    p.symbol(")")?;
    p.symbol("->")?;
    let result = p.name()?;
    p.symbol("{")?;
    let mut bindings = vec![];
    while p.take_if("bind") {
        let name = p.name()?;
        let annotation = if p.take_if(":") {
            Some(p.array_spelling(0)?)
        } else {
            None
        };
        p.contextual("to")?;
        let value = if let Some(open) = p.tokens.next_if(|t| t.text == "[") {
            let mut items = vec![];
            if !p.take_if("]") {
                loop {
                    let first = p
                        .tokens
                        .peek()
                        .copied()
                        .ok_or_else(|| open.error("missing array element"))?;
                    items.push((first, p.expression(0, 0)?));
                    if !p.take_if(",") {
                        break;
                    }
                }
                p.symbol("]")?;
            }
            Initializer::Literal(open, items)
        } else {
            Initializer::Scalar(p.expression(0, 0)?)
        };
        bindings.push(Binding {
            name,
            annotation,
            value,
        });
    }
    p.symbol("return")?;
    let returned = p.expression(0, 0)?;
    p.symbol("}")?;
    if let Some(t) = p.tokens.next() {
        return Err(t.error("array checking supports one closed function"));
    }
    Ok(Source {
        types,
        function,
        result,
        bindings,
        returned,
        accesses: p.accesses.unwrap_or_default(),
    })
}
