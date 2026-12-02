use crate::{lexer::Token, Diagnostic};

#[derive(Debug)]
pub struct Refinement<'a> {
    pub name: Token<'a>,
    pub base: Token<'a>,
    pub conditions: Vec<(Token<'a>, u64)>,
}

#[derive(Debug)]
pub struct Function<'a> {
    pub name: Token<'a>,
    pub parameters: Vec<(Token<'a>, Token<'a>)>,
    pub result: Token<'a>,
    pub effects: Vec<Token<'a>>,
    pub value: Token<'a>,
    pub arguments: Option<Vec<Token<'a>>>,
}

#[derive(Debug, Default)]
pub struct Program<'a> {
    pub types: Vec<Refinement<'a>>,
    pub functions: Vec<Function<'a>>,
}

struct Parser<'a> {
    tokens: std::iter::Peekable<std::vec::IntoIter<Token<'a>>>,
    end: usize,
}

impl<'a> Parser<'a> {
    fn take_if(&mut self, text: &str) -> bool {
        self.tokens.next_if(|t| t.text == text).is_some()
    }

    fn expect(
        &mut self,
        what: &str,
        accept: impl FnOnce(Token<'a>) -> bool,
    ) -> Result<Token<'a>, Diagnostic> {
        match self.tokens.next() {
            Some(t) if accept(t) => Ok(t),
            Some(t) => Err(t.error(format!("expected {what}, found '{}'", t.text))),
            None => Err(Diagnostic(
                self.end,
                1,
                format!("expected {what}, found end of file"),
            )),
        }
    }

    fn symbol(&mut self, s: &str) -> Result<(), Diagnostic> {
        self.expect(s, |t| t.text == s).map(|_| ())
    }

    fn name(&mut self) -> Result<Token<'a>, Diagnostic> {
        self.expect("identifier", |t| t.kind == "identifier")
    }

    fn refinement(&mut self) -> Result<Refinement<'a>, Diagnostic> {
        let name = self.name()?;
        self.symbol("=")?;
        let base = self.name()?;
        self.symbol("where")?;
        let mut conditions = Vec::new();
        loop {
            self.symbol("self")?;
            let op = self.expect("comparison", |t| {
                matches!(t.text, ">=" | "<=" | ">" | "<" | "==" | "!=")
            })?;
            let number = self.expect("unsigned integer", |t| t.kind == "number")?;
            conditions.push((op, number.integer()?));
            if !self.take_if("&&") {
                break;
            }
        }
        Ok(Refinement {
            name,
            base,
            conditions,
        })
    }

    fn function(&mut self) -> Result<Function<'a>, Diagnostic> {
        let name = self.name()?;
        self.symbol("(")?;
        let mut parameters = Vec::new();
        if !self.take_if(")") {
            loop {
                let param = self.name()?;
                self.symbol(":")?;
                parameters.push((param, self.name()?));
                if !self.take_if(",") {
                    break;
                }
            }
            self.symbol(")")?;
        }
        self.symbol("->")?;
        let result = self.name()?;
        let effects = if self.take_if("!") {
            self.symbol("{")?;
            self.list("}", Self::name)?
        } else {
            Vec::new()
        };
        self.symbol("{")?;
        self.symbol("return")?;
        let value = self.atom()?;
        let arguments = if value.kind == "identifier" && self.take_if("(") {
            Some(self.list(")", Self::atom)?)
        } else {
            None
        };
        self.symbol("}")?;
        Ok(Function {
            name,
            parameters,
            result,
            effects,
            value,
            arguments,
        })
    }

    fn atom(&mut self) -> Result<Token<'a>, Diagnostic> {
        let token = self.expect("integer or identifier", |t| {
            matches!(t.kind, "number" | "identifier")
        })?;
        if token.kind == "number" {
            token.integer()?;
        }
        Ok(token)
    }

    fn list(
        &mut self,
        end: &str,
        item: fn(&mut Self) -> Result<Token<'a>, Diagnostic>,
    ) -> Result<Vec<Token<'a>>, Diagnostic> {
        let mut items = Vec::new();
        if !self.take_if(end) {
            loop {
                items.push(item(self)?);
                if !self.take_if(",") {
                    break;
                }
            }
            self.symbol(end)?;
        }
        Ok(items)
    }
}

pub fn parse(tokens: Vec<Token<'_>>, end: usize) -> Result<Program<'_>, Diagnostic> {
    let mut p = Parser {
        tokens: tokens.into_iter().peekable(),
        end,
    };
    let mut program = Program::default();
    while let Some(t) = p.tokens.next() {
        match t.text {
            "fn" => program.functions.push(p.function()?),
            "type" => program.types.push(p.refinement()?),
            _ => return Err(t.error(format!("expected type or fn, found '{}'", t.text))),
        }
    }
    Ok(program)
}
