use crate::{lexer::Token, Diagnostic};

#[derive(Debug)]
pub struct Refinement<'a> {
    pub name: Token<'a>,
    pub base: Token<'a>,
    pub conditions: Vec<(Token<'a>, i128)>,
}

#[derive(Debug)]
pub struct Function<'a> {
    pub name: Token<'a>,
    pub public: bool,
    pub parameters: Vec<(Token<'a>, SignatureType<'a>)>,
    pub result: SignatureType<'a>,
    pub effects: Vec<Token<'a>>,
    pub body: Block<'a>,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub struct SignatureType<'a> {
    pub name: Token<'a>,
    pub borrow: Option<BorrowKind>,
    pub inner: Option<Token<'a>>,
}

impl std::fmt::Display for SignatureType<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            out,
            "{}{}",
            self.borrow.map_or("", BorrowKind::prefix),
            self.name.text
        )?;
        if let Some(inner) = self.inner {
            write!(out, "<{}>", inner.text)?;
        }
        Ok(())
    }
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum BorrowKind {
    Shared,
    Exclusive,
}

impl BorrowKind {
    pub fn prefix(self) -> &'static str {
        match self {
            Self::Shared => "show ",
            Self::Exclusive => "lend ",
        }
    }
}

#[derive(Debug)]
pub struct Block<'a> {
    pub statements: Vec<Statement<'a>>,
    pub exit: Exit<'a>,
}

#[derive(Debug)]
pub enum Statement<'a> {
    Bind {
        name: Token<'a>,
        annotation: Option<SignatureType<'a>>,
        value: Expression<'a>,
        mutable: bool,
    },
    Set {
        name: Token<'a>,
        value: Expression<'a>,
    },
    Close(Token<'a>, Token<'a>),
    Branch {
        site: Token<'a>,
        branch: Box<Exit<'a>>,
    },
    While {
        prefix: Option<Box<Block<'a>>>,
        stop: Option<Stop>,
        site: Token<'a>,
        condition: Expression<'a>,
        body: Box<Block<'a>>,
    },
}

/// Equality on the updated driver, tested before the next header visit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Stop {
    pub bound: i128,
    pub action: Action,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Action {
    Break,
    Return,
    Continue,
}
impl Stop {
    pub fn returns(self) -> bool {
        self.action == Action::Return
    }
    pub fn skips(self) -> bool {
        self.action == Action::Continue
    }
}

fn latch(condition: &Expression, body: &Block, header: Token) -> Option<Stop> {
    let Expression::Binary(_, lhs, _) = condition else {
        return None;
    };
    let Expression::Atom(driver) = &**lhs else {
        return None;
    };
    let (test, skip) = match body.statements.as_slice() {
        [.., test, Statement::Set { .. }] => (test, true),
        [.., test] => (test, false),
        _ => return None,
    };
    let Statement::Branch { branch, .. } = test else {
        return None;
    };
    let Exit::If {
        name,
        op,
        bound,
        yes,
        no,
    } = branch.as_ref()
    else {
        return None;
    };
    if driver.kind != "identifier"
        || name.text != driver.text
        || op.text != "=="
        || !yes.statements.is_empty()
        || !no.statements.is_empty()
        || !matches!(no.exit, Exit::Fallthrough(_))
        || !matches!(body.exit, Exit::Fallthrough(_))
    {
        return None;
    }
    let action = match yes.exit {
        Exit::Continue { header: target, .. } if target == header && skip => Action::Continue,
        Exit::Break { header: target, .. } if target == header && !skip => Action::Break,
        Exit::Return(Expression::Atom(result))
            if !skip && result.kind == "identifier" && result.text == driver.text =>
        {
            Action::Return
        }
        _ => return None,
    };
    Some(Stop {
        bound: *bound,
        action,
    })
}

#[derive(Debug)]
pub enum Exit<'a> {
    /// A literal true guard and an identity transition, with no successor.
    Repeat(Token<'a>),
    Cycle(Token<'a>, Box<Block<'a>>),
    Fallthrough(Token<'a>),
    ReturnUnit(Token<'a>),
    Break {
        site: Token<'a>,
        header: Token<'a>,
    },
    Continue {
        site: Token<'a>,
        header: Token<'a>,
    },
    Return(Expression<'a>),
    Shadow(Token<'a>, Expression<'a>),
    Open {
        name: Token<'a>,
        disk: Token<'a>,
        permit: Token<'a>,
        success: Box<Block<'a>>,
        failure: Box<Block<'a>>,
    },
    When {
        condition: Expression<'a>,
        yes: Box<Block<'a>>,
        no: Box<Block<'a>>,
    },
    If {
        name: Token<'a>,
        op: Token<'a>,
        bound: i128,
        yes: Box<Block<'a>>,
        no: Box<Block<'a>>,
    },
}

impl<'a> Exit<'a> {
    pub(crate) fn arms(&self) -> Option<[&Block<'a>; 2]> {
        match self {
            Self::If { yes, no, .. } | Self::When { yes, no, .. } => Some([yes, no]),
            Self::Open {
                success, failure, ..
            } => Some([success, failure]),
            Self::Cycle(..)
            | Self::Repeat(_)
            | Self::Return(_)
            | Self::ReturnUnit(_)
            | Self::Shadow(..)
            | Self::Fallthrough(_)
            | Self::Break { .. }
            | Self::Continue { .. } => None,
        }
    }
}

#[derive(Debug)]
pub enum Expression<'a> {
    Atom(Token<'a>),
    Negate(Token<'a>, Box<Expression<'a>>),
    Borrow(Token<'a>, BorrowKind),
    Acquire(Token<'a>, Box<Expression<'a>>),
    Call(Option<Token<'a>>, Token<'a>, Vec<Expression<'a>>),
    Binary(Token<'a>, Box<Expression<'a>>, Box<Expression<'a>>),
}

#[derive(Debug, Default)]
pub struct Program<'a> {
    pub imports: Vec<Token<'a>>,
    pub resources: Vec<Token<'a>>,
    pub types: Vec<Refinement<'a>>,
    pub functions: Vec<Function<'a>>,
}

struct Parser<'a> {
    tokens: std::iter::Peekable<std::vec::IntoIter<Token<'a>>>,
    end: usize,
    enclosing_loop: Option<Token<'a>>,
}

impl<'a> Parser<'a> {
    fn take_if(&mut self, text: &str) -> bool {
        self.tokens
            .next_if(|t| t.text == text && matches!(t.kind, "keyword" | "symbol"))
            .is_some()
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
                format!("expected {what}, found end of file").into(),
            )),
        }
    }

    fn symbol(&mut self, s: &str) -> Result<(), Diagnostic> {
        self.expect(s, |t| t.text == s && matches!(t.kind, "keyword" | "symbol"))
            .map(|_| ())
    }

    fn contextual(&mut self, word: &str) -> Result<Token<'a>, Diagnostic> {
        self.expect(word, |t| t.kind == "identifier" && t.text == word)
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
            self.symbol("itself")?;
            conditions.push(self.comparison()?);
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

    fn function(&mut self, public: bool) -> Result<Function<'a>, Diagnostic> {
        let name = self.name()?;
        self.symbol("(")?;
        let mut parameters = Vec::new();
        if !self.take_if(")") {
            loop {
                let param = self.name()?;
                self.symbol(":")?;
                let borrow = self.borrow_kind();
                parameters.push((param, self.signature_type(borrow)?));
                if !self.take_if(",") {
                    break;
                }
            }
            self.symbol(")")?;
        }
        self.symbol("->")?;
        let result = self.signature_type(None)?;
        let effects = if self.take_if("!") {
            self.symbol("{")?;
            self.list("}", Self::name)?
        } else {
            Vec::new()
        };
        let body = self.block(0)?;
        Ok(Function {
            name,
            public,
            parameters,
            result,
            effects,
            body,
        })
    }

    fn signature_type(
        &mut self,
        borrow: Option<BorrowKind>,
    ) -> Result<SignatureType<'a>, Diagnostic> {
        let name = self.name()?;
        let inner = if matches!(name.text, "Unseen" | "UnseenSource") {
            self.symbol("<")?;
            let inner = self.name()?;
            self.symbol(">")?;
            Some(inner)
        } else {
            None
        };
        Ok(SignatureType {
            name,
            borrow,
            inner,
        })
    }
    fn comparison(&mut self) -> Result<(Token<'a>, i128), Diagnostic> {
        let op = self.expect("comparison", |t| {
            matches!(t.text, ">=" | "<=" | ">" | "<" | "==" | "!=")
        })?;
        let negative = self.take_if("-");
        let num = self
            .expect("whole-number literal", |t| t.kind == "number")?
            .integer()?;
        let bound = if negative {
            num.checked_neg()
                .ok_or_else(|| op.error("refinement literal out of range"))?
        } else {
            num
        };
        Ok((op, bound))
    }

    fn block(&mut self, depth: usize) -> Result<Block<'a>, Diagnostic> {
        let open = self.expect("{", |t| t.text == "{")?;
        if depth >= 64 {
            return Err(open.error("block nesting exceeds 64 levels"));
        }
        let mut statements = Vec::new();
        let exit = loop {
            let mutable = self.take_if("start");
            if mutable || self.take_if("bind") {
                let name = self.name()?;
                let annotation = if self.take_if(":") {
                    Some(self.signature_type(None)?)
                } else {
                    None
                };
                self.contextual(if mutable { "at" } else { "to" })?;
                statements.push(Statement::Bind {
                    name,
                    annotation,
                    value: self.expression(0, 0)?,
                    mutable,
                });
            } else if self.take_if("set") {
                let name = self.name()?;
                self.contextual("to")?;
                statements.push(Statement::Set {
                    name,
                    value: self.expression(0, 0)?,
                });
            } else if let Some(disk) = self.tokens.next_if(|t| t.text == "Disk") {
                self.symbol(".")?;
                self.contextual("close")?;
                self.symbol("(")?;
                let handle = self.name()?;
                self.symbol(")")?;
                statements.push(Statement::Close(disk, handle));
            } else if let Some(site) = self
                .tokens
                .next_if(|t| t.kind == "keyword" && t.text == "while")
            {
                let condition = self.expression(0, 0)?;
                let enclosing = self.enclosing_loop.replace(site);
                let body = self.block(depth + 1);
                self.enclosing_loop = enclosing;
                let mut body = body?;
                // A tail continue is exactly the ordinary latch. A body with
                // an unconditional exit has no backedge and uses the existing
                // conditional join and ownership obligations.
                if let Exit::Continue { site: end, header } = body.exit {
                    if header == site {
                        body.exit = Exit::Fallthrough(end);
                    }
                }
                if matches!(
                    body.exit,
                    Exit::Break { .. } | Exit::Return(_) | Exit::ReturnUnit(_)
                ) {
                    if let Exit::Break { site: end, header } = body.exit {
                        if header != site {
                            return Err(end.error("incorrect loop target"));
                        }
                        body.exit = Exit::Fallthrough(end);
                    }
                    statements.push(Statement::Branch {
                        site,
                        branch: Box::new(Exit::When {
                            condition,
                            yes: Box::new(body),
                            no: Box::new(Block {
                                statements: Vec::new(),
                                exit: Exit::Fallthrough(site),
                            }),
                        }),
                    });
                    continue;
                }
                if matches!(&condition, Expression::Atom(token) if token.boolean() && token.text == "true")
                    && matches!(body.exit, Exit::Fallthrough(_))
                    && self.tokens.peek().is_some_and(|t| t.text == "}")
                {
                    break if body.statements.is_empty() {
                        Exit::Repeat(site)
                    } else {
                        Exit::Cycle(site, Box::new(body))
                    };
                }
                let stop = latch(&condition, &body, site);
                if let Some(action) = stop {
                    body.statements
                        .remove(body.statements.len() - 1 - usize::from(action.skips()));
                }
                // Iteration-local work preceding the carried assignments
                // has its own lifetime. Its declarations cannot escape.
                let count = body
                    .statements
                    .iter()
                    .take_while(|stmt| {
                        matches!(stmt, Statement::Bind { .. } | Statement::While { .. })
                    })
                    .count();
                let prefix = (count > 0).then(|| {
                    Box::new(Block {
                        statements: body.statements.drain(..count).collect(),
                        exit: Exit::Fallthrough(site),
                    })
                });
                statements.push(Statement::While {
                    prefix,
                    stop,
                    site,
                    condition,
                    body: Box::new(body),
                });
            } else if let Some(site) = self
                .tokens
                .next_if(|t| t.kind == "keyword" && matches!(t.text, "break" | "continue"))
            {
                let header = self.enclosing_loop.ok_or_else(|| {
                    site.error(format!("{} requires an enclosing while", site.text))
                })?;
                break if site.text == "break" {
                    Exit::Break { site, header }
                } else {
                    Exit::Continue { site, header }
                };
            } else if let Some(site) = self
                .tokens
                .next_if(|t| t.kind == "keyword" && t.text == "if")
            {
                let branch = self.branch(depth, site)?;
                let terminal = branch.arms().is_some_and(|arms| {
                    arms.iter()
                        .all(|arm| !matches!(arm.exit, Exit::Fallthrough(_)))
                });
                if terminal && self.tokens.peek().is_some_and(|t| t.text == "}") {
                    break branch;
                }
                statements.push(Statement::Branch {
                    site,
                    branch: Box::new(branch),
                });
            } else if let Some(shadow) = self
                .tokens
                .next_if(|t| t.kind == "keyword" && t.text == "shadow")
            {
                self.symbol("{")?;
                self.symbol("return")?;
                let expression = self.expression(0, 0)?;
                self.symbol("}")?;
                break Exit::Shadow(shadow, expression);
            } else if let Some(site) = self
                .tokens
                .next_if(|t| t.kind == "keyword" && t.text == "return")
            {
                if self.tokens.peek().is_some_and(|t| t.text == "}") {
                    break Exit::ReturnUnit(site);
                }
                break Exit::Return(self.expression(0, 0)?);
            } else if let Some(&close) = self.tokens.peek().filter(|t| t.text == "}") {
                break Exit::Fallthrough(close);
            } else {
                return self
                    .expect("return, statement or '}'", |_| false)
                    .map(|_| unreachable!());
            }
        };
        self.symbol("}")?;
        Ok(Block { statements, exit })
    }

    fn branch(&mut self, depth: usize, site: Token<'a>) -> Result<Exit<'a>, Diagnostic> {
        if self.take_if("bind") {
            let name = self.name()?;
            self.contextual("to")?;
            let disk = self.contextual("Disk")?;
            self.symbol(".")?;
            self.contextual("open")?;
            self.symbol("(")?;
            let permit = self.name()?;
            self.symbol(")")?;
            let success = Box::new(self.block(depth + 1)?);
            self.symbol("else")?;
            let failure = Box::new(self.block(depth + 1)?);
            Ok(Exit::Open {
                name,
                disk,
                permit,
                success,
                failure,
            })
        } else {
            let condition = self.expression(0, 0)?;
            let yes = Box::new(self.block(depth + 1)?);
            let no = if self.take_if("else") {
                Box::new(self.block(depth + 1)?)
            } else {
                Box::new(Block {
                    statements: Vec::new(),
                    exit: Exit::Fallthrough(site),
                })
            };
            if let Expression::Binary(op, lhs, rhs) = &condition {
                if let Expression::Atom(name) = &**lhs {
                    if op.comparison() && name.kind == "identifier" {
                        let bound = match &**rhs {
                            Expression::Atom(b) if b.kind == "number" => Some(b.integer()?),
                            Expression::Negate(_, inner) => match &**inner {
                                Expression::Atom(b) if b.kind == "number" => Some(
                                    b.integer()?
                                        .checked_neg()
                                        .ok_or_else(|| b.error("guard literal out of range"))?,
                                ),
                                _ => None,
                            },
                            _ => None,
                        };
                        if let Some(bound) = bound {
                            return Ok(Exit::If {
                                name: *name,
                                op: *op,
                                bound,
                                yes,
                                no,
                            });
                        }
                    }
                }
            }
            Ok(Exit::When { condition, yes, no })
        }
    }

    fn expression(&mut self, minimum: u8, depth: usize) -> Result<Expression<'a>, Diagnostic> {
        Ok(self.sized_expression(minimum, depth)?.0)
    }
    fn sized_expression(
        &mut self,
        minimum: u8,
        depth: usize,
    ) -> Result<(Expression<'a>, usize), Diagnostic> {
        if depth >= 64 {
            return Err(Diagnostic(
                self.tokens.peek().map_or(self.end, |t| t.offset),
                1,
                "expression nesting exceeds 64 levels".into(),
            ));
        }
        let (mut left, mut height) = if let Some(kind) = self.borrow_kind() {
            (Expression::Borrow(self.name()?, kind), 1)
        } else if let Some(minus) = self.tokens.next_if(|t| t.kind == "symbol" && t.text == "-") {
            let (inner, child) = self.sized_expression(4, depth + 1)?;
            let height = child + 1;
            if height > 64 {
                return Err(minus.error("expression nesting exceeds 64 levels"));
            }
            (Expression::Negate(minus, Box::new(inner)), height)
        } else if self.take_if("(") {
            let inner = self.sized_expression(0, depth + 1)?;
            self.symbol(")")?;
            inner
        } else {
            let mut t = self.atom()?;
            let module = if t.kind == "identifier" && self.take_if(".") {
                let module = t;
                t = self.name()?;
                self.symbol("(")?;
                Some(module)
            } else {
                None
            };
            if module.is_some() || (t.kind == "identifier" && self.take_if("(")) {
                let mut args = Vec::new();
                let mut height = 1;
                if !self.take_if(")") {
                    loop {
                        let (arg, child) = self.sized_expression(0, depth + 1)?;
                        height = height.max(child + 1);
                        if height > 64 {
                            return Err(t.error("expression nesting exceeds 64 levels"));
                        }
                        args.push(arg);
                        if !self.take_if(",") {
                            break;
                        }
                    }
                    self.symbol(")")?;
                }
                if module.is_some_and(|m| m.text == "UnseenSource") {
                    if t.text != "read" {
                        return Err(t.error("unknown UnseenSource operation"));
                    }
                    let [arg]: [Expression; 1] = args
                        .try_into()
                        .map_err(|_| t.error("UnseenSource.read requires one owned source"))?;
                    (Expression::Acquire(t, Box::new(arg)), height)
                } else {
                    (Expression::Call(module, t, args), height)
                }
            } else {
                (Expression::Atom(t), 1)
            }
        };

        while let Some(&op) = self.tokens.peek() {
            let precedence = match op.text {
                _ if op.comparison() => 1,
                "+" | "-" => 2,
                "*" | "/" | "%" => 3,
                _ => break,
            };
            if precedence < minimum {
                break;
            }
            self.tokens.next();
            let (right, child) = self.sized_expression(precedence + 1, depth + 1)?;
            height = height.max(child) + 1;
            if height > 64 {
                return Err(op.error("expression nesting exceeds 64 levels"));
            }

            left = Expression::Binary(op, Box::new(left), Box::new(right));
        }
        Ok((left, height))
    }
    fn borrow_kind(&mut self) -> Option<BorrowKind> {
        if self.take_if("show") {
            Some(BorrowKind::Shared)
        } else if self.take_if("lend") {
            Some(BorrowKind::Exclusive)
        } else {
            None
        }
    }

    fn atom(&mut self) -> Result<Token<'a>, Diagnostic> {
        let token = self.expect("integer or identifier", |t| {
            matches!(t.kind, "number" | "identifier") || t.boolean()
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
        enclosing_loop: None,
    };
    let mut program = Program::default();
    while let Some(t) = p.tokens.next() {
        match (t.kind, t.text) {
            ("keyword", "linear") => {
                p.symbol("resource")?;
                program.resources.push(p.name()?);
            }
            ("keyword", "import") => program.imports.push(p.name()?),
            ("keyword", "function") => program.functions.push(p.function(false)?),
            ("keyword", "export") => {
                p.symbol("function")?;
                program.functions.push(p.function(true)?);
            }
            ("keyword", "type") => program.types.push(p.refinement()?),
            _ => {
                return Err(t.error(format!(
                    "expected a declaration or import, found '{}'",
                    t.text
                )))
            }
        }
    }
    Ok(program)
}
