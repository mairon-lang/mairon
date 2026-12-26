use super::*;

// Conservative return provenance. Confidentiality is enforced separately by
// the typed checker. A refinement proof never clears an origin.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct Origins {
    pub arguments: bool,
    pub external: bool,
    pub assumption: bool,
}

impl Origins {
    fn join(self, other: Self) -> Self {
        Self {
            arguments: self.arguments || other.arguments,
            external: self.external || other.external,
            assumption: self.assumption || other.assumption,
        }
    }
}

pub(super) fn summaries(typed: &typed::TypedProject<'_>) -> HashMap<usize, Origins> {
    let mut order: Vec<_> = typed.functions.iter().collect();
    order.sort_unstable_by_key(|f| std::cmp::Reverse(typed.bounds[&f.contract.name.offset].0));
    let mut state = Analysis {
        functions: &typed.functions,
        locals: HashMap::new(),
        results: HashMap::new(),
    };
    for f in order {
        state.locals.clear();
        for (binding, _) in &f.contract.parameters {
            state.locals.insert(
                binding.name.offset,
                Origins {
                    arguments: true,
                    ..Origins::default()
                },
            );
        }
        let result = state.block(&f.body);
        state.results.insert(f.contract.name.offset, result);
    }
    state.results
}

struct Analysis<'a, 'r> {
    functions: &'r [TypedFunction<'a>],
    locals: HashMap<usize, Origins>,
    results: HashMap<usize, Origins>,
}

impl Analysis<'_, '_> {
    fn local(&self, local: Local<'_>) -> Origins {
        self.locals[&local.version]
    }

    fn expr(&self, expr: &Term<'_>) -> Origins {
        match &expr.kind {
            TermKind::Array(items) => items
                .iter()
                .fold(Origins::default(), |acc, (_, t)| acc.join(self.expr(t))),
            TermKind::Record(op) => {
                let origin =
                    if let super::typed::records::Operation::Path { owner, .. } = op.as_ref() {
                        self.local(**owner)
                    } else {
                        Origins::default()
                    };
                op.operands()
                    .into_iter()
                    .fold(origin, |a, x| a.join(self.expr(x)))
            }
            TermKind::Length(..) => Origins::default(),
            TermKind::Select(r) => r
                .indices()
                .fold(self.local(r.owner), |a, e| a.join(self.expr(e))),
            TermKind::Update(w) => w
                .position
                .indices()
                .fold(self.local(w.position.owner), |a, e| a.join(self.expr(e)))
                .join(self.expr(&w.value)),
            TermKind::Literal(_) | TermKind::Bool(_) | TermKind::Unit => Origins::default(),
            TermKind::Negate(arg) | TermKind::Wrap(arg) => self.expr(arg),
            TermKind::Read(local) | TermKind::Borrow(local, _) => self.local(*local),
            TermKind::Acquire(arg) => Origins {
                external: true,
                ..self.expr(arg)
            },
            TermKind::Compare(_, left, right) | TermKind::Arithmetic(_, left, right) => {
                self.expr(left).join(self.expr(right))
            }
            TermKind::Call {
                target, arguments, ..
            } => {
                let mut flow = self.results[&self.functions[*target].contract.name.offset];
                if flow.arguments {
                    flow.arguments = false;
                    for arg in arguments {
                        flow = flow.join(self.expr(arg));
                    }
                }
                flow
            }
        }
    }

    fn block(&mut self, block: &Body<'_>) -> Origins {
        let mut origins = Origins::default();
        for stmt in &block.statements {
            let (version, value) = match stmt {
                Instruction::Bind(declaration, value) => (declaration.name.offset, value),
                Instruction::Set(target, value) => (target.site.offset, value),
                Instruction::Loop {
                    condition,
                    body,
                    carried,
                    ..
                } => {
                    origins = origins.join(self.expr(condition)).join(self.block(body));
                    for edge in carried {
                        origins = origins
                            .join(self.locals[&edge.input])
                            .join(self.locals[&edge.output]);
                    }
                    continue;
                }
                Instruction::Close { .. } => continue,
                Instruction::Branch { branch, joins, .. } => {
                    origins = origins.join(self.end(branch));
                    for join in joins {
                        let incoming = join
                            .incoming
                            .iter()
                            .flatten()
                            .fold(Origins::default(), |flow, version| {
                                flow.join(self.locals[version])
                            });
                        self.locals.insert(join.version, incoming);
                    }
                    continue;
                }
            };
            let flow = self.expr(value);
            self.locals.insert(version, flow);
        }
        origins.join(self.end(&block.exit))
    }

    fn end(&mut self, exit: &End<'_>) -> Origins {
        match exit {
            End::Unreachable(_) | End::Fallthrough { .. } => Origins::default(),
            End::Transfer { versions, .. } => versions
                .values()
                .fold(Origins::default(), |acc, id| acc.join(self.locals[id])),
            End::Return { value, trusted } => {
                let mut flow = self.expr(value);
                flow.assumption |= trusted.is_some();
                flow
            }
            End::When { condition, yes, no } => self
                .expr(condition)
                .join(self.block(yes))
                .join(self.block(no)),
            End::If { local, yes, no, .. } => self
                .local(*local)
                .join(self.block(yes))
                .join(self.block(no)),
            End::Open {
                result,
                permit,
                success,
                failure,
                ..
            } => {
                let flow = Origins {
                    external: true,
                    ..self.local(*permit)
                };
                self.locals.insert(result.name.offset, flow);
                flow.join(self.block(success)).join(self.block(failure))
            }
        }
    }
}
