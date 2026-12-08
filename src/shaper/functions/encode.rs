//! Inline acyclic public calls into one leaf. Both startup stubs reserve at
//! least 32 bytes at caller RSP before CALL. The leaf never changes RSP.
use super::*;
use std::collections::HashSet;
type Frame = HashMap<usize, u8>;

impl Op {
    fn inputs(&self) -> Vec<Reg> {
        match self {
            Self::Constant(_) => vec![],
            Self::Binary(_, a, b) | Self::Compare(_, a, b) => vec![*a, *b],
            Self::Call(_, args) => args.clone(),
        }
    }
}

struct Emitter<'a> {
    program: &'a Functions,
    code: Vec<u8>,
    budget: usize,
}
impl Functions {
    pub(crate) fn encode(&self) -> Option<Vec<u8>> {
        let f = self.functions.get(&self.entry)?;
        let mut e = Emitter {
            program: self,
            code: Vec::new(),
            budget: 4096,
        };
        e.block(f, f.entry, Frame::new(), 0, 0)?;
        e.code.push(0xc3);
        (e.code.len() >= 6 && e.code.len() <= 512).then_some(e.code)
    }
}
impl Emitter<'_> {
    fn jump(&mut self, opcode: &[u8]) -> usize {
        self.code.extend(opcode);
        let at = self.code.len();
        self.code.extend([0; 4]);
        at
    }
    fn patch(&mut self, at: usize) {
        let distance = (self.code.len() - at - 4) as u32;
        self.code[at..at + 4].copy_from_slice(&distance.to_le_bytes());
    }
    fn block(
        &mut self,
        f: &Function,
        id: usize,
        mut frame: Frame,
        reserved: u16,
        depth: usize,
    ) -> Option<()> {
        self.budget = self.budget.checked_sub(1)?;
        if depth > 96 || self.code.len() > 511 {
            return None;
        }
        if !matches!(f.parameters, Parameters::Public(_)) {
            return None;
        }
        let b = &f.blocks[id];
        // Successor blocks keep ancestor definitions until the branch splits.
        // Within each block release a slot immediately after its last read.
        let mut needed: HashSet<usize> = match b.end {
            End::DestroyInputAndReturn(_) => return None,
            End::Return(r) => [r.0].into_iter().collect(),
            End::Branch(r, ..) => frame
                .keys()
                .copied()
                .chain(b.instructions.iter().map(|(r, _)| r.0))
                .chain([r.0])
                .collect(),
        };
        let mut kills = vec![Vec::new(); b.instructions.len()];
        for (i, (dest, op)) in b.instructions.iter().enumerate().rev() {
            if !needed.remove(&dest.0) {
                kills[i].push(dest.0);
            }
            for src in op.inputs() {
                if needed.insert(src.0) {
                    kills[i].push(src.0);
                }
            }
        }
        frame.retain(|id, _| needed.contains(id));
        for ((dest, op), kill) in b.instructions.iter().zip(kills) {
            self.budget = self.budget.checked_sub(1)?;
            if self.code.len() > 511 {
                return None;
            }
            match op {
                Op::Constant(n) => {
                    self.code.push(0xb8);
                    self.code
                        .extend(u32::try_from(n.value()).ok()?.to_le_bytes());
                }
                Op::Call(id, args) => {
                    let callee = self.program.functions.get(id)?;
                    let mut next = Frame::new();
                    for (i, arg) in args.iter().enumerate() {
                        next.insert(i, *frame.get(&arg.0)?);
                    }
                    let held = frame.values().fold(reserved, |mask, s| mask | (1 << s));
                    self.block(callee, callee.entry, next, held, depth + 1)?;
                }
                Op::Compare(_, a, b) | Op::Binary(_, a, b) => {
                    self.load(*frame.get(&a.0)?, false);
                    self.load(*frame.get(&b.0)?, true);
                    match op {
                        Op::Compare(c, ..) => {
                            let cc = match c {
                                Comparison::Equal => 0x94,
                                Comparison::Unequal => 0x95,
                                Comparison::Less => 0x92,
                                Comparison::LessEqual => 0x96,
                                Comparison::Greater => 0x97,
                                Comparison::GreaterEqual => 0x93,
                            };
                            self.code
                                .extend([0x39, 0xc8, 0x0f, cc, 0xc0, 0x0f, 0xb6, 0xc0]);
                        }
                        Op::Binary(ar, ..) => self.code.extend_from_slice(match ar {
                            Arithmetic::Add => &[1, 0xc8],
                            Arithmetic::Subtract => &[0x29, 0xc8],
                            Arithmetic::Multiply => &[0x0f, 0xaf, 0xc1],
                            Arithmetic::Divide => &[0x31, 0xd2, 0xf7, 0xf1],
                            Arithmetic::Remainder => &[0x31, 0xd2, 0xf7, 0xf1, 0x89, 0xd0],
                        }),
                        _ => unreachable!(),
                    }
                }
            }
            for reg in &kill {
                frame.remove(reg);
            }
            if !kill.contains(&dest.0) {
                let used = frame.values().fold(reserved, |m, s| m | (1 << s));
                let slot = (0..10).find(|s| used & (1 << s) == 0)?;
                match slot {
                    0 | 1 => self.code.extend([0x41, 0x89, 0xc2 + slot]), // MOV R10D/R11D,EAX
                    spill => self.code.extend([0x89, 0x44, 0x24, 8 + 4 * (spill - 2)]),
                }
                frame.insert(dest.0, slot);
            }
        }
        match b.end {
            End::DestroyInputAndReturn(_) => return None,
            End::Return(r) => self.load(*frame.get(&r.0)?, false),
            End::Branch(r, y, n) => {
                self.load(*frame.get(&r.0)?, false);
                self.code.extend([0x85, 0xc0]);
                let no = self.jump(&[0x0f, 0x84]);
                self.block(f, y, frame.clone(), reserved, depth + 1)?;
                let end = self.jump(&[0xe9]);
                self.patch(no);
                self.block(f, n, frame, reserved, depth + 1)?;
                self.patch(end);
            }
        }
        Some(())
    }
    fn load(&mut self, slot: u8, ecx: bool) {
        let destination = if ecx { 8 } else { 0 };
        match slot {
            0 | 1 => self.code.extend([0x41, 0x8b, 0xc2 + destination + slot]),
            spill => self
                .code
                .extend([0x8b, 0x44 + destination, 0x24, 8 + 4 * (spill - 2)]),
        }
    }
}
