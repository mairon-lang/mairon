//! Replay an entire closed public leaf. The only memory operands address a
//! dword in the caller's 32-byte scratch area above the saved return address.
//! Branches move strictly forward to decoded instruction boundaries.
#[derive(Clone, Copy)]
enum Step {
    Imm(u32),
    Load(usize, bool),
    Store(usize),
    Add,
    Sub,
    Mul,
    Div(bool),
    Compare(u8),
    Branch(usize, bool),
    Return,
}
fn decode(code: &[u8], pc: usize) -> Result<(Step, usize), String> {
    let bytes = &code[pc..];
    let slot = |d: u8| {
        if (8..=36).contains(&d) && d.is_multiple_of(4) {
            Ok(usize::from((d - 8) / 4))
        } else {
            Err("invalid public scratch slot")
        }
    };
    let jump = |raw: &[u8], len: usize, conditional: bool| -> Result<(Step, usize), String> {
        let offset = u32::from_le_bytes(raw.try_into().unwrap()) as usize;
        let target = (pc + len)
            .checked_add(offset)
            .filter(|t| *t < code.len())
            .ok_or("public branch outside leaf")?;
        Ok((Step::Branch(target, conditional), len))
    };
    Ok(match bytes {
        [0xb8, a, b, c, d, ..] => (Step::Imm(u32::from_le_bytes([*a, *b, *c, *d])), 5),
        [0x41, 0x89, m @ 0xc2..=0xc3, ..] => (Step::Store(8 + usize::from(*m - 0xc2)), 3),
        [0x41, 0x8b, m @ 0xc2..=0xc3, ..] => (Step::Load(8 + usize::from(*m - 0xc2), false), 3),
        [0x41, 0x8b, m @ 0xca..=0xcb, ..] => (Step::Load(8 + usize::from(*m - 0xca), true), 3),
        [0x8b, m @ (0x44 | 0x4c), 0x24, d, ..] => (Step::Load(slot(*d)?, *m == 0x4c), 4),
        [0x89, 0x44, 0x24, d, ..] => (Step::Store(slot(*d)?), 4),
        [1, 0xc8, ..] => (Step::Add, 2),
        [0x29, 0xc8, ..] => (Step::Sub, 2),
        [0x0f, 0xaf, 0xc1, ..] => (Step::Mul, 3),
        [0x31, 0xd2, 0xf7, 0xf1, 0x89, 0xd0, ..] => (Step::Div(true), 6),
        [0x31, 0xd2, 0xf7, 0xf1, ..] => (Step::Div(false), 4),
        [0x39, 0xc8, 0x0f, c @ 0x92..=0x97, 0xc0, 0x0f, 0xb6, 0xc0, ..] => (Step::Compare(*c), 8),
        [0x85, 0xc0, 0x0f, 0x84, raw @ ..] if raw.len() >= 4 => return jump(&raw[..4], 8, true),
        [0xe9, raw @ ..] if raw.len() >= 4 => return jump(&raw[..4], 5, false),
        [0xc3] => (Step::Return, 1),
        _ => return Err("unsupported public machine instruction".into()),
    })
}

pub(super) fn check(code: &[u8], expected: u16) -> Result<(), String> {
    if code.is_empty() || code.len() > 512 {
        return Err("invalid closed public leaf size".into());
    }
    let mut steps = vec![None; code.len()];
    let mut pc = 0;
    while pc < code.len() {
        let (op, len) = decode(code, pc)?;
        steps[pc] = Some((op, len));
        pc += len;
    }
    for &(op, _) in steps.iter().flatten() {
        if let Step::Branch(t, _) = op {
            if steps[t].is_none() {
                return Err("public branch splits an instruction".into());
            }
        }
    }
    // Forward edges make byte order topological. Intersect initialized
    // locations at joins, including predecessors on the unselected path.
    let mut incoming = vec![None; code.len()];
    incoming[0] = Some(0u16);
    const EAX: u16 = 1 << 10;
    const ECX: u16 = 1 << 11;
    for (pc, entry) in steps.iter().enumerate() {
        let Some((op, len)) = *entry else { continue };
        let state = incoming[pc].ok_or("unreachable public instruction")?;
        let (reads, writes) = match op {
            Step::Imm(_) => (0, EAX),
            Step::Load(i, to_ecx) => (1 << i, if to_ecx { ECX } else { EAX }),
            Step::Store(i) => (EAX, 1 << i),
            Step::Branch(_, false) => (0, 0),
            Step::Branch(_, true) | Step::Return => (EAX, 0),
            _ => (EAX | ECX, EAX),
        };
        if state & reads != reads {
            return Err("public operand is undefined on a control-flow path".into());
        }
        let mut merge = |next: usize| -> Result<(), String> {
            let target = incoming.get_mut(next).ok_or("missing public successor")?;
            let outgoing = state | writes;
            *target = Some(target.map_or(outgoing, |prev| prev & outgoing));
            Ok(())
        };
        if let Step::Branch(target, _) = op {
            merge(target)?;
        }
        if !matches!(op, Step::Branch(_, false) | Step::Return) {
            merge(pc + len)?;
        }
    }
    // Locations 0..8 are stack dwords; 8 and 9 are volatile R10D/R11D.
    let mut slots = [None; 10];
    let (mut eax, mut ecx) = (None, None);
    pc = 0;
    loop {
        let (op, len) = steps
            .get(pc)
            .copied()
            .flatten()
            .ok_or("missing public return")?;
        pc += len;
        let a = || eax.ok_or("undefined public accumulator");
        match op {
            Step::Imm(n) => eax = Some(n),
            Step::Load(i, to_ecx) => {
                let n = slots[i].ok_or("read before scratch initialization")?;
                if to_ecx {
                    ecx = Some(n)
                } else {
                    eax = Some(n)
                }
            }
            Step::Store(i) => slots[i] = Some(a()?),
            Step::Branch(t, conditional) => {
                if !conditional || a()? == 0 {
                    pc = t;
                }
            }
            Step::Return => {
                return if a()? == u32::from(expected) {
                    Ok(())
                } else {
                    Err("machine return disagrees with semantic replay".into())
                }
            }
            op => {
                let (x, y) = (a()?, ecx.ok_or("undefined public operand")?);
                eax = Some(match op {
                    Step::Compare(cc) => u32::from(match cc {
                        0x92 => x < y,
                        0x93 => x >= y,
                        0x94 => x == y,
                        0x95 => x != y,
                        0x96 => x <= y,
                        0x97 => x > y,
                        _ => unreachable!(),
                    }),
                    _ => {
                        let x = u16::try_from(x).map_err(|_| "invalid word operand")?;
                        let y = u16::try_from(y).map_err(|_| "invalid word operand")?;
                        u32::from(
                            match op {
                                Step::Add => x.checked_add(y),
                                Step::Sub => x.checked_sub(y),
                                Step::Mul => x.checked_mul(y),
                                Step::Div(false) => x.checked_div(y),
                                Step::Div(true) => x.checked_rem(y),
                                _ => unreachable!(),
                            }
                            .ok_or("undefined public machine arithmetic")?,
                        )
                    }
                });
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn checks_all_edges_and_scratch_ownership() {
        // MOV EAX,1; TEST/JZ to load; store EAX; load EAX; RET.
        // The concrete invocation initializes slot zero, the other edge skips it.
        let mut code = vec![
            0xb8, 1, 0, 0, 0, 0x85, 0xc0, 0x0f, 0x84, 4, 0, 0, 0, 0x89, 0x44, 0x24, 8, 0x8b, 0x44,
            0x24, 8, 0xc3,
        ];
        assert!(check(&code, 1).is_err());
        code[9] = 0;
        assert!(check(&code, 1).is_ok());
        code[9] = 2;
        assert!(check(&code, 1).is_err());
        code[9] = 0;
        for offset in [0, 4, 9, 37, 40, 255] {
            code[16] = offset;
            assert!(check(&code, 1).is_err());
        }
    }
}
