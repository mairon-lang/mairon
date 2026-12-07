// Fixed-size, little-endian v1 envelope. The final SHA-256 covers every
// preceding byte, including the version, claim, public literal and padding.
// The literal-identity rule has no premises. Its conclusion is checked by
// decoding the named leaf in the bound PE/ELF image, independently of Shaper.
use sha2::{Digest, Sha256};
use std::io::{Read, Write};

const MAGIC: &[u8; 8] = b"MAIINSCR";
const HEADER: usize = 24;
const FOOTER: usize = HEADER + 32;
const MAX_SIZE: usize = 1 << 20;
const PAGE: usize = 4096;

pub fn read(reader: impl Read) -> Result<Vec<u8>, String> {
    let mut image = Vec::new();
    reader
        .take(MAX_SIZE as u64 + 1)
        .read_to_end(&mut image)
        .map_err(|e| e.to_string())?;
    if image.len() > MAX_SIZE {
        return Err("inscribed image exceeds validation limit".into());
    }
    Ok(image)
}

pub fn append(
    file: &mut std::fs::File,
    word: &super::CheckedWord,
    proof: &[u8],
    rule: Rule,
) -> Result<(), String> {
    let image = read(&mut *file)?;
    let base = image.len().next_multiple_of(PAGE);
    if base + FOOTER + proof.len() > MAX_SIZE {
        return Err("inscribed image exceeds validation limit".into());
    }
    super::literal::check(&image, cfg!(windows), word.value())?;
    let mut header = [0; HEADER];
    header[..8].copy_from_slice(MAGIC);
    header[8..14].copy_from_slice(&[1, 1, 1, 1, if cfg!(windows) { 1 } else { 2 }, 2]);
    header[11] = rule as u8;
    header[14..16].copy_from_slice(&word.value().to_le_bytes());
    header[16..].copy_from_slice(&(image.len() as u64).to_le_bytes());
    let padding = &[0; PAGE][..base - image.len()];
    let mut hash = Sha256::new();
    hash.update(&image);
    hash.update(padding);
    hash.update(proof);
    hash.update(header);
    file.write_all(padding)
        .and_then(|_| file.write_all(proof))
        .and_then(|_| file.write_all(&header))
        .and_then(|_| file.write_all(&hash.finalize()))
        .map_err(|e| e.to_string())
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Rule {
    Literal = 1,
    Arithmetic = 2,
    PublicProgram = 3,
}
impl Rule {
    pub fn name(self) -> &'static str {
        match self {
            Self::Literal => "public-literal-entry",
            Self::Arithmetic => "closed-expression-entry",
            Self::PublicProgram => "closed-public-program",
        }
    }
}

pub struct Claim<'a> {
    pub rule: Rule,
    pub proof: &'a [u8],
    pub value: u16,
    pub windows: bool,
}

pub fn replay(bytes: &[u8]) -> Result<Claim<'_>, String> {
    if bytes.len() > MAX_SIZE {
        return Err("inscribed image exceeds validation limit".into());
    }
    let base = bytes
        .len()
        .checked_sub(FOOTER)
        .ok_or("missing Inscription")?;
    let footer = &bytes[base..];
    if &footer[..8] != MAGIC || footer[8..11] != [1, 1, 1] || footer[13] != 2 {
        return Err("missing or unsupported public-entry Inscription".into());
    }
    let windows = match footer[12] {
        1 => true,
        2 => false,
        _ => return Err("unsupported Inscription target".into()),
    };
    let value = u16::from_le_bytes(footer[14..16].try_into().unwrap());
    let len = usize::try_from(u64::from_le_bytes(footer[16..24].try_into().unwrap()))
        .map_err(|_| "invalid Inscription image size")?;
    if len > base {
        return Err("invalid Inscription image size".into());
    }
    let aligned = len.next_multiple_of(PAGE);
    if aligned > base || bytes[len..aligned].iter().any(|b| *b != 0) {
        return Err("invalid Inscription layout".into());
    }
    let proof = &bytes[aligned..base];
    let rule = match footer[11] {
        1 if proof.is_empty() => Rule::Literal,
        2 if !proof.is_empty() && replay_expression(proof)? == value => Rule::Arithmetic,
        3 if super::public::replay(proof)? == value => Rule::PublicProgram,
        _ => return Err("public derivation disagrees with Inscription".into()),
    };
    if bytes[..len].windows(MAGIC.len()).any(|w| w == MAGIC) {
        return Err("ambiguous Inscription".into());
    }
    if Sha256::digest(&bytes[..base + HEADER])[..] != footer[HEADER..] {
        return Err("Inscription digest mismatch".into());
    }
    super::literal::check(&bytes[..len], windows, value)?;
    Ok(Claim {
        rule,
        value,
        windows,
        proof,
    })
}

pub fn verify(path: &std::path::Path) -> Result<serde_json::Value, String> {
    let file = crate::staging::locked_file(path, false).map_err(|e| e.to_string())?;
    if !file.metadata().map_err(|e| e.to_string())?.is_file() {
        return Err("verification requires a regular executable file".into());
    }
    let bytes = read(file)?;
    if bytes.len() >= FOOTER && bytes[bytes.len() - FOOTER + 11] == 4 {
        let (claim, steps) = super::credential::replay_read_discard(&bytes)?;
        return Ok(serde_json::json!({
            "outcome": "hosted-read-discard-verified",
            "target": if claim.windows() { "windows-x64" } else { "linux-x86-64" },
            "protected_steps": steps.len(),
            "requires_host": true,
            "result_on_success": claim.result(),
            "confidentiality": {
                "model": "hosted-architectural-erasure-v2",
                "storage": "single-host-protected-page",
                "payload_registers": [],
                "authorized_disclosures": [],
                "secret_operand_timing_qualified": false
            },
            "artifact_sha256": format!("{:x}", Sha256::digest(&bytes))
        }));
    }
    let claim = replay(&bytes)?;
    Ok(
        serde_json::json!({"outcome":format!("{}-verified",claim.rule.name()),"target":if claim.windows {"windows-x64"} else {"linux-x86-64"},"result":claim.value,"artifact_sha256":format!("{:x}",Sha256::digest(&bytes))}),
    )
}

pub(crate) fn match_expression(
    expr: &crate::check::native::Expr,
    proof: &[u8],
) -> Result<(), String> {
    use crate::check::native::{Arithmetic, Expr};
    fn consume(expr: &Expr, tape: &mut &[u8]) -> Result<(), String> {
        match expr {
            Expr::Constant(v) => {
                let [0, lo, hi, rest @ ..] = *tape else {
                    return Err("missing literal derivation".into());
                };
                if u16::from_le_bytes([*lo, *hi]) != *v {
                    return Err("derivation literal differs from source".into());
                }
                *tape = rest;
            }
            Expr::Binary(op, l, r) => {
                consume(l, tape)?;
                consume(r, tape)?;
                let expected = match op {
                    Arithmetic::Add => 1,
                    Arithmetic::Subtract => 2,
                    Arithmetic::Multiply => 3,
                    Arithmetic::Divide => 4,
                    Arithmetic::Remainder => 5,
                };
                let (code, rest) = tape.split_first().ok_or("missing derivation step")?;
                if *code != expected {
                    return Err("arithmetic derivation differs from source".into());
                }
                *tape = rest;
            }
            _ => return Err("unsupported expression in arithmetic derivation".into()),
        }
        Ok(())
    }
    let mut tape = proof;
    consume(expr, &mut tape)?;
    if !tape.is_empty() {
        return Err("trailing arithmetic derivation".into());
    }
    Ok(())
}

pub(crate) fn replay_expression(mut proof: &[u8]) -> Result<u16, String> {
    let mut stack = Vec::<u16>::new();
    while let Some((&opcode, rest)) = proof.split_first() {
        proof = rest;
        let result = if opcode == 0 {
            let [lo, hi, tail @ ..] = proof else {
                return Err("truncated public literal".into());
            };
            proof = tail;
            u16::from_le_bytes([*lo, *hi])
        } else {
            let b = u32::from(stack.pop().ok_or("missing right operand")?);
            let a = u32::from(stack.pop().ok_or("missing left operand")?);
            let n = match opcode {
                1 => a + b,
                2 => a.checked_sub(b).ok_or("negative intermediate")?,
                3 => a * b,
                4 => a.checked_div(b).ok_or("zero divisor")?,
                5 => a.checked_rem(b).ok_or("zero divisor")?,
                _ => return Err("unknown arithmetic proof rule".into()),
            };
            u16::try_from(n).map_err(|_| "intermediate exceeds u16")?
        };
        if stack.len() >= 64 {
            return Err("derivation stack exceeds expression depth".into());
        }
        stack.push(result);
    }
    match stack.as_slice() {
        [value] => Ok(*value),
        _ => Err("expected one arithmetic conclusion".into()),
    }
}
