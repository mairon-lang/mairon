// Fixed-size, little-endian public envelope (32-byte header + 32-byte SHA-256).
// Hosted Rule 4 retains its 24-byte header + 32-byte SHA-256 envelope.
use super::public::{EntryContract, EntryResult};
use crate::check::native::IntRep;
use sha2::{Digest, Sha256};
use std::io::{Read, Write};

const MAGIC: &[u8; 8] = b"MAIINSCR";
const HEADER: usize = 32;
const FOOTER: usize = HEADER + 32;
const HOSTED_FOOTER: usize = 24 + 32;
const MAX_SIZE: usize = 1 << 20;
const PAGE: usize = 4096;

fn encode_rep(rep: IntRep) -> u8 {
    match rep {
        IntRep::U8 => 0,
        IntRep::U16 => 1,
        IntRep::U32 => 2,
        IntRep::U64 => 3,
        IntRep::I8 => 4,
        IntRep::I16 => 5,
        IntRep::I32 => 6,
        IntRep::I64 => 7,
    }
}

fn decode_rep(code: u8) -> Result<IntRep, String> {
    match code {
        0 => Ok(IntRep::U8),
        1 => Ok(IntRep::U16),
        2 => Ok(IntRep::U32),
        3 => Ok(IntRep::U64),
        4 => Ok(IntRep::I8),
        5 => Ok(IntRep::I16),
        6 => Ok(IntRep::I32),
        7 => Ok(IntRep::I64),
        _ => Err("unsupported Inscription representation code".into()),
    }
}

fn encode_result_bits(value: i128, rep: IntRep) -> Result<[u8; 8], String> {
    if !rep.contains(crate::check::native::Bounds::singleton(value)) {
        return Err("result value outside declared Inscription representation".into());
    }
    let bits: u64 = if rep.signed() {
        (value as i64) as u64
    } else {
        value as u64
    };
    Ok(bits.to_le_bytes())
}

fn decode_result_bits(raw: [u8; 8], rep: IntRep) -> Result<i128, String> {
    let bits = u64::from_le_bytes(raw);
    let value = if rep.signed() {
        i128::from(bits as i64)
    } else {
        i128::from(bits)
    };
    if !rep.contains(crate::check::native::Bounds::singleton(value)) {
        return Err("Inscription result falls outside declared representation".into());
    }
    Ok(value)
}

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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum PublicFormat {
    Arrays,
    Domains,
    Composite,
    Entry,
    Bindings,
    Continuations,
    General,
    Unit,
}

impl PublicFormat {
    const fn bytes(self) -> [u8; 3] {
        match self {
            Self::Entry => [8, 2, 2],
            Self::Bindings => [9, 3, 2],
            Self::Continuations => [10, 4, 2],
            Self::Unit => [11, 5, 2],
            Self::General => [15, 8, 5],
            Self::Composite => [19, 12, 6],
            Self::Domains => [20, 13, 6],
            Self::Arrays => [21, 14, 7],
        }
    }

    pub(crate) fn of(functions: &[crate::check::native::Function], result: EntryResult) -> Self {
        if super::public::inferred(functions) {
            Self::Domains
        } else if result == EntryResult::Unclaimed || functions.iter().any(|f| f.body.cyclic()) {
            Self::General
        } else if crate::check::native::uses_unit(functions) {
            Self::Unit
        } else if functions.iter().any(|f| f.body.has_continuations()) {
            Self::Continuations
        } else if functions.iter().any(|f| f.body.has_transitions()) {
            Self::Bindings
        } else {
            Self::Entry
        }
    }
}

pub fn append(
    file: &mut std::fs::File,
    result: EntryResult,
    proof: &[u8],
    rule: Rule,
    format: PublicFormat,
) -> Result<(), String> {
    let image = read(&mut *file)?;
    let base = image.len().next_multiple_of(PAGE);
    if base + FOOTER + proof.len() > MAX_SIZE {
        return Err("inscribed image exceeds validation limit".into());
    }
    rule.check_image(&image, cfg!(windows), result, proof)?;
    let mut header = [0; HEADER];
    header[..8].copy_from_slice(MAGIC);
    header[8..11].copy_from_slice(&format.bytes());
    header[11..14].copy_from_slice(&[rule as u8, if cfg!(windows) { 1 } else { 2 }, 2]);
    match result {
        EntryResult::Number(value, rep) => {
            header[14] = u8::from(rep.signed());
            header[15] = encode_rep(rep);
            header[16..24].copy_from_slice(&encode_result_bits(value, rep)?);
        }
        EntryResult::Unclaimed => header[15] = 0xfd,
        EntryResult::Diverges => header[15] = 0xfe,
        EntryResult::Unit => header[15] = 0xff,
    }
    header[24..32].copy_from_slice(&(image.len() as u64).to_le_bytes());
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

pub(crate) fn encode_machine_proof(
    source_digest: &[u8; 32],
    semantic_digest: &[u8; 32],
    layouts: &[crate::shaper::FunctionLayout],
    semantic_subject: &[u8],
) -> Result<Vec<u8>, String> {
    let layout_json = serde_json::to_vec(layouts).map_err(|e| e.to_string())?;
    let layout_len = u32::try_from(layout_json.len())
        .map_err(|_| "native function layout exceeds size budget")?;
    let mut proof = Vec::with_capacity(68 + layout_json.len() + semantic_subject.len());
    proof.extend_from_slice(source_digest);
    proof.extend_from_slice(semantic_digest);
    proof.extend_from_slice(&layout_len.to_le_bytes());
    proof.extend_from_slice(&layout_json);
    proof.extend_from_slice(semantic_subject);
    Ok(proof)
}

pub(crate) struct MachineProof<'a> {
    pub(crate) source_digest: &'a [u8],
    pub(crate) semantic_digest: &'a [u8],
    pub(crate) layouts: Vec<crate::shaper::FunctionLayout>,
    pub(crate) semantic_subject: &'a [u8],
}

pub(crate) fn parse_machine_proof(proof: &[u8]) -> Result<MachineProof<'_>, String> {
    if proof.len() < 68 {
        return Err("truncated machine Inscription proof".into());
    }
    let source_digest = &proof[0..32];
    let semantic_digest = &proof[32..64];
    let layout_len = u32::from_le_bytes(proof[64..68].try_into().unwrap()) as usize;
    if layout_len == 0 || layout_len > 65_536 || 68 + layout_len > proof.len() {
        return Err("invalid native function layout extent".into());
    }
    let layout_bytes = &proof[68..68 + layout_len];
    let layouts: Vec<crate::shaper::FunctionLayout> =
        serde_json::from_slice(layout_bytes).map_err(|_| "malformed native function layout")?;
    if serde_json::to_vec(&layouts).map_err(|e| e.to_string())? != layout_bytes {
        return Err("noncanonical native function layout".into());
    }
    let semantic_subject = &proof[68 + layout_len..];
    Ok(MachineProof {
        source_digest,
        semantic_digest,
        layouts,
        semantic_subject,
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Rule {
    Literal = 1,
    Arithmetic = 2,
    PublicProgram = 3,
    NativeAdd = 5,
    Machine = 6,
}
impl Rule {
    fn check_image(
        self,
        image: &[u8],
        windows: bool,
        result: EntryResult,
        proof: &[u8],
    ) -> Result<(), String> {
        if self == Self::Machine {
            let parsed = parse_machine_proof(proof)?;
            let (leaf, field) = if windows { (1024, 0x1b8) } else { (8192, 208) };
            let raw = image
                .get(field..field + 4)
                .ok_or("truncated machine layout")?;
            let size = u32::from_le_bytes(raw.try_into().unwrap()) as usize;
            let expected_len = if windows {
                0x400 + size.next_multiple_of(512) + 0x200
            } else {
                leaf + size
            };
            if !(6..=crate::shaper::MAX_CODE_SIZE).contains(&size) || image.len() != expected_len {
                return Err("invalid machine leaf extent".into());
            }
            if parsed.semantic_subject.starts_with(b"A1") {
                let verified = super::array_machine::replay_array_machine(
                    &image[leaf..leaf + size],
                    proof,
                    windows,
                    result,
                )?;
                let signed = verified.contract.output_signed();
                return Self::check_extended_layout(image, windows, leaf, size, signed);
            }
            let verified = super::public::replay_program(parsed.semantic_subject)?;
            if verified.result() != result || verified.semantic_digest() != parsed.semantic_digest {
                return Err("machine Inscription semantic binding mismatch".into());
            }
            super::machine::verify_module(
                &image[leaf..leaf + size],
                windows,
                &verified,
                &parsed.layouts,
            )?;
            let signed = verified.contract().output_signed();
            return Self::check_extended_layout(image, windows, leaf, size, signed);
        }
        let (value, rep) = result.number()?;
        if self != Self::NativeAdd {
            let leaf = if windows { 1024 } else { 8192 };
            let expected_code = crate::shaper::load_public_result(value, rep);
            let size = expected_code.len() + 1;
            if image.len() != (if windows { 2048 } else { leaf + size })
                || &image[leaf..leaf + expected_code.len()] != expected_code.as_slice()
                || image[leaf + expected_code.len()] != 0xc3
            {
                return Err("literal leaf disagrees with Inscription".into());
            }
            return Self::check_extended_layout(image, windows, leaf, size, Some(rep.signed()));
        }
        let [0, lo, hi, tail @ ..] = proof else {
            return Err("invalid addition prefix".into());
        };
        if tail.is_empty() || tail.len() > 404 || !tail.len().is_multiple_of(4) {
            return Err("invalid addition chain length".into());
        }
        let size = 6 + 5 * (tail.len() / 4);
        let leaf = if windows { 1024 } else { 8192 };
        if image.len() != (if windows { 2048 } else { leaf + size })
            || image[leaf..leaf + 5] != [0xb8, *lo, *hi, 0, 0]
            || image[leaf + size - 1] != 0xc3
        {
            return Err("invalid addition entry or return".into());
        }
        let mut result = u16::from_le_bytes([*lo, *hi]);
        for (step, code) in tail
            .chunks(4)
            .zip(image[leaf + 5..leaf + size - 1].chunks(5))
        {
            let &[0, a, b, 1] = step else {
                return Err("invalid addition step".into());
            };
            if code != [5, a, b, 0, 0] {
                return Err("addition instruction disagrees with evidence".into());
            }
            result = result
                .checked_add(u16::from_le_bytes([a, b]))
                .ok_or("addition overflows u16")?;
        }
        if i128::from(result) != value {
            return Err("invalid addition result".into());
        }
        Self::check_extended_layout(image, windows, leaf, size, Some(false))
    }
    fn check_extended_layout(
        image: &[u8],
        windows: bool,
        leaf: usize,
        size: usize,
        signed: Option<bool>,
    ) -> Result<(), String> {
        let mut layout = image.to_vec();
        if windows {
            let raw_size = size.next_multiple_of(512);
            let extra = raw_size - 512;
            if layout[0x1b8..0x1bc] != (size as u32).to_le_bytes() {
                return Err("invalid machine leaf extent".into());
            }
            if layout[0x1c0..0x1c4] != (raw_size as u32).to_le_bytes() {
                return Err("invalid PE raw code size".into());
            }
            if layout[0x9c..0xa0] != ((0x200 + raw_size) as u32).to_le_bytes() {
                return Err("invalid PE SizeOfCode".into());
            }
            if layout[0x1ec..0x1f0] != ((0x600 + extra) as u32).to_le_bytes() {
                return Err("invalid PE .rdata file offset".into());
            }
            if layout[leaf + size..leaf + raw_size].iter().any(|&b| b != 0) {
                return Err("nonzero padding in PE code section".into());
            }
            if extra > 0 {
                let rdata = layout[0x600 + extra..0x800 + extra].to_vec();
                layout.truncate(0x800);
                layout[0x600..0x800].copy_from_slice(&rdata);
                layout[0x9c..0xa0].copy_from_slice(&0x400u32.to_le_bytes());
                layout[0x1c0..0x1c4].copy_from_slice(&512u32.to_le_bytes());
                layout[0x1ec..0x1f0].copy_from_slice(&0x600u32.to_le_bytes());
            }
            layout[0x1b8..0x1bc].copy_from_slice(&6u32.to_le_bytes());
            layout[leaf + 6..leaf + 512].fill(0);
        } else {
            for &offset in &[208usize, 216, 672] {
                let field = &mut layout[offset..offset + 8];
                if field != (size as u64).to_le_bytes() {
                    return Err("invalid addition leaf extent".into());
                }
                field.copy_from_slice(&6u64.to_le_bytes());
            }
            layout.truncate(leaf + 6);
        }
        if let Some(signed) = signed {
            layout[leaf..leaf + 6].copy_from_slice(&[0xb8, 0, 0, 0, 0, 0xc3]);
            super::literal::check(&layout, windows, 0, signed)
        } else {
            super::literal::check_unit(&layout, windows)
        }
    }
    pub fn name(self) -> &'static str {
        match self {
            Self::Machine => "closed-public-machine",
            Self::NativeAdd => "public-native-add",
            Self::Literal => "public-literal-entry",
            Self::Arithmetic => "closed-expression-entry",
            Self::PublicProgram => "closed-public-program",
        }
    }
}

pub struct Claim<'a> {
    pub rule: Rule,
    pub proof: &'a [u8],
    pub(crate) result: EntryResult,
    pub windows: bool,
    pub(crate) format: PublicFormat,
    machine: Option<(EntryContract, bool)>,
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
    let format = [
        PublicFormat::Entry,
        PublicFormat::Bindings,
        PublicFormat::Continuations,
        PublicFormat::Unit,
        PublicFormat::General,
        PublicFormat::Composite,
        PublicFormat::Domains,
        PublicFormat::Arrays,
    ]
    .into_iter()
    .find(|format| footer[8..11] == format.bytes())
    .ok_or("missing or unsupported public-entry Inscription")?;
    if &footer[..8] != MAGIC
        || (format == PublicFormat::Bindings && !matches!(footer[11], 3 | 6))
        || (matches!(
            format,
            PublicFormat::Continuations
                | PublicFormat::Unit
                | PublicFormat::General
                | PublicFormat::Composite
                | PublicFormat::Domains
                | PublicFormat::Arrays
        ) && footer[11] != 6)
        || footer[13] != 2
    {
        return Err("missing or unsupported public-entry Inscription".into());
    }
    let windows = match footer[12] {
        1 => true,
        2 => false,
        _ => return Err("unsupported Inscription target".into()),
    };
    let result = if footer[15] == 0xfd {
        if !matches!(
            format,
            PublicFormat::General
                | PublicFormat::Composite
                | PublicFormat::Domains
                | PublicFormat::Arrays
        ) || footer[14] != 0
            || footer[16..24] != [0; 8]
        {
            return Err("invalid contract-only entry record".into());
        }
        EntryResult::Unclaimed
    } else if footer[15] == 0xfe {
        if !matches!(
            format,
            PublicFormat::General | PublicFormat::Composite | PublicFormat::Domains
        ) || footer[14] != 0
            || footer[16..24] != [0; 8]
        {
            return Err("invalid non-returning entry record".into());
        }
        EntryResult::Diverges
    } else if footer[15] == 0xff {
        if !matches!(
            format,
            PublicFormat::Unit
                | PublicFormat::General
                | PublicFormat::Composite
                | PublicFormat::Domains
        ) || footer[14] != 0
            || footer[16..24] != [0; 8]
        {
            return Err("invalid unit result record".into());
        }
        EntryResult::Unit
    } else {
        let rep = decode_rep(footer[15])?;
        if footer[14] != u8::from(rep.signed()) {
            return Err("Inscription signedness disagrees with representation".into());
        }
        EntryResult::Number(
            decode_result_bits(footer[16..24].try_into().unwrap(), rep)?,
            rep,
        )
    };
    let len = usize::try_from(u64::from_le_bytes(footer[24..32].try_into().unwrap()))
        .map_err(|_| "invalid Inscription image size")?;
    if len > base {
        return Err("invalid Inscription image size".into());
    }
    let aligned = len.next_multiple_of(PAGE);
    if aligned > base || bytes[len..aligned].iter().any(|b| *b != 0) {
        return Err("invalid Inscription layout".into());
    }
    let proof = &bytes[aligned..base];
    let mut machine = None;
    let rule = match footer[11] {
        1 if proof.is_empty() => Rule::Literal,
        2 if !proof.is_empty() && i128::from(replay_expression(proof)?) == result.number()?.0 => {
            Rule::Arithmetic
        }
        6 => {
            let parsed = parse_machine_proof(proof)?;
            if parsed.semantic_subject.starts_with(b"A1") {
                if format != PublicFormat::Arrays {
                    return Err("array evidence disagrees with Inscription version".into());
                }
                if result != EntryResult::Unclaimed {
                    return Err("array artifact requires unclaimed entry behavior".into());
                }
                let verified = super::array_machine::verify_subject(
                    parsed.semantic_subject,
                    parsed.source_digest,
                    parsed.semantic_digest,
                )?;
                machine = Some((
                    verified.contract,
                    super::array_machine::program_has_loops(&verified.program),
                ));
            } else {
                let verified = super::public::replay_program(parsed.semantic_subject)?;
                let expected = if parsed.semantic_subject.starts_with(b"C8") {
                    PublicFormat::Domains
                } else if parsed.semantic_subject.starts_with(b"C7") {
                    PublicFormat::Composite
                } else {
                    PublicFormat::of(verified.functions(), verified.result())
                };
                if expected != format {
                    return Err("public binding evidence disagrees with Inscription version".into());
                }
                if verified.result() != result
                    || verified.semantic_digest() != parsed.semantic_digest
                {
                    return Err("public derivation disagrees with Inscription".into());
                }
                machine = Some((
                    verified.contract(),
                    verified
                        .functions()
                        .iter()
                        .any(|f| !verified.products.reads.contains_key(&f.id) && f.body.cyclic()),
                ));
            }
            Rule::Machine
        }
        5 if i128::from(replay_expression(proof)?) == result.number()?.0 => Rule::NativeAdd,
        3 => {
            if matches!(proof.get(32..34), Some(b"C7" | b"C8" | b"A1")) {
                return Err("composites and arrays require machine correspondence".into());
            }
            let verified =
                super::public::replay_program(proof.get(32..).ok_or("missing source binding")?)?;
            if PublicFormat::of(verified.functions(), verified.result()) != format {
                return Err("public binding evidence disagrees with Inscription version".into());
            }
            if verified
                .functions()
                .iter()
                .any(|f| f.body.has_assignments())
            {
                return Err(
                    "public assignment evidence requires native machine correspondence".into(),
                );
            }
            if verified.result() != result {
                return Err("public derivation disagrees with Inscription".into());
            }
            Rule::PublicProgram
        }
        _ => return Err("public derivation disagrees with Inscription".into()),
    };
    if bytes[..len].windows(MAGIC.len()).any(|w| w == MAGIC) {
        return Err("ambiguous Inscription".into());
    }
    if Sha256::digest(&bytes[..base + HEADER])[..] != footer[HEADER..] {
        return Err("Inscription digest mismatch".into());
    }
    rule.check_image(&bytes[..len], windows, result, proof)?;
    Ok(Claim {
        machine,
        rule,
        result,
        windows,
        proof,
        format,
    })
}

type SourceModules<'a> = (
    &'a [crate::parser::Program<'a>],
    &'a [std::collections::HashMap<String, usize>],
    [u8; 32],
);

fn read_artifact(path: &std::path::Path) -> Result<Vec<u8>, String> {
    let file = crate::staging::locked_file(path, false).map_err(|e| e.to_string())?;
    if !file.metadata().map_err(|e| e.to_string())?.is_file() {
        return Err("verification requires a regular executable file".into());
    }
    read(file)
}

pub fn verify(
    path: &std::path::Path,
    source: Option<SourceModules<'_>>,
) -> Result<serde_json::Value, String> {
    let bytes = read_artifact(path)?;
    if bytes.len() >= HOSTED_FOOTER
        && &bytes[bytes.len() - HOSTED_FOOTER..bytes.len() - HOSTED_FOOTER + 8] == MAGIC
        && bytes[bytes.len() - HOSTED_FOOTER + 11] == 4
    {
        let (claim, steps) = super::credential::replay_read_discard(&bytes)?;
        let mut record = serde_json::json!({
            "outcome": "hosted-read-discard-verified",
            "target": if claim.windows() { "windows-x64" } else { "linux-x86-64" },
            "protected_steps": steps.len(),
            "requires_host": true,
            "effect_scope": "single-protected-read-and-erase",
            "result_on_success": claim.result(),
            "confidentiality": {
                "model": "hosted-architectural-erasure-v2",
                "storage": "single-host-protected-page",
                "payload_registers": [],
                "authorized_disclosures": [],
                "secret_operand_timing_qualified": false
            },
            "artifact_sha256": format!("{:x}", Sha256::digest(&bytes))
        });
        if let Some((programs, _, digest)) = source {
            if claim.source_digest() != digest {
                return Err("hosted source snapshot differs from the artifact binding".into());
            }
            super::source::check_hosted(programs, claim.result(), steps)?;
            record["source_correspondence"] = "hosted-read-discard-source-v1".into();
        }
        return Ok(record);
    }
    verify_public(&bytes, source.map(PublicSource::Modules))
}

enum PublicSource<'a> {
    Modules(SourceModules<'a>),
    Arrays(
        &'a crate::check::native::arrays::ArrayProjectEvidence,
        [u8; 32],
    ),
}

pub(crate) fn verify_array_with_source(
    path: &std::path::Path,
    expected_evidence: &crate::check::native::arrays::ArrayProjectEvidence,
    expected_digest: [u8; 32],
) -> Result<serde_json::Value, String> {
    verify_public(
        &read_artifact(path)?,
        Some(PublicSource::Arrays(expected_evidence, expected_digest)),
    )
}

// Keep replay, source correspondence and record construction on one snapshot.
fn verify_public(
    bytes: &[u8],
    source: Option<PublicSource<'_>>,
) -> Result<serde_json::Value, String> {
    let claim = replay(bytes)?;
    let mut record = serde_json::json!({
        "outcome": format!("{}-verified", claim.rule.name()),
        "target": if claim.windows { "windows-x64" } else { "linux-x86-64" },
        "artifact_sha256": format!("{:x}", Sha256::digest(bytes))
    });
    match claim.result {
        EntryResult::Number(result, rep) => {
            record["result"] = serde_json::json!(result);
            record["representation"] = rep.name().into();
        }
        EntryResult::Unclaimed => record["entry_behavior"] = "unclaimed".into(),
        EntryResult::Diverges => record["entry_behavior"] = "non-returning".into(),
        EntryResult::Unit => record["result_type"] = "unit".into(),
    }
    record["effect_scope"] = "closed-public-computation".into();
    if claim.rule == Rule::Machine {
        let parsed = parse_machine_proof(claim.proof)?;
        let semantic_hex: String = parsed
            .semantic_digest
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        record["abi"] = if claim.windows {
            "microsoft-x64"
        } else {
            "system-v-amd64"
        }
        .into();
        record["semantic_sha256"] = semantic_hex.into();
        record["native_functions"] = parsed.layouts.len().into();
        record["function_correspondence"] = if claim.format == PublicFormat::Arrays {
            super::array_machine::CORRESPONDENCE_RULE
        } else if claim.format == PublicFormat::Domains {
            "universal-symbolic-v11"
        } else if claim.format == PublicFormat::Composite {
            "universal-symbolic-v10"
        } else if claim.format == PublicFormat::General {
            "universal-symbolic-v6"
        } else if matches!(
            claim.format,
            PublicFormat::Continuations | PublicFormat::Unit
        ) {
            "universal-symbolic-v2"
        } else {
            "universal-symbolic-v1"
        }
        .into();
        record["verification_coverage"] = serde_json::json!({
            "semantic_contracts": "independent-replay",
            "machine_correspondence": "universal-symbolic-per-function",
            "entry_return_contract": "independent-replay",
            "source_correspondence": false
        });
        let (contract, cyclic) = claim.machine.ok_or("missing machine entry contract")?;
        record["return_contract"] = match contract {
            EntryContract::Unit => serde_json::json!({"type":"unit"}),
            EntryContract::Number(family, domain) => {
                let mut info = serde_json::json!({"type":family.name()});
                if let Some((rep, bounds)) = domain {
                    info["representation"] = rep.name().into();
                    info["bounds"] = serde_json::json!([bounds.lo, bounds.hi]);
                }
                info
            }
        };
        if cyclic {
            record["verification_coverage"]["cycles"] = "inductive-replay".into();
        }
        let property = match claim.result {
            EntryResult::Unclaimed => None,
            EntryResult::Diverges => Some("non_return"),
            EntryResult::Unit => Some("unit_completion"),
            EntryResult::Number(..) => Some("closed_entry_result"),
        };
        if let Some(name) = property {
            record["verification_coverage"][name] = "independent-replay".into();
        }
        record["trusted_assumptions"] = serde_json::json!([
            "council-implementation",
            "host-os-loader",
            "x86-64-processor",
            "sha256"
        ]);
    }
    if let Some(PublicSource::Arrays(evidence, digest)) = source {
        if claim.format != PublicFormat::Arrays || claim.rule != Rule::Machine {
            return Err("array source requires native array Inscription evidence".into());
        }
        let parsed = parse_machine_proof(claim.proof)?;
        if parsed.source_digest != digest {
            return Err("source snapshot differs from the recorded array artifact binding".into());
        }
        let (embedded, _) =
            crate::check::native::arrays::decode_a1_subject(parsed.semantic_subject)?;
        if embedded != *evidence {
            return Err("embedded array evidence disagrees with supplied source project".into());
        }

        record["source_correspondence"] = "resolved-public-array-project-v1".into();
        record["verification_coverage"]["source_correspondence"] = true.into();
    } else if let Some(PublicSource::Modules((programs, imports, digest))) = source {
        if programs.iter().any(|p| p.structure.is_some())
            && !matches!(
                claim.format,
                PublicFormat::Composite | PublicFormat::Domains
            )
        {
            return Err("structural source requires composite evidence".into());
        }
        if claim.rule == Rule::Machine {
            let parsed = parse_machine_proof(claim.proof)?;
            if parsed.source_digest != digest {
                return Err(
                    "source snapshot differs from the recorded refinement and program inputs"
                        .into(),
                );
            }
            record["interval_evidence"] =
                super::source::check(programs, imports, parsed.semantic_subject)?;
            record["source_correspondence"] = "resolved-public-project-v2".into();
            record["verification_coverage"]["source_correspondence"] = true.into();
            return Ok(record);
        }
        if claim.rule == Rule::PublicProgram {
            let (binding, semantic) = claim.proof.split_at(32);
            if binding != digest {
                return Err(
                    "source snapshot differs from the recorded refinement and program inputs"
                        .into(),
                );
            }
            record["interval_evidence"] = super::source::check(programs, imports, semantic)?;
            record["source_correspondence"] = "resolved-public-project-v2".into();
            return Ok(record);
        }
        let [program] = programs else {
            return Err("expression replay requires one source module".into());
        };
        match_source(program, &claim)?;
        record["source_correspondence"] = "closed-numeric-expression-v2".into();
    }
    Ok(record)
}

fn match_source(program: &crate::parser::Program, claim: &Claim) -> Result<(), String> {
    use crate::parser::{Exit, Expression};
    let (result, _) = claim.result.number()?;
    let [main] = program.functions.as_slice() else {
        return Err("source replay requires one main function".into());
    };
    if !program.imports.is_empty()
        || !program.types.is_empty()
        || !program.resources.is_empty()
        || main.name.text != "main"
        || main.public
        || !main.parameters.is_empty()
        || !matches!(main.result.name.text, "natural" | "integer")
        || main.result.borrow.is_some()
        || main.result.inner.is_some()
        || !main.effects.is_empty()
        || !main.body.statements.is_empty()
    {
        return Err("unsupported source contract for expression replay".into());
    }
    let Exit::Return(expr) = &main.body.exit else {
        return Err("source replay requires a public return expression".into());
    };
    if claim.rule == Rule::Literal {
        let val = match expr {
            Expression::Atom(t) if t.kind == "number" => t.integer().map_err(|e| e.2.text)?,
            Expression::Negate(_, inner) => match &**inner {
                Expression::Atom(t) if t.kind == "number" => t
                    .integer()
                    .ok()
                    .and_then(i128::checked_neg)
                    .ok_or("invalid negative literal")?,
                _ => return Err("source expression disagrees with literal evidence".into()),
            },
            _ => return Err("source expression disagrees with literal evidence".into()),
        };
        if val != result {
            return Err("source expression disagrees with executable evidence".into());
        }
        return Ok(());
    }
    fn derive(expr: &Expression, out: &mut Vec<u8>) -> Result<(), String> {
        match expr {
            Expression::Atom(t) if t.kind == "number" => {
                let value = t
                    .integer()
                    .ok()
                    .and_then(|n| u16::try_from(n).ok())
                    .ok_or("invalid word literal")?;
                out.push(0);
                out.extend(value.to_le_bytes());
            }
            Expression::Binary(op, a, b) => {
                derive(a, out)?;
                derive(b, out)?;
                out.push(match op.text {
                    "+" => 1,
                    "-" => 2,
                    "*" => 3,
                    "/" => 4,
                    "%" => 5,
                    _ => return Err("unsupported source operator".into()),
                });
            }
            _ => return Err("unsupported source operand".into()),
        }
        Ok(())
    }
    let mut tape = Vec::new();
    derive(expr, &mut tape)?;
    let matches = match claim.rule {
        Rule::Literal => false,
        Rule::NativeAdd | Rule::Arithmetic => tape == claim.proof,
        Rule::PublicProgram | Rule::Machine => false,
    };
    if !matches || i128::from(replay_expression(&tape)?) != result {
        return Err("source expression disagrees with executable evidence".into());
    }
    Ok(())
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
                if i128::from(u16::from_le_bytes([*lo, *hi])) != *v {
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

#[cfg(test)]
mod unit_tests {
    use super::*;

    #[test]
    fn conditional_correspondence_rejects_resealed_false_claims() {
        use crate::check::native::{arrays::*, IntRep};
        use std::fs;
        let dir = std::env::temp_dir().join(format!("forge-edges-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let source = dir.join("main.mai");
        let path = dir.join("program");
        fs::write(
            &source,
            "function pick(flag:bool)->natural{if flag{return 42}else{return 5000000000}}
            function main()->natural{bind a to [3,1] start v at 1
            if false{set v to 5000000000}else{set v to 2}
            bind x to pick(true) if true{return pick(false)} return v}",
        )
        .unwrap();
        crate::project::process(&source, None, Some(&path)).unwrap_or_else(|e| panic!("{e}"));
        let bytes = read_artifact(&path).unwrap();
        fs::remove_dir_all(dir).unwrap();
        let claim = replay(&bytes).unwrap();
        let proof = parse_machine_proof(claim.proof).unwrap();
        let (evidence, native) = decode_a1_subject(proof.semantic_subject).unwrap();
        let reject = |altered: &ArrayNativeProgram, expected: &str| {
            let base = bytes.len() - FOOTER;
            let mut forged = bytes[..base - claim.proof.len()].to_vec();
            let subject = encode_a1_subject(&evidence, altered).unwrap();
            let semantic = crate::council::array_machine::semantic_digest(&subject);
            let new =
                encode_machine_proof(&native.source_digest, &semantic, &proof.layouts, &subject)
                    .unwrap();
            forged.extend_from_slice(&new);
            forged.extend_from_slice(&bytes[base..base + HEADER]);
            let digest = Sha256::digest(&forged);
            forged.extend_from_slice(&digest);
            let err = replay(&forged).err().unwrap();
            assert!(err.contains(expected), "{err}, expected {expected}");
        };
        for change in 0..8 {
            let mut altered = native.clone();
            let body = &mut altered
                .functions
                .iter_mut()
                .find(|f| f.id == native.entry)
                .unwrap()
                .body;
            let ArrayStmt::Branch {
                site,
                yes,
                no,
                condition,
                joins,
            } = &mut body.stmts[2]
            else {
                panic!()
            };
            assert_eq!(joins[0].incoming[0], None);
            assert!(yes.stmts.is_empty() && matches!(yes.exit, ArrayExit::Unreachable));
            let expected = match change {
                0 => {
                    std::mem::swap(yes, no);
                    "excluded branch arm"
                }
                1 => {
                    yes.stmts.clone_from(&no.stmts);
                    "excluded branch arm"
                }
                2 => {
                    yes.exit = ArrayExit::Resume;
                    "excluded branch arm"
                }
                3 => {
                    joins[0].incoming[0] = joins[0].incoming[1];
                    "Branch join disagrees"
                }
                4 => {
                    *site += 1;
                    "Branch site"
                }
                5 => {
                    *condition = ArrayExpr::Bool(true);
                    "disagrees"
                }
                6 => {
                    body.exit = ArrayExit::Resume;
                    "expected unreachable continuation"
                }
                _ => {
                    no.stmts.clear();
                    no.exit = ArrayExit::Unreachable;
                    "statement count"
                }
            };
            reject(&altered, expected);
        }
        for change in 0..4 {
            let mut altered = native.clone();
            let body = &mut altered
                .functions
                .iter_mut()
                .find(|f| f.id != native.entry)
                .unwrap()
                .body;
            let ArrayStmt::Branch { site, yes, no, .. } = &mut body.stmts[0] else {
                panic!()
            };
            let expected = match change {
                0 => {
                    yes.exit = ArrayExit::Unreachable;
                    "block exit"
                }
                1 => {
                    no.exit = ArrayExit::Unreachable;
                    "block exit"
                }
                2 => {
                    *site += 1;
                    "terminal branch site"
                }
                _ => {
                    let ArrayExit::Return(ArrayExpr::Constant { rep, .. }) = &mut no.exit else {
                        panic!()
                    };
                    *rep = IntRep::U8;
                    "representation cannot hold"
                }
            };
            reject(&altered, expected);
        }
    }

    #[test]
    fn array_verification_reports_the_acquired_artifact_after_republication() {
        use std::fs;

        let dir = std::env::temp_dir().join(format!("forge-array-snapshot-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let source = dir.join("main.mai");
        let path = dir.join("program");
        let build = |text| {
            fs::write(&source, text).unwrap();
            crate::project::process(&source, None, Some(&path)).unwrap_or_else(|e| panic!("{e}"));
        };
        build("function main()->natural{bind a to [7] return 7}");
        let snapshot = read_artifact(&path).unwrap();
        let first = verify(&path, None).unwrap();
        let claim = replay(&snapshot).unwrap();
        let proof = parse_machine_proof(claim.proof).unwrap();
        let (mut evidence, _) =
            crate::check::native::arrays::decode_a1_subject(proof.semantic_subject).unwrap();
        let digest = proof.source_digest.try_into().unwrap();

        let expected = verify_array_with_source(&path, &evidence, digest).unwrap();
        fs::remove_file(&path).unwrap();
        std::thread::scope(|scope| {
            scope.spawn(|| build("function main()->natural{bind a to [8] return 800}"));
            let record =
                verify_public(&snapshot, Some(PublicSource::Arrays(&evidence, digest))).unwrap();
            assert_eq!(record, expected);
        });
        let second = verify(&path, None).unwrap();
        for field in ["artifact_sha256", "semantic_sha256", "return_contract"] {
            assert_ne!(first[field], second[field]);
        }
        assert_eq!(
            verify_array_with_source(&path, &evidence, digest).unwrap_err(),
            "source snapshot differs from the recorded array artifact binding"
        );
        let record =
            verify_public(&snapshot, Some(PublicSource::Arrays(&evidence, digest))).unwrap();
        assert_eq!(record, expected);
        assert_eq!(
            record["verification_coverage"]["source_correspondence"],
            true
        );
        for field in ["artifact_sha256", "semantic_sha256", "return_contract"] {
            assert_eq!(record[field], first[field]);
        }
        fs::remove_file(&path).unwrap();
        evidence.modules[0].source.push(' ');
        assert_eq!(
            verify_public(&snapshot, Some(PublicSource::Arrays(&evidence, digest))).unwrap_err(),
            "embedded array evidence disagrees with supplied source project"
        );
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn contract_only_replay_still_checks_semantics_layout_and_startup() {
        use crate::check::native::{Certificate, Exit, Function, Module, NumRefinement};
        use crate::council::public;
        let text="function main() -> natural { start a at true start b at true while a { set a to b set b to false } return 65536 }";
        let programs =
            [crate::parser::parse(crate::lexer::lex(text).unwrap(), text.len()).unwrap()];
        let imports = [std::collections::HashMap::new()];
        let project =
            crate::project::AdmittedProject::untrusted_fixture(&programs, &imports).unwrap();
        let checked = crate::check::check(&project).unwrap();
        let native = checked.native().unwrap();
        let admitted = public::admit(&native).unwrap();
        assert_eq!(admitted.result(), EntryResult::Unclaimed);
        for remove_certificate in [true, false] {
            let (entry, modules, mut functions, refinements): (
                usize,
                Vec<Module>,
                Vec<Function>,
                Vec<NumRefinement>,
            ) = serde_json::from_slice(admitted.subject()).unwrap();
            let Exit::Loop { proof, next, .. } = &mut functions[0].body.exit else {
                panic!("missing loop")
            };
            if remove_certificate {
                *proof = Certificate::Missing;
            } else {
                next.exit = Exit::Unreachable;
            }
            let forged = public::encode(entry, &modules, &functions, &refinements).unwrap();
            let err = public::replay_program(&forged).err().unwrap();
            assert!(
                err.contains(if remove_certificate {
                    "inductive domains"
                } else {
                    "unjustified unreachable"
                }),
                "{err}"
            );
        }
        let ir = crate::shaper::Functions::lower(&admitted).unwrap();
        for windows in [false, true] {
            let mut module = ir.compile(windows).unwrap();
            let encode = |layouts: &[crate::shaper::FunctionLayout]| {
                encode_machine_proof(
                    native.source_digest(),
                    admitted.semantic_digest(),
                    layouts,
                    admitted.subject(),
                )
                .unwrap()
            };
            let proof = encode(&module.functions);
            let image = crate::shaper::image::public_leaf(&module.code, false, windows);
            let check = |bytes: &[u8], claim, evidence: &[u8]| {
                Rule::Machine.check_image(bytes, windows, claim, evidence)
            };
            check(&image, EntryResult::Unclaimed, &proof).unwrap();
            for wrong in [
                crate::shaper::image::unit_leaf(&module.code, windows),
                crate::shaper::image::public_leaf(&module.code, true, windows),
            ] {
                assert!(check(&wrong, EntryResult::Unclaimed, &proof).is_err());
            }
            for false_claim in [
                EntryResult::Diverges,
                EntryResult::Unit,
                EntryResult::Number(65536, IntRep::U32),
            ] {
                assert!(check(&image, false_claim, &proof).is_err());
            }
            for wrong in [None, Some(IntRep::U8)] {
                module.functions[0].return_rep = wrong;
                assert!(check(&image, EntryResult::Unclaimed, &encode(&module.functions)).is_err());
            }
        }
    }

    #[test]
    fn identity_cycle_requires_exact_native_backedge_and_no_completion_claim() {
        for text in [
            "function main() -> unit { while true {} }",
            "function main() -> natural { while true { continue } }",
        ] {
            let programs =
                [crate::parser::parse(crate::lexer::lex(text).unwrap(), text.len()).unwrap()];
            let imports = [std::collections::HashMap::new()];
            let project =
                crate::project::AdmittedProject::untrusted_fixture(&programs, &imports).unwrap();
            let verified = crate::check::check(&project).unwrap();
            let native = verified.native().unwrap();
            let admitted = super::super::public::admit(&native).unwrap();
            assert_eq!(admitted.result(), EntryResult::Diverges);
            let ir = crate::shaper::Functions::lower(&admitted).unwrap();
            for windows in [false, true] {
                let mut module = ir.compile(windows).unwrap();
                assert_eq!(module.functions[0].return_rep, None);
                let proof = encode_machine_proof(
                    native.source_digest(),
                    admitted.semantic_digest(),
                    &module.functions,
                    admitted.subject(),
                )
                .unwrap();
                let image = match admitted.contract().output_signed() {
                    Some(signed) => {
                        crate::shaper::image::public_leaf(&module.code, signed, windows)
                    }
                    None => crate::shaper::image::unit_leaf(&module.code, windows),
                };
                Rule::Machine
                    .check_image(&image, windows, EntryResult::Diverges, &proof)
                    .unwrap();
                assert!(Rule::Machine
                    .check_image(&image, windows, EntryResult::Unit, &proof)
                    .is_err());
                let n = module.code.len();
                module.code[n - 4] -= 1;
                let altered = match admitted.contract().output_signed() {
                    Some(signed) => {
                        crate::shaper::image::public_leaf(&module.code, signed, windows)
                    }
                    None => crate::shaper::image::unit_leaf(&module.code, windows),
                };
                assert!(Rule::Machine
                    .check_image(&altered, windows, EntryResult::Diverges, &proof)
                    .is_err());
            }
        }
    }

    #[test]
    fn unit_uses_no_value_slots_and_its_startup_is_independently_checked() {
        let text = "
            function empty() -> unit { return }
            function forward(value: unit) -> unit { return value }
            function main() -> unit { return forward(empty()) }
        ";
        let programs =
            [crate::parser::parse(crate::lexer::lex(text).unwrap(), text.len()).unwrap()];
        let imports = [std::collections::HashMap::new()];
        let project =
            crate::project::AdmittedProject::untrusted_fixture(&programs, &imports).unwrap();
        let verified = crate::check::check(&project).unwrap();
        let native = verified.native().unwrap();
        let admitted = super::super::public::admit(&native).unwrap();
        let ir = crate::shaper::Functions::lower(&admitted).unwrap();
        assert_eq!(admitted.result(), EntryResult::Unit);
        assert_eq!(ir.closed_result().unwrap(), None);
        for windows in [false, true] {
            let module = ir.compile(windows).unwrap();
            for f in &module.functions[1..] {
                assert_eq!(f.frame_size, 0);
                assert_eq!(f.return_rep, None);
                let at = f.offset as usize;
                assert_eq!(
                    &module.code[at..at + f.size as usize],
                    &[0xe9, 0, 0, 0, 0, 0xc3]
                );
            }
            let proof = encode_machine_proof(
                native.source_digest(),
                admitted.semantic_digest(),
                &module.functions,
                admitted.subject(),
            )
            .unwrap();
            let image = crate::shaper::image::unit_leaf(&module.code, windows);
            assert!(Rule::Machine
                .check_image(&image, windows, EntryResult::Unit, &proof)
                .is_ok());
            let numeric_stub = crate::shaper::image::public_leaf(&module.code, false, windows);
            assert!(Rule::Machine
                .check_image(&numeric_stub, windows, EntryResult::Unit, &proof)
                .is_err());
        }
    }
}

#[cfg(test)]
mod addition_tests {
    use super::EntryResult;
    use super::{IntRep, Rule};

    #[test]
    fn replay_checks_each_operand_and_section_capacity() {
        for windows in [false, true] {
            let addends = vec![1; 101];
            let image = crate::shaper::image::addition(2, &addends, windows);
            let mut proof = vec![0, 2, 0];
            for _ in &addends {
                proof.extend([0, 1, 0, 1]);
            }
            assert!(Rule::NativeAdd
                .check_image(
                    &image,
                    windows,
                    EntryResult::Number(103, IntRep::U8),
                    &proof
                )
                .is_ok());
            // Same sum and extent, different first two ADD operands.
            proof[4] = 0;
            proof[8] = 2;
            assert!(Rule::NativeAdd
                .check_image(
                    &image,
                    windows,
                    EntryResult::Number(103, IntRep::U8),
                    &proof
                )
                .is_err());
            proof[4] = 1;
            proof[8] = 1;
            proof.extend([0, 0, 0, 1]);
            assert!(Rule::NativeAdd
                .check_image(
                    &image,
                    windows,
                    EntryResult::Number(103, IntRep::U8),
                    &proof
                )
                .is_err());
        }
    }
}
