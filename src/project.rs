use crate::{check, lexer, parser, render, shaper, Diagnostic, Report};
use std::{
    collections::{HashMap, HashSet},
    fs,
    path::{Path, PathBuf},
};

pub struct AdmittedProject<'a> {
    programs: &'a [parser::Program<'a>],
    imports: &'a [HashMap<String, usize>],
    approved: &'a [bool],
    source_digest: [u8; 32],
}
impl<'a> AdmittedProject<'a> {
    pub(crate) fn new(
        programs: &'a [parser::Program<'a>],
        imports: &'a [HashMap<String, usize>],
        approved: &'a [bool],
        source_digest: [u8; 32],
    ) -> Result<Self, Diagnostic> {
        if programs.is_empty()
            || programs.len() != imports.len()
            || programs.len() != approved.len()
            || imports
                .iter()
                .flat_map(|aliases| aliases.values())
                .any(|&i| i >= programs.len())
        {
            return Err(Diagnostic(
                0,
                1,
                "inconsistent project admission metadata".into(),
            ));
        }
        Ok(Self {
            programs,
            imports,
            approved,
            source_digest,
        })
    }
    pub(crate) fn source_digest(&self) -> [u8; 32] {
        self.source_digest
    }

    pub fn programs(&self) -> &'a [parser::Program<'a>] {
        self.programs
    }
    pub fn imports(&self) -> &'a [HashMap<String, usize>] {
        self.imports
    }
    pub fn authorizations(&self) -> impl Iterator<Item = (&parser::Program<'a>, &bool)> {
        self.programs.iter().zip(self.approved)
    }
    #[cfg(test)]
    pub fn untrusted_fixture(
        programs: &'a [parser::Program<'a>],
        imports: &'a [HashMap<String, usize>],
    ) -> Result<Self, Diagnostic> {
        Self::new(programs, imports, &[false], [0; 32])
    }
}
struct Source {
    generic: Option<crate::instance::GenericEvidence>,
    origins: std::collections::BTreeMap<usize, usize>,
    project_evidence: Option<String>,
    path: PathBuf,
    text: String,
    expansion: Option<check::composite::Expansion>,
    start: usize,
}

fn project_digest(sources: &[Source], imports: &[HashMap<String, usize>]) -> [u8; 32] {
    use sha2::{Digest, Sha256};
    let mut hash = Sha256::new();
    hash.update(b"mairon-public-source-v1");
    for (source, edges) in sources.iter().zip(imports) {
        hash.update((source.text.len() as u64).to_le_bytes());
        hash.update(source.text.as_bytes());
        let mut edges: Vec<_> = edges.iter().collect();
        edges.sort_unstable_by_key(|(name, _)| *name);
        hash.update((edges.len() as u64).to_le_bytes());
        for (name, index) in edges {
            hash.update((name.len() as u64).to_le_bytes());
            hash.update(name.as_bytes());
            hash.update((*index as u64).to_le_bytes());
        }
    }
    hash.finalize().into()
}

pub(crate) fn verify_with_source(
    artifact: &Path,
    source: &Path,
) -> Result<serde_json::Value, Report> {
    let (sources, imports) = load_sources(source, true, true)?;
    if is_array_project(&sources)? {
        let evidence = build_array_evidence(&sources, &imports)?;
        let mut record = crate::council::inscription::verify_array_with_source(
            artifact,
            &evidence,
            project_digest(&sources, &imports),
        )?;
        let manifest = module_manifest(&sources, &imports);
        record["source_sha256"] = manifest[0]["sha256"].clone();
        record["source_modules"] = manifest;
        return Ok(record);
    }
    let mut budget = crate::budget::TOKENS;
    let programs = sources
        .iter()
        .map(|s| s.parse_counted(&mut budget))
        .collect::<Result<Vec<_>, _>>()?;
    let mut record = crate::council::inscription::verify(
        artifact,
        Some((&programs, &imports, project_digest(&sources, &imports))),
    )?;
    let manifest = module_manifest(&sources, &imports);
    record["source_sha256"] = manifest[0]["sha256"].clone();
    record["source_modules"] = manifest;
    Ok(record)
}

fn is_array_project(sources: &[Source]) -> Result<bool, Report> {
    for source in sources {
        if source.text.contains('[') || source.text.contains("Array") {
            let tokens = lexer::lex(&source.text).map_err(|e| source.render(e))?;
            if parser::arrays::detect(&tokens).is_some() {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn build_array_evidence(
    sources: &[Source],
    imports: &Imports,
) -> Result<check::native::arrays::ArrayProjectEvidence, Report> {
    let mut names = vec![std::collections::BTreeSet::new(); sources.len()];
    for (alias, &idx) in imports.iter().flatten() {
        names[idx].insert(alias.clone());
    }
    let mut modules = Vec::with_capacity(sources.len());
    for ((source, aliases), mod_names) in sources.iter().zip(imports).zip(names) {
        let stripped = lexer::public_spelling(&source.text).map_err(|e| source.render(e))?;
        modules.push(check::native::arrays::ArrayModuleEvidence {
            names: mod_names.into_iter().collect(),
            start: source.start,
            source: stripped,
            imports: aliases.iter().map(|(k, &v)| (k.clone(), v)).collect(),
        });
    }
    Ok(check::native::arrays::ArrayProjectEvidence { modules })
}

fn process_array_project(
    sources: &[Source],
    imports: &Imports,
    output: Option<&Path>,
) -> Result<(), Report> {
    let mut token_vecs: Vec<Vec<lexer::Token<'_>>> = Vec::with_capacity(sources.len());
    let mut total_tokens = 0usize;
    for source in sources {
        let mut tokens = lexer::lex(&source.text).map_err(|e| source.render(e))?;
        total_tokens = total_tokens
            .checked_add(tokens.len())
            .filter(|&t| t <= crate::budget::TOKENS)
            .ok_or_else(|| {
                source.render(Diagnostic(
                    source.start,
                    1,
                    "project token budget exhausted".into(),
                ))
            })?;
        for tok in &mut tokens {
            tok.offset += source.start;
        }
        token_vecs.push(tokens);
    }

    let mut spec_budget = check::typed::generics::Specializations::default();
    let mut remaining_tokens = crate::budget::TOKENS.saturating_sub(total_tokens);
    let mut expand_slots = crate::instance::MAX_SPECIALIZATIONS;
    let mut expand_fuel = crate::budget::GENERIC_WORK;
    let mut expand_tokens = crate::budget::TOKENS;
    let mut expand_bytes = crate::budget::SOURCE_BYTES;

    let mut expansions: Vec<Option<crate::council::generic::arrays::Expansion<'_>>> =
        Vec::with_capacity(sources.len());
    let mut raw_programs: Vec<Option<parser::Program<'_>>> = Vec::with_capacity(sources.len());
    for (i, source) in sources.iter().enumerate() {
        let tokens = &token_vecs[i];
        let end = source.start + source.text.len();
        let (original, templates) =
            parser::arrays::parse_templates(tokens, end).map_err(|e| source.render(e))?;
        if templates.parameters.is_empty() {
            expansions.push(None);
            raw_programs.push(Some(original));
        } else {
            let rows = check::typed::generics::array_instances_in_project(
                &original,
                &templates,
                tokens.len(),
                &mut remaining_tokens,
                &mut spec_budget,
            )
            .map_err(|e| source.render(e))?;
            let exp = crate::council::generic::arrays::expand_in_project(
                tokens,
                &original,
                &templates,
                &rows,
                &mut expand_slots,
                &mut expand_fuel,
                &mut expand_tokens,
                &mut expand_bytes,
            )
            .map_err(|e| source.render(e))?;
            expansions.push(Some(exp));
            raw_programs.push(None);
        }
    }

    let report_error = |error: Diagnostic| -> Report {
        let idx = sources
            .partition_point(|s| s.start <= error.0)
            .saturating_sub(1);
        let mapped = match &expansions[idx] {
            Some(exp) => exp.original(error),
            None => error,
        };
        let mapped_idx = sources
            .partition_point(|s| s.start <= mapped.0)
            .saturating_sub(1);
        sources[mapped_idx].render(mapped)
    };

    let mut programs: Vec<parser::Program<'_>> = Vec::with_capacity(sources.len());
    for (i, raw) in raw_programs.into_iter().enumerate() {
        if let Some(p) = raw {
            programs.push(p);
        } else {
            let p = expansions[i]
                .as_ref()
                .unwrap()
                .parse()
                .map_err(report_error)?;
            programs.push(p);
        }
    }

    let approved = vec![false; programs.len()];
    let digest = project_digest(sources, imports);
    let project =
        AdmittedProject::new(&programs, imports, &approved, digest).map_err(report_error)?;

    let Some(output) = output else {
        check::check_arrays(&project).map_err(report_error)?;
        if crate::json_errors() {
            println!(
                "{}",
                serde_json::json!({
                    "schema": "forge.array-check.v1",
                    "outcome": "verified",
                    "trusted_operations": [],
                    "modules": module_manifest(sources, imports)
                })
            );
        }
        return Ok(());
    };

    if !cfg!(all(
        target_arch = "x86_64",
        any(windows, target_os = "linux")
    )) {
        return Err("native array compilation requires Windows x64 or Linux x86-64".into());
    }

    let array_program = check::check_arrays_native(&project).map_err(report_error)?;
    let evidence = build_array_evidence(sources, imports)?;
    let subject = check::native::arrays::encode_a1_subject(&evidence, &array_program)?;
    let sem_digest = crate::council::array_machine::semantic_digest(&subject);

    let compiled = shaper::arrays::compile(&array_program, cfg!(windows)).map_err(|err| {
        let reason = match err {
            shaper::EncodeError::Capacity(msg) | shaper::EncodeError::Invalid(msg) => msg,
            shaper::EncodeError::Unsupported(msg) => msg.to_owned(),
        };
        format!("native array compilation failed: {reason}")
    })?;

    let entry_fn = array_program
        .functions
        .iter()
        .find(|f| f.id == array_program.entry)
        .ok_or("missing entry function in native array program")?;
    let signed = match entry_fn.result {
        check::native::arrays::NativeType::Int { rep, .. } => rep.signed(),
        _ => return Err("native array entry requires a public numerical return".into()),
    };

    let image = shaper::image::public_leaf(&compiled.code, signed, cfg!(windows));
    let proof = crate::council::inscription::encode_machine_proof(
        &digest,
        &sem_digest,
        &compiled.functions,
        &subject,
    )?;

    let mut record = publish_public(
        crate::council::public::EntryResult::Unclaimed,
        &proof,
        crate::council::inscription::Rule::Machine,
        &image,
        output,
        crate::council::inscription::PublicFormat::Arrays,
    )?;
    use sha2::{Digest, Sha256};
    let modules: Vec<_> = sources
        .iter()
        .zip(imports)
        .map(|(source, edges)| {
            serde_json::json!({
                "path": source.path.to_string_lossy(),
                "sha256": format!("{:x}", Sha256::digest(source.text.as_bytes())),
                "imports": edges
            })
        })
        .collect();
    record["modules"] = modules.into();
    if crate::json_errors() {
        println!("{record}");
    }
    Ok(())
}
pub fn read_input(path: &Path) -> std::io::Result<String> {
    read_snapshot(&path.canonicalize()?, crate::budget::SOURCE_BYTES)
}
fn read_snapshot(path: &Path, limit: usize) -> std::io::Result<String> {
    use std::io::{Error, Read};
    let mut options = fs::OpenOptions::new();
    options.read(true);
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        // Refuse concurrent writer/delete handles while reading this snapshot.
        options.share_mode(1);
    }
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(libc::O_NONBLOCK | libc::O_NOFOLLOW);
    }
    let file = options.open(path)?;
    if !file.metadata()?.is_file() {
        return Err(Error::other("expected regular file"));
    }
    #[cfg(windows)]
    let actual = {
        use std::{
            ffi::OsString,
            os::windows::{ffi::OsStringExt, io::AsRawHandle},
        };
        use windows_sys::Win32::Storage::FileSystem::GetFinalPathNameByHandleW;
        let mut buf = vec![0u16; 32768];
        // SAFETY: file owns the live handle and buf has the given writable capacity.
        let len = unsafe {
            GetFinalPathNameByHandleW(file.as_raw_handle(), buf.as_mut_ptr(), buf.len() as u32, 0)
        };
        if len == 0 {
            return Err(Error::last_os_error());
        }
        if len as usize >= buf.len() {
            return Err(Error::other("resolved source path is too long"));
        }
        PathBuf::from(OsString::from_wide(&buf[..len as usize]))
    };
    #[cfg(target_os = "linux")]
    let actual = {
        use std::os::fd::AsRawFd;
        fs::read_link(format!("/proc/self/fd/{}", file.as_raw_fd()))?
    };
    #[cfg(any(windows, target_os = "linux"))]
    if actual != path {
        return Err(Error::other(
            "opened file differs from resolved project identity",
        ));
    }
    let mut text = String::new();
    file.take(limit as u64 + 1).read_to_string(&mut text)?;
    if text.len() > limit {
        return Err(Error::other("project source byte budget exhausted"));
    }
    Ok(text)
}
impl Source {
    fn read(path: PathBuf, start: usize) -> Result<Self, String> {
        let text = read_snapshot(&path, crate::budget::SOURCE_BYTES.saturating_sub(start))
            .map_err(|error| format!("{}: {error}", path.display()))?;
        Ok(Self {
            generic: None,
            origins: Default::default(),
            project_evidence: None,
            path,
            text,
            start,
            expansion: None,
        })
    }

    fn parse_counted(&self, remaining: &mut usize) -> Result<parser::Program<'_>, Report> {
        if let Some(g) = &self.generic {
            let tokens = lexer::lex(&self.text)
                .map_err(|e| render(&self.path.to_string_lossy(), &self.text, e))?;
            let (original, syntax) = parser::parse_module(tokens.clone(), self.text.len(), true)
                .map_err(|e| render(&self.path.to_string_lossy(), &self.text, e))?;
            let mut concrete = g.instantiate(&original, &syntax, &tokens, self.start)?;
            if let Some(e) = &self.expansion {
                let view = crate::structural::adapt(
                    concrete.program,
                    concrete.span,
                    concrete.cost,
                    &e.ops,
                    &e.symbols,
                    self.start,
                )?;
                concrete.program = view.program;
                concrete.cost = view.cost;
            }
            *remaining = remaining
                .checked_sub(concrete.cost)
                .ok_or("project instance budget exhausted")?;
            concrete.program.structure = self.project_evidence.clone();
            return Ok(concrete.program);
        }
        if let Some(e) = &self.expansion {
            let mut view =
                crate::structural::materialize(&self.text, &e.ops, &e.symbols, self.start)?;
            *remaining = remaining
                .checked_sub(view.cost)
                .ok_or("structural project budget exhausted")?;
            view.program.structure = self.project_evidence.clone();
            return Ok(view.program);
        }
        let input = &self.text;
        let mut tokens = lexer::lex(input)
            .map_err(|error| render(&self.path.to_string_lossy(), input, error))?;
        *remaining = remaining
            .checked_sub(tokens.len())
            .ok_or("project syntax token budget exhausted")?;
        for token in &mut tokens {
            token.offset += self.start;
        }
        let mut p =
            parser::parse(tokens, self.start + input.len()).map_err(|error| self.render(error))?;
        p.structure = self.project_evidence.clone();

        Ok(p)
    }

    fn parse(&self) -> Result<parser::Program<'_>, Report> {
        let mut remaining = crate::budget::TOKENS;
        self.parse_counted(&mut remaining)
    }
    fn render(&self, Diagnostic(offset, width, mut message): Diagnostic) -> Report {
        if let Some(&site) = self.origins.get(&(offset - self.start)) {
            if let Some(expansion) = &self.expansion {
                let origin = lexer::lex(&self.text).ok().and_then(|tokens| {
                    tokens
                        .into_iter()
                        .find(|t| t.offset == site && t.kind == "identifier")
                });
                message.text = expansion
                    .symbols
                    .describe(&message.text, origin.map(|t| t.text));
                if message.text.contains("counterexample") {
                    message.text=format!("composite proof unavailable for this function. The scalar counterexample may omit field relationships. {}",message.text);
                }
            }
            return render(
                &self.path.to_string_lossy(),
                &self.text,
                Diagnostic(site, width, message),
            );
        }

        render(
            &self.path.to_string_lossy(),
            &self.text,
            Diagnostic(offset - self.start, width, message),
        )
    }
}

type Imports = Vec<HashMap<String, usize>>;

fn load_sources(
    entry: &Path,
    native_evidence: bool,
    array_check: bool,
) -> Result<(Vec<Source>, Imports), Report> {
    let path = entry
        .canonicalize()
        .map_err(|error| format!("{}: {error}", entry.display()))?;
    let root = path.parent().ok_or("entry must be a file")?.to_owned();
    if !path.is_file() {
        return Err(format!("{}: entry must be a file", path.display()).into());
    }
    let mut indices = HashMap::from([(path.clone(), 0)]);
    let mut sources = vec![Source::read(path, 0)?];
    let mut imports = Vec::new();
    let mut exports = Vec::new();
    let mut tokens = crate::budget::TOKENS;
    let mut specializations = check::typed::generics::Specializations::default();
    let mut replay_work = crate::budget::GENERIC_WORK;
    let mut array_mode = false;
    while imports.len() < sources.len() {
        let count = sources.len();
        let source = &mut sources[imports.len()];
        if !array_mode && (source.text.contains('[') || source.text.contains("Array")) {
            let input = lexer::lex(&source.text)
                .map_err(|e| render(&source.path.to_string_lossy(), &source.text, e))?;
            if let Some(site) = parser::arrays::detect(&input) {
                if !array_check {
                    return Err(render(
                        &source.path.to_string_lossy(),
                        &source.text,
                        site.error("array modules do not support legacy scalar certificates"),
                    ));
                }
                array_mode = true;
            }
        }
        if array_mode {
            let mut input = lexer::lex(&source.text)
                .map_err(|e| render(&source.path.to_string_lossy(), &source.text, e))?;
            tokens = tokens.checked_sub(input.len()).ok_or_else(|| {
                source.render(Diagnostic(
                    source.start,
                    1,
                    "project token budget exhausted".into(),
                ))
            })?;
            for tok in &mut input {
                tok.offset += source.start;
            }
            let (original, _) =
                parser::arrays::parse_templates(&input, source.start + source.text.len())
                    .map_err(|e| source.render(e))?;
            let mut aliases = HashMap::new();
            let mut discovered = Vec::new();
            for import in original.imports {
                let name = import.text;
                if aliases.contains_key(name) {
                    return Err(source.render(import.error("duplicate import")));
                }
                if cfg!(windows) && reserved_windows_name(name) {
                    return Err(source.render(import.error("module name is reserved by Windows")));
                }
                let candidate = root.join(format!("{name}.mai"));
                let path = candidate.canonicalize().map_err(|error| {
                    source.render(import.error(format!("cannot resolve '{name}.mai': {error}")))
                })?;
                if path.parent() != Some(&root) || !path.is_file() {
                    return Err(source.render(
                        import.error("import must resolve to a file in the project directory"),
                    ));
                }
                let next_index = count + discovered.len();
                if next_index >= crate::budget::MODULES && !indices.contains_key(&path) {
                    return Err(source.render(import.property(
                        "F1502",
                        "resource-limit",
                        "project module budget exhausted",
                    )));
                }
                let index = *indices.entry(path.clone()).or_insert_with(|| {
                    discovered.push(path);
                    next_index
                });
                aliases.insert(name.to_owned(), index);
            }
            for path in discovered {
                let previous = sources.last().expect("entry source exists");
                let start = previous.start + previous.text.len() + 1;
                sources.push(Source::read(path, start)?);
            }
            imports.push(aliases);
            continue;
        }
        source.generic =
            check::typed::generics::specialize_module(&source.text, tokens, &mut specializations)
                .map_err(|e| render(&source.path.to_string_lossy(), &source.text, e))?;
        if let Some(g) = &source.generic {
            let input = lexer::lex(&source.text).map_err(|e| source.render(e))?;
            let (original, syntax) = parser::parse_module(input.clone(), source.text.len(), true)
                .map_err(|e| source.render(e))?;
            let concrete = g.instantiate(&original, &syntax, &input, 0)?;
            source.origins = concrete.sites;
            if !concrete.program.composites.is_empty() {
                source.expansion = Some(
                    check::composite::specialized(&concrete.program)
                        .map_err(|e| source.render(e))?,
                );
            }
        }
        if let Some(g) = source
            .generic
            .as_ref()
            .filter(|_| source.expansion.is_none())
        {
            crate::council::generic::check_module(g, 0, &[], &mut replay_work)?;
        }
        let mut aliases = HashMap::new();
        let mut discovered = Vec::new();
        let original = source.parse_counted(&mut tokens)?;
        exports.push(check::typed::scalar_exports(&original));
        for import in original.imports {
            let name = import.text;
            if aliases.contains_key(name) {
                return Err(source.render(import.error("duplicate import")));
            }
            if cfg!(windows) && reserved_windows_name(name) {
                return Err(source.render(import.error("module name is reserved by Windows")));
            }
            let candidate = root.join(format!("{name}.mai"));
            let path = candidate.canonicalize().map_err(|error| {
                source.render(import.error(format!("cannot resolve '{name}.mai': {error}")))
            })?;
            if path.parent() != Some(&root) || !path.is_file() {
                return Err(source.render(
                    import.error("import must resolve to a file in the project directory"),
                ));
            }
            let next_index = count + discovered.len();
            if next_index >= crate::budget::MODULES && !indices.contains_key(&path) {
                return Err(source.render(import.property(
                    "F1502",
                    "resource-limit",
                    "project module budget exhausted",
                )));
            }
            let index = *indices.entry(path.clone()).or_insert_with(|| {
                discovered.push(path);
                next_index
            });
            aliases.insert(name.to_owned(), index);
        }
        for path in discovered {
            let previous = sources.last().expect("entry source exists");
            let start = previous.start + previous.text.len() + 1;
            sources.push(Source::read(path, start)?);
        }
        imports.push(aliases);
    }
    if array_mode {
        return Ok((sources, imports));
    }
    // Close the graph before lowering any composite. A caller sees only
    // the original exported interfaces, independent of discovery order.
    let mut base = 0;
    let mut remaining = crate::budget::TOKENS;
    let mut work = crate::budget::TOKENS;
    for (s, aliases) in sources.iter_mut().zip(&imports) {
        let imported = aliases
            .iter()
            .flat_map(|(alias, &i)| {
                exports[i]
                    .iter()
                    .map(move |(n, &ty)| ((alias.clone(), n.clone()), ty))
            })
            .collect();
        if s.generic.is_none() {
            s.expansion = check::composite::expand(&s.text, &imported)
                .map_err(|e| render(&s.path.to_string_lossy(), &s.text, e))?;
        }
        s.start = base;
        let len = if let Some(e) = &s.expansion {
            work = work
                .checked_sub(e.ops.len())
                .ok_or("structural operation capacity exceeded")?;
            let (view, span) = if let Some(g) = &s.generic {
                let c = crate::council::generic::check_module(g, base, &e.ops, &mut replay_work)?;
                (
                    crate::structural::adapt(c.program, c.span, c.cost, &e.ops, &e.symbols, base)?,
                    c.span,
                )
            } else {
                (
                    crate::structural::materialize(&s.text, &e.ops, &e.symbols, base)?,
                    s.text.len(),
                )
            };
            remaining = remaining
                .checked_sub(view.cost)
                .ok_or("structural project budget exhausted")?;
            let len = span + view.origins.len();
            for (key, value) in view.origins {
                let original = s.origins.get(&value).copied().unwrap_or(value);
                s.origins.insert(key, original);
            }
            len
        } else {
            s.parse_counted(&mut remaining)?;
            s.text.len().max(s.origins.len())
        };
        base += len + 1;
        if base > crate::budget::SOURCE_BYTES + 1 {
            return Err("expanded project exceeds source budget".into());
        }
    }
    if native_evidence
        && sources
            .iter()
            .any(|s| s.generic.is_some() || s.expansion.as_ref().is_some_and(|e| e.active))
    {
        let mut evidence = vec![];
        let mut names = vec![std::collections::BTreeSet::new(); sources.len()];
        for (alias, &i) in imports.iter().flatten() {
            names[i].insert(alias.clone());
        }
        for (source, name) in sources.iter_mut().zip(names) {
            let nominal = source
                .expansion
                .as_ref()
                .filter(|_| source.generic.is_none())
                .map(|_| lexer::public_spelling(&source.text))
                .transpose()
                .map_err(|e| e.2.text)?;
            let scalar = if source.generic.is_some() || nominal.is_some() {
                String::new()
            } else {
                lexer::public_spelling(&source.text).map_err(|e| e.2.text)?
            };
            evidence.push(crate::council::interface::ModuleEvidence {
                generic: source.generic.clone(),
                structural_v1: source.expansion.as_ref().map(|e| e.ops.clone()),
                names: name.into_iter().collect(),
                start: source.start,
                nominal,
                scalar,
            });
        }
        let bytes = crate::council::public::encode_evidence(&evidence)?;
        sources[0].project_evidence = Some(String::from_utf8(bytes).map_err(|e| e.to_string())?);
    }
    Ok((sources, imports))
}

fn module_manifest(sources: &[Source], imports: &Imports) -> serde_json::Value {
    use sha2::{Digest, Sha256};
    sources.iter().zip(imports).map(|(s, imports)|
        serde_json::json!({"path":s.path.to_string_lossy(),"start":s.start,"sha256":format!("{:x}", Sha256::digest(s.text.as_bytes())),"imports":imports})
    ).collect()
}

pub fn verify_record(
    entry: &Path,
    certificate: &Path,
    intervals: bool,
) -> Result<serde_json::Value, Report> {
    let (sources, imports) = load_sources(entry, false, false)?;
    let path = certificate.canonicalize().map_err(|e| e.to_string())?;
    if !path.is_file() {
        return Err("certificate must be a regular file".into());
    }
    let bytes = read_snapshot(&path, 32 * 1024 * 1024).map_err(|e| e.to_string())?;
    let record: serde_json::Value = serde_json::from_str(&bytes).map_err(|e| e.to_string())?;
    if record["schema"] != "forge.check.v1"
        || record["modules"] != module_manifest(&sources, &imports)
    {
        return Err("certificate schema or source manifest mismatch".into());
    }
    let programs = sources
        .iter()
        .map(Source::parse)
        .collect::<Result<Vec<_>, _>>()?;
    crate::council::replay(&programs, &imports, &record, intervals, |error| {
        let index = sources.partition_point(|source| source.start <= error.0) - 1;
        sources[index].render(error)
    })
}

pub fn process(entry: &Path, config: Option<&Path>, output: Option<&Path>) -> Result<(), Report> {
    let (sources, imports) = load_sources(entry, output.is_some(), true)?;
    if is_array_project(&sources)? {
        if config.is_some() {
            return Err("arrays do not support shadow configuration".into());
        }
        return process_array_project(&sources, &imports, output);
    }
    let approvals = read_approvals(
        sources[0].path.parent().ok_or("missing entry directory")?,
        config,
    )?;
    let programs = sources
        .iter()
        .map(Source::parse)
        .collect::<Result<Vec<_>, _>>()?;
    if config.is_some() {
        let identity = approval_identity(&sources, &imports, &approvals)?;
        if Some(identity.as_str()) != option_env!("FORGE_APPROVED_SHADOW_SHA256") {
            return Err(format!(
                "shadow snapshot lacks toolchain authorization (review identity {identity})"
            )
            .into());
        }
    }
    let approved: Vec<_> = sources
        .iter()
        .map(|source| {
            source
                .path
                .file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| approvals.contains(name))
        })
        .collect();
    let report = |error: Diagnostic| {
        let index = sources.partition_point(|source| source.start <= error.0) - 1;
        sources[index].render(error)
    };
    let admitted = AdmittedProject::new(
        &programs,
        &imports,
        &approved,
        project_digest(&sources, &imports),
    )
    .map_err(report)?;
    let verified = check::check(&admitted).map_err(report)?;
    if let Some(output) = output {
        if programs[0].structure.is_some()
            && (verified.credential_entry().is_some()
                || programs.iter().any(|p| {
                    !p.resources.is_empty()
                        || p.functions.iter().any(|f| {
                            !f.effects.is_empty()
                                || f.result.inner.is_some()
                                || f.parameters
                                    .iter()
                                    .any(|(_, t)| t.inner.is_some() || t.borrow.is_some())
                        })
                }))
        {
            return Err("composite execution requires public effect-free functions without ownership-bearing operations".into());
        }
        use sha2::{Digest, Sha256};
        let modules: Vec<_> = sources
            .iter()
            .zip(&imports)
            .map(|(source, edges)| {
                serde_json::json!({
                    "path":source.path.to_string_lossy(),
                    "sha256":format!("{:x}",Sha256::digest(source.text.as_bytes())),
                    "imports":edges
                })
            })
            .collect();
        let mut record = if let Some(entry) = verified.credential_entry() {
            build_credential(&entry, &programs, output)?
        } else {
            build_native(&verified.native().map_err(report)?, &admitted, output)?
        };
        record["modules"] = modules.into();
        if crate::json_errors() {
            println!("{record}");
        }
    }
    let mut sites = Vec::new();
    for site in verified.trusted_sites() {
        let index = sources.partition_point(|source| source.start <= site.offset) - 1;
        let notice = sources[index].render(site.property(
            "T1001",
            "trusted-assumption",
            "trusted shadow block",
        ));
        if crate::json_errors() {
            sites.push(serde_json::json!({"operation":"trust-return-refinement","location":notice.structured}));
        } else {
            eprintln!("{notice}");
        }
    }
    if output.is_none() && crate::json_errors() {
        let modules = module_manifest(&sources, &imports);
        let intervals = crate::council::interval_evidence(&programs).map_err(report)?;
        println!(
            "{}",
            serde_json::json!({"schema":"forge.check.v1","outcome":if sites.is_empty() {"verified"}else{"verified-with-trusted-assumptions"},"trusted_operations":sites,"modules":modules,"call_evidence":verified.call_evidence(),"return_flows":verified.return_flows(),"numeric_replay":verified.numeric_evidence(),"interval_evidence":intervals})
        );
    }
    Ok(())
}

fn build_credential(
    entry: &check::native::CredentialEntry,
    modules: &[parser::Program],
    output: &Path,
) -> Result<serde_json::Value, String> {
    use sha2::{Digest, Sha256};
    use std::io::Write;
    if !cfg!(all(
        target_arch = "x86_64",
        any(windows, target_os = "linux")
    )) {
        return Err("unsupported protected host target".into());
    }
    let staging = crate::staging::Staging::new(output)?;
    let path = staging.0.join("program");
    let mut options = fs::OpenOptions::new();
    options.create_new(true).write(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o700);
    }
    let bytes = shaper::image::credential(entry, cfg!(windows))?;
    options
        .open(&path)
        .and_then(|mut f| f.write_all(&bytes))
        .map_err(|e| e.to_string())?;
    let file = crate::staging::locked_file(&path, true).map_err(|e| e.to_string())?;
    let measured = crate::council::inscription::read(&file)?;
    let (checked, steps) = crate::council::credential::replay_read_discard(&measured)?;
    if checked.source_digest() != entry.source_digest()
        || checked.result() != entry.result()
        || checked.windows() != cfg!(windows)
        || checked.entry().is_empty()
        || !steps
            .iter()
            .copied()
            .eq(entry.steps().iter().map(|step| step.evidence()))
    {
        return Err("hosted artifact disagrees with admitted entry".into());
    }
    crate::council::source::check_hosted(modules, checked.result(), steps)?;
    crate::staging::publish(&file, &path, output).map_err(|e| e.to_string())?;
    Ok(
        serde_json::json!({"schema":"forge.native-build.v1","pipeline":"shaper","verification":"hosted-read-discard","validation_boundary":"hosted-x86-64","artifact_sha256":format!("{:x}",Sha256::digest(&measured))}),
    )
}

fn build_native(
    native: &check::native::Program,
    source: &AdmittedProject<'_>,
    output: &Path,
) -> Result<serde_json::Value, String> {
    if cfg!(all(
        target_arch = "x86_64",
        any(windows, target_os = "linux")
    )) {
        return build_machine(native, source, output);
    }
    let generated = crate::council::check_rust(native, shaper::lower(native)?)?;
    crate::bootstrap::compile(&generated, output)
}

fn build_machine(
    native: &check::native::Program,
    source: &AdmittedProject<'_>,
    output: &Path,
) -> Result<serde_json::Value, String> {
    use crate::council::inscription::{PublicFormat, Rule};
    use crate::council::public::EntryResult;
    let structure = source.programs()[0].structure.as_deref();
    let admitted = match structure {
        Some(s) => crate::council::public::admit_with_structure(native, Some(s))?,
        None => crate::council::public::admit(native)?,
    };
    if structure.is_some() || native.has_continuations() || native.uses_unit() {
        if native.source_digest() != &source.source_digest() {
            return Err("native source identity disagrees with the admitted project".into());
        }
        crate::council::source::check(source.programs(), source.imports(), admitted.subject())?;
    }
    let result = admitted.result();
    let ir = shaper::Functions::lower(&admitted)?;
    // Only expression specializations need an independently computed literal.
    // Rule 6 always validates the decoded module against the semantic program.
    if let (EntryResult::Number(_, result_rep), Some(expr)) = (
        result,
        native.entry_expression().filter(|_| {
            structure.is_none() && !crate::council::public::inferred(native.functions())
        }),
    ) {
        let computed = || {
            ir.closed_result()?
                .ok_or_else(|| String::from("numeric expression has no result"))
        };
        if let check::native::Expr::Constant(n) = expr {
            let computed = computed()?;
            let word = crate::council::check_word_with_rep(
                *n,
                result_rep,
                &shaper::load_public_result(computed, result_rep),
            )?;
            return publish_public(
                EntryResult::Number(word.value(), word.rep()),
                &[],
                Rule::Literal,
                &shaper::image::literal(computed, result_rep, cfg!(windows)),
                output,
                PublicFormat::Entry,
            );
        }
        if let Some((first, addends)) = ir.immediate_add() {
            let computed = computed()?;
            let mut proof = vec![0];
            proof.extend(first.to_le_bytes());
            for n in &addends {
                proof.push(0);
                proof.extend(n.to_le_bytes());
                proof.push(1);
            }
            crate::council::inscription::match_expression(expr, &proof)?;
            let expected = i128::from(crate::council::inscription::replay_expression(&proof)?);
            let word = crate::council::check_word_with_rep(
                expected,
                result_rep,
                &shaper::load_public_result(computed, result_rep),
            )?;
            return publish_public(
                EntryResult::Number(word.value(), word.rep()),
                &proof,
                Rule::NativeAdd,
                &shaper::image::addition(first, &addends, cfg!(windows)),
                output,
                PublicFormat::Entry,
            );
        }
    }
    let (rule, image, proof, fallback) = match ir.compile(cfg!(windows)) {
        Ok(compiled) => (
            Rule::Machine,
            match admitted.contract().output_signed() {
                Some(signed) => shaper::image::public_leaf(&compiled.code, signed, cfg!(windows)),
                None => shaper::image::unit_leaf(&compiled.code, cfg!(windows)),
            },
            crate::council::inscription::encode_machine_proof(
                native.source_digest(),
                admitted.semantic_digest(),
                &compiled.functions,
                admitted.subject(),
            )?,
            None,
        ),
        Err(error) => {
            let (category, reason) = match error {
                shaper::EncodeError::Capacity(reason) => ("encoding-limit", reason),
                shaper::EncodeError::Unsupported(reason) => ("unsupported-encoding", reason.into()),
                shaper::EncodeError::Invalid(reason) => return Err(reason),
            };
            if crate::council::public::inferred(native.functions()) {
                return Err(format!(
                    "inferred domains require machine correspondence: {reason}"
                ));
            }
            if structure.is_some() {
                return Err(format!("unsupported composite encoding: {reason}"));
            }
            if native.has_assignments() {
                return Err(format!(
                    "cannot encode verified assignments for native validation: {reason}"
                ));
            }
            if native.has_continuations() {
                return Err(format!(
                    "cannot encode conditional continuations for native validation: {reason}"
                ));
            }
            if native.uses_unit() {
                return Err(format!(
                    "cannot encode unit for native validation: {reason}"
                ));
            }
            let (value, result_rep) = result.number()?;
            // Deliberate constant evaluation of the independently admitted
            // pure closed program. The literal is Council's result.
            (
                Rule::PublicProgram,
                shaper::image::literal(value, result_rep, cfg!(windows)),
                [native.source_digest().as_slice(), admitted.subject()].concat(),
                Some(serde_json::json!({"category":category,"reason":reason})),
            )
        }
    };
    let mut record = publish_public(
        result,
        &proof,
        rule,
        &image,
        output,
        if admitted.subject().starts_with(b"C8") {
            PublicFormat::Domains
        } else if structure.is_some() {
            PublicFormat::Composite
        } else {
            PublicFormat::of(native.functions(), result)
        },
    )?;
    if let Some(reason) = fallback {
        record["constant_evaluation"] = reason;
    }
    Ok(record)
}
fn publish_public(
    result: crate::council::public::EntryResult,
    proof: &[u8],
    rule: crate::council::inscription::Rule,
    image: &[u8],
    output: &Path,
    format: crate::council::inscription::PublicFormat,
) -> Result<serde_json::Value, String> {
    use sha2::{Digest, Sha256};
    use std::io::{Seek, Write};
    let staging = crate::staging::Staging::new(output)?;
    let path = staging.0.join("program");
    {
        let mut options = fs::OpenOptions::new();
        options.create_new(true).write(true).read(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o700);
        }
        let mut file = options.open(&path).map_err(|e| e.to_string())?;
        file.write_all(image).map_err(|e| e.to_string())?;
        file.rewind().map_err(|e| e.to_string())?;
        crate::council::inscription::append(&mut file, result, proof, rule, format)?;
    }
    let file = crate::staging::locked_file(&path, true).map_err(|e| e.to_string())?;
    let bytes = crate::council::inscription::read(&file)?;
    let claim = crate::council::inscription::replay(&bytes)?;
    if claim.rule != rule
        || claim.result != result
        || claim.proof != proof
        || claim.windows != cfg!(windows)
    {
        return Err("Inscription does not establish the admitted entry".into());
    }
    let record = serde_json::json!({"schema":"forge.native-build.v1","pipeline":"shaper","validation_boundary":if rule == crate::council::inscription::Rule::NativeAdd {"x86-64-public-add"} else if rule == crate::council::inscription::Rule::Machine {"x86-64-public-machine"} else {"x86-64-literal-program"},"verification":rule.name(),"artifact_sha256":format!("{:x}",Sha256::digest(&bytes))});
    crate::staging::publish(&file, &path, output)
        .map_err(|e| format!("could not publish {}: {e}", output.display()))?;
    Ok(record)
}

fn approval_identity(
    sources: &[Source],
    imports: &[HashMap<String, usize>],
    approvals: &HashSet<String>,
) -> Result<String, String> {
    use sha2::{Digest, Sha256};
    let mut hash = Sha256::new();
    fn field(hash: &mut Sha256, data: &[u8]) {
        hash.update((data.len() as u64).to_le_bytes());
        hash.update(data);
    }
    hash.update(b"Forge shadow return-refinement v1");
    hash.update((sources.len() as u64).to_le_bytes());
    for (source, aliases) in sources.iter().zip(imports) {
        field(
            &mut hash,
            source
                .path
                .to_str()
                .ok_or("shadow approval requires UTF-8 module paths")?
                .as_bytes(),
        );
        field(&mut hash, source.text.as_bytes());
        let mut edges: Vec<_> = aliases.iter().collect();
        edges.sort_unstable();
        hash.update((edges.len() as u64).to_le_bytes());
        for (alias, target) in edges {
            field(&mut hash, alias.as_bytes());
            hash.update((*target as u64).to_le_bytes());
        }
    }
    let mut grants: Vec<_> = approvals.iter().collect();
    grants.sort_unstable();
    for grant in grants {
        field(&mut hash, grant.as_bytes());
    }
    Ok(format!("{:x}", hash.finalize()))
}
fn read_approvals(root: &Path, config: Option<&Path>) -> Result<HashSet<String>, String> {
    let Some(config) = config else {
        return Ok(HashSet::new());
    };
    let read_error = |error| format!("{}: {error}", config.display());
    let path = config.canonicalize().map_err(read_error)?;
    if path.parent() != Some(root) || !path.is_file() {
        return Err(format!(
            "{}: shadow config must be a file in the project directory",
            config.display()
        ));
    }
    let mut approvals = HashSet::new();
    for (index, line) in read_snapshot(&path, crate::budget::SOURCE_BYTES)
        .map_err(read_error)?
        .lines()
        .enumerate()
    {
        let name = line.trim();
        if name.is_empty() {
            continue;
        }
        if !name.strip_suffix(".mai").is_some_and(|stem| {
            let mut chars = stem.bytes();
            chars
                .next()
                .is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
                && chars.all(|c| c.is_ascii_alphanumeric() || c == b'_')
        }) {
            return Err(format!(
                "{}:{}: expected a module filename such as helper.mai",
                config.display(),
                index + 1
            ));
        }
        approvals.insert(name.to_owned());
    }
    Ok(approvals)
}
fn reserved_windows_name(name: &str) -> bool {
    let upper = name.to_ascii_uppercase();
    matches!(upper.as_str(), "CON" | "PRN" | "AUX" | "NUL")
        || matches!(
            upper.as_bytes(),
            [b'C', b'O', b'M', b'1'..=b'9'] | [b'L', b'P', b'T', b'1'..=b'9']
        )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn native_publication_uses_the_verified_source_snapshot() {
        let dir =
            std::env::temp_dir().join(format!("forge-source-snapshot-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let path = dir.join("main.mai");
        fs::write(&path, "function main() -> natural { return 7 }").unwrap();
        let source = Source::read(path.canonicalize().unwrap(), 0).unwrap();
        let programs = [source.parse().unwrap_or_else(|e| panic!("{e}"))];
        let imports = [HashMap::new()];
        let digest = project_digest(std::slice::from_ref(&source), &imports);
        let admitted = AdmittedProject::new(&programs, &imports, &[false], digest).unwrap();
        let verified = check::check(&admitted).unwrap();
        fs::write(&path, "function main() -> natural { return 19 }").unwrap();
        let output = dir.join(format!("snapshot{}", std::env::consts::EXE_SUFFIX));
        let native = verified.native().unwrap();
        assert_eq!(native.source_digest(), &digest);
        let record = build_native(&native, &admitted, &output).unwrap();
        if cfg!(all(
            target_arch = "x86_64",
            any(windows, target_os = "linux")
        )) {
            assert_eq!(record["validation_boundary"], "x86-64-literal-program");
            let word = crate::council::check_literal_entry(
                &native,
                &shaper::load_public_result(7, check::native::IntRep::U8),
            )
            .unwrap();
            let mut image = fs::read(&output).unwrap();
            let at = crate::council::linked::check(&image, &word).unwrap();
            let claim = crate::council::inscription::replay(&image).unwrap();
            assert_eq!(claim.result.number().unwrap().0, 7);
            assert_eq!(claim.windows, cfg!(windows));
            let end = image.len();
            assert!(crate::council::inscription::replay(&image[..end - 64]).is_err());
            for index in [0, at, at + 5, end - 64, end - 1] {
                image[index] ^= 1;
                assert!(crate::council::inscription::replay(&image).is_err());
                image[index] ^= 1;
            }
            // Even with a fresh digest, the literal claim must match the leaf.
            let mut altered = image.clone();
            altered[end - 48] ^= 1;
            use sha2::{Digest, Sha256};
            let digest = Sha256::digest(&altered[..end - 32]);
            altered[end - 32..].copy_from_slice(&digest);
            assert!(crate::council::inscription::replay(&altered).is_err());
            for index in at..at + 6 {
                image[index] ^= 1;
                assert!(crate::council::linked::check(&image, &word).is_err());
                image[index] ^= 1;
            }
            assert!(crate::council::linked::check(&image[..at + 5], &word).is_err());
        }
        let run = std::process::Command::new(&output).output().unwrap();
        assert!(run.status.success());
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "7");
        #[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
        {
            // Rule 6 carries the digest. Replacing the source path after checking
            // must change neither the embedded identity nor the lowered value.
            fs::write(&path, "function main() -> natural { bind x to 7 return 7 }").unwrap();
            let source = Source::read(path.canonicalize().unwrap(), 0).unwrap();
            let programs = [source.parse().unwrap_or_else(|e| panic!("{e}"))];
            let digest = project_digest(std::slice::from_ref(&source), &imports);
            let admitted = AdmittedProject::new(&programs, &imports, &[false], digest).unwrap();
            let verified = check::check(&admitted).unwrap();
            fs::write(&path, "function main() -> natural { bind x to 8 return 8 }").unwrap();
            let distinct = dir.join(format!("bound{}", std::env::consts::EXE_SUFFIX));
            build_native(&verified.native().unwrap(), &admitted, &distinct).unwrap();
            let bytes = fs::read(&distinct).unwrap();
            let claim = crate::council::inscription::replay(&bytes).unwrap();
            assert_eq!(claim.result.number().unwrap().0, 7);
            assert_eq!(&claim.proof[..32], &digest);
            assert!(verify_with_source(&distinct, &path).is_err());
            fs::write(&path, &source.text).unwrap();
            assert!(verify_with_source(&distinct, &path).is_ok());
        }
        fs::remove_dir_all(dir).unwrap();
    }
}

#[cfg(test)]
mod admission_tests {
    use super::*;
    #[test]
    fn rejects_incomplete_authorization_and_invalid_import_targets() {
        let program = parser::Program::default();
        for (imports, approvals) in [
            (vec![HashMap::new()], vec![]),
            (vec![], vec![false]),
            (vec![HashMap::from([("alias".into(), 1)])], vec![false]),
        ] {
            assert!(AdmittedProject::new(
                std::slice::from_ref(&program),
                &imports,
                &approvals,
                [0; 32]
            )
            .is_err());
        }
    }
}
