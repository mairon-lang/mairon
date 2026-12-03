use crate::{backend, check, lexer, parser, render, Diagnostic, Report};
use std::{
    collections::{HashMap, HashSet},
    fs,
    path::{Path, PathBuf},
};

pub struct AdmittedProject<'a> {
    programs: &'a [parser::Program<'a>],
    imports: &'a [HashMap<String, usize>],
    approved: &'a [bool],
}
impl<'a> AdmittedProject<'a> {
    fn new(
        programs: &'a [parser::Program<'a>],
        imports: &'a [HashMap<String, usize>],
        approved: &'a [bool],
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
        })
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
        Self::new(programs, imports, &[false])
    }
}
struct Source {
    path: PathBuf,
    text: String,
    start: usize,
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
        Ok(Self { path, text, start })
    }

    fn parse_counted(&self, remaining: &mut usize) -> Result<parser::Program<'_>, Report> {
        let mut tokens = lexer::lex(&self.text)
            .map_err(|error| render(&self.path.to_string_lossy(), &self.text, error))?;
        *remaining = remaining
            .checked_sub(tokens.len())
            .ok_or("project syntax token budget exhausted")?;
        for token in &mut tokens {
            token.offset += self.start;
        }
        parser::parse(tokens, self.start + self.text.len()).map_err(|error| self.render(error))
    }

    fn parse(&self) -> Result<parser::Program<'_>, Report> {
        let mut remaining = crate::budget::TOKENS;
        self.parse_counted(&mut remaining)
    }
    fn render(&self, Diagnostic(offset, width, message): Diagnostic) -> Report {
        render(
            &self.path.to_string_lossy(),
            &self.text,
            Diagnostic(offset - self.start, width, message),
        )
    }
}

pub fn process(entry: &Path, config: Option<&Path>, output: Option<&Path>) -> Result<(), Report> {
    let path = entry
        .canonicalize()
        .map_err(|error| format!("{}: {error}", entry.display()))?;
    let root = path.parent().ok_or("entry must be a file")?.to_owned();
    let approvals = read_approvals(&root, config)?;
    if !path.is_file() {
        return Err(format!("{}: entry must be a file", path.display()).into());
    }
    let mut indices = HashMap::from([(path.clone(), 0)]);
    let mut sources = vec![Source::read(path, 0)?];
    let mut imports = Vec::new();
    let mut tokens = crate::budget::TOKENS;
    while imports.len() < sources.len() {
        let source = &sources[imports.len()];
        let mut aliases = HashMap::new();
        let mut discovered = Vec::new();
        for import in source.parse_counted(&mut tokens)?.imports {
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
            let next_index = sources.len() + discovered.len();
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
    let verified =
        check::check(&AdmittedProject::new(&programs, &imports, &approved).map_err(report)?)
            .map_err(report)?;
    if let Some(output) = output {
        let generated = backend::lower(&verified.native().map_err(report)?);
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
        let mut record = backend::compile(&generated, output)?;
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
        println!(
            "{}",
            serde_json::json!({"schema":"forge.check.v1","outcome":if sites.is_empty() {"verified"}else{"verified-with-trusted-assumptions"},"trusted_operations":sites})
        );
    }
    Ok(())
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
        fs::write(&path, "function main() -> u16 { return 7 }").unwrap();
        let source = Source::read(path.canonicalize().unwrap(), 0).unwrap();
        let programs = [source.parse().unwrap_or_else(|e| panic!("{e}"))];
        let imports = [HashMap::new()];
        let verified =
            check::check(&AdmittedProject::untrusted_fixture(&programs, &imports).unwrap())
                .unwrap();
        fs::write(&path, "function main() -> u16 { return 19 }").unwrap();
        let output = dir.join(format!("snapshot{}", std::env::consts::EXE_SUFFIX));
        let code = backend::lower(&verified.native().unwrap());
        backend::compile(&code, &output).unwrap();
        let run = std::process::Command::new(&output).output().unwrap();
        assert!(run.status.success());
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "7");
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
            assert!(
                AdmittedProject::new(std::slice::from_ref(&program), &imports, &approvals).is_err()
            );
        }
    }
}
