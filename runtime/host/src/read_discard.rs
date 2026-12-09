//! Embedded and worker admission for the read-and-discard rule.
use crate::{credential, entry::PreparedReadDiscard, ProtectedWord, MAX_ARTIFACT_BYTES};
use sha2::{Digest, Sha256};
use std::io;

/// Authority to use one protected pipe with one approved read-and-discard artifact.
pub struct ReadDiscardGrant {
    provider: io::PipeReader,
    issuer_process: u32,
    expected_artifact: [u8; 32],
}

impl ReadDiscardGrant {
    /// The trusted issuer supplies an already-open protected input pipe and
    /// independently authorized artifact identity.
    pub fn issue(expected_artifact: [u8; 32], provider: io::PipeReader) -> Self {
        Self {
            provider,
            expected_artifact,
            issuer_process: std::process::id(),
        }
    }

    /// Consumes the grant and returns the checked public result, after erasure.
    /// The provider writes into protected storage and must expose only
    /// content-independent acquisition status.
    pub fn read_discard(self, artifact: &[u8]) -> io::Result<u16> {
        self.admit(artifact)?.run()
    }

    fn admit(self, artifact: &[u8]) -> io::Result<AdmittedReadDiscard> {
        if self.issuer_process != std::process::id() {
            return Err(io::Error::other(
                "protected input belongs to another invocation",
            ));
        }
        if artifact.len() > MAX_ARTIFACT_BYTES
            || Sha256::digest(artifact)[..] != self.expected_artifact
        {
            return Err(io::Error::other("credential artifact is not authorized"));
        }
        let (claim, _) = credential::replay_read_discard(artifact).map_err(io::Error::other)?;
        Ok(AdmittedReadDiscard {
            provider: self.provider,
            entry: PreparedReadDiscard::prepare(&claim)?,
            result: claim.result(),
        })
    }
}

/// Acquisition and entry execution meet only after Council accepts the
/// read-and-discard rule and the host seals the checked leaf.
struct AdmittedReadDiscard {
    provider: io::PipeReader,
    entry: PreparedReadDiscard,
    result: u16,
}

impl AdmittedReadDiscard {
    fn run(self) -> io::Result<u16> {
        let mut word = ProtectedWord::acquire(&self.provider)?;
        let result = self.entry.run(&mut word);
        word.finish()?;
        if result != self.result {
            return Err(io::Error::other("invalid hosted return"));
        }
        Ok(result)
    }
}
