//! Persist the independent proof when a rank search keeps a higher target.
use super::*;
use serde::{Deserialize, Serialize};
use sudriter_cert::shared_products::Witness;

// Keep optional bounds within the existing manifest allowance even for
// the smallest frontier. Direct SDT proofs have their own larger limit.
pub(super) const JSON_LIMIT: u64 = 1 << 20;

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct Bound {
    pub lower: usize,
    axis: u8,
    proof: String,
}

impl Bound {
    pub fn to_step(&self) -> Result<Step> {
        Ok(Step::SharedProducts(
            self.axis,
            Witness::new(self.proof.clone())?,
        ))
    }

    pub fn replay(&self, t: &wide::Tensor, lower: usize) -> Result<()> {
        ensure!(
            lower > 0 && self.lower == lower,
            "wrong shared products bound"
        );
        let input = t.narrow().context("unsupported shared products tensor")?;
        let step = self.to_step()?;
        sudriter_cert::verify(&input, lower - 1, &step).context("invalid shared products proof")
    }
}

pub(super) struct CertifiedBound {
    pub bytes: Vec<u8>,
    pub emit_ms: f64,
}

impl Problem {
    fn encode_verified(&self, cap: usize, step: &Step) -> Option<CertifiedBound> {
        let start = Instant::now();
        let (bytes, _) = sudriter_cert::encode_input(&self.t, cap, step).ok()?;
        let emit_ms = ms(start);
        sudriter_cert::verify_input(&self.t, cap, &bytes).ok()?;
        Some(CertifiedBound { bytes, emit_ms })
    }

    fn reuse_known_bound(&self, target: usize) -> Option<CertifiedBound> {
        let (lower_cert, shared_bound) = {
            let live = self.lock();
            (live.lower_cert.clone(), live.shared_bound.clone())
        };
        if let Some(cert) = lower_cert
            && cert.lower == target + 1
            && let Ok(bytes) = cert.decode_bytes()
            && sudriter_cert::verify_input(&self.t, target, &bytes).is_ok()
        {
            return Some(CertifiedBound {
                bytes,
                emit_ms: 0.0,
            });
        }
        if let Some(bound) = shared_bound
            && bound.lower == target + 1
            && let Ok(step) = bound.to_step()
        {
            return self.encode_verified(target, &step);
        }
        None
    }

    pub(super) fn probe_refutation(&self, target: usize, b: &Budget) -> Option<CertifiedBound> {
        if self.lock().current_lower() > target
            && let Some(proved) = self.reuse_known_bound(target)
        {
            return Some(proved);
        }
        if b.expired() {
            return None;
        }
        let t = self.t.narrow()?;
        let (lower, step) = self
            .pool
            .install(|| rules::probe_root_lower(&t, target, target, b))?;
        (lower > target)
            .then(|| self.encode_verified(target, &step))
            .flatten()
    }

    pub(super) fn probe_lower(&self, target: usize, b: &Budget) -> Option<CertifiedBound> {
        let known = self.lock().current_lower();
        if known > target {
            return self.probe_refutation(target, b);
        }
        if b.expired() {
            return None;
        }
        let t = self.t.narrow()?;
        let (lower, step) = self
            .pool
            .install(|| rules::probe_root_lower(&t, known, target, b))?;
        if lower <= known {
            return None;
        }
        let proved = self.encode_verified(lower - 1, &step)?;
        if let Some(cert) = resume::LowerCert::from_bytes(lower, &proved.bytes) {
            let mut live = self.lock();
            if lower > live.current_lower() {
                live.lower = lower;
                live.stats.root_lower.fetch_max(lower as u64, Relaxed);
                live.lower_cert = Some(cert);
                live.shared_bound = None;
            }
        }
        if lower > target {
            if lower == target + 1 {
                return Some(proved);
            }
            return self.encode_verified(target, &step);
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn resumed_bound_is_replayed_on_the_original_input() {
        let t = wide::Tensor {
            dims: [2, 2, 2],
            bits: vec![1, 2, 2, 3],
        };
        let bound = Bound {
            lower: 3,
            axis: 0,
            proof: "SP1 2 1 1 1 0 0 1 H 0 L 3 1 0 0 1 2 0 0 1 3 0 0 1".into(),
        };
        let mut back: Bound = serde_json::from_slice(&serde_json::to_vec(&bound).unwrap()).unwrap();
        back.replay(&t, 3).unwrap();
        assert!(back.replay(&t, 4).is_err());
        assert!(
            back.replay(
                &wide::Tensor {
                    dims: [2, 2, 2],
                    bits: vec![0; 4]
                },
                3
            )
            .is_err()
        );
        back.proof.pop();
        assert!(back.replay(&t, 3).is_err());
    }
}
