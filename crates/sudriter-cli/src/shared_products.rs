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
    pub fn replay(&self, t: &wide::Tensor, lower: usize) -> Result<()> {
        ensure!(
            lower > 0 && self.lower == lower,
            "wrong shared products bound"
        );
        let input = t.narrow().context("unsupported shared products tensor")?;
        let step = Step::SharedProducts(self.axis, Witness::new(self.proof.clone())?);
        sudriter_cert::verify(&input, lower - 1, &step).context("invalid shared products proof")
    }
}

impl Problem {
    pub(super) fn shared_lower(&self, target: usize, b: &Budget) {
        let known = self.lock().current_lower();
        if known >= target || b.expired() {
            return;
        }
        let Some(t) = self.t.narrow() else { return };
        let Some((lower, axis, w)) = self
            .pool
            .install(|| rules::shared_products::partial(&t, target, known, b))
        else {
            return;
        };
        let bound = Bound {
            lower,
            axis,
            proof: w.as_str().to_owned(),
        };
        if serde_json::to_vec(&bound).is_ok_and(|bytes| bytes.len() as u64 <= JSON_LIMIT) {
            let mut live = self.lock();
            live.lower = live.lower.max(lower);
            live.shared_bound = Some(bound);
        }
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
