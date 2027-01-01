//! Persist the selected cuts, axes, maps and ordered premises. A partition
//! trace is deterministic for the corresponding tensor, cap and banned
//! directions. Only materialize it when building evidence, never on resume.
use super::{graph::*, *};
use sha2::{Digest, Sha256};
use std::time::Duration;
use sudriter_cert::{MAX_BYTES, checkpoint_steps, read_checkpoint_steps};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) struct Decisions {
    pub(super) steps: Vec<u8>,
    raw: u32,
    charged: u32,
    fingerprint: [u8; 16],
}

// A reference addresses just the stripped opcodes. Keep the length, SDT
// limits and original fingerprint independent of the page and of node IDs.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub(super) struct Reference {
    pub page: u32,
    pub offset: u32,
    pub len: u32,
    raw: u32,
    charged: u32,
    fingerprint: [u8; 16],
}

impl Reference {
    pub fn new(page: u32, offset: usize, d: &Decisions) -> Self {
        Self {
            page,
            offset: offset as u32,
            len: d.steps.len() as u32,
            raw: d.raw,
            charged: d.charged,
            fingerprint: d.fingerprint,
        }
    }

    pub fn get<'a>(&self, bytes: &'a [u8]) -> Result<&'a [u8]> {
        let start = self.offset as usize;
        let end = start.saturating_add(self.len as usize);
        ensure!(
            self.len != 0
                && end <= bytes.len()
                && self.len as usize + 24 <= self.charged as usize
                && self.charged as usize <= MAX_BYTES
                && (self.len as usize + 37..=MAX_BYTES).contains(&(self.raw as usize)),
            "bad proof page range or lengths"
        );
        Ok(&bytes[start..end])
    }

    pub fn summary(&self, bytes: &[u8]) -> Result<Summary> {
        Summary::local(&read_checkpoint_steps(self.get(bytes)?)?, self.raw as usize)
    }

    pub fn expand(&self, bytes: &[u8], t: &TensorF2, r: usize) -> Result<Step> {
        let steps = self.get(bytes)?;
        reconstruct(steps, self.raw as usize, self.fingerprint, t, r)
    }
}

fn fingerprint(bytes: &[u8]) -> [u8; 16] {
    Sha256::digest(bytes)[..16].try_into().unwrap()
}

fn strip(p: &mut Step) {
    match p {
        Step::Labels(v) | Step::Four(v) => v.clear(),
        Step::Restricted(xs, v) => {
            v.clear();
            for (_, _, child) in xs {
                strip(child);
            }
        }
        Step::Swap(_, child) | Step::Project(_, _, child) => strip(child),
        Step::Cover(_, _, children) => children.iter_mut().for_each(strip),
        _ => (),
    }
}

// The worker already decoded the frame to preflight the SDT. Compact it
// there so the coordinator never retains the partition trace per node.
pub(super) fn prepare(mut step: Step, raw: usize, z: Vec<u8>) -> Result<Recipe> {
    if !matches!(
        step,
        Step::Labels(_)
            | Step::Four(_)
            | Step::Restricted(..)
            | Step::Cover(..)
            | Step::Swap(..)
            | Step::Project(..)
    ) {
        return Ok(Recipe::Local(z));
    }
    let full = checkpoint_steps(&step)?;
    strip(&mut step);
    let steps = checkpoint_steps(&step)?;
    if steps.len() + 24 < z.len() && steps.len() < full.len() {
        return Ok(Recipe::Decisions(Decisions {
            steps,
            raw: raw as u32,
            charged: z.len() as u32,
            fingerprint: fingerprint(&full),
        }));
    }
    Ok(Recipe::Local(z))
}

impl Decisions {
    // Only the old accounting used the entire transport frame as a reservation.
    pub(super) fn old_charge(&self) -> usize {
        self.charged as usize
    }
    pub(super) fn charge(&self) -> usize {
        self.steps.len() + 24
    }
    pub(super) fn size(&self) -> usize {
        self.raw as usize
    }
    pub(super) fn check(&self) -> Result<()> {
        ensure!(
            self.charge() <= self.old_charge()
                && self.old_charge() <= MAX_BYTES
                && (self.steps.len() + 37..=MAX_BYTES).contains(&self.size()),
            "bad saved proof sizes"
        );
        Ok(())
    }
    pub(super) fn steps(&self) -> Result<Step> {
        self.check()?;
        read_checkpoint_steps(&self.steps)
    }
    pub(super) fn expand(&self, t: &TensorF2, r: usize) -> Result<Step> {
        self.check()?;
        reconstruct(&self.steps, self.size(), self.fingerprint, t, r)
    }
}

fn reconstruct(
    steps: &[u8],
    size: usize,
    expected: [u8; 16],
    t: &TensorF2,
    r: usize,
) -> Result<Step> {
    let mut step = read_checkpoint_steps(steps)?;
    let mut remaining = size - 37 - steps.len();
    fill(&mut step, t, r, &mut remaining)?;
    let bytes = checkpoint_steps(&step)?;
    ensure!(
        bytes.len() + 37 == size && fingerprint(&bytes) == expected,
        "partition reconstruction differs from saved proof"
    );
    Ok(step)
}

fn trace(t: &TensorF2, r: usize, deny: &[Vec<u32>; 2], left: &mut usize) -> Result<Vec<u8>> {
    // One interval byte represents at most 192 visits. Limit regeneration
    // even for an inconsistent checkpoint. No work updates search counters.
    let budget = Budget::new(left.saturating_mul(192), Duration::from_secs(60));
    let state = NodeState::new(t.clone(), r);
    let RuleOutcome::Excluded(trace) = rules::labels_2a::decide_in(&state, &budget, deny) else {
        anyhow::bail!("saved partition could not be reconstructed");
    };
    ensure!(
        trace.len() <= *left,
        "reconstructed trace exceeds saved size"
    );
    *left -= trace.len();
    Ok(trace)
}

fn fill(step: &mut Step, t: &TensorF2, r: usize, left: &mut usize) -> Result<()> {
    match step {
        Step::Labels(v) | Step::Four(v) => *v = trace(t, r, &[vec![], vec![]], left)?,
        Step::Restricted(bans, v) => {
            ensure!(r > 0, "zero cap for restriction");
            let mut deny = [vec![], vec![]];
            for (axis, x, p) in bans {
                let a = *axis as usize;
                ensure!(
                    a < 2 && t.dims[a] > 1 && valid(*x, t.dims[a]),
                    "invalid restriction"
                );
                deny[a].push(*x);
                fill(p, &t.quotient(a, *x), r - 1, left)?;
            }
            *v = trace(t, r, &deny, left)?;
        }
        Step::Cover(axis, h, children) => {
            let a = *axis as usize;
            ensure!(
                r > 0 && a < 3 && (2..=11).contains(&t.dims[a]) && valid(*h, t.dims[a]),
                "invalid saved cover"
            );
            let xs = directions(t.dims[a], *h);
            ensure!(xs.len() == children.len(), "incomplete saved cover");
            for (p, x) in children.iter_mut().zip(xs) {
                fill(p, &t.quotient(a, x), r - 1, left)?;
            }
        }
        Step::Project(axis, rows, p) => {
            let a = *axis as usize;
            ensure!(
                a < 3
                    && !rows.is_empty()
                    && rows.len() < t.dims[a]
                    && rows.iter().all(|&x| valid(x, t.dims[a])),
                "invalid saved projection"
            );
            fill(p, &t.map(a, rows), r, left)?;
        }
        Step::Swap(axis, p) => {
            ensure!(*axis < 2, "invalid saved swap");
            let mut order = [0, 1, 2];
            order.swap(2, *axis as usize);
            fill(p, &t.permute(order), r, left)?;
        }
        _ => (),
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stored_decisions_rebuild_the_same_restricted_proof_and_reject_changes() {
        let mut t = TensorF2::zero([2; 3]);
        for term in [[1, 1, 2], [1, 2, 1], [2, 1, 1]] {
            t.add(term);
        }
        let mut state = NodeState::new(t.clone(), 2);
        let b = Budget::new(8192, Duration::from_secs(5));
        let RuleOutcome::Excluded(p) = dispatch(
            &rules::restricted_rq::RestrictedRQ,
            &mut state,
            EventMask::ROOT,
            &b,
        ) else {
            panic!("missing restriction")
        };
        let mut node = Node::new(t.clone(), 2);
        node.phase = Phase::Refuted(Recipe::local(&t, 2, &p).unwrap());
        let charge = node.bytes();
        let Phase::Refuted(Recipe::Decisions(mut d)) = node.phase else {
            panic!("expected a compact recipe")
        };
        assert!(d.charge() < d.old_charge());
        let pending = Node::new(t.clone(), 2);
        assert_eq!(
            charge,
            pending.bytes() - pending.witness_reserve() + d.charge() - (OPEN_BYTES - CLOSED_BYTES)
        );
        let Step::Restricted(xs, trace) = d.steps().unwrap() else {
            panic!()
        };
        assert!(trace.is_empty() && !xs.is_empty());
        let proof = d.expand(&t, 2).unwrap();
        assert_eq!(proof, p);
        sudriter_cert::verify(&t, 2, &proof).unwrap();
        d.fingerprint[0] ^= 1;
        assert!(d.expand(&t, 2).is_err());
        d.raw = 0;
        assert!(d.steps().is_err());
    }
}
