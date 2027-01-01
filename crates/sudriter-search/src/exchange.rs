//! Candidate validation and seed selection run on the CPU side of the
//! bridge. A GPU walker never takes a scheduler lock or drives the frontier.
use super::*;
use bridge::{DeviceTask, TaskKind};
use std::sync::atomic::{AtomicUsize, Ordering::Acquire};

pub(super) struct Exchange<'a> {
    pub accept: &'a (dyn Fn(RuleOutcome) -> Result<()> + Sync),
    pub input: &'a TensorF2,
    pub target: usize,
    pub activity: &'a Activity,
    pub online: AtomicBool,
    pub cursor: AtomicUsize,
}

impl Exchange<'_> {
    fn residual(&self, mut seed: Vec<Term>) -> bool {
        if seed.is_empty() || self.target == 0 {
            return false;
        }
        let index = self.cursor.fetch_add(1, Relaxed) % seed.len();
        let term = seed.swap_remove(index);
        let mut tensor = self.input.clone();
        tensor.add(term);
        self.activity.bridge.offer(DeviceTask {
            kind: TaskKind::Residual(term),
            tensor,
            seed,
            target: self.target - 1,
        })
    }
}
impl frontier::Exchange for Exchange<'_> {
    fn decide(&self, answer: RuleOutcome) -> Result<()> {
        (self.accept)(answer)
    }
    fn enabled(&self) -> bool {
        self.online.load(Acquire)
    }
    fn improved_seed(&self, shorter_than: usize) -> Option<Vec<Term>> {
        if (self.activity.best.load(Acquire) as usize) < shorter_than {
            self.activity.best_model()
        } else {
            None
        }
    }
    fn observe(&self, start: Instant, end: Instant, nodes: u64, rules: u64) {
        self.activity.mark_cpu(start, end, nodes, rules);
    }
    fn send(&self, id: usize, t: &TensorF2, cap: usize, seed: Vec<Term>) -> bool {
        if id == 0 {
            return self.residual(seed);
        }
        self.activity.bridge.offer(DeviceTask {
            tensor: t.clone(),
            seed,
            target: cap,
            kind: TaskKind::Quotient(id),
        })
    }
    fn receive(&self) -> Option<frontier::Incoming> {
        let mut posted = 0;
        let (kind, mut w) = self.activity.bridge.receive()?;
        match kind {
            TaskKind::Quotient(id) => {
                // Refactor an intermediate decomposition before applying
                // the quotient cap. The coordinator checks the exact tensor.
                #[cfg(feature = "cuda")]
                let w = crate::seeds::compress(w);
                return Some(frontier::Incoming {
                    id,
                    terms: w,
                    posted,
                });
            }
            TaskKind::Residual(term) => w.push(term),
            TaskKind::Root => (),
        }
        if !self.input.verified(&w) {
            return None;
        }
        // Exact refactorization of shared slices, without host-side flips.
        #[cfg(feature = "cuda")]
        {
            let simplified = crate::seeds::compress(w.clone());
            if simplified.len() < w.len() && self.input.verified(&simplified) {
                w = simplified;
                posted += u64::from(self.activity.bridge.offer(DeviceTask {
                    kind: TaskKind::Root,
                    tensor: self.input.clone(),
                    seed: w.clone(),
                    target: self.target,
                }));
            }
        }
        if w.len() < (self.activity.best.load(Acquire) as usize) && check_entries(self.input, &w) {
            self.activity.publish(&w);
        }
        if w.len() > self.target {
            posted += u64::from(self.residual(w.clone()));
        }
        Some(frontier::Incoming {
            id: 0,
            terms: w,
            posted,
        })
    }
    fn exclude(&self, masks: [Vec<u32>; 3]) {
        self.activity.bridge.ban(masks);
    }
    fn lift(&self, k: usize) {
        self.activity.lifts.fetch_add(1, Relaxed);
        if k != usize::MAX {
            self.activity.histogram[k.min(31)].fetch_add(1, Relaxed);
        }
    }
}
