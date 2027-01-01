//! Optional, bounded samples of narrow CPU rule inputs. A worker owns every
//! slot it updates. The coordinator only visits the buffers at pool barriers.
use super::{Budget, N, NAMES, NodeState, Rule, RuleId, RuleOutcome, TensorF2, apply_rule};
use rayon::ThreadPool;
use serde::Serialize;
use std::cell::{Cell, RefCell};
use std::time::Instant;

pub const PER_RULE: usize = 256;

thread_local! {
    // The disabled path reads a single native TLS flag. No lazy allocation,
    // destructor registration, random number generation or shared counters.
    static ACTIVE: Cell<bool> = const { Cell::new(false) };
    static WORKER: RefCell<Option<Box<Worker>>> = const { RefCell::new(None) };
}

#[inline(always)]
pub(crate) fn enabled() -> bool {
    ACTIVE.get()
}

#[derive(Serialize)]
pub struct Stream {
    pub worker: usize,
    pub rule: &'static str,
    pub calls: u64,
    pub samples: Vec<Sample>,
}

#[derive(Serialize)]
pub struct Sample {
    pub ordinal: u64,
    pub wall_ns: u64,
    pub elapsed_ns: u64,
    pub source: &'static str,
    pub target: usize,
    pub cap: usize,
    pub tensor: TensorF2,
    pub axes: [usize; 3],
    pub frontier_budget: bool,
    pub node_budget: usize,
    pub remaining_ns: u64,
    pub optimized: bool,
    pub outcome: &'static str,
    pub past_deadline: bool,
    pub cancelled: bool,
}

// SplitMix64 is private to the sampler. It cannot consume solver randomness.
struct Random(u64);
impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        x ^ (x >> 31)
    }
    fn unit(&mut self) -> f64 {
        // Open interval so neither logarithm receives a zero argument.
        ((self.next() >> 12) as f64 + 0.5) * (1.0 / (1u64 << 52) as f64)
    }
}

#[derive(Default)]
struct Reservoir {
    seen: u64,
    skip: u64,
    weight: f64,
    slots: Vec<Sample>,
}

impl Reservoir {
    // Algorithm L. After filling the reservoir, draw the number of calls
    // to skip in advance. Only admitted calls need random draws or a copy.
    fn admit(&mut self, limit: usize, rng: &mut Random) -> Option<usize> {
        self.seen += 1;
        if self.skip != 0 {
            self.skip -= 1;
            return None;
        }
        let slot = if self.seen <= limit as u64 {
            self.seen as usize - 1
        } else {
            ((rng.next() as u128 * limit as u128) >> 64) as usize
        };
        if self.seen >= limit as u64 {
            if self.seen == limit as u64 {
                self.weight = 1.0;
            }
            self.weight *= (rng.unit().ln() / limit as f64).exp();
            self.skip = (rng.unit().ln() / (-self.weight).ln_1p()) as u64;
        }
        Some(slot)
    }
}

struct Worker {
    epoch: Instant,
    target: usize,
    limit: usize,
    random: Random,
    streams: [Reservoir; N],
}

/// Install on an idle, dedicated proof pool. Stratification by worker gives
/// a hard bound even when one worker runs a disproportionate share of a rule.
pub fn install(pool: &ThreadPool, epoch: Instant, seed: u64) {
    let n = pool.current_num_threads();
    assert!(n <= PER_RULE);
    pool.broadcast(|ctx| {
        let i = ctx.index();
        let limit = PER_RULE / n + usize::from(i < PER_RULE % n);
        WORKER.set(Some(Box::new(Worker {
            epoch,
            target: 0,
            limit,
            random: Random(seed ^ i as u64),
            streams: std::array::from_fn(|_| Reservoir::default()),
        })));
        ACTIVE.set(true);
    });
}

/// A rank run can change target without starting a new process.
pub fn set_target(pool: &ThreadPool, target: usize) {
    pool.broadcast(|_| {
        WORKER.with_borrow_mut(|w| {
            if let Some(worker) = w {
                worker.target = target;
            }
        });
    });
}

pub fn drain(pool: &ThreadPool) -> Vec<Stream> {
    pool.broadcast(|ctx| {
        ACTIVE.set(false);
        WORKER.take().map(|worker| (ctx.index(), worker))
    })
    .into_iter()
    .flatten()
    .flat_map(|(worker, w)| {
        w.streams
            .into_iter()
            .enumerate()
            .filter_map(move |(i, mut r)| {
                if r.seen == 0 {
                    return None;
                }
                r.slots.sort_unstable_by_key(|s| s.ordinal);
                Some(Stream {
                    worker,
                    rule: NAMES[i],
                    calls: r.seen,
                    samples: r.slots,
                })
            })
    })
    .collect()
}

pub(crate) struct Ticket {
    rule: usize,
    slot: usize,
    ordinal: u64,
    start: Instant,
}

#[inline]
pub(crate) fn lift(s: &NodeState, b: &Budget, source: &'static str) -> Option<Ticket> {
    if enabled() {
        begin(RuleId::Lift, s, b, source)
    } else {
        None
    }
}

// Never retain a TLS borrow across the call. A nested dispatch or a Rayon
// join may run another application of this same rule on the same thread.
fn begin(id: RuleId, s: &NodeState, b: &Budget, source: &'static str) -> Option<Ticket> {
    WORKER.with_borrow_mut(|w| {
        let w = w.as_mut()?;
        let rule = id as usize;
        let r = &mut w.streams[rule];
        let slot = r.admit(w.limit, &mut w.random)?;
        let ordinal = r.seen;
        let sample = Sample {
            ordinal,
            wall_ns: 0,
            elapsed_ns: 0,
            source,
            target: w.target,
            cap: s.cap(),
            tensor: s.tensor().clone(),
            axes: b.axes,
            frontier_budget: b.frontier,
            node_budget: b.nodes,
            remaining_ns: 0,
            optimized: b.optimized,
            outcome: "Incomplete",
            past_deadline: false,
            cancelled: false,
        };
        if slot == r.slots.len() {
            r.slots.push(sample);
        } else {
            r.slots[slot] = sample;
        }
        // Exclude selection, cloning and any slot allocation from timing.
        let entry = &mut r.slots[slot];
        let start = Instant::now();
        entry.wall_ns = start.saturating_duration_since(w.epoch).as_nanos() as u64;
        entry.remaining_ns = b.until.saturating_duration_since(start).as_nanos() as u64;
        Some(Ticket {
            rule,
            slot,
            ordinal,
            start,
        })
    })
}

impl Ticket {
    pub(crate) fn finish(self, b: &Budget, outcome: &'static str) {
        let end = Instant::now();
        WORKER.with_borrow_mut(|w| {
            let Some(w) = w else { return };
            let entry = &mut w.streams[self.rule].slots[self.slot];
            if entry.ordinal != self.ordinal {
                return; // A later call already replaced this sample.
            }
            entry.elapsed_ns = end.duration_since(self.start).as_nanos() as u64;
            entry.outcome = outcome;
            entry.past_deadline = end >= b.until;
            use std::sync::atomic::Ordering::Relaxed;
            entry.cancelled = b.interrupted.load(Relaxed)
                || b.stop.load(Relaxed)
                || b.branch_stop.as_ref().is_some_and(|s| s.load(Relaxed));
        });
    }
}

#[inline(never)]
pub(super) fn observe(rule: &dyn Rule, state: &mut NodeState, b: &Budget) -> RuleOutcome {
    let ticket = begin(rule.id(), state, b, "dispatch");
    let result = apply_rule(rule, state, b);
    if let Some(ticket) = ticket {
        ticket.finish(
            b,
            match &result {
                RuleOutcome::Open => "Open",
                RuleOutcome::Excluded(_) => "Excluded",
                RuleOutcome::Model(_) => "Model",
            },
        );
    }
    result
}

#[cfg(test)]
#[path = "debug_samples/tests.rs"]
mod tests;
