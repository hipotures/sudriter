//! CPU reduction and construction share only validated positive witnesses
//! and search hints. Proof rules never assume a particular decomposition.
pub mod analysis;
mod bridge;
#[cfg(feature = "cuda")]
pub mod cuda;
mod exchange;
mod large;
mod rng;
#[cfg(any(feature = "cuda", test))]
mod sat_lns;
#[cfg(any(feature = "cuda", test))]
mod seeds;
pub use large::{Decision, WideRequest};
pub mod walk;
use anyhow::{Result, ensure};
use std::{
    sync::{
        Mutex,
        atomic::{
            AtomicBool, AtomicU64,
            Ordering::{AcqRel, Acquire, Relaxed, Release},
        },
    },
    time::{Duration, Instant},
};
use sudriter_core::*;
use walk::{WalkParams, Walker};

const MAX_TIES: usize = 16;

pub(crate) fn sym_diff_sorted(a: &[Term], b: &[Term]) -> usize {
    let (mut i, mut j, mut diff) = (0, 0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => {
                diff += 1;
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                diff += 1;
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                i += 1;
                j += 1;
            }
        }
    }
    diff + (a.len() - i) + (b.len() - j)
}

#[derive(Default)]
pub struct Activity {
    pub analysis: Option<analysis::Guide>,
    pub frontier: frontier::FrontierState,
    bridge: bridge::Bridge,
    running: AtomicBool,
    // Independent restarts must not replay the same deterministic walks.
    walk_salt: u64,
    // Sample the engines independently. A CUDA batch must never look like
    // transient CPU work between updates of a total and a device counter.
    pub cpu_flips: AtomicU64,
    pub gpu_flips: AtomicU64,
    pub gpu_batches: AtomicU64,
    pub gpu_ns: AtomicU64,
    pub lifts: AtomicU64,
    pub residuals: AtomicU64,
    pub quotients: AtomicU64,
    pub full: AtomicU64,
    pub histogram: [AtomicU64; 32],
    pub best: AtomicU64,
    // Per input. Only constructive workers may read this witness.
    incumbent: Mutex<Option<Vec<Term>>>,
    // Diverse verified equal-length witnesses at `incumbent.len()`.
    // Lock order is always `incumbent` -> `ties`.
    ties: Mutex<Vec<Vec<Term>>>,
    /// Strictly decreasing verified bounds. Recorded only on improvements,
    /// never on individual flips.
    pub descent: Mutex<Vec<(Instant, usize)>>,
}
// A generation owns both bridge endpoints until its scoped workers have
// joined. Reusing the activity concurrently would also reuse quotient IDs.
struct Generation<'a> {
    activity: &'a Activity,
    bridge: bool,
}
impl Drop for Generation<'_> {
    fn drop(&mut self) {
        if self.bridge {
            self.activity.bridge.end();
        }
        self.activity.running.store(false, Release);
    }
}
impl Activity {
    fn enter(&self, bridge: bool) -> Result<Generation<'_>> {
        ensure!(
            self.running
                .compare_exchange(false, true, AcqRel, Acquire)
                .is_ok(),
            "search activity already in use"
        );
        if bridge {
            self.bridge.begin();
        }
        Ok(Generation {
            activity: self,
            bridge,
        })
    }
    pub fn with_walk_salt(walk_salt: u64) -> Self {
        Self {
            walk_salt,
            ..Self::default()
        }
    }
    pub fn best_model(&self) -> Option<Vec<Term>> {
        self.incumbent.lock().unwrap().clone()
    }

    pub fn tie_models(&self) -> Vec<Vec<Term>> {
        let _current = self.incumbent.lock().unwrap();
        self.ties.lock().unwrap().clone()
    }

    // Only call after entrywise verification. The lock orders concurrent
    // improvements and diverse equal-length ties from the host and device.
    fn publish(&self, v: &[Term]) {
        let mut current = self.incumbent.lock().unwrap();
        if let Some(w) = current.as_ref() {
            if w.len() < v.len() {
                return;
            }
            if w.len() == v.len() {
                let mut sorted = v.to_vec();
                sorted.sort_unstable();
                let min_sym = if v.len() >= 8 { 8 } else { 4.min(v.len()) };
                let mut ties = self.ties.lock().unwrap();
                if !ties
                    .iter()
                    .any(|prev| prev == &sorted || sym_diff_sorted(prev, &sorted) < min_sym)
                {
                    if ties.len() >= MAX_TIES {
                        ties.remove(0);
                    }
                    ties.push(sorted);
                }
                return;
            }
        }
        let mut history = self.descent.lock().unwrap();
        if current.is_some() {
            history.push((Instant::now(), v.len()));
        }
        drop(history);
        if let Some(guide) = &self.analysis {
            guide.observe(v);
        }
        let mut sorted = v.to_vec();
        sorted.sort_unstable();
        *current = Some(v.to_vec());
        *self.ties.lock().unwrap() = vec![sorted];
        self.best.store(v.len() as u64, Release);
    }
}
pub struct Request<'a> {
    pub input: &'a TensorF2,
    pub target: usize,
    pub seed: Option<&'a [Term]>,
    pub workers: usize,
    pub budget: Budget,
    pub plateau: Duration,
    pub activity: &'a Activity,
}
impl Request<'_> {
    fn start(&self) -> Vec<Term> {
        let first = self
            .seed
            .filter(|w| check_entries(self.input, w))
            .map_or_else(|| self.input.terms(), |w| w.to_vec());
        self.activity.publish(&first);
        if self.activity.best.load(Acquire) < first.len() as u64
            && let Some(best) = self.activity.best_model()
            && check_entries(self.input, &best)
        {
            return best;
        }
        first
    }
}
pub trait ConstructiveBackend: Sync {
    fn enabled(&self) -> bool {
        true
    }
    fn device(&self) -> Option<&str> {
        None
    }
    fn search(&self, request: Request<'_>) -> Result<Option<Vec<Term>>>;
    fn search_wide(&self, _request: WideRequest<'_>) -> Result<Vec<wide::Term>> {
        anyhow::bail!("this backend does not implement wide coordinate words")
    }
}
/// Disables constructive flip walks completely.
pub struct Disabled;
impl ConstructiveBackend for Disabled {
    fn enabled(&self) -> bool {
        false
    }
    fn search(&self, _request: Request<'_>) -> Result<Option<Vec<Term>>> {
        Ok(None)
    }
    fn search_wide(&self, request: WideRequest<'_>) -> Result<Vec<wide::Term>> {
        Ok(request.seed.to_vec())
    }
}
pub struct Cpu;
struct Random(u64);
impl Random {
    fn pick(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 as usize) % n
    }
}

fn seed(t: &TensorF2, axis: usize, rng: &mut Random) -> Vec<Term> {
    let u = t.permute([axis, (axis + 1) % 3, (axis + 2) % 3]);
    let [a, b, _] = u.dims;
    let mut xs = (0..a).map(|i| 1u32 << i).collect::<Vec<_>>();
    let mut mats = u.bits.chunks(b).map(|v| v.to_vec()).collect::<Vec<_>>();
    for _ in 0..3 * a {
        let (i, j) = (rng.pick(a), rng.pick(a));
        if i != j {
            xs[i] ^= xs[j];
            let [dst, src] = mats.get_disjoint_mut([j, i]).unwrap();
            for (v, w) in dst.iter_mut().zip(src) {
                *v ^= *w
            }
        }
    }
    let mut out = vec![];
    for (x, mut rows) in xs.into_iter().zip(mats) {
        while let Some(&v) = rows.iter().find(|&&r| r != 0) {
            let mut y = 0;
            let bit = 1 << v.trailing_zeros();
            for (i, r) in rows.iter_mut().enumerate() {
                if *r & bit != 0 {
                    *r ^= v;
                    y |= 1 << i
                }
            }
            let mut w = [x, y, v];
            w.rotate_right(axis);
            out.push(w)
        }
    }
    out
}

/// Never accept a model solely on a successful walk or backend flag.
pub fn check_entries(t: &TensorF2, v: &[Term]) -> bool {
    if !t.verified(v) {
        return false;
    }
    let [a, b, c] = t.dims;
    (0..a).all(|i| {
        (0..b).all(|j| {
            (0..c).all(|k| {
                let actual = v
                    .iter()
                    .fold(0, |p, w| p ^ ((w[0] >> i) & (w[1] >> j) & (w[2] >> k) & 1));
                actual == ((t.bits[i * b + j] >> k) & 1)
            })
        })
    })
}
#[derive(Clone, Copy)]
enum Job {
    Full,
    Residual(Term),
    Quotient(u32),
}
impl Job {
    // Restrict the verified incumbent with the very same map as the tensor.
    // This is a constructive seed only. It never restricts the proof tree.
    fn projected(x: u32, base: &[Term]) -> Vec<Term> {
        let p = 1u32 << x.trailing_zeros();
        base.iter()
            .filter_map(|&[a, b, c]| {
                let a = if a & p != 0 { a ^ x } else { a };
                let u = (a & (p - 1)) | ((a >> 1) & !(p - 1));
                (u != 0).then_some([u, b, c])
            })
            .collect()
    }
    // Sample one bounded fiber chunk. Only a reconstructed parent can
    // improve the incumbent. The persistent frontier handles longer lifts.
    fn recover(&self, req: &Request<'_>, mut terms: Vec<Term>) -> Option<Vec<Term>> {
        match *self {
            Self::Full => Some(terms),
            Self::Residual(term) => {
                terms.push(term);
                Some(terms)
            }
            Self::Quotient(x) if terms.len() < req.target => {
                let chunk = frontier::lift_chunk(
                    req.input,
                    0,
                    x,
                    &terms,
                    req.target,
                    0,
                    &req.budget.limited(256),
                );
                if chunk.residual != usize::MAX {
                    req.activity.lifts.fetch_add(1, Relaxed);
                    req.activity.histogram[chunk.residual.min(31)].fetch_add(1, Relaxed);
                }
                chunk.model
            }
            _ => None,
        }
    }
}
fn task(t: &TensorF2, k: usize, base: &[Term], r: usize, act: &Activity) -> (Job, TensorF2, usize) {
    if k % 8 == 6 && r > 1 && t.dims[0] > 1 {
        act.quotients.fetch_add(1, Relaxed);
        let pass = k / 8;
        // Alternate coordinate and incumbent directions. The latter kill
        // at least one summand, including in a dense input basis.
        let x = if pass.is_multiple_of(2) && !base.is_empty() {
            base[(pass / 2) % base.len()][0]
        } else {
            1 << ((pass / 2) % t.dims[0])
        };
        return (Job::Quotient(x), t.quotient(0, x), r - 1);
    }
    if k % 8 == 7 && r > 1 && !base.is_empty() {
        act.residuals.fetch_add(1, Relaxed);
        let index = act
            .analysis
            .as_ref()
            .and_then(|guide| guide.residual(base, &mut rng::Rng::new(act.walk_salt ^ k as u64)))
            .unwrap_or_else(|| (k / 8) % base.len());
        let term = base[index];
        let mut sub = t.clone();
        sub.add(term);
        return (Job::Residual(term), sub, r - 1);
    }
    act.full.fetch_add(1, Relaxed);
    (Job::Full, t.clone(), r)
}
fn allowed(w: &[Term], b: &Budget) -> bool {
    let masks = b.stats.masks.each_ref().map(|x| x.load(Relaxed));
    w.iter()
        .all(|v| (0..3).all(|a| v[a] > 64 || v[a] == 0 || masks[a] >> (v[a] - 1) & 1 == 0))
}
impl ConstructiveBackend for Cpu {
    fn search_wide(&self, request: WideRequest<'_>) -> Result<Vec<wide::Term>> {
        request.cpu()
    }
    fn search(&self, req: Request<'_>) -> Result<Option<Vec<Term>>> {
        let t = req.input;
        let start = Instant::now();
        let first = req.start();
        let best = Mutex::new((first.clone(), start));
        let done = AtomicBool::new(first.len() <= req.target);
        std::thread::scope(|scope| {
            for worker in 0..req.workers {
                let req = &req;
                let best = &best;
                let done = &done;
                let first = &first;
                scope.spawn(move || {
                    if let Some(&cpu) = req.budget.walk_cpus.iter().rev().nth(worker) {
                        bitops::affinity::pin_current_thread(cpu);
                    }
                    let mut k = worker;
                    while !req.budget.expired() && !done.load(Relaxed) {
                        if req.plateau != Duration::ZERO
                            && best.lock().unwrap().1.elapsed() >= req.plateau
                        {
                            break;
                        }
                        // Guided residuals must score the current decomposition,
                        // even after another worker has reduced the initial seed.
                        let use_latest = k % 8 == 6 || (k % 8 == 7 && req.activity.analysis.is_some());
                        let incumbent = use_latest.then(|| req.activity.best_model()).flatten();
                        let base = incumbent.as_deref().unwrap_or(first);
                        let (kind, job, target) = task(t, k, base, req.target, req.activity);
                        let salt = (0xa44b10u64
                            .wrapping_add(0x9e3779b97f4a7c15u64.wrapping_mul(k as u64 + 1))
                            ^ req.activity.walk_salt)
                            .max(1);
                        let init = if let Job::Quotient(x) = kind {
                            Job::projected(x, base)
                        } else if matches!(kind, Job::Full) && k % 5 == 0 {
                            req.activity.best_model().unwrap_or_else(|| first.clone())
                        } else {
                            seed(&job, k % 3, &mut Random(salt))
                        };
                        let products = init
                            .into_iter()
                            .map(|v| v.map(u128::from))
                            .collect::<Vec<_>>();
                        let mut w = Walker::from_terms(&products, salt);
                        let mut local = w.terms.clone();
                        let p = WalkParams {
                            plateau: [32, 128, 512, 2048, 8192][(k / 3) % 5],
                            slack: 2 + k % 4,
                            ..Default::default()
                        };
                        let mut seen = usize::MAX;
                        for i in 0..=[8, 32, 128][(k / 5) % 3] {
                            // Initialization can already have collapsed the
                            // seed. Check it before declining another batch.
                            if i != 0 && (done.load(Relaxed) || req.budget.expired()) {
                                break;
                            }
                            if i != 0 && local.len() > target && w.rank() >= 2 {
                                let before = w.stats.flips;
                                w.run(1024, &p, &mut local, target, |_| {});
                                req.activity
                                    .cpu_flips
                                    .fetch_add(w.stats.flips - before, Relaxed);
                            }
                            if local.len() < seen {
                                seen = local.len();
                                let v = local
                                    .iter()
                                    .map(|w| w.map(|x| x as u32))
                                    .collect::<Vec<_>>();
                                let candidate = kind.recover(req, v);
                                if let Some(v) = candidate
                                    && v.len() < (req.activity.best.load(Relaxed) as usize)
                                    && check_entries(t, &v)
                                {
                                    let mut current = best.lock().unwrap();
                                    if v.len() < current.0.len() {
                                        current.0 = v;
                                        current.1 = Instant::now();
                                        req.activity.publish(&current.0);
                                        if current.0.len() <= req.target {
                                            done.store(true, Relaxed)
                                        }
                                    }
                                }
                                // Support masks only prioritize restarts. A conflicting candidate
                                // never contributes a negative verdict.
                                if matches!(kind, Job::Full)
                                    && i >= 4
                                    && req.budget.stats.masks.iter().any(|m| m.load(Relaxed) != 0)
                                    && !allowed(
                                        &local
                                            .iter()
                                            .map(|w| w.map(|z| z as u32))
                                            .collect::<Vec<_>>(),
                                        &req.budget,
                                    )
                                {
                                    break;
                                }
                            }
                            if w.rank() < 2 || local.len() <= target {
                                break;
                            }
                        }
                        k += req.workers;
                    }
                });
            }
        });
        let w = best.into_inner().unwrap().0;
        Ok(check_entries(t, &w).then_some(w))
    }
}

#[test]
fn projected_seed_matches_every_pivot_including_the_top_bit() {
    let terms = [
        [1u32 << 31, 2, 4],
        [0x80000005, 1, 1],
        [9, 3, 7],
        [0x12345678, 2, 3],
    ];
    let mut t = TensorF2::zero([32, 2, 3]);
    for w in terms {
        t.add(w);
    }
    for i in 0..32 {
        for x in [1u32 << i, u32::MAX << i, 0x80000005] {
            let q = t.quotient(0, x);
            assert!(check_entries(&q, &Job::projected(x, &terms)));
        }
    }
}
pub struct Race<'a> {
    pub pool: &'a rayon::ThreadPool,
    pub backend: &'a dyn ConstructiveBackend,
    pub workers: usize,
    pub budget: Budget,
    pub activity: &'a Activity,
}
impl Race<'_> {
    // Cancel the other lane before the scope waits for it, including when
    // an accelerator or worker fails while the CPU queue is idle.
    fn constructive<T>(&self, f: impl FnOnce() -> Result<T>) -> Result<T> {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(f))
            .unwrap_or_else(|_| Err(anyhow::anyhow!("constructive worker panicked")))
            .inspect_err(|_| self.budget.stop.store(true, Release))
    }

    pub fn run(&self, t: &TensorF2, r: usize, seed: Option<&[Term]>) -> Result<RuleOutcome> {
        let stop = &self.budget.stop;
        let result = Mutex::new(RuleOutcome::Open);
        let gpu = self.backend.device().is_some();
        let flips = self.backend.enabled();
        let _generation = self.activity.enter(gpu)?;
        let accept = |p: RuleOutcome| -> Result<()> {
            match &p {
                RuleOutcome::Open => return Ok(()),
                RuleOutcome::Model(w) if w.len() > r || !check_entries(t, w) => return Ok(()),
                RuleOutcome::Model(w) => self.activity.publish(w),
                RuleOutcome::Excluded(p) => self.pool.install(|| sudriter_cert::verify(t, r, p))?,
            }
            if stop.compare_exchange(false, true, AcqRel, Acquire).is_ok() {
                *result.lock().unwrap() = p;
            }
            Ok(())
        };
        let exchange = exchange::Exchange {
            input: t,
            target: r,
            activity: self.activity,
            accept: &accept,
            cursor: Default::default(),
            online: AtomicBool::new(gpu),
        };
        let walk = |budget: Budget| -> Result<()> {
            if gpu && let Some(&cpu) = budget.walk_cpus.get(self.pool.current_num_threads()) {
                bitops::affinity::pin_current_thread(cpu);
            }
            let result = self.constructive(|| {
                let mut next = None;
                loop {
                    let Some(w) = self.backend.search(Request {
                        input: t,
                        target: r,
                        seed: next.as_deref().or(seed),
                        workers: self.workers.max(1),
                        budget: budget.clone(),
                        plateau: Duration::ZERO,
                        activity: self.activity,
                    })?
                    else {
                        // The backend explicitly has no work.
                        break;
                    };
                    if w.len() <= r {
                        return accept(RuleOutcome::Model(w));
                    }
                    if !check_entries(t, &w) {
                        break;
                    }
                    self.activity.publish(&w);
                    if budget.expired() {
                        break;
                    }
                    next = self.activity.best_model();
                }
                Ok(())
            });
            exchange.online.store(false, Release);
            result
        };
        std::thread::scope(|scope| -> Result<()> {
            let handle = if flips && (gpu || self.workers > 0) {
                Some(scope.spawn(|| walk(self.budget.clone())))
            } else if flips {
                // CPU-only, one compute lane. CUDA never takes this branch.
                let mut first = self.budget.clone();
                first.until = first.until.min(Instant::now() + Duration::from_millis(5));
                walk(first)?;
                None
            } else {
                exchange.online.store(false, Release);
                None
            };
            let proof = if !self.budget.expired() {
                self.activity
                    .frontier
                    .run(t, r, &self.budget, self.pool, &exchange, seed)
                    .inspect_err(|_| stop.store(true, Release))
            } else {
                Ok(())
            };
            if self.activity.frontier.metrics().reclaim_stalled {
                stop.store(true, Release);
            }
            if let Some(worker) = handle {
                worker
                    .join()
                    .map_err(|_| anyhow::anyhow!("constructive worker panicked"))??;
            } else if flips && !self.budget.expired() {
                walk(self.budget.clone())?;
            }
            proof
        })?;
        let outcome = result.into_inner().unwrap();
        // A better model may have crossed the channel just as the first
        // model won. Reconcile all verified improvements after joining.
        if let Some(w) = self.activity.best_model()
            && w.len() <= r
            && check_entries(t, &w)
        {
            ensure!(
                !matches!(outcome, RuleOutcome::Excluded(_)),
                "conflicting decomposition and proof"
            );
            stop.store(true, Release);
            self.activity.frontier.take_snapshot();
            return Ok(RuleOutcome::Model(w));
        }
        Ok(outcome)
    }
    pub fn warmup(
        &self,
        t: &TensorF2,
        seed: Option<&[Term]>,
        plateau: Duration,
    ) -> Result<Vec<Term>> {
        let _generation = self.activity.enter(false)?;
        let req = Request {
            input: t,
            target: t.ranks().into_iter().max().unwrap(),
            seed,
            workers: self.workers.max(1),
            budget: self.budget.clone(),
            plateau,
            activity: self.activity,
        };
        let first = req.start();
        if self.backend.enabled()
            && first.len() > req.target
            && !req.budget.expired()
            && let Some(w) = self.backend.search(req)?
            && w.len() < first.len()
            && check_entries(t, &w)
        {
            self.activity.publish(&w);
        }
        Ok(self
            .activity
            .best_model()
            .filter(|v| v.len() < first.len() && check_entries(t, v))
            .unwrap_or(first))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_lane_continues_from_a_partial_model_after_open() -> Result<()> {
        // Every nonzero slice in the three-dimensional support has rank
        // two. Even the best basis of slices therefore needs six terms,
        // so the bounded pressure pass cannot preempt the partial walk.
        const MODEL: [Term; 4] = [[1; 3], [2; 3], [4; 3], [7; 3]];
        struct Partial(AtomicU64);
        impl ConstructiveBackend for Partial {
            fn search(&self, req: Request<'_>) -> Result<Option<Vec<Term>>> {
                let partial = [MODEL[0], MODEL[1], MODEL[2], [7, 1, 7], [7, 6, 7]];
                match self.0.fetch_add(1, Relaxed) {
                    0 => Ok(None), // yield the short first slice to the proof pass
                    1 => Ok(Some(partial.to_vec())),
                    _ => {
                        assert_eq!(req.seed, Some(partial.as_slice()));
                        Ok(Some(MODEL.to_vec()))
                    }
                }
            }
        }
        let mut t = TensorF2::zero([12; 3]);
        for term in MODEL {
            t.add(term);
        }
        assert!(t.terms().len() > MODEL.len() + 1);
        let backend = Partial(AtomicU64::new(0));
        let race = Race {
            pool: &rayon::ThreadPoolBuilder::new().num_threads(1).build()?,
            backend: &backend,
            workers: 0,
            budget: Budget::new(1024, Duration::from_secs(3)),
            activity: &Activity::default(),
        };
        frontier::testing::limit_to_root(&race.activity.frontier, &t, MODEL.len());
        let RuleOutcome::Model(w) = race.run(&t, MODEL.len(), Some(&t.terms()))? else {
            panic!("a partial model ended the one-lane search");
        };
        assert!(check_entries(&t, &w));
        assert!(race.activity.frontier.metrics().limited > 0);
        assert_eq!(backend.0.load(Relaxed), 3);
        assert_eq!(race.activity.best_model(), Some(w));
        Ok(())
    }

    #[test]
    fn wide_cover_solves_a_one_lane_boundary_before_fallback() -> Result<()> {
        struct YieldOnce(AtomicU64);
        impl ConstructiveBackend for YieldOnce {
            fn search(&self, _: Request<'_>) -> Result<Option<Vec<Term>>> {
                assert_eq!(self.0.fetch_add(1, Relaxed), 0);
                Ok(None)
            }
        }
        let mut t = TensorF2::zero([12; 3]);
        t.add([1, 7, 1]);
        let backend = YieldOnce(AtomicU64::new(0));
        let race = Race {
            pool: &rayon::ThreadPoolBuilder::new().num_threads(1).build()?,
            backend: &backend,
            workers: 0,
            budget: Budget::new(1024, Duration::from_secs(3)),
            activity: &Activity::default(),
        };
        let RuleOutcome::Model(w) = race.run(&t, 1, Some(&t.terms()))? else {
            panic!("wide cover did not lift a witness");
        };
        assert_eq!(w.len(), 1);
        assert!(check_entries(&t, &w));
        assert_eq!(backend.0.load(Relaxed), 1);
        assert!(race.activity.frontier.metrics().max_depth >= 1);
        assert_eq!(race.activity.best_model(), Some(w));
        Ok(())
    }

    #[test]
    fn cpu_recovery_accepts_long_quotient_models() {
        let t = TensorF2 {
            dims: [2, 1, 1],
            bits: vec![1, 1],
        };
        for n in [33, 65] {
            let req = Request {
                input: &t,
                target: n + 1,
                seed: None,
                workers: 1,
                budget: Budget::new(256, Duration::from_secs(3)),
                plateau: Duration::ZERO,
                activity: &Activity::default(),
            };
            let model = Job::Quotient(1).recover(&req, vec![[1, 1, 1]; n]).unwrap();
            assert!(check_entries(&t, &model));
            assert_eq!(model.len(), n + 1);
            assert_eq!(req.activity.lifts.load(Relaxed), 1);
        }
    }

    #[test]
    fn warmup_preserves_a_checked_seed_if_the_device_has_no_candidate() -> Result<()> {
        struct Empty(AtomicU64);
        impl ConstructiveBackend for Empty {
            fn device(&self) -> Option<&str> {
                Some("test accelerator")
            }
            fn search(&self, req: Request<'_>) -> Result<Option<Vec<Term>>> {
                assert!(!req.activity.bridge.active());
                self.0.fetch_add(1, Relaxed);
                Ok(None)
            }
        }
        let t = TensorF2 {
            dims: [2, 2, 1],
            bits: vec![1, 1, 1, 1],
        };
        let seed = [[1, 1, 1], [1, 2, 1], [2, 3, 1]];
        let backend = Empty(AtomicU64::new(0));
        let race = Race {
            pool: &rayon::ThreadPoolBuilder::new().num_threads(1).build()?,
            backend: &backend,
            workers: 1,
            budget: Budget::new(1024, Duration::from_secs(3)),
            activity: &Activity::default(),
        };
        assert_eq!(race.warmup(&t, Some(&seed), Duration::ZERO)?, seed);
        assert_eq!(backend.0.load(Relaxed), 1);
        assert_eq!(race.activity.cpu_flips.load(Relaxed), 0);
        let generation = race.activity.enter(true)?;
        assert!(race.warmup(&t, None, Duration::ZERO).is_err());
        assert!(race.activity.bridge.active());
        drop(generation);
        assert!(!race.activity.bridge.active());
        Ok(())
    }

    #[test]
    fn activity_publish_tracks_diverse_equal_length_ties_and_resets_on_drop() {
        let activity = Activity::default();
        let base: Vec<Term> = (0..10).map(|i| [1 << i, 1, i + 1]).collect();
        activity.publish(&base);
        assert_eq!(activity.best.load(Acquire), 10);
        assert_eq!(activity.tie_models().len(), 1);
        assert!(activity.descent.lock().unwrap().is_empty());

        // Reordered duplicate and 1-flip clone (sym_diff == 4 < 8) are skipped.
        let mut rev = base.clone();
        rev.reverse();
        activity.publish(&rev);
        let mut one_flip = base.clone();
        one_flip[0][1] = 2;
        one_flip[1][1] = 2;
        activity.publish(&one_flip);
        assert_eq!(activity.tie_models().len(), 1);

        // Distinct ties (sym_diff >= 8) accumulate up to MAX_TIES without touching descent.
        for k in 1..=(MAX_TIES + 3) {
            let mut tie = base.clone();
            for item in tie.iter_mut().take(4) {
                item[1] = k as u32 + 1;
            }
            activity.publish(&tie);
        }
        assert_eq!(activity.tie_models().len(), MAX_TIES);
        assert_eq!(activity.best_model().as_deref(), Some(base.as_slice()));
        assert!(activity.descent.lock().unwrap().is_empty());

        // A strictly shorter witness resets ties and records descent.
        let shorter = base[..9].to_vec();
        activity.publish(&shorter);
        assert_eq!(activity.best.load(Acquire), 9);
        assert_eq!(activity.tie_models(), vec![shorter.clone()]);
        assert_eq!(activity.descent.lock().unwrap().len(), 1);

        // Worse witnesses are ignored.
        activity.publish(&base);
        assert_eq!(activity.best.load(Acquire), 9);
        assert_eq!(activity.tie_models(), vec![shorter]);
    }

    #[test]
    fn disabled_backend_skips_walks_and_warmup() -> Result<()> {
        let mut t = TensorF2::zero([2, 2, 2]);
        for i in 0..2 {
            t.add([1 << i, 1 << i, 1 << i]);
        }
        let seed = t.terms();
        let activity = Activity::default();
        let race = Race {
            pool: &rayon::ThreadPoolBuilder::new().num_threads(2).build()?,
            backend: &Disabled,
            workers: 0,
            budget: Budget::new(1024, Duration::from_secs(3)),
            activity: &activity,
        };
        assert_eq!(race.warmup(&t, Some(&seed), Duration::from_secs(1))?, seed);
        assert!(matches!(
            race.run(&t, 1, Some(&seed))?,
            RuleOutcome::Excluded(_)
        ));
        assert_eq!(activity.cpu_flips.load(Relaxed), 0);
        assert_eq!(activity.gpu_flips.load(Relaxed), 0);
        assert!(!activity.bridge.active());
        Ok(())
    }
}
