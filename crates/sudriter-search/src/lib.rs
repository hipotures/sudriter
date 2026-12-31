//! CPU reduction and construction share only validated positive witnesses
//! and search hints. Proof rules never assume a particular decomposition.
mod bridge;
#[cfg(feature = "cuda")]
pub mod cuda;
mod exchange;
mod large;
mod rng;
#[cfg(any(feature = "cuda", test))]
mod seeds;
pub use large::{Decision, WideRequest};
pub mod walk;
use anyhow::Result;
use std::{
    sync::{
        Mutex,
        atomic::{AtomicBool, AtomicU64, Ordering::Relaxed},
    },
    time::{Duration, Instant},
};
use sudriter_core::{rules::lift::lift, *};
use walk::{WalkParams, Walker};

#[derive(Default)]
pub struct Activity {
    pub frontier: frontier::FrontierState,
    bridge: bridge::Bridge,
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
    /// Strictly decreasing verified bounds. Recorded only on improvements,
    /// never on individual flips.
    pub descent: Mutex<Vec<(Instant, usize)>>,
}
impl Activity {
    pub fn with_walk_salt(walk_salt: u64) -> Self {
        Self {
            walk_salt,
            ..Self::default()
        }
    }
    pub fn best_model(&self) -> Option<Vec<Term>> {
        self.incumbent.lock().unwrap().clone()
    }

    // Only call after entrywise verification. The lock orders concurrent
    // improvements from the host and the device across boundary restarts.
    fn publish(&self, v: &[Term]) {
        let mut current = self.incumbent.lock().unwrap();
        if current.as_ref().is_some_and(|w| w.len() <= v.len()) {
            return;
        }
        let mut history = self.descent.lock().unwrap();
        if current.is_some() {
            history.push((Instant::now(), v.len()));
        }
        *current = Some(v.to_vec());
        self.best
            .store(v.len() as u64, std::sync::atomic::Ordering::Release);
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
        first
    }
}
pub trait ConstructiveBackend: Sync {
    fn device(&self) -> Option<&str> {
        None
    }
    fn search(&self, request: Request<'_>) -> Result<Option<Vec<Term>>>;
    fn search_wide(&self, _request: WideRequest<'_>) -> Result<Vec<wide::Term>> {
        anyhow::bail!("this backend does not implement wide coordinate words")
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
    // Both backends return candidates to the same host-side bridge. A
    // quotient alone never establishes an upper bound on the parent.
    fn recover(&self, req: &Request<'_>, mut terms: Vec<Term>) -> Option<Vec<Term>> {
        match *self {
            Self::Full => Some(terms),
            Self::Residual(term) => {
                terms.push(term);
                Some(terms)
            }
            Self::Quotient(x) if terms.len() < req.target => {
                req.activity.lifts.fetch_add(1, Relaxed);
                let (model, k) = lift(req.input, x, &terms, req.target, &req.budget.limited(256))?;
                if k <= 32 {
                    req.activity.histogram[k.min(31)].fetch_add(1, Relaxed);
                }
                model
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
        let term = base[(k / 8) % base.len()];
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
                        let incumbent = (k % 8 == 6).then(|| req.activity.best_model()).flatten();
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
                            if done.load(Relaxed) || req.budget.expired() {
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
    pub fn run(&self, t: &TensorF2, r: usize, seed: Option<&[Term]>) -> Result<RuleOutcome> {
        use std::sync::atomic::Ordering::{AcqRel, Acquire, Release};
        let stop = &self.budget.stop;
        let result = Mutex::new(RuleOutcome::Open);
        let gpu = self.backend.device().is_some();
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
            let answer = self.backend.search(Request {
                input: t,
                target: r,
                seed,
                workers: self.workers.max(1),
                budget,
                plateau: Duration::ZERO,
                activity: self.activity,
            });
            exchange.online.store(false, Release);
            if let Some(w) = answer.inspect_err(|_| stop.store(true, Release))? {
                accept(RuleOutcome::Model(w))?;
            }
            Ok(())
        };
        if gpu {
            self.activity.bridge.begin()
        }
        let outcome = std::thread::scope(|scope| -> Result<()> {
            let handle = if gpu || self.workers > 0 {
                Some(scope.spawn(|| walk(self.budget.clone())))
            } else {
                // CPU-only, one compute lane. CUDA never takes this branch.
                let mut first = self.budget.clone();
                first.until = first.until.min(Instant::now() + Duration::from_millis(5));
                walk(first)?;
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
            if let Some(worker) = handle {
                worker
                    .join()
                    .map_err(|_| anyhow::anyhow!("constructive worker panicked"))??;
            } else if !self.budget.expired() {
                walk(self.budget.clone())?;
            }
            proof
        });
        if gpu {
            self.activity.bridge.end()
        }
        outcome?;
        let outcome = result.into_inner().unwrap();
        // An improvement may have crossed the channel as the budget expired.
        // Never save a rank checkpoint at a boundary its own witness beats.
        if matches!(outcome, RuleOutcome::Open)
            && let Some(w) = self.activity.best_model()
            && w.len() <= r
            && check_entries(t, &w)
        {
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
        let req = Request {
            input: t,
            target: t.ranks().into_iter().max().unwrap(),
            seed,
            workers: self.workers.max(1),
            budget: self.budget.clone(),
            plateau,
            activity: self.activity,
        };
        Ok(self
            .backend
            .search(req)?
            .filter(|v| check_entries(t, v))
            .unwrap_or_else(|| t.terms()))
    }
}
