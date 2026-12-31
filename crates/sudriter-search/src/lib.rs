//! Constructive portfolio and boundary race. The proof worker receives
//! only the problem and its own budgets. In particular it never reads a seed.
mod rng;
pub mod walk;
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
    pub flips: AtomicU64,
    pub lifts: AtomicU64,
    pub residuals: AtomicU64,
    pub quotients: AtomicU64,
    pub full: AtomicU64,
    pub histogram: [AtomicU64; 32],
    pub best: AtomicU64,
    /// Strictly decreasing verified bounds. Recorded only on improvements,
    /// never on individual flips.
    pub descent: Mutex<Vec<(Instant, usize)>>,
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
pub trait ConstructiveBackend: Sync {
    fn available(&self) -> bool;
    fn search(&self, request: Request<'_>) -> Option<Vec<Term>>;
}
pub struct CudaHook;
impl ConstructiveBackend for CudaHook {
    fn available(&self) -> bool {
        false
    }
    fn search(&self, _: Request<'_>) -> Option<Vec<Term>> {
        None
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
enum Job {
    Full,
    Residual(Term),
    Quotient(u32),
}
fn task(t: &TensorF2, k: usize, base: &[Term], r: usize, act: &Activity) -> (Job, TensorF2, usize) {
    if k % 8 == 6 && r > 1 && t.dims[0] > 1 {
        act.quotients.fetch_add(1, Relaxed);
        let x = 1 << ((k / 8) % t.dims[0]);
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
    fn available(&self) -> bool {
        true
    }
    fn search(&self, req: Request<'_>) -> Option<Vec<Term>> {
        let t = req.input;
        let start = Instant::now();
        let first = req
            .seed
            .filter(|w| check_entries(t, w))
            .map_or_else(|| t.terms(), |w| w.to_vec());
        let best = Mutex::new((first.clone(), start));
        req.activity.best.store(first.len() as u64, Relaxed);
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
                        let (kind, job, target) = task(t, k, first, req.target, req.activity);
                        let salt = 0xa44b10u64
                            .wrapping_add(0x9e3779b97f4a7c15u64.wrapping_mul(k as u64 + 1));
                        let init = if matches!(kind, Job::Full) && k % 5 == 0 {
                            best.lock().unwrap().0.clone()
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
                                    .flips
                                    .fetch_add(w.stats.flips - before, Relaxed);
                            }
                            if local.len() < seen {
                                seen = local.len();
                                let mut v = local
                                    .iter()
                                    .map(|w| w.map(|x| x as u32))
                                    .collect::<Vec<_>>();
                                let candidate = match kind {
                                    Job::Full => Some(v),
                                    Job::Residual(term) => {
                                        v.push(term);
                                        Some(v)
                                    }
                                    Job::Quotient(x) if v.len() <= target => {
                                        req.activity.lifts.fetch_add(1, Relaxed);
                                        if let Some((model, k)) =
                                            lift(t, x, &v, req.target, &req.budget.limited(256))
                                        {
                                            if k <= 32 {
                                                req.activity.histogram[k.min(31)]
                                                    .fetch_add(1, Relaxed);
                                            }
                                            model
                                        } else {
                                            None
                                        }
                                    }
                                    _ => None,
                                };
                                if let Some(v) = candidate
                                    && v.len() < (req.activity.best.load(Relaxed) as usize)
                                    && check_entries(t, &v)
                                {
                                    let mut current = best.lock().unwrap();
                                    if v.len() < current.0.len() {
                                        current.0 = v;
                                        current.1 = Instant::now();
                                        req.activity
                                            .descent
                                            .lock()
                                            .unwrap()
                                            .push((current.1, current.0.len()));
                                        req.activity.best.store(current.0.len() as u64, Relaxed);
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
        check_entries(t, &w).then_some(w)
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
    pub fn run(&self, t: &TensorF2, r: usize, seed: Option<&[Term]>) -> RuleOutcome {
        let stop = &self.budget.stop;
        let result = Mutex::new(RuleOutcome::Open);
        let accept = |p: RuleOutcome| {
            let valid = match &p {
                RuleOutcome::Open => false,
                RuleOutcome::Model(w) => w.len() <= r && check_entries(t, w),
                RuleOutcome::Excluded(_) => true,
            };
            if valid && stop.compare_exchange(false, true, Relaxed, Relaxed).is_ok() {
                *result.lock().unwrap() = p
            }
        };
        let reduce = || {
            let mut s = NodeState::new(t.clone(), r);
            let p = self.pool.install(|| rules::solve(&mut s, &self.budget));
            accept(p)
        };
        let walk = |budget: Budget| {
            let v = self.backend.search(Request {
                input: t,
                target: r,
                seed,
                workers: self.workers.max(1),
                budget,
                plateau: Duration::ZERO,
                activity: self.activity,
            });
            if let Some(w) = v {
                accept(RuleOutcome::Model(w))
            }
        };
        std::thread::scope(|scope| {
            if self.workers > 0 {
                scope.spawn(|| walk(self.budget.clone()));
            } else {
                // A single compute lane time-slices the two procedures.
                let mut first = self.budget.clone();
                first.until = first.until.min(Instant::now() + Duration::from_millis(5));
                walk(first);
            }
            if !self.budget.expired() {
                reduce()
            }
            if self.workers == 0 && !self.budget.expired() {
                walk(self.budget.clone());
            }
        });
        result.into_inner().unwrap()
    }
    pub fn warmup(&self, t: &TensorF2, seed: Option<&[Term]>, plateau: Duration) -> Vec<Term> {
        let req = Request {
            input: t,
            target: t.ranks().into_iter().max().unwrap(),
            seed,
            workers: self.workers.max(1),
            budget: self.budget.clone(),
            plateau,
            activity: self.activity,
        };
        self.backend
            .search(req)
            .filter(|v| check_entries(t, v))
            .unwrap_or_else(|| t.terms())
    }
}
