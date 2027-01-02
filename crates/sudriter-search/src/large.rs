//! Word-width dispatch at the boundary. Device candidates must reconstruct
//! the original tensor before they can change the incumbent or stop the proof.
use super::*;
use anyhow::{Context, ensure};
use wide::Term as LargeTerm;

#[derive(Clone, Copy)]
pub struct WideRequest<'a> {
    pub input: &'a wide::Tensor,
    pub target: usize,
    pub seed: &'a [LargeTerm],
    pub workers: usize,
    pub budget: &'a Budget,
    pub plateau: Duration,
    pub activity: &'a Activity,
}
impl WideRequest<'_> {
    pub(crate) fn expired(&self, last: Instant) -> bool {
        self.budget.expired() || (!self.plateau.is_zero() && last.elapsed() >= self.plateau)
    }
    pub(crate) fn publish(&self, w: &[LargeTerm]) -> Result<()> {
        ensure!(wide::check_entries(self.input, w), "invalid wide candidate");
        let mut history = self.activity.descent.lock().unwrap();
        let prior = self.activity.best.load(Relaxed);
        if prior == 0 || prior as usize > w.len() {
            if prior > 0 {
                history.push((Instant::now(), w.len()));
            }
            if let Some(guide) = &self.activity.analysis {
                guide.observe(w);
            }
            self.activity.best.store(w.len() as u64, Release);
        }
        Ok(())
    }
    fn batches(
        &self,
        mut walker: Walker,
        params: &WalkParams,
        count: usize,
        best: &Mutex<(Vec<LargeTerm>, Instant)>,
        done: &AtomicBool,
    ) -> Result<()> {
        let mut local = walker.terms.clone();
        let mut seen = self.seed.len();
        for batch in 0..=count {
            // Settle the initial seed and each completed batch before the
            // next cancellation check, even when the last step hit the cap.
            if local.len() < seen {
                seen = local.len();
                let mut current = best.lock().unwrap();
                if local.len() < current.0.len() {
                    self.publish(&local)?;
                    *current = (local.clone(), Instant::now());
                    if local.len() <= self.target {
                        done.store(true, Relaxed);
                    }
                }
            }
            if batch == count
                || walker.rank() < 2
                || done.load(Relaxed)
                || self.budget.expired()
                || (!self.plateau.is_zero() && best.lock().unwrap().1.elapsed() >= self.plateau)
            {
                break;
            }
            let before = walker.stats.flips;
            walker.run(1024, params, &mut local, self.target, |_| {});
            self.activity
                .cpu_flips
                .fetch_add(walker.stats.flips - before, Relaxed);
        }
        Ok(())
    }
    pub(crate) fn cpu(&self) -> Result<Vec<LargeTerm>> {
        let best = Mutex::new((self.seed.to_vec(), Instant::now()));
        let done = AtomicBool::new(false);
        std::thread::scope(|scope| -> Result<()> {
            let mut workers = Vec::new();
            for worker in 0..self.workers {
                let best = &best;
                let done = &done;
                workers.push(scope.spawn(move || -> Result<()> {
                    if let Some(&cpu) = self.budget.walk_cpus.iter().rev().nth(worker) {
                        bitops::affinity::pin_current_thread(cpu);
                    }
                    let mut rng = super::rng::Rng::new(
                        self.activity.walk_salt ^ (worker as u64).wrapping_mul(0x9e3779b97f4a7c15),
                    );
                    loop {
                        let (mut local, last) = best.lock().unwrap().clone();
                        if local.len() <= self.target || self.expired(last) || done.load(Relaxed) {
                            break;
                        }
                        self.activity.full.fetch_add(1, Relaxed);
                        for j in 1..local.len() {
                            local.swap(j, rng.below(j + 1));
                        }
                        let walker = Walker::from_terms(&local, rng.next_u64());
                        let params = WalkParams {
                            plateau: 128 << rng.below(5),
                            slack: 2 + rng.below(5),
                            ..Default::default()
                        };
                        self.batches(walker, &params, 32, best, done)?;
                    }
                    Ok(())
                }));
            }
            for w in workers {
                w.join().unwrap()?;
            }
            Ok(())
        })?;
        Ok(best.into_inner().unwrap().0)
    }
}

fn narrow_seed(seed: &[LargeTerm]) -> Result<Vec<Term>> {
    seed.iter()
        .map(|w| {
            Ok([
                u32::try_from(w[0])?,
                u32::try_from(w[1])?,
                u32::try_from(w[2])?,
            ])
        })
        .collect()
}
fn expand(v: Vec<Term>) -> Vec<LargeTerm> {
    v.into_iter().map(|w| w.map(u128::from)).collect()
}
pub enum Decision {
    Model(Vec<LargeTerm>),
    Excluded(Step),
    Open(Vec<LargeTerm>),
}
impl Race<'_> {
    fn large_walk(
        &self,
        t: &wide::Tensor,
        target: usize,
        seed: &[LargeTerm],
        plateau: Duration,
    ) -> Result<Vec<LargeTerm>> {
        let req = WideRequest {
            input: t,
            target,
            seed,
            workers: self.workers.max(1),
            budget: &self.budget,
            plateau,
            activity: self.activity,
        };
        req.publish(seed)?;
        if !self.backend.enabled() || seed.len() <= target || self.budget.expired() {
            return Ok(seed.to_vec());
        }
        let result = self.backend.search_wide(req)?;
        ensure!(result.len() <= seed.len(), "wide model validation failed");
        // A backend may return its final batch without a progress callback.
        // Publish only after checking the original coordinates.
        req.publish(&result)?;
        Ok(result)
    }
    pub fn warmup_input(
        &self,
        t: &wide::Tensor,
        seed: &[LargeTerm],
        plateau: Duration,
    ) -> Result<Vec<LargeTerm>> {
        if let Some(small) = t.narrow() {
            return self
                .warmup(&small, Some(&narrow_seed(seed)?), plateau)
                .map(expand);
        }
        let _generation = self.activity.enter(false)?;
        self.large_walk(t, *t.ranks().iter().max().unwrap(), seed, plateau)
    }
    pub fn decide(&self, t: &wide::Tensor, r: usize, seed: &[LargeTerm]) -> Result<Decision> {
        ensure!(
            wide::check_entries(t, seed),
            "invalid initial decomposition"
        );
        if seed.len() <= r {
            return Ok(Decision::Model(seed.to_vec()));
        }
        if let Some(small) = t.narrow() {
            return Ok(match self.run(&small, r, Some(&narrow_seed(seed)?))? {
                RuleOutcome::Excluded(p) => Decision::Excluded(p),
                RuleOutcome::Model(w) => Decision::Model(expand(w)),
                RuleOutcome::Open => Decision::Open(
                    self.activity
                        .best_model()
                        .map(expand)
                        .filter(|v| v.len() < seed.len())
                        .unwrap_or_else(|| seed.to_vec()),
                ),
            });
        }
        let gpu = self.backend.device().is_some();
        let flips = self.backend.enabled();
        let _generation = self.activity.enter(gpu)?;
        let reduce = || {
            let start = Instant::now();
            let proof = self.pool.install(|| rules::solve_wide(t, r, &self.budget));
            let end = Instant::now();
            let calls = self
                .budget
                .stats
                .calls
                .iter()
                .map(|n| n.load(Relaxed))
                .sum();
            self.activity.mark_cpu(start, end, 1, calls);
            if proof.is_some() {
                self.budget.stop.store(true, Release);
            } else if !self.budget.expired() {
                let _ = self.budget.stats.reduction_open.set(Instant::now());
            }
            proof
        };
        let walk = || {
            self.constructive(|| {
                if gpu
                    && let Some(&cpu) = self.budget.walk_cpus.get(self.pool.current_num_threads())
                {
                    bitops::affinity::pin_current_thread(cpu);
                }
                let mut model = self.large_walk(t, r, seed, Duration::ZERO)?;
                while model.len() > r && !self.budget.expired() {
                    model = self.large_walk(t, r, &model, Duration::ZERO)?;
                }
                if model.len() <= r {
                    self.budget.stop.store(true, Release);
                }
                Ok(model)
            })
        };
        let (proof, model) = std::thread::scope(|s| -> Result<_> {
            if !flips {
                Ok((reduce(), seed.to_vec()))
            } else if gpu || self.workers > 0 {
                let worker = s.spawn(walk);
                let proof = reduce();
                Ok((proof, worker.join().ok().context("walk thread failed")??))
            } else {
                Ok((reduce(), walk()?))
            }
        })?;
        if let Some(p) = proof {
            ensure!(model.len() > r, "conflicting decomposition and proof");
            Ok(Decision::Excluded(p))
        } else if model.len() <= r {
            Ok(Decision::Model(model))
        } else {
            Ok(Decision::Open(model))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn last_wide_batch_can_hit_the_target() -> Result<()> {
        let high = 1u128 << 32;
        let t = wide::Tensor {
            dims: [1, 2, 33],
            bits: vec![high ^ 4, 6],
        };
        let seed = vec![[1, 1, high], [1, 2, 2], [1, 3, 4]];
        let req = WideRequest {
            input: &t,
            target: 2,
            seed: &seed,
            workers: 1,
            budget: &Budget::new(1024, Duration::from_secs(3)),
            plateau: Duration::ZERO,
            activity: &Activity::default(),
        };
        req.publish(&seed)?;
        let done = AtomicBool::new(false);
        let best = Mutex::new((seed.clone(), Instant::now()));
        let walker = Walker::from_terms(&seed, 1);
        assert_eq!(walker.rank(), 3);
        req.batches(walker, &WalkParams::default(), 1, &best, &done)?;
        let model = best.into_inner().unwrap().0;
        assert!(done.load(Relaxed));
        assert_eq!(model.len(), 2);
        assert!(wide::check_entries(&t, &model));
        assert_eq!(req.activity.best.load(Acquire), 2);
        Ok(())
    }

    #[test]
    fn open_wide_pass_keeps_the_selected_backend_and_closes_the_generation() -> Result<()> {
        struct Partial {
            gpu: bool,
            calls: AtomicU64,
        }
        impl ConstructiveBackend for Partial {
            fn device(&self) -> Option<&str> {
                self.gpu.then_some("test accelerator")
            }
            fn search(&self, _: Request<'_>) -> Result<Option<Vec<Term>>> {
                unreachable!()
            }
            fn search_wide(&self, req: WideRequest<'_>) -> Result<Vec<LargeTerm>> {
                assert_eq!(req.activity.bridge.active(), self.gpu);
                if self.calls.fetch_add(1, Relaxed) == 0 {
                    return Ok(req.seed.to_vec());
                }
                Ok(vec![[1, 3, 1 << 32]])
            }
        }
        let t = wide::Tensor {
            dims: [1, 2, 33],
            bits: vec![1 << 32; 2],
        };
        let pool = rayon::ThreadPoolBuilder::new().num_threads(1).build()?;
        for gpu in [false, true] {
            let backend = Partial {
                gpu,
                calls: AtomicU64::new(0),
            };
            let race = Race {
                pool: &pool,
                backend: &backend,
                workers: 0,
                budget: Budget::new(1024, Duration::from_secs(3)),
                activity: &Activity::default(),
            };
            let Decision::Model(w) = race.decide(&t, 1, &t.terms())? else {
                panic!("partial result ended the race");
            };
            assert!(wide::check_entries(&t, &w));
            assert_eq!(backend.calls.load(Relaxed), 2);
            assert_eq!(race.activity.best.load(Acquire), 1);
            assert!(!race.activity.bridge.active());
            assert!(race.budget.stop.load(Acquire));
            let windows = race.activity.race_windows();
            assert_eq!(windows.iter().map(|w| w.nodes).sum::<u64>(), u64::from(gpu));
        }
        Ok(())
    }

    #[test]
    fn disabled_wide_backend_skips_walks() -> Result<()> {
        let t = wide::Tensor {
            dims: [1, 2, 33],
            bits: vec![1 << 32; 2],
        };
        let seed = t.terms();
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build()?;
        let activity = Activity::default();
        let race = Race {
            pool: &pool,
            backend: &Disabled,
            workers: 0,
            budget: Budget::new(1024, Duration::from_secs(1)),
            activity: &activity,
        };
        assert_eq!(race.warmup_input(&t, &seed, Duration::from_secs(1))?, seed);
        let Decision::Excluded(_) = race.decide(&t, 0, &seed)? else {
            panic!("expected wide proof exclusion without walks");
        };
        assert_eq!(activity.cpu_flips.load(Relaxed), 0);
        assert_eq!(activity.gpu_flips.load(Relaxed), 0);
        assert!(!activity.bridge.active());
        Ok(())
    }
}
