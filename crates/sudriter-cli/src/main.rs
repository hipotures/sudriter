#![recursion_limit = "256"]
use anyhow::{Context, Result, bail, ensure};
use clap::{Args, Parser, Subcommand, ValueEnum};
use serde_json::{Value, json};
use std::{
    fs,
    path::PathBuf,
    sync::{Arc, Mutex, atomic::Ordering::Relaxed},
    time::{Duration, Instant},
};
use sudriter_core::*;
use sudriter_search::{Activity, ConstructiveBackend, Cpu, Decision, Disabled, Race};
use sudriter_telemetry::{Control, atomic};
use wide::check_entries;
mod analysis;
mod debug;
mod live;
mod metrics;
mod resume;
mod seed;
mod shared_products;
use live::Live;
#[derive(Parser)]
#[command(
    version,
    about = "Find tensor rank over F2 and verify rank bounds",
    after_help = r#"Quick start (120 s per run, GPU auto)
  export VISUALIS_SPOOL="$(visualis spool)"  # Optional, once per shell
  sudriter generate mm 2 2 2 --out mm222.json
  sudriter rank mm222.json --session Demo --experiment MM222 --warmup-secs 1

Other commands
  sudriter analyze mm222.json --out mm222.analysis.json
  sudriter solve mm222.json --analysis mm222.analysis.json --cap 6 --time-limit 30 --cert lower.sdt.zst
  sudriter verify mm222.json --cap 6 --cert lower.sdt.zst
  sudriter bench mm222.json --cap 6

Search options (rank and solve)
  --analysis-secs N Build a map in memory and sample every N seconds. Save it on exit.
  --analysis FILE   Load a map instead of building it. Default interval 60 seconds.
  --no-analysis     Disable analysis inherited from a checkpoint.
  --session NAME    Create or reuse a session by name, or pass its ID.
  --experiment NAME Name the experiment in that session (alias --name).
  --time-limit SEC  Total search time, including warmup (120 s by default).
  --warmup-secs SEC Defaults to 60 for rank, 0 for solve and resumed searches.
  --frontier-mib N  Limit the retained proof frontier (1024 MiB by default).
  --revalidate-secs SEC  Recheck live projections periodically (0 disables).
  --orbit-propagate[=DEPTH]  Propagate witness orbits incrementally on workers
                             (default depth 8, 0 = unlimited; off by default).
  --debug[=FILE]    Save sampled CPU rule inputs at exit, including Ctrl+C.

Resume an unfinished search (rank or solve only)
  sudriter rank input.json --resume
  sudriter solve input.json --cap 20 --resume ID --time-limit 120
  Start without --resume. On timeout, Sudriter saves a checkpoint in
  .sudriter/. Keep the JSON manifests and all referenced .sdb packs together.
  Omit ID to resume the latest match with an additional budget.
  A finished search prints its saved result and performs no more work."#
)]
struct Cli {
    /// Arithmetic field (currently F2 only)
    #[arg(long, global = true, default_value = "f2")]
    field: FieldSpec,
    #[command(subcommand)]
    command: Action,
}
mod generator;
#[derive(ValueEnum, Clone, Copy)]
enum Device {
    Auto,
    Off,
    On,
}
fn select_backend(o: &Options) -> Result<Box<dyn ConstructiveBackend>> {
    if o.no_flips {
        return Ok(Box::new(Disabled));
    }
    if matches!(o.gpu, Device::Off) {
        return Ok(Box::new(Cpu));
    }
    #[cfg(feature = "cuda")]
    match sudriter_search::cuda::Cuda::open(o.device) {
        Ok(cuda) => return Ok(Box::new(cuda)),
        Err(e) if matches!(o.gpu, Device::On) => return Err(e),
        Err(e) => eprintln!("CUDA unavailable ({e:#}). Using CPU walks."),
    }
    #[cfg(not(feature = "cuda"))]
    ensure!(
        !matches!(o.gpu, Device::On),
        "this binary is CPU-only. Rebuild with --features cuda to use --gpu on"
    );
    Ok(Box::new(Cpu))
}
#[derive(ValueEnum, Clone, Copy)]
enum Pin {
    Off,
    Physical,
    Cache,
}
const DEFAULT_FRONTIER_MIB: usize = 1024;
fn parse_frontier_mib(value: &str) -> Result<usize, String> {
    let max = usize::MAX >> 20;
    value
        .parse::<usize>()
        .ok()
        .filter(|mib| (1..=max).contains(mib))
        .ok_or_else(|| format!("expected a frontier limit between 1 and {max} MiB"))
}
#[derive(Args, Clone)]
struct Options {
    tensor: PathBuf,
    /// CPU compute threads. With CUDA, all run proofs and a separate thread
    /// drives the GPU on the next allowed CPU when pinning is enabled.
    #[arg(long,default_value_t=16,value_parser=clap::value_parser!(u16).range(1..=256))]
    threads: u16,
    /// Flip engine. Auto uses CUDA if available, on requires CUDA, off uses CPU.
    #[arg(long,default_value_t=Device::Auto,value_enum)]
    gpu: Device,
    /// Disable flip walks (CPU and GPU) and assign all threads to proofs.
    #[arg(long, conflicts_with_all = ["gpu", "device"])]
    no_flips: bool,
    /// CUDA ordinal after CUDA_VISIBLE_DEVICES filtering.
    #[arg(long, default_value_t = 0)]
    device: usize,
    #[arg(long,default_value_t=Pin::Off,value_enum)]
    pin: Pin,
    /// Total search budget for this run, including warmup. Proof I/O and checks can add time.
    #[arg(long,value_name="SECONDS",default_value_t=120,value_parser=clap::value_parser!(u64).range(1..=31536000))]
    time_limit: u64,
    #[arg(long, default_value_t = 500_000)]
    nodes: usize,
    /// Memory budget for the geometric frontier in MiB.
    #[arg(long, default_value_t = DEFAULT_FRONTIER_MIB, value_parser = parse_frontier_mib)]
    frontier_mib: usize,
    #[arg(long)]
    cert: Option<PathBuf>,
    #[arg(long,default_value_t=sudriter_cert::MAX_BYTES)]
    max_cert_bytes: usize,
    #[arg(long, default_value_t = 0.)]
    min_emit_mbps: f64,
    #[arg(long, default_value_t = 0.)]
    max_emit_mbps: f64,
    /// Save a verified decomposition. Rank also saves a checked upper bound on timeout.
    #[arg(long)]
    witness: Option<PathBuf>,
    /// Start from checked JSON triples or an indexed F2 scheme in hexadecimal.
    #[arg(long)]
    seed: Option<PathBuf>,
    /// Sample CPU rule inputs in memory. Write one new .json.zst file at exit.
    #[arg(long, value_name = "FILE", num_args = 0..=1, require_equals = true)]
    debug: Option<Option<PathBuf>>,
    #[arg(long, default_value_t = 0)]
    plateau_secs: u64,
}
#[derive(Args)]
struct Experiment {
    /// Use a tensor map from analyze for verified seeding and local search, including on resume.
    #[arg(long, value_name = "FILE")]
    analysis: Option<PathBuf>,
    /// Enable analysis, building the map in memory unless --analysis FILE is supplied.
    /// Sample every N seconds. Zero keeps only the first and final samples.
    #[arg(long, value_name = "SECONDS", value_parser = clap::value_parser!(u64).range(0..=31536000))]
    analysis_secs: Option<u64>,
    /// Disable analysis inherited from a checkpoint.
    #[arg(long, conflicts_with_all = ["analysis", "analysis_secs"])]
    no_analysis: bool,
    /// Seconds of frontier search between in-memory revalidation passes.
    /// Zero disables periodic revalidation, including on resume.
    #[arg(long, value_name = "SECONDS", default_value_t = 0)]
    revalidate_secs: u64,
    /// Incremental worker-side orbit propagation on nodes receiving new witnesses.
    /// Omit to disable; pass `--orbit-propagate` for default depth 8, or `=N`
    /// (`=0` for unlimited depth). Local to this run, including on resume.
    #[arg(long, value_name = "DEPTH", num_args = 0..=1, require_equals = true)]
    orbit_propagate: Option<Option<usize>>,
    /// Experiment name in Visualis. Inherited on resume.
    #[arg(long = "experiment", visible_alias = "name", value_name = "NAME")]
    name: Option<String>,
    /// Join a session by ID or title. A new title creates a session on first use.
    #[arg(long, value_name = "NAME_OR_ID")]
    session: Option<String>,
    /// Continue the latest matching checkpoint or a specific experiment ID.
    /// Recheck the best model and continue the saved proof frontier without warmup.
    #[arg(long, value_name="ID", num_args=0..=1, conflicts_with="seed")]
    resume: Option<Option<String>>,
}
#[derive(Subcommand)]
enum Action {
    /// Create a tensor from matrix dimensions or raw data
    Generate(generator::Generator),
    /// Map contraction ranks, low-rank supports and bases to reusable JSON
    #[command(visible_aliases = ["analyse", "research"])]
    Analyze(analysis::Analyze),
    /// Find a decomposition and try to prove its rank is optimal
    Rank {
        #[command(flatten)]
        o: Options,
        #[command(flatten)]
        experiment: Experiment,
        /// Constructive warmup within the time limit. Defaults to zero on resume or --no-flips.
        #[arg(
            long,
            default_value_t = 60,
            default_value_if("resume", clap::builder::ArgPredicate::IsPresent, "0"),
            default_value_if("no_flips", clap::builder::ArgPredicate::IsPresent, "0")
        )]
        warmup_secs: u64,
    },
    /// Decide whether the tensor rank is at most --cap
    Solve {
        #[command(flatten)]
        o: Options,
        #[arg(long)]
        cap: usize,
        #[command(flatten)]
        experiment: Experiment,
        /// Constructive warmup within the time limit.
        #[arg(long, default_value_t = 0)]
        warmup_secs: u64,
    },
    /// Check a certificate that the rank is greater than --cap
    Verify {
        tensor: PathBuf,
        #[arg(long)]
        cap: usize,
        #[arg(long)]
        cert: PathBuf,
        #[arg(long,default_value_t=16,value_parser=clap::value_parser!(u16).range(1..=256))]
        threads: u16,
    },
    /// Compare CPU reductions on a target that can be excluded
    Bench {
        #[command(flatten)]
        o: Options,
        #[arg(long)]
        cap: usize,
        #[arg(long,default_value_t=2,value_parser=clap::value_parser!(u16).range(1..=100))]
        rounds: u16,
    },
}
struct Problem {
    t: wide::Tensor,
    meta: Value,
    opt: Options,
    backend: Box<dyn ConstructiveBackend>,
    walk_workers: usize,
    pool: rayon::ThreadPool,
    cpus: Arc<Vec<usize>>,
    live: Mutex<Live>,
    control: Control,
    until: Instant,
}
fn ms(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.
}
fn cpus(pin: Pin) -> Vec<usize> {
    use bitops::affinity::*;
    allowed(match pin {
        Pin::Off => PinMode::Off,
        Pin::Physical => PinMode::Physical,
        Pin::Cache => PinMode::Ccd0,
    })
}
fn boundary_workers(n: usize, gpu: bool, flips: bool, ids: &mut Vec<usize>) -> (usize, usize) {
    // Proof-only runs assign every thread to the proof pool. CUDA takes the
    // slot immediately after the proof pool. CPU walkers take slots from the
    // end of the same n-CPU list, in reverse order.
    if !flips {
        ids.truncate(n);
        (n, 0)
    } else if gpu {
        ids.truncate(n + 1);
        (n, 1)
    } else {
        ids.truncate(n);
        let walks = if n == 1 { 0 } else { (n / 4).max(1) };
        (n - walks, walks)
    }
}
#[test]
fn boundary_cpu_placement() {
    let mut ids = (0..32).collect();
    assert_eq!(boundary_workers(16, true, true, &mut ids), (16, 1));
    assert_eq!(ids, (0..=16).collect::<Vec<_>>());
    assert_eq!(boundary_workers(16, false, true, &mut ids), (12, 4));
    assert_eq!(ids, (0..16).collect::<Vec<_>>());
    // No spare logical CPU. Leave the driver unpinned.
    assert_eq!(boundary_workers(16, true, true, &mut ids), (16, 1));
    assert_eq!(ids.get(16), None);
    assert_eq!(boundary_workers(1, false, true, &mut ids), (1, 0));
    assert_eq!(boundary_workers(1, true, true, &mut Vec::new()), (1, 1));
    let mut ids = (0..32).collect();
    assert_eq!(boundary_workers(16, false, false, &mut ids), (16, 0));
    assert_eq!(ids, (0..16).collect::<Vec<_>>());
    assert_eq!(boundary_workers(1, false, false, &mut ids), (1, 0));
    assert_eq!(ids, vec![0]);
}
fn pool(n: usize, ids: &[usize]) -> Result<rayon::ThreadPool> {
    let ids = ids[..n.min(ids.len())].to_vec();
    Ok(rayon::ThreadPoolBuilder::new()
        .num_threads(n)
        .start_handler(move |i| {
            if let Some(&cpu) = ids.get(i) {
                bitops::affinity::pin_current_thread(cpu);
            }
        })
        .build()?)
}
fn canonical_basis(t: &wide::Tensor, value: &Value) -> Result<(wide::Tensor, wide::Maps)> {
    let maps: wide::Maps = serde_json::from_value(value.clone())?;
    let mut canonical = t.clone();
    for (a, m) in maps.iter().enumerate() {
        ensure!(
            m.len() == t.dims[a]
                && m.iter().all(|&x| wide::valid(x, m.len()))
                && wide::rank(m.iter().copied()) == m.len(),
            "invalid inverse map"
        );
        canonical = canonical.map(a, m)
    }
    Ok((canonical, maps))
}
fn validate_witness(t: &wide::Tensor, meta: &Value, v: &[wide::Term]) -> Result<()> {
    ensure!(check_entries(t, v), "invalid model");
    if let Some(value) = meta.get("inverse_rows") {
        let (canonical, maps) = canonical_basis(t, value)?;
        let mapped: Vec<_> = v
            .iter()
            .map(|w| std::array::from_fn(|i| wide::image(&maps[i], w[i])))
            .collect();
        ensure!(check_entries(&canonical, &mapped), "inverse model failed");
    }
    Ok(())
}
impl Problem {
    fn lock(&self) -> std::sync::MutexGuard<'_, Live> {
        self.live.lock().unwrap()
    }
    fn budget(&self, until: Instant) -> Budget {
        let mut b = Budget::new(self.opt.nodes, Duration::ZERO);
        b.until = until.min(self.until);
        b.interrupted = self.control.interrupted.clone();
        b.paused = self.control.paused.clone();
        b.walk_cpus = self.cpus.clone();
        b
    }
    fn stage(&self, phase: &'static str, target: Option<usize>, event: &str) -> Result<()> {
        if self.opt.debug.is_some()
            && phase == "BOUNDARY_RACE"
            && let Some(cap) = target
        {
            debug_samples::set_target(&self.pool, cap);
        }
        let mut l = self.lock();
        l.phase = phase;
        l.target = target;
        l.publish("running", event)
    }
    fn verify(&self, r: usize, bytes: &[u8]) -> Result<String> {
        self.stage("VERIFY", Some(r), "check")?;
        let start = Instant::now();
        let (p, raw) = pool(self.opt.threads as usize, &self.cpus)?
            .install(|| sudriter_cert::verify_input(&self.t, r, bytes))?;
        let mut l = self.lock();
        l.verify = Some(ms(start));
        l.verified = true;
        l.lower = l.lower.max(r + 1);
        l.checked_cells = p.cells();
        l.raw = Some(raw);
        l.bytes = Some(bytes.len());
        Ok(p.name().into())
    }
    fn emit_bytes(&self, r: usize, bytes: &[u8], emit_ms: f64) -> Result<String> {
        self.stage("EMIT_CERT", Some(r), "unsat_proven")?;
        self.lock().emit = Some(emit_ms);
        ensure!(
            bytes.len() <= self.opt.max_cert_bytes,
            "certificate exceeds byte guard"
        );
        if (bytes.len() as f64) < self.opt.min_emit_mbps * emit_ms * 1000. {
            eprintln!("Warning: emission below configured throughput")
        }
        if self.opt.max_emit_mbps > 0.
            && (bytes.len() as f64) > self.opt.max_emit_mbps * emit_ms * 1000.
        {
            eprintln!("Warning: emission above configured throughput")
        }
        let name = self.verify(r, bytes)?;
        let path = self
            .opt
            .cert
            .clone()
            .unwrap_or_else(|| PathBuf::from("boundary.sdt.zst"));
        atomic(&path, bytes, true)?;
        Ok(name)
    }
    fn emit(&self, r: usize, p: &Step) -> Result<String> {
        self.stage("EMIT_CERT", Some(r), "unsat_proven")?;
        let start = Instant::now();
        let (bytes, _) = sudriter_cert::encode_input(&self.t, r, p)?;
        let elapsed = ms(start);
        self.emit_bytes(r, &bytes, elapsed)
    }
    fn report(
        &self,
        decision: &str,
        r: usize,
        w: Option<&[wide::Term]>,
        rule: &str,
    ) -> Result<Value> {
        let mut model_ms = None;
        if let Some(v) = w {
            let start = Instant::now();
            validate_witness(&self.t, &self.meta, v)?;
            model_ms = Some(ms(start));
            ensure!(
                v.len() <= r + usize::from(decision == "EXACT"),
                "model exceeds cap"
            );
            if let Some(path) = &self.opt.witness {
                atomic(path, &serde_json::to_vec(v)?, true)?
            }
        }
        let mut l = self.lock();
        if let Some(v) = w {
            l.upper = Some(v.len());
            if l.verify.is_none() {
                l.verify = model_ms;
            }
            l.verified = true;
        }
        let c = &l.stats;
        let flips = l.flips();
        Ok(
            json!({"verdict":decision,"field":FieldSpec::F2,"cap":r,"rank":w.map(|w|w.len()),"terms":w,"rule":rule,
 "descent":l.activity.descent.lock().unwrap().iter().map(|(t,r)|json!({"ms":t.saturating_duration_since(l.started).as_secs_f64()*1000.,"upper":r})).collect::<Vec<_>>(),
 "solve_ms":l.solve,"verify_ms":l.verify,"model_check_ms":model_ms,"emit_ms":l.emit,"raw_bytes":l.raw,"zstd_bytes":l.bytes,
 "cells_checked":l.checked_cells,"excluded":c.excluded.load(Relaxed),"planned":c.planned.load(Relaxed),"nodes":c.visited.load(Relaxed),
 "sat_calls":0,"gpu":l.activity.gpu_batches.load(Relaxed)>0,"gpu_name":self.backend.device(),
 "gpu_device":self.backend.device().map(|_| self.opt.device),
 "cpu_flips":flips.cpu,"gpu_flips":flips.gpu,"gpu_batches":l.activity.gpu_batches.load(Relaxed),
 "gpu_kernel_ms":l.activity.gpu_ns.load(Relaxed) as f64/1e6,"gpu_kernel_flips_per_s":l.kernel_rate(),
 "upper":l.best(),"lower":l.current_lower(),"proof_workers":self.pool.current_num_threads(),
 "threads":self.opt.threads,"flips":flips.total(),
 "frontier":l.activity.frontier.metrics(),"race_windows":l.activity.race_windows(),
 "descendant_metrics":l.activity.frontier.rule_totals(),
 "wall_ms":ms(l.started),"metrics":l.run_rules().report(),"root_pass":metrics::root_pass(c)}),
        )
    }
    fn proof_exhausted(&self) -> bool {
        if self.backend.enabled() {
            return false;
        }
        let live = self.lock();
        let tree = live.activity.frontier.metrics();
        if self.t.narrow().is_some() {
            tree.idle
                && tree.memory_pending == 0
                && live.stats.reduction_open.get().is_some()
        } else {
            live.stats.reduction_open.get().is_some()
        }
    }
    fn inconclusive(&self, cap: usize, rank_mode: bool, best: &[wide::Term]) -> Result<Value> {
        let rule = if self.control.interrupted.load(Relaxed) {
            "Interrupted"
        } else if self.lock().activity.frontier.metrics().reclaim_stalled {
            eprintln!(
                "Frontier paused after repeated memory pressure without proof progress. Increase --frontier-mib or supply a better seed."
            );
            "ReclaimStalled"
        } else if Instant::now() >= self.until {
            "TimeLimit"
        } else if self.proof_exhausted() {
            eprintln!(
                "Proof frontier exhausted without closing cap {cap} (flips disabled). Supply a better --seed, lower --cap, or enable flips."
            );
            "ProofExhausted"
        } else {
            ensure!(Instant::now() >= self.until, "premature end of search");
            "TimeLimit"
        };
        let mut out = self.report("UNKNOWN", cap, None, rule)?;
        let v = best.to_vec();
        validate_witness(&self.t, &self.meta, &v)?;
        if rank_mode && let Some(path) = &self.opt.witness {
            atomic(path, &serde_json::to_vec(&v)?, true)?;
            out["witness_rank"] = json!(v.len());
        }
        self.lock().checkpoint = Some(v);
        Ok(out)
    }
    fn run(
        &self,
        direct: Option<usize>,
        warm: u64,
        restored: Option<&[wide::Term]>,
    ) -> Result<Value> {
        let start = Instant::now();
        let n = self.opt.threads as usize;
        let backend = self.backend.as_ref();
        let activity = self.lock().activity.clone();
        let mut best = self.t.terms();
        if let Some(model) = restored.filter(|model| model.len() <= best.len()) {
            best = model.to_vec();
        }
        if let Some(path) = &self.opt.seed {
            let seed = seed::load(path, &self.t, &self.meta)?;
            if seed.len() < best.len() {
                best = seed
            }
        }
        if let Some(guide) = &activity.analysis
            && guide.seed.len() < best.len()
        {
            validate_witness(&self.t, &self.meta, &guide.seed)?;
            // A better rank incumbent changes the decision target. A fixed
            // solve cap can still use its restored proof graph.
            if direct.is_none() && restored.is_some() {
                activity.frontier.reset();
            }
            best.clone_from(&guide.seed);
        }
        if let Some(guide) = &activity.analysis {
            guide.observe(&best);
        }
        self.lock().upper = Some(best.len());
        if warm > 0 && direct.is_none_or(|cap| best.len() > cap) {
            self.stage("WARMUP", direct, "start")?;
            let b = self.budget(start + Duration::from_secs(warm.min(self.opt.time_limit)));
            best = Race {
                pool: &self.pool,
                backend,
                workers: n,
                budget: b,
                activity: &activity,
            }
            .warmup_input(
                &self.t,
                &best,
                Duration::from_secs(self.opt.plateau_secs),
            )?;
            self.lock().upper = Some(best.len());
        }
        let mut first = true;
        let mut published_target = None;
        loop {
            let r = direct.unwrap_or(best.len().saturating_sub(1));
            if direct.is_none() && best.is_empty() {
                self.lock().solve = Some(ms(start));
                return self.report("EXACT", 0, Some(&best), "Zero");
            }
            if first || published_target != Some(r) {
                self.stage(
                    "BOUNDARY_RACE",
                    Some(r),
                    if first && warm != 0 {
                        "warmup_end"
                    } else {
                        "boundary"
                    },
                )?;
                published_target = Some(r);
            }
            let is_first = first;
            first = false;
            // The input, a restored model, or the final warmup batch can
            // already meet the requested cap even at the deadline.
            if direct.is_some() && best.len() <= r {
                self.lock().solve = Some(ms(start));
                return self.report("SAT", r, Some(&best), "Verified model");
            }
            if self.control.interrupted.load(Relaxed) || Instant::now() >= self.until {
                self.lock().solve = Some(ms(start));
                return self.inconclusive(r, direct.is_none(), &best);
            }
            let b = self.budget(self.until);
            self.lock().begin_budget(b.stats.clone());
            let proved = if direct.is_none() {
                self.probe_lower(r, &b)
            } else if self.lock().current_lower() > r
                || (is_first && activity.frontier.metrics().restored > 0)
            {
                self.probe_refutation(r, &b)
            } else {
                None
            };
            if let Some(proved) = proved {
                self.lock().solve = Some(ms(start));
                let rule = self.emit_bytes(r, &proved.bytes, proved.emit_ms)?;
                if direct.is_none() {
                    ensure!(best.len() == r + 1, "boundary moved");
                    return self.report("EXACT", r, Some(&best), &rule);
                }
                return self.report("UNSAT", r, None, &rule);
            }
            let race = Race {
                pool: &self.pool,
                backend,
                workers: self.walk_workers,
                budget: b,
                activity: &activity,
            };
            let decision = race.decide(&self.t, r, &best)?;
            self.lock().solve = Some(ms(start));
            match decision {
                Decision::Excluded(p) => {
                    let rule = self.emit(r, &p)?;
                    if direct.is_none() {
                        ensure!(best.len() == r + 1, "boundary moved");
                        return self.report("EXACT", r, Some(&best), &rule);
                    }
                    return self.report("UNSAT", r, None, &rule);
                }
                Decision::Model(w) => {
                    validate_witness(&self.t, &self.meta, &w)?;
                    self.lock().upper = Some(w.len());
                    self.stage("BOUNDARY_RACE", Some(r), "sat_hit")?;
                    if direct.is_some() {
                        return self.report("SAT", r, Some(&w), "Verified model");
                    }
                    activity.frontier.reset();
                    best = Race {
                        pool: &self.pool,
                        backend,
                        workers: n,
                        budget: self.budget(Instant::now() + Duration::from_millis(3)),
                        activity: &activity,
                    }
                    .warmup_input(&self.t, &w, Duration::ZERO)?;
                    self.lock().upper = Some(best.len());
                }
                Decision::Open(w) => {
                    validate_witness(&self.t, &self.meta, &w)?;
                    ensure!(w.len() <= best.len(), "open result lost the incumbent");
                    let improved = w.len() < best.len();
                    if improved {
                        self.lock().upper = Some(w.len());
                        if direct.is_none() {
                            activity.frontier.reset();
                        }
                        best = w;
                    }
                    if best.len() <= r {
                        continue;
                    }
                    if activity.frontier.metrics().reclaim_stalled
                        || (!improved && self.proof_exhausted())
                        || self.control.interrupted.load(Relaxed)
                        || Instant::now() >= self.until
                    {
                        return self.inconclusive(r, direct.is_none(), &best);
                    }
                    // OPEN is local to this pass. Keep the experiment alive.
                    std::thread::yield_now();
                }
            }
        }
    }
}
fn bench(p: &Problem, r: usize, rounds: u16) -> Result<Value> {
    let mut samples = vec![];
    for _ in 0..rounds {
        for optimized in [false, true, false, true] {
            let mut b = p.budget(p.until);
            b.optimized = optimized;
            p.lock().begin_budget(b.stats.clone());
            p.stage("BOUNDARY_RACE", Some(r), if optimized { "B" } else { "A" })?;
            let st = Instant::now();
            let out = p.pool.install(|| {
                if let Some(t) = p.t.narrow() {
                    rules::solve(&mut NodeState::new(t, r), &b)
                } else {
                    rules::solve_wide(&p.t, r, &b).map_or(RuleOutcome::Open, RuleOutcome::Excluded)
                }
            });
            let solve_ms = ms(st);
            p.lock().solve = Some(solve_ms);
            let RuleOutcome::Excluded(q) = out else {
                bail!("benchmark requires an excluded target")
            };
            let st = Instant::now();
            let (z, raw) = sudriter_cert::encode_input(&p.t, r, &q)?;
            let emit_ms = ms(st);
            p.lock().emit = Some(emit_ms);
            let name = p.verify(r, &z)?;
            let verify_ms = p.lock().verify.unwrap();
            samples.push(json!({"arm":if optimized{"B"}else{"A"},"solve_ms":solve_ms,"verify_ms":verify_ms,"emit_ms":emit_ms,"raw":raw,"compressed":z.len(),"rule":name,"grid_work":b.stats.visited.load(Relaxed)}));
        }
    }
    Ok(
        json!({"samples":samples,"threads":p.opt.threads,"proof_workers":p.pool.current_num_threads()}),
    )
}
/// This route uses only the certificate library and telemetry. It never
/// constructs a search backend, a proof frontier, or the solver worker pool.
fn verify_file(tensor: PathBuf, cap: usize, cert: PathBuf, threads: u16) -> Result<()> {
    ensure!(cap <= u32::MAX as usize, "cap out of range");
    let control = Control::install()?;
    let title = format!("Replay {} · cap {cap}", tensor.display());
    let view = std::env::var_os("VISUALIS_SPOOL")
        .map(|_| sudriter_telemetry::View::gate(&title))
        .transpose()?;
    if let Some(v) = &view {
        v.event("running")?;
    }
    control.tick(&json!({"phase":"VERIFY","target":cap}))?;
    let result = (|| -> Result<Value> {
        let t: sudriter_cert::wide::Tensor = serde_json::from_slice(&fs::read(tensor)?)?;
        t.validate()?;
        let bytes = sudriter_cert::read_certificate(cert)?;
        let check = rayon::ThreadPoolBuilder::new()
            .num_threads(threads.into())
            .build()?;
        let start = Instant::now();
        let (step, raw) = check.install(|| sudriter_cert::verify_input(&t, cap, &bytes))?;
        Ok(
            json!({"verdict":"OK","field":"f2","cap":cap,"rule":step.name(),
           "verify_ms":ms(start),"raw_bytes":raw,"zstd_bytes":bytes.len(),
           "cells_checked":step.cells(),"threads":threads,"proof_workers":0,
           "cpu_flips":0,"gpu_flips":0,"sat_calls":0,"gpu":false,"lower":cap+1}),
        )
    })();
    let stopped = control
        .finish(&json!({"phase":if result.is_ok() {"VERIFIED"} else {"FAILED"},"target":cap}))?;
    if let Some(v) = view {
        v.event(if stopped {
            "interrupted"
        } else if result.is_ok() {
            "completed"
        } else {
            "failed"
        })?;
    }
    if stopped {
        std::process::exit(75);
    }
    println!("{}", result?);
    Ok(())
}
fn main() -> Result<()> {
    let cli = Cli::parse();
    cli.field.require_binary()?;
    let cmd = cli.command;
    let (o, cap, warm, task, rounds, experiment) = match cmd {
        Action::Generate(g) => return g.run(),
        Action::Analyze(a) => return a.run(),
        Action::Rank {
            o,
            warmup_secs,
            experiment,
        } => (o, None, warmup_secs, "rank", 0, Some(experiment)),
        Action::Solve {
            o,
            warmup_secs,
            cap,
            experiment,
        } => (o, Some(cap), warmup_secs, "solve", 0, Some(experiment)),
        Action::Bench { o, cap, rounds } => (o, Some(cap), 0, "ABAB", rounds, None),
        Action::Verify {
            tensor,
            cap,
            cert,
            threads,
        } => return verify_file(tensor, cap, cert, threads),
    };
    let analysis_path = experiment.as_ref().and_then(|e| e.analysis.as_deref());
    {
        let mut paths = vec![o.tensor.canonicalize()?];
        if let Some(input) = analysis_path {
            paths.push(input.canonicalize().context("analysis input")?);
        }
        if let Some(input) = &o.seed {
            paths.push(input.canonicalize()?)
        }
        let proof = o
            .cert
            .clone()
            .unwrap_or_else(|| PathBuf::from("boundary.sdt.zst"));
        let debug_path = o.debug.as_ref().and_then(Option::as_ref);
        if let Some(path) = debug_path {
            ensure!(
                !path.try_exists()?,
                "debug output already exists: {}",
                path.display()
            );
        }
        for out in std::iter::once(&proof)
            .chain(o.witness.iter())
            .chain(debug_path)
        {
            let parent = out
                .parent()
                .filter(|x| !x.as_os_str().is_empty())
                .unwrap_or(std::path::Path::new("."));
            let dest = parent
                .canonicalize()?
                .join(out.file_name().context("missing output filename")?);
            ensure!(
                !paths.contains(&dest),
                "output would overwrite an input or another result"
            );
            paths.push(dest);
        }
    }
    ensure!(
        !o.no_flips || warm == 0,
        "--warmup-secs requires flip walks and cannot be combined with --no-flips"
    );
    ensure!(
        o.min_emit_mbps.is_finite()
            && o.max_emit_mbps.is_finite()
            && o.min_emit_mbps >= 0.
            && o.max_emit_mbps >= 0.,
        "invalid rate guard"
    );
    let meta: Value = serde_json::from_slice(&fs::read(&o.tensor).context("tensor input")?)?;
    let t: wide::Tensor = serde_json::from_value(meta.clone())?;
    t.validate()?;
    ensure!(
        cap.is_none_or(|r| r <= u32::MAX as usize),
        "cap out of range"
    );
    let basis = meta["basis"]
        .as_str()
        .unwrap_or("raw")
        .chars()
        .filter(|x| x.is_ascii_alphanumeric() || *x == '-')
        .take(24)
        .collect::<String>();
    let canonical = meta
        .get("inverse_rows")
        .map(|v| canonical_basis(&t, v))
        .transpose()?;
    let problem = generator::label(canonical.as_ref().map_or(&t, |x| &x.0));
    let title = format!(
        "{problem} · {task} · {basis} {}",
        cap.map_or("free".into(), |v| format!("≤ {v}"))
    );
    let n = o.threads as usize;
    let mut cpus = cpus(o.pin);
    let verifier = self::pool(n, &cpus)?;
    let mut history = verifier.install(|| {
        experiment
            .as_ref()
            .map(|request| resume::History::open(&t, &meta, cap, request, &title, o.frontier_mib))
            .transpose()
    })?;
    if let Some(receipt) = history.as_ref().and_then(|h| h.completed.as_ref()) {
        let rank = receipt["prior_rank"]
            .as_u64()
            .map(|r| format!(", rank {r}"))
            .unwrap_or_default();
        eprintln!(
            "Already finished ({}{}, cap {}). Nothing to resume. No new search started.",
            receipt["prior_verdict"].as_str().unwrap_or("unknown"),
            rank,
            receipt["prior_cap"]
        );
        println!(
            "{}",
            json!({"status":"already_resolved","previous":receipt})
        );
        return Ok(());
    }
    let (guide, analysis_secs) = match (&mut history, &experiment) {
        (Some(h), Some(e)) => h.prepare_analysis(&t, e)?,
        _ => (None, None),
    };
    // Validate the graph before opening a new Visualis experiment or starting
    // its clock. A warmup could invalidate the restored rank boundary.
    let mut frontier = frontier::FrontierState::default();
    frontier.configure(o.frontier_mib);
    let revalidate_secs = experiment.as_ref().map_or(0, |e| e.revalidate_secs);
    frontier.set_revalidate_secs(revalidate_secs);
    let orbit_propagate = experiment
        .as_ref()
        .and_then(|e| e.orbit_propagate)
        .map(|depth| frontier::OrbitPropagateConfig {
            max_depth: match depth {
                None => Some(frontier::DEFAULT_ORBIT_PROPAGATE_DEPTH),
                Some(0) => None,
                Some(d) => Some(d),
            },
        });
    frontier.set_orbit_propagate(orbit_propagate);
    let warm = if let Some(h) = &mut history
        && verifier.install(|| h.restore_frontier(&frontier, &t, cap))?
    {
        0
    } else {
        warm
    };
    // The full-size verifier is needed only during restore or after the
    // search. Do not retain a second parked worker pool during the race.
    drop(verifier);
    let title = history.as_ref().map_or(title.as_str(), |h| h.name.as_str());
    let control = Control::install()?;
    let backend: Box<dyn ConstructiveBackend> = if rounds > 0 {
        ensure!(
            !matches!(o.gpu, Device::On),
            "bench measures only the CPU proof engine"
        );
        if o.no_flips {
            Box::new(Disabled)
        } else {
            Box::new(Cpu)
        }
    } else {
        select_backend(&o)?
    };
    let (proof_workers, walk_workers) =
        boundary_workers(n, backend.device().is_some(), backend.enabled(), &mut cpus);
    let pool = pool(proof_workers, &cpus)?;
    let until = Instant::now() + Duration::from_secs(o.time_limit);
    let mut live = Live::new(
        &t,
        basis,
        n,
        live::Display {
            title,
            problem,
            cap,
            revalidate_secs,
            orbit_propagate: orbit_propagate.is_some(),
            analysis_secs,
        },
        o.time_limit,
        history.as_ref(),
        backend.as_ref(),
    )?;
    let activity = Arc::get_mut(&mut live.activity)
        .context("search activity is already shared")?;
    activity.frontier = frontier;
    activity.analysis = guide;
    let p = Problem {
        t,
        meta,
        opt: o,
        backend,
        walk_workers,
        pool,
        cpus: Arc::new(cpus),
        control,
        live: Mutex::new(live),
        until,
    };
    p.control.tick(&p.lock().summary())?;
    let debug = debug::Output::start(&p);
    let mut monitor_error = None;
    let mut result = std::thread::scope(|scope| {
        let (tx, rx) = std::sync::mpsc::channel::<()>();
        let job = scope.spawn(|| -> Result<Value> {
            // Close the notification channel on any return, including unwind.
            let _notify = tx;
            if history.is_none() && p.control.interrupted.load(Relaxed) {
                return Ok(Value::Null);
            }
            if rounds > 0 {
                bench(&p, cap.unwrap(), rounds)
            } else {
                p.run(cap, warm, history.as_ref().and_then(resume::History::model))
            }
        });
        let mut stop_announced = false;
        let mut next = Instant::now() + Duration::from_secs(5);
        let mut profile_timer = analysis_secs.filter(|&s| s > 0).map(|s| {
            let interval = Duration::from_secs(s);
            (Instant::now() + interval, interval)
        });
        while let Err(std::sync::mpsc::RecvTimeoutError::Timeout) =
            rx.recv_timeout(Duration::from_millis(100))
        {
            let update = if Instant::now() >= next {
                next = Instant::now() + Duration::from_secs(5);
                let snapshot = p.lock().summary();
                p.control
                    .tick(&snapshot)
                    .and_then(|_| p.lock().publish("running", "heartbeat"))
            } else {
                p.control.check_markers()
            };
            let update = update.and_then(|_| {
                if let Some((due, interval)) = &mut profile_timer
                    && Instant::now() >= *due
                {
                    p.lock().publish_profile()?;
                    *due += *interval;
                    if *due <= Instant::now() {
                        *due = Instant::now() + *interval;
                    }
                }
                Ok(())
            });
            if let Err(err) = update {
                // A failed heartbeat must not discard the worker's checkpoint.
                p.control.interrupted.store(true, Relaxed);
                p.control.paused.store(false, Relaxed);
                monitor_error = Some(err);
                break;
            }
            if !stop_announced && p.control.interrupted.load(Relaxed) {
                stop_announced = true;
                if history.is_some() {
                    eprintln!(
                        "\nStopping... waiting for workers (checkpoint will be saved, please wait)."
                    );
                } else {
                    eprintln!("\nStopping... waiting for workers.");
                }
            }
        }
        let outcome = job.join().unwrap();
        if !stop_announced && p.control.interrupted.load(Relaxed) {
            eprintln!("\nStopping...");
        }
        outcome
    });
    {
        let mut live = p.lock();
        live.phase = match &result {
            _ if p.control.interrupted.load(Relaxed) => "STOPPED",
            Err(_) => "FAILED",
            Ok(v) => match v["verdict"].as_str() {
                Some("EXACT") => "EXACT",
                Some("SAT") => "SAT",
                Some("UNSAT") => "UNSAT",
                Some("UNKNOWN") if v["rule"] == "TimeLimit" => "TIME LIMIT",
                Some("UNKNOWN") => "UNKNOWN",
                Some("OK") => "VERIFIED",
                _ => "DONE",
            },
        };
    }
    let checkpoint = if let (Some(h), Ok(out)) = (&history, &mut result) {
        self::pool(n, &p.cpus).and_then(|pool| {
            pool.install(|| h.finish(&mut p.lock(), p.opt.time_limit, out))
        })
    } else {
        Ok(())
    };
    if let Some(debug) = debug {
        debug.finish(&p, &mut result);
    }
    if let Ok(out) = &mut result
        && let Some(stats) = p.lock().activity.frontier.revalidation()
    {
        out["revalidation"] = json!(stats);
    }
    if let Ok(out) = &mut result
        && let Some(stats) = p.lock().activity.frontier.orbit_propagate()
    {
        out["orbit_propagate"] = json!(stats);
    }
    checkpoint?;
    let stopped = p.control.finish(&p.lock().summary())?;
    p.lock().publish(
        if stopped {
            "interrupted"
        } else if result.is_ok() {
            "completed"
        } else {
            "failed"
        },
        "end",
    )?;
    if let Some(err) = monitor_error {
        return Err(err.context("experiment monitor"));
    }
    if stopped {
        std::process::exit(75)
    }
    println!("{}", result?);
    Ok(())
}
