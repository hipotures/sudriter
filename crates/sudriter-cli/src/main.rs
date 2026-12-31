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
use sudriter_search::{Activity, ConstructiveBackend, Cpu, CudaHook, Race, check_entries};
use sudriter_telemetry::{Control, atomic};
mod live;
use live::Live;
#[derive(Parser)]
#[command(
    version,
    about = "Free binary tensor rank with independently checked refutations"
)]
struct Cli {
    /// Arithmetic backend. Other finite-field tags are reserved.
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
}
#[derive(ValueEnum, Clone, Copy)]
enum Pin {
    Off,
    Physical,
    Cache,
}
#[derive(Args, Clone)]
struct Options {
    tensor: PathBuf,
    #[arg(long,default_value_t=16,value_parser=clap::value_parser!(u16).range(1..=256))]
    threads: u16,
    #[arg(long,default_value_t=Device::Auto,value_enum)]
    gpu: Device,
    #[arg(long,default_value_t=Pin::Off,value_enum)]
    pin: Pin,
    #[arg(long,default_value_t=120,value_parser=clap::value_parser!(u64).range(1..=31536000))]
    time_limit: u64,
    #[arg(long, default_value_t = 500_000)]
    nodes: usize,
    #[arg(long)]
    cert: Option<PathBuf>,
    #[arg(long,default_value_t=sudriter_cert::MAX_BYTES)]
    max_cert_bytes: usize,
    #[arg(long, default_value_t = 0.)]
    min_emit_mbps: f64,
    #[arg(long, default_value_t = 0.)]
    max_emit_mbps: f64,
    #[arg(long)]
    witness: Option<PathBuf>,
    #[arg(long)]
    seed: Option<PathBuf>,
    #[arg(long, default_value_t = 0)]
    plateau_secs: u64,
}
#[derive(Subcommand)]
enum Action {
    /// Print a raw, field-tagged tensor or write it with --out.
    Generate(generator::Generator),
    Rank {
        #[command(flatten)]
        o: Options,
        #[arg(long, default_value_t = 60)]
        warmup_secs: u64,
    },
    Solve {
        #[command(flatten)]
        o: Options,
        #[arg(long)]
        cap: usize,
        #[arg(long, default_value_t = 0)]
        warmup_secs: u64,
    },
    Verify {
        tensor: PathBuf,
        #[arg(long)]
        cap: usize,
        #[arg(long)]
        cert: PathBuf,
        #[arg(long,default_value_t=16,value_parser=clap::value_parser!(u16).range(1..=256))]
        threads: u16,
    },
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
    t: TensorF2,
    meta: Value,
    opt: Options,
    pool: rayon::ThreadPool,
    check: rayon::ThreadPool,
    cpus: Arc<Vec<usize>>,
    live: Mutex<Live>,
    control: Control,
    until: Instant,
}
fn ms(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.
}
fn cpus(pin: Pin, n: usize) -> Arc<Vec<usize>> {
    use bitops::affinity::*;
    let mut ids = allowed(match pin {
        Pin::Off => PinMode::Off,
        Pin::Physical => PinMode::Physical,
        Pin::Cache => PinMode::Ccd0,
    });
    ids.truncate(n);
    Arc::new(ids)
}
fn pool(n: usize, ids: Arc<Vec<usize>>) -> Result<rayon::ThreadPool> {
    Ok(rayon::ThreadPoolBuilder::new()
        .num_threads(n)
        .start_handler(move |i| {
            if let Some(&cpu) = ids.get(i) {
                bitops::affinity::pin_current_thread(cpu);
            }
        })
        .build()?)
}
fn validate_witness(t: &TensorF2, meta: &Value, v: &[Term]) -> Result<()> {
    ensure!(check_entries(t, v), "invalid model");
    if let Some(value) = meta.get("inverse_rows") {
        let maps: [Vec<u32>; 3] = serde_json::from_value(value.clone())?;
        let mut canonical = t.clone();
        for (a, m) in maps.iter().enumerate() {
            ensure!(
                m.len() == t.dims[a]
                    && m.iter().all(|&x| valid(x, m.len()))
                    && rank(m.iter().copied()) == m.len(),
                "invalid inverse map"
            );
            canonical = canonical.map(a, m)
        }
        let mapped: Vec<_> = v
            .iter()
            .map(|w| std::array::from_fn(|i| sudriter_cert::image(&maps[i], w[i])))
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
        let mut l = self.lock();
        l.phase = phase;
        l.target = target;
        l.publish("running", event)
    }
    fn verify(&self, r: usize, bytes: &[u8]) -> Result<String> {
        self.stage("VERIFY", Some(r), "check")?;
        let start = Instant::now();
        let (p, raw) = self
            .check
            .install(|| sudriter_cert::verify_bytes(&self.t, r, bytes))?;
        let mut l = self.lock();
        l.verify = Some(ms(start));
        l.verified = true;
        l.lower = l.lower.max(r + 1);
        l.checked_cells = p.cells();
        l.raw = Some(raw);
        l.bytes = Some(bytes.len());
        Ok(p.name().into())
    }
    fn emit(&self, r: usize, p: &Step) -> Result<String> {
        self.stage("EMIT_CERT", Some(r), "unsat_proven")?;
        let start = Instant::now();
        let (bytes, _) = sudriter_cert::encode(&self.t, r, p)?;
        let elapsed = ms(start);
        self.lock().emit = Some(elapsed);
        ensure!(
            bytes.len() <= self.opt.max_cert_bytes,
            "certificate exceeds byte guard"
        );
        if (bytes.len() as f64) < self.opt.min_emit_mbps * elapsed * 1000. {
            eprintln!("Warning: emission below configured throughput")
        }
        if self.opt.max_emit_mbps > 0.
            && (bytes.len() as f64) > self.opt.max_emit_mbps * elapsed * 1000.
        {
            eprintln!("Warning: emission above configured throughput")
        }
        let name = self.verify(r, &bytes)?;
        let path = self
            .opt
            .cert
            .clone()
            .unwrap_or_else(|| PathBuf::from("boundary.sdt.zst"));
        atomic(&path, &bytes, true)?;
        Ok(name)
    }
    fn report(&self, decision: &str, r: usize, w: Option<&[Term]>, rule: &str) -> Result<Value> {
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
        Ok(
            json!({"verdict":decision,"field":FieldSpec::F2,"cap":r,"rank":w.map(|w|w.len()),"terms":w,"rule":rule,
 "descent":l.activity.descent.lock().unwrap().iter().map(|(t,r)|json!({"ms":t.saturating_duration_since(l.started).as_secs_f64()*1000.,"upper":r})).collect::<Vec<_>>(),
 "solve_ms":l.solve,"verify_ms":l.verify,"model_check_ms":model_ms,"emit_ms":l.emit,"raw_bytes":l.raw,"zstd_bytes":l.bytes,
 "cells_checked":l.checked_cells,"excluded":c.excluded.load(Relaxed),"planned":c.planned.load(Relaxed),"nodes":c.visited.load(Relaxed),
 "sat_calls":0,"gpu":false,"threads":self.opt.threads,"flips":l.activity.flips.load(Relaxed),
 "wall_ms":ms(l.started),"metrics":(0..N).map(|i|json!({"rule":NAMES[i],"calls":c.calls[i].load(Relaxed),"hits":c.wins[i].load(Relaxed),"us":c.ns[i].load(Relaxed)/1000})).collect::<Vec<_>>()}),
        )
    }
    fn run(&self, direct: Option<usize>, warm: u64) -> Result<Value> {
        let start = Instant::now();
        let n = self.opt.threads as usize;
        let backend: &dyn ConstructiveBackend =
            if matches!(self.opt.gpu, Device::Auto) && CudaHook.available() {
                &CudaHook
            } else {
                &Cpu
            };
        let activity = self.lock().activity.clone();
        let mut best = self.t.terms();
        if let Some(path) = &self.opt.seed {
            let seed: Vec<Term> = serde_json::from_slice(&fs::read(path)?)?;
            validate_witness(&self.t, &self.meta, &seed)?;
            if seed.len() < best.len() {
                best = seed
            }
        }
        self.lock().upper = Some(best.len());
        if warm > 0 {
            self.stage("WARMUP", direct, "start")?;
            let b = self.budget(start + Duration::from_secs(warm.min(self.opt.time_limit)));
            best = Race {
                pool: &self.pool,
                backend,
                workers: n,
                budget: b,
                activity: &activity,
            }
            .warmup(
                &self.t,
                Some(&best),
                Duration::from_secs(self.opt.plateau_secs),
            );
            self.lock().upper = Some(best.len());
        }
        let mut first = true;
        loop {
            let r = direct.unwrap_or(best.len().saturating_sub(1));
            if direct.is_none() && best.is_empty() {
                self.lock().solve = Some(ms(start));
                return self.report("EXACT", 0, Some(&best), "Zero");
            }
            self.stage(
                "BOUNDARY_RACE",
                Some(r),
                if first && warm != 0 {
                    "warmup_end"
                } else {
                    "boundary"
                },
            )?;
            first = false;
            if self.control.interrupted.load(Relaxed) || Instant::now() >= self.until {
                self.lock().solve = Some(ms(start));
                return self.report("UNKNOWN", r, None, "Limit");
            }
            let b = self.budget(self.until);
            self.lock().stats = b.stats.clone();
            let workers = if n == 1 { 0 } else { (n / 4).max(1) };
            let race = Race {
                pool: &self.pool,
                backend,
                workers,
                budget: b,
                activity: &activity,
            };
            let decision = if best.len() <= r {
                RuleOutcome::Model(best.clone())
            } else {
                race.run(&self.t, r, Some(&best))
            };
            self.lock().solve = Some(ms(start));
            match decision {
                RuleOutcome::Excluded(p) => {
                    let rule = self.emit(r, &p)?;
                    if direct.is_none() {
                        ensure!(best.len() == r + 1, "boundary moved");
                        return self.report("EXACT", r, Some(&best), &rule);
                    }
                    return self.report("UNSAT", r, None, &rule);
                }
                RuleOutcome::Model(w) => {
                    validate_witness(&self.t, &self.meta, &w)?;
                    self.lock().upper = Some(w.len());
                    self.stage("BOUNDARY_RACE", Some(r), "sat_hit")?;
                    if direct.is_some() {
                        return self.report("SAT", r, Some(&w), "Verified model");
                    }
                    best = Race {
                        pool: &self.pool,
                        backend,
                        workers: n,
                        budget: self.budget(Instant::now() + Duration::from_millis(3)),
                        activity: &activity,
                    }
                    .warmup(&self.t, Some(&w), Duration::ZERO);
                    self.lock().upper = Some(best.len());
                }
                RuleOutcome::Open => return self.report("UNKNOWN", r, None, "Limits"),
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
            p.lock().stats = b.stats.clone();
            p.stage("BOUNDARY_RACE", Some(r), if optimized { "B" } else { "A" })?;
            let mut s = NodeState::new(p.t.clone(), r);
            let st = Instant::now();
            let out = p.pool.install(|| rules::solve(&mut s, &b));
            let solve_ms = ms(st);
            p.lock().solve = Some(solve_ms);
            let RuleOutcome::Excluded(q) = out else {
                bail!("benchmark requires an excluded target")
            };
            let st = Instant::now();
            let (z, raw) = sudriter_cert::encode(&p.t, r, &q)?;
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
fn main() -> Result<()> {
    let cli = Cli::parse();
    cli.field.require_binary()?;
    let cmd = cli.command;
    let (o, cap, warm, task, check, rounds) = match cmd {
        Action::Generate(g) => return g.run(),
        Action::Rank { o, warmup_secs } => (o, None, warmup_secs, "rank", None, 0),
        Action::Solve {
            o,
            warmup_secs,
            cap,
        } => (o, Some(cap), warmup_secs, "solve", None, 0),
        Action::Bench { o, cap, rounds } => (o, Some(cap), 0, "ABAB", None, rounds),
        Action::Verify {
            tensor,
            cap,
            cert,
            threads,
        } => (
            Options {
                tensor,
                threads,
                gpu: Device::Off,
                pin: Pin::Off,
                time_limit: 120,
                nodes: 0,
                cert: None,
                max_cert_bytes: sudriter_cert::MAX_BYTES,
                min_emit_mbps: 0.,
                max_emit_mbps: 0.,
                witness: None,
                seed: None,
                plateau_secs: 0,
            },
            Some(cap),
            0,
            "verify",
            Some(cert),
            0,
        ),
    };
    if check.is_none() {
        let mut paths = vec![o.tensor.canonicalize()?];
        if let Some(input) = &o.seed {
            paths.push(input.canonicalize()?)
        }
        let proof = o
            .cert
            .clone()
            .unwrap_or_else(|| PathBuf::from("boundary.sdt.zst"));
        for out in std::iter::once(&proof).chain(o.witness.iter()) {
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
        o.min_emit_mbps.is_finite()
            && o.max_emit_mbps.is_finite()
            && o.min_emit_mbps >= 0.
            && o.max_emit_mbps >= 0.,
        "invalid rate guard"
    );
    let meta: Value = serde_json::from_slice(&fs::read(&o.tensor).context("tensor input")?)?;
    let t: TensorF2 = serde_json::from_value(meta.clone())?;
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
    let title = format!(
        "{} · {task} · {basis} {}",
        t.dims.map(|n| n.to_string()).join("×"),
        cap.map_or("free".into(), |v| format!("≤ {v}"))
    );
    let n = o.threads as usize;
    let control = Control::install()?;
    let cpus = cpus(o.pin, n);
    let pool = pool(n.saturating_sub((n / 4).max(1)).max(1), cpus.clone())?;
    let verifier = self::pool(n, cpus.clone())?;
    let until = Instant::now() + Duration::from_secs(o.time_limit);
    let live = Mutex::new(Live::new(&t, basis, n, &title, o.time_limit)?);
    let p = Problem {
        t,
        meta,
        opt: o,
        pool,
        check: verifier,
        cpus,
        control,
        live,
        until,
    };
    p.control.tick(&p.lock().summary())?;
    let result = std::thread::scope(|scope| {
        let (tx, rx) = std::sync::mpsc::channel::<()>();
        let job = scope.spawn(|| -> Result<Value> {
            // Close the notification channel on any return, including unwind.
            let _notify = tx;
            if p.control.interrupted.load(Relaxed) {
                return Ok(Value::Null);
            }
            if let Some(path) = check {
                ensure!(
                    fs::metadata(&path)?.len() <= sudriter_cert::MAX_BYTES as u64,
                    "oversized proof"
                );
                let r = cap.unwrap();
                let name = p.verify(r, &fs::read(path)?)?;
                p.report("OK", r, None, &name)
            } else if rounds > 0 {
                bench(&p, cap.unwrap(), rounds)
            } else {
                p.run(cap, warm)
            }
        });
        let mut next = Instant::now() + Duration::from_secs(5);
        while let Err(std::sync::mpsc::RecvTimeoutError::Timeout) =
            rx.recv_timeout(Duration::from_millis(250))
        {
            if Instant::now() >= next {
                p.control.tick(&p.lock().summary())?;
                p.lock().publish("running", "heartbeat")?;
                next = Instant::now() + Duration::from_secs(5)
            } else if !p.control.paused.load(Relaxed) {
                p.control.check_markers()?;
            }
        }
        job.join().unwrap()
    });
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
    if stopped {
        std::process::exit(75)
    }
    println!("{}", result?);
    Ok(())
}
