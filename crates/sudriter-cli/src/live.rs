use super::*;
use sudriter_core::Counters;
use sudriter_telemetry::{CUTS, View, timestamp};

#[derive(Clone, Copy, Default)]
pub(super) struct Flips {
    pub cpu: u64,
    pub gpu: u64,
}

impl Flips {
    pub fn total(self) -> u64 {
        self.cpu.saturating_add(self.gpu)
    }

    pub fn plus(self, other: Self) -> Self {
        Self {
            cpu: self.cpu.saturating_add(other.cpu),
            gpu: self.gpu.saturating_add(other.gpu),
        }
    }

    fn rows(self, cumulative: Self) -> [Value; 3] {
        [
            ("GPU", self.gpu, cumulative.gpu),
            ("CPU", self.cpu, cumulative.cpu),
            ("All", self.total(), cumulative.total()),
        ]
        // Decimal strings preserve every digit beyond the browser's safe integer range.
        .map(|(engine, run, total)| json!({"engine":engine, "this_run":run.to_string(), "all_runs":total.to_string()}))
    }
}

fn compact_flips(count: u64) -> String {
    if count < 1000 {
        return count.to_string();
    }
    let mut value = count as f64;
    for suffix in ["K", "M", "B", "T", "P", "E"] {
        value /= 1000.;
        if value < 999.995 {
            let digits = format!("{value:.2}");
            return format!(
                "{}{suffix}",
                digits.trim_end_matches('0').trim_end_matches('.')
            );
        }
    }
    unreachable!("all u64 values fit in exa units")
}

pub struct Live {
    pub id: String,
    pub view: Option<View>,
    pub checkpoint: Option<Vec<Term>>,
    pub shape: String,
    pub basis: String,
    pub nnz: u32,
    pub threads: usize,
    pub started: Instant,
    pub phase: &'static str,
    pub target: Option<usize>,
    pub upper: Option<usize>,
    pub lower: usize,
    previous_lower: usize,
    pub raw: Option<usize>,
    pub bytes: Option<usize>,
    pub solve: Option<f64>,
    pub verify: Option<f64>,
    pub emit: Option<f64>,
    pub stats: Arc<Counters>,
    pub activity: Arc<Activity>,
    pub verified: bool,
    pub checked_cells: usize,
    pub(super) inherited: Flips,
    previous: Flips,
    engine: &'static str,
    reported: usize,
    prev: Instant,
}
impl Live {
    pub fn new(
        t: &TensorF2,
        basis: String,
        threads: usize,
        title: &str,
        secs: u64,
        history: Option<&resume::History>,
        cuda: bool,
    ) -> Result<Self> {
        let view = if std::env::var_os("VISUALIS_SPOOL").is_some() {
            let mut def = sudriter_telemetry::definition(5, secs);
            if let Some(h) = history {
                h.annotate(&mut def);
            }
            Some(View::open(title, def)?)
        } else {
            None
        };
        let [a, b, c] = t.dims;
        let lower = t.ranks().into_iter().max().unwrap();
        let mut live = Self {
            id: match &view {
                Some(v) => v.id.clone(),
                None => sudriter_telemetry::uid()?,
            },
            view,
            checkpoint: None,
            shape: format!("{a}×{b}×{c}"),
            basis,
            nnz: t.bits.iter().map(|x| x.count_ones()).sum(),
            threads,
            started: Instant::now(),
            phase: "BOUNDARY_RACE",
            target: None,
            upper: None,
            lower,
            previous_lower: lower,
            raw: None,
            bytes: None,
            solve: None,
            verify: None,
            emit: None,
            stats: Arc::default(),
            activity: Arc::default(),
            verified: false,
            checked_cells: 0,
            inherited: Flips::default(),
            previous: Flips::default(),
            engine: if history.is_none() {
                "—"
            } else if cuda {
                "GPU"
            } else {
                "CPU"
            },
            reported: 0,
            prev: Instant::now(),
        };
        if let Some(h) = history {
            h.restore(&mut live)?;
            live.previous_lower = live.lower;
        }
        Ok(live)
    }
    pub(super) fn flips(&self) -> Flips {
        Flips {
            cpu: self.activity.cpu_flips.load(Relaxed),
            gpu: self.activity.gpu_flips.load(Relaxed),
        }
    }
    pub fn best(&self) -> Option<usize> {
        match self.activity.best.load(Relaxed) {
            0 => self.upper,
            n => Some(self.upper.unwrap_or(usize::MAX).min(n as usize)),
        }
    }
    pub fn kernel_rate(&self) -> Option<f64> {
        let ns = self.activity.gpu_ns.load(Relaxed);
        (ns > 0).then(|| self.activity.gpu_flips.load(Relaxed) as f64 * 1e9 / ns as f64)
    }
    pub fn current_lower(&self) -> usize {
        self.lower.max(self.stats.root_lower.load(Relaxed) as usize)
    }
    pub fn summary(&self) -> Value {
        json!({"time":timestamp(),"phase":self.phase,"target":self.target,"upper":self.best(),"lower":self.current_lower(),"cells":self.stats.cells.load(Relaxed),"verified":self.verified,"wall_s":self.started.elapsed().as_secs_f64()})
    }

    // Keep the mathematical conclusion separate from the reason work stopped.
    fn decision(&self, best: Option<usize>, lower: usize) -> Value {
        let (verdict, stage) = match self.phase {
            "TIME LIMIT" => ("UNKNOWN", "TIMEOUT"),
            "UNKNOWN" => ("UNKNOWN", "DONE"),
            "STOPPED" | "FAILED" => ("UNKNOWN", self.phase),
            "BOUNDARY_RACE" => ("OPEN", "RACE"),
            "EMIT_CERT" => ("OPEN", "EMIT"),
            "VERIFIED" => ("OK", "CHECKED"),
            "EXACT" | "SAT" | "UNSAT" => (self.phase, "CHECKED"),
            "DONE" => ("OK", "DONE"),
            _ => ("OPEN", self.phase),
        };
        json!({"gap":best.and_then(|r| r.checked_sub(lower)), "verdict":verdict, "stage":stage})
    }
    pub fn publish(&mut self, status: &str, event: &str) -> Result<()> {
        let Some(v) = &self.view else { return Ok(()) };
        let c = &self.stats;
        let a = &self.activity;
        let run = self.flips();
        let cumulative = self.inherited.plus(run);
        let now = Instant::now();
        let seconds = (now - self.prev).as_secs_f64().max(1e-8);
        let cpu_delta = run.cpu.saturating_sub(self.previous.cpu);
        let gpu_delta = run.gpu.saturating_sub(self.previous.gpu);
        let rate = (cpu_delta as f64 + gpu_delta as f64) / seconds;
        self.prev = now;
        self.previous = run;
        let descent = a.descent.lock().unwrap();
        let mut history: Vec<Value> = descent[self.reported..].iter().map(|(instant,rank)| {
            json!({"wall":instant.saturating_duration_since(self.started).as_secs_f64(),
                "best":rank, "lower":self.previous_lower, "warmup_end":null,"sat_hit":null,"unsat_proven":null})
        }).collect();
        self.reported = descent.len();
        let best = self.best();
        let lower = self.current_lower();
        self.previous_lower = lower;
        let wall = self.started.elapsed().as_secs_f64();
        drop(descent);
        let total = c.ns.iter().map(|x| x.load(Relaxed)).sum::<u64>();
        let mut row = json!({"time":timestamp(),"shape":self.shape,"basis":self.basis,"nnz":self.nnz,"phase":self.phase,"target":self.target,
 "best":best,"lower":lower,"wall":wall,"threads":self.threads,"gpu":if a.gpu_batches.load(Relaxed)>0{"on"}else{"off"},
 "check":if self.verified{"OK"}else if status=="running"{"pending"}else{"unproved"},
 "raw":self.raw.map(|x|x as f64/1000.),"zstd":self.bytes.map(|x|x as f64/1000.),"solve_ms":self.solve,"verify_ms":self.verify,
 "event":event,"lifts":a.lifts.load(Relaxed),"flip_rate":rate});
        for k in ["warmup_end", "sat_hit", "unsat_proven"] {
            row[k] = if event == k {
                json!(self.target.or(best))
            } else {
                Value::Null
            }
        }
        for name in CUTS {
            row[name] = json!(0)
        }
        let mut taken = 0;
        let rules=(0..N).map(|i|{
 let n=c.ns[i].load(Relaxed);let hits=c.wins[i].load(Relaxed);
 let name=NAMES[i];let count=c.cell_rules[i].load(Relaxed);taken+=count;
 let field=match name{"1C"=>"Weights1C","Labels2A"|"SpanCut"|"Capacity"|"Tight"|"Cross"|"Profile"|"RQ"|"Q4"=>name,_=>"LabelCut"};
 let sum=row[field].as_u64().unwrap()+count;row[field]=json!(sum);
 json!({"rule":name,"calls":c.calls[i].load(Relaxed),"hits":hits,"share":if total>0{Some(n as f64*100./total as f64)}else{None},"yield_sec":if n>0{Some(hits as f64*1e9/n as f64)}else{None}})
 }).collect::<Vec<_>>();
        row["open"] = json!(c.planned.load(Relaxed).saturating_sub(taken));
        let hist=a.histogram.iter().enumerate().map(|(i,x)|json!({"residual_rank":if i==31{"31+".into()}else{i.to_string()},"hits":x.load(Relaxed)})).collect::<Vec<_>>();
        let targets = [
            ("full", &a.full),
            ("residual", &a.residuals),
            ("quotient", &a.quotients),
        ]
        .map(|(k, q)| json!({"kind":k,"attempts":q.load(Relaxed)}));
        let proof = json!({"ratio":self.solve.zip(self.verify).filter(|x|x.1>0.).map(|(x,y)|x/y),
 "emit_rate":self.bytes.zip(self.emit).filter(|x|x.1>0.).map(|(x,y)|x as f64/(1000.*y)),
 "verify_rate":self.verify.filter(|x|*x>0.&&self.checked_cells>0).map(|x|1000.*self.checked_cells as f64/x),
 "lean":option_env!("SUDRITER_LEAN_PERCENT").and_then(|v|v.parse::<f64>().ok())});
        history.push(json!({"wall":wall, "best":best,"lower":lower,
            "warmup_end":row["warmup_end"],"sat_hit":row["sat_hit"],"unsat_proven":row["unsat_proven"]}));
        let walks = json!({"wall":wall,"lifts":row["lifts"],
            "cpu":(run.cpu > 0).then(||cpu_delta as f64/1e6/seconds),
            "cuda":(run.gpu > 0).then(||gpu_delta as f64/1e6/seconds)});
        let flips = json!({"engine":self.engine, "flips":compact_flips(run.total()),
            "total_flips":compact_flips(cumulative.total())});
        v.sample(
            status,
            json!({"history":history,"progress":[row],"rules":rules,"targets":targets,
            "flip_summary":[flips],"flip_counts":run.rows(cumulative),
            "histogram":hist,"proof":[proof],"decision":[self.decision(best,lower)],"walks":[walks]}),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_counters_keep_the_table_exact() {
        for (n, expected) in [
            (0, "0"),
            (999, "999"),
            (1024, "1.02K"),
            (999_999, "1M"),
            (650_941_255_680, "650.94B"),
            (u64::MAX, "18.45E"),
        ] {
            assert_eq!(compact_flips(n), expected);
        }
        let run = Flips { cpu: 0, gpu: 10 };
        let history = Flips {
            cpu: 7,
            gpu: u64::MAX - 17,
        };
        let rows = run.rows(history.plus(run));
        assert_eq!(rows[1]["this_run"], "0");
        assert_eq!(rows[1]["all_runs"], "7");
        assert_eq!(rows[2]["all_runs"], u64::MAX.to_string());
    }
}
