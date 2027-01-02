use super::*;
use metrics::RuleTotals;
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

fn memory_indicator(tree: frontier::Metrics) -> String {
    if tree.limited == 0 && tree.memory_pending == 0 {
        return String::new();
    }
    format!(
        " · Memory {:.2} MiB ({} denied, {} waiting)",
        tree.bytes as f64 / 1_048_576.0,
        tree.limited,
        tree.memory_pending
    )
}

fn compact_flips(count: u64) -> String {
    let mut value = count as f64;
    let mut suffix = "";
    for next in ["K", "M", "B", "T", "P", "E"] {
        if value < 999.5 {
            break;
        }
        value /= 1000.;
        suffix = next;
    }
    if value >= 9.95 || suffix.is_empty() {
        return format!("{value:.0}{suffix}");
    }
    let digits = format!("{value:.1}");
    format!(
        "{}{suffix}",
        digits.trim_end_matches('0').trim_end_matches('.')
    )
}

fn flips_with_rate(count: u64, wall: f64) -> String {
    let flips = compact_flips(count);
    if count == 0 || wall <= 0. {
        return flips;
    }
    let average = compact_flips((count as f64 / wall).round() as u64);
    format!("{flips} {average}/s")
}

#[derive(Default)]
struct FrontierRates {
    target: Option<usize>,
    totals: [u64; 3],
}

impl FrontierRates {
    /// Rates measure work between two observations of the same target. A
    /// new segment takes its first reading after restoring the graph.
    fn sample(
        &mut self,
        target: Option<usize>,
        tree: frontier::Metrics,
        seconds: f64,
    ) -> [Option<f64>; 3] {
        let totals = [
            tree.expanded,
            tree.cumulative_refuted,
            tree.cumulative_exclusions,
        ];
        let prev = std::mem::replace(self, Self { target, totals });
        if target.is_none()
            || target != prev.target
            || seconds <= 0.
            || totals.iter().zip(prev.totals).any(|(&n, old)| n < old)
        {
            return [None; 3];
        }
        std::array::from_fn(|i| Some((totals[i] - prev.totals[i]) as f64 / seconds))
    }
}

// Visualis retains an omitted snapshot until the next complete replacement.
// Keep append datasets and the terminal measurement self-contained.
const REPEATED_TABLES: [&str; 6] = [
    "root_pass",
    "rule_cost",
    "descendant_rules",
    "histogram",
    "proof",
    "targets",
];

#[derive(Default)]
struct SnapshotCache([Value; REPEATED_TABLES.len()]);

impl SnapshotCache {
    fn omit_unchanged(&mut self, datasets: &mut Value) {
        let rows = datasets.as_object_mut().unwrap();
        for (name, previous) in REPEATED_TABLES.into_iter().zip(&mut self.0) {
            if let Some(current) = rows.get(name) {
                if current == previous {
                    rows.remove(name);
                } else {
                    previous.clone_from(current);
                }
            }
        }
    }
}

pub struct Live {
    pub problem: String,
    pub id: String,
    pub view: Option<View>,
    pub checkpoint: Option<Vec<wide::Term>>,
    pub shape: String,
    pub basis: String,
    pub nnz: u32,
    pub threads: usize,
    pub started: Instant,
    pub phase: &'static str,
    pub target: Option<usize>,
    pub upper: Option<usize>,
    pub lower: usize,
    pub shared_bound: Option<crate::shared_products::Bound>,
    pub lower_cert: Option<crate::resume::LowerCert>,
    previous_lower: usize,
    proof_reported: bool,
    profile_started: bool,
    profile_layout: sudriter_telemetry::ProfileLayout,
    pub raw: Option<usize>,
    pub bytes: Option<usize>,
    pub solve: Option<f64>,
    pub verify: Option<f64>,
    pub emit: Option<f64>,
    pub stats: Arc<Counters>,
    finished: RuleTotals,
    pub(super) previous_rules: RuleTotals,
    pub activity: Arc<Activity>,
    pub verified: bool,
    pub checked_cells: usize,
    pub(super) inherited: Flips,
    previous: Flips,
    frontier_rates: FrontierRates,
    snapshots: SnapshotCache,
    engine: &'static str,
    reported: usize,
    prev: Instant,
}
pub struct Display<'a> {
    pub title: &'a str,
    pub problem: String,
    pub cap: Option<usize>,
    pub revalidate_secs: u64,
    pub orbit_propagate: bool,
    pub analysis_secs: Option<u64>,
}

fn milestone(wall: f64, field: &str, value: usize) -> Value {
    let mut m = json!({"wall":wall,"warmup_end":null,"open_bound":null,"exact_end":null,"decision_end":null,"limit_end":null,"other_end":null});
    m[field] = json!(value);
    m
}
impl Live {
    pub fn new(
        t: &wide::Tensor,
        basis: String,
        threads: usize,
        display: Display<'_>,
        secs: u64,
        history: Option<&resume::History>,
        backend: &dyn ConstructiveBackend,
    ) -> Result<Self> {
        let profile_layout = history.map(|h| h.profile_layout).unwrap_or_default();
        let view = if std::env::var_os("VISUALIS_SPOOL").is_some() {
            let mut dims = t.dims;
            dims.sort_unstable();
            let mut def = sudriter_telemetry::definition_for(
                5,
                secs,
                rules::mixed_grid::MixedGrid::eligible(dims, display.cap),
            );
            if display.revalidate_secs > 0 {
                sudriter_telemetry::add_revalidation_panel(&mut def);
            }
            if display.orbit_propagate {
                sudriter_telemetry::add_orbit_propagate_panel(&mut def);
            }
            if let Some(seconds) = display.analysis_secs {
                sudriter_telemetry::add_analysis_panel(&mut def, seconds, profile_layout);
            }
            if let Some(h) = history {
                h.annotate(&mut def);
            }
            Some(View::open(display.title, def)?)
        } else {
            None
        };
        let [a, b, c] = t.dims;
        let lower = t.ranks().into_iter().max().unwrap();
        let mut live = Self {
            problem: display.problem,
            proof_reported: false,
            profile_started: false,
            profile_layout,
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
            shared_bound: None,
            lower_cert: None,
            raw: None,
            bytes: None,
            solve: None,
            verify: None,
            emit: None,
            stats: Arc::default(),
            finished: RuleTotals::default(),
            previous_rules: RuleTotals::default(),
            activity: Arc::default(),
            verified: false,
            checked_cells: 0,
            inherited: Flips::default(),
            previous: Flips::default(),
            frontier_rates: FrontierRates::default(),
            snapshots: SnapshotCache::default(),
            engine: if history.is_none() {
                "—"
            } else if !backend.enabled() {
                "OFF"
            } else if backend.device().is_some() {
                "GPU"
            } else {
                "CPU"
            },
            reported: 0,
            prev: Instant::now(),
        };
        live.activity = Arc::new(Activity::with_walk_salt(u64::from_str_radix(
            &live.id[..16],
            16,
        )?));
        if let Some(h) = history {
            h.restore(&mut live)?;
            live.previous_lower = live.lower;
        }
        Ok(live)
    }
    pub(super) fn begin_budget(&mut self, active: Arc<Counters>) {
        self.lower = self.current_lower();
        self.finished.include(&self.stats);
        if self.view.is_some() {
            active
                .timeline
                .get_or_init(|| RuleTimeline::new(self.started, self.threads));
        }
        self.proof_reported = false;
        self.stats = active;
    }

    pub(super) fn run_rules(&self) -> RuleTotals {
        let mut totals = self.finished.clone();
        totals.include(&self.stats);
        totals
    }

    pub(super) fn all_rules(&self) -> RuleTotals {
        self.run_rules().combined(&self.previous_rules)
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
        json!({"time":timestamp(),"phase":self.phase,"target":self.target,"upper":self.best(),
            "lower":self.current_lower(),"cells":self.stats.cells.load(Relaxed),
            "frontier":self.activity.frontier.metrics(),"verified":self.verified,
            "cpu_flips":self.flips().cpu,"gpu_flips":self.flips().gpu,
            "gpu_batches":self.activity.gpu_batches.load(Relaxed),
            "lifts":self.activity.lifts.load(Relaxed),
            "wall_s":self.started.elapsed().as_secs_f64()})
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
    fn result_line(&self, best: Option<usize>, lower: usize, tree: frontier::Metrics) -> String {
        let depth = tree.max_depth;
        let range = match best {
            Some(b) if b == lower => format!("Rank {b}"),
            Some(b) => format!("Rank {lower}–{b}"),
            None => format!("Rank ≥ {lower}"),
        };
        let target = self
            .target
            .map_or_else(|| "rank".to_string(), |r| format!("rank ≤ {r}"));
        let detail = match self.phase {
            "EXACT" => "Optimal rank proved".to_string(),
            "SAT" => format!("Verified decomposition meets {target}"),
            "UNSAT" | "VERIFIED" => format!("Certified · {target} impossible"),
            "TIME LIMIT" => format!("Time limit · {target} unresolved"),
            "UNKNOWN" if tree.reclaim_stalled => format!(
                "Frontier paused · {} pressure passes without proof progress · {target} unresolved",
                tree.reclaim_streak
            ),
            "UNKNOWN"
                if self.engine == "OFF"
                    && tree.memory_pending == 0
                    && (tree.idle || self.stats.reduction_open.get().is_some()) =>
            {
                format!("Proof frontier exhausted · flips disabled · {target} unresolved")
            }
            "UNKNOWN" => format!("Search ended · {target} unresolved"),
            "STOPPED" => format!("Stopped · {target} unresolved"),
            "FAILED" => "Run failed".to_string(),
            "WARMUP" => format!("{} searching for a shorter decomposition", self.engine),
            "BOUNDARY_RACE" if self.engine == "—" => "Measuring CPU reductions".to_string(),
            "BOUNDARY_RACE" if self.engine == "OFF" && tree.idle && tree.memory_pending > 0 => {
                format!("CPU stalled · proofs only for {target}")
            }
            "BOUNDARY_RACE"
                if self.engine == "OFF"
                    && (tree.idle || tree.expanded == 0)
                    && self.stats.reduction_open.get().is_some() =>
            {
                format!("CPU queue empty · proofs only for {target}")
            }
            "BOUNDARY_RACE" if self.engine == "OFF" && depth > 0 => {
                format!("CPU tree reached depth {depth} · proofs only for {target}")
            }
            "BOUNDARY_RACE" if self.engine == "OFF" => {
                format!("CPU proofs only for {target}")
            }
            "BOUNDARY_RACE" if tree.idle && tree.memory_pending > 0 => {
                format!("CPU stalled · {} searching for {target}", self.engine)
            }
            "BOUNDARY_RACE"
                if (tree.idle || tree.expanded == 0)
                    && self.stats.reduction_open.get().is_some() =>
            {
                format!("CPU queue empty · {} searching for {target}", self.engine)
            }
            "BOUNDARY_RACE" if depth > 0 => {
                format!(
                    "CPU tree reached depth {depth} · {} searching for {target}",
                    self.engine
                )
            }
            "BOUNDARY_RACE" => format!("CPU reductions and {} search for {target}", self.engine),
            "EMIT_CERT" => "Writing proof".to_string(),
            "VERIFY" => "Checking proof".to_string(),
            _ => "Finished".to_string(),
        };
        let reclaimed = if tree.reclaimed_bytes > 0 {
            format!(
                " · Reclaimed {:.1} MiB ({} nodes removed)",
                tree.reclaimed_bytes as f64 / 1_048_576.0,
                tree.collected_nodes
            )
        } else {
            String::new()
        };
        let blocked: String = tree
            .blocked_axes
            .iter()
            .zip(['A', 'B', 'C'])
            .filter_map(|(hit, label)| hit.then_some(label))
            .collect();
        let coverage = if blocked.is_empty() {
            String::new()
        } else {
            format!(" · Covers blocked on {blocked}")
        };
        format!(
            "{} · {range} · {detail}{coverage}{}{reclaimed}",
            self.problem,
            memory_indicator(tree)
        )
    }
    fn profile_row(&self, wall: f64) -> Option<Value> {
        let mut row = json!(self.activity.analysis.as_ref()?.profile()?);
        row["wall"] = json!(wall);
        Some(row)
    }

    // A separate measurement leaves heartbeat rate baselines and rule
    // timelines intact even when the requested interval is below five seconds.
    pub fn publish_profile(&self) -> Result<()> {
        if let Some(row) = self.profile_row(self.started.elapsed().as_secs_f64())
            && let Some(v) = &self.view
        {
            let mut datasets = json!({});
            self.profile_layout.insert(&mut datasets, row);
            v.sample("running", datasets)?;
        }
        Ok(())
    }

    pub fn publish(&mut self, status: &str, event: &str) -> Result<()> {
        let Some(v) = &self.view else {
            if !self.profile_started && let Some(guide) = &self.activity.analysis {
                self.profile_started = guide.profile().is_some();
            }
            return Ok(());
        };
        let c = &self.stats;
        let a = &self.activity;
        // These counters describe one target, including work restored for it.
        // Sample once per publication so the status and tables agree.
        let tree = a.frontier.metrics();
        let run = self.flips();
        let cumulative = self.inherited.plus(run);
        let marks = c
            .timeline
            .get()
            .map(RuleTimeline::drain)
            .unwrap_or_default();
        let now = Instant::now();
        let elapsed = (now - self.prev).as_secs_f64();
        let [expanded_s, refuted_s, exclusions_s] = self.frontier_rates.sample(
            self.target.filter(|_| self.phase != "WARMUP"),
            tree,
            elapsed,
        );
        let seconds = elapsed.max(1e-8);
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
        let mut milestones = Vec::new();
        if !self.proof_reported
            && let Some(&when) = c.reduction_open.get()
        {
            let time = when.saturating_duration_since(self.started).as_secs_f64();
            milestones.push(milestone(time, "open_bound", lower));
            if lower > self.previous_lower {
                let index = history.partition_point(|p| p["wall"].as_f64().unwrap() <= time);
                let at_bound = history
                    .get(index.wrapping_sub(1))
                    .map(|row| row["best"].clone())
                    .or_else(|| self.upper.map(|b| json!(b)))
                    .unwrap_or(Value::Null);
                for row in &mut history[index..] {
                    row["lower"] = json!(lower);
                }
                history.insert(index,json!({"wall":time,"best":at_bound,"lower":lower,"warmup_end":null,"sat_hit":null,"unsat_proven":null}));
            }
            self.proof_reported = true;
        }
        self.previous_lower = lower;
        let wall = self.started.elapsed().as_secs_f64();
        drop(descent);
        if event == "warmup_end"
            && let Some(r) = best
        {
            milestones.push(milestone(wall, "warmup_end", r));
        }
        if event == "end" {
            let field = match self.phase {
                "EXACT" => "exact_end",
                "TIME LIMIT" => "limit_end",
                "SAT" | "UNSAT" | "VERIFIED" => "decision_end",
                _ => "other_end",
            };
            let y = if matches!(self.phase, "VERIFIED" | "UNSAT") {
                lower
            } else {
                best.unwrap_or(lower)
            };
            milestones.push(milestone(wall, field, y));
        }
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
        for (name, counter) in NAMES.into_iter().zip(&c.cell_rules) {
            let count = counter.load(Relaxed);
            taken += count;
            let field = match name {
                "1C" => "Weights1C",
                "Labels2A" | "SpanCut" | "Capacity" | "Tight" | "Cross" | "Profile" | "RQ"
                | "Q4" => name,
                _ => "LabelCut",
            };
            row[field] = json!(row[field].as_u64().unwrap() + count);
        }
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
        let flips = json!({"engine":self.engine, "flips":flips_with_rate(run.total(), wall),
            "total_flips":compact_flips(cumulative.total())});
        let totals = self.all_rules().dashboard();
        let mut descendants = a.frontier.rule_totals();
        descendants.sort_by_key(|row| std::cmp::Reverse(row.ran_count));
        let costs = totals
            .iter()
            .filter(|w| w["calls"] != 0)
            .collect::<Vec<_>>();
        let mut calls = Vec::new();
        let mut cuts = Vec::new();
        for m in marks {
            let rows = if m.cut { &mut cuts } else { &mut calls };
            rows.push(json!({"wall":m.first_ns as f64/1e9,"rule":NAMES[m.rule],"count":m.count,"span_us":(m.last_ns-m.first_ns)/1000}));
        }
        // Keep the numeric snapshots for continuations. The visible table
        // omits memory columns because Visualis always shows every header.
        let front = json!({"expanded":tree.expanded,"open":tree.open,"closed":tree.closed,
            "max_depth":tree.max_depth,"cache_hits":tree.cache_hits,"exclusions":tree.exclusions,
            "restored":tree.restored,"memory":tree.bytes as f64 / 1_048_576.0,"limited":tree.limited});
        let mut detailed = front.clone();
        detailed["witnesses"] = json!(tree.witnesses);
        detailed["refuted"] = json!(tree.refuted);
        detailed["memory_pending"] = json!(tree.memory_pending);
        detailed["proof_limits"] = json!(tree.proof_limits);
        let mut summary = detailed.clone();
        summary
            .as_object_mut()
            .unwrap()
            .retain(|field, _| !matches!(field.as_str(), "memory" | "limited" | "memory_pending"));
        let exchange = json!({"dispatched":tree.dispatched,"candidates":tree.candidates,"lifted":tree.lifted,
            "gpu_lifts":tree.gpu_lifts,"lift_hits":tree.lift_hits});
        let exchange_totals = sudriter_telemetry::EXCHANGE
            .map(|(field, label)| json!({"activity":label,"count":exchange[field]}));
        let [feasible_a, feasible_b, feasible_c] = tree.feasible_rank;
        let [models_a, models_b, models_c] = tree.root_feasible;
        let dirty_open = tree.open.saturating_sub(tree.live_open);
        let mut datasets = json!({"history":history,"progress":[row],"rule_totals":totals,"targets":targets,
            "outcome":[{"result":self.result_line(best,lower,tree)}],"rule_calls":calls,"rule_cuts":cuts,"rule_cost":costs,"milestones":milestones,
            "root_pass":metrics::root_pass(c),
            "descendant_rules":descendants,
            "proof_frontier":[front],"proof_frontier_v2":[detailed],
            "frontier_summary":[summary],
            "proof_storage":[{"budget_used":tree.bytes as f64 / 1_048_576.0,
                "pages":tree.proof_pages,"page_ram":tree.proof_resident_bytes as f64 / 1_048_576.0,
                "reads":tree.proof_page_reads,"read_mib":tree.proof_read_bytes as f64 / 1_048_576.0,
                "hits":tree.proof_cache_hits,"evicted":tree.evicted_closed}],
            "frontier_history":[{"wall":wall,"open":tree.open,"refuted":tree.refuted,"exclusions":tree.exclusions}],
            "frontier_history_v2":[{"wall":wall,"open":tree.open,"live_open":tree.live_open,"dirty_open":dirty_open,"refuted":tree.refuted,"exclusions":tree.exclusions}],
            "frontier_rates":[{"wall":wall,"expanded_s":expanded_s,"refuted_s":refuted_s,"exclusions_s":exclusions_s}],
            "root_coverage":[{"root_settled":tree.root_settled,
                "models_a":models_a,"models_b":models_b,"models_c":models_c,"feasible_a":feasible_a,"feasible_b":feasible_b,
                "feasible_c":feasible_c,"root_fibers":tree.root_fibers}],
            "exchange":[exchange],"exchange_totals":exchange_totals,
            "flip_summary":[flips],"flip_counts":run.rows(cumulative),
            "histogram":hist,"proof":[proof],"decision":[self.decision(best,lower)],"walks":[walks]});
        if let Some(stats) = a.frontier.revalidation() {
            datasets["revalidation"] = json!([stats]);
        }
        if let Some(stats) = a.frontier.orbit_propagate() {
            datasets["orbit_propagate"] = json!([stats]);
        }
        if let Some(guide) = &a.analysis {
            datasets["analysis"] = json!([guide.stats()]);
            if (!self.profile_started || event == "end")
                && let Some(row) = self.profile_row(wall)
            {
                self.profile_layout.insert(&mut datasets, row);
                self.profile_started = true;
            }
        }
        if status == "running" {
            self.snapshots.omit_unchanged(&mut datasets);
        }
        v.sample(status, datasets)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frontier_rates_exclude_restores_and_survive_collection() {
        let mut rates = FrontierRates::default();
        let mut tree = frontier::Metrics {
            expanded: 1_000_000,
            cumulative_refuted: 900_000,
            cumulative_exclusions: 950_000,
            refuted: 40,
            exclusions: 80,
            ..Default::default()
        };
        assert_eq!(rates.sample(Some(31), tree, 0.001), [None; 3]);
        tree.expanded += 21;
        tree.cumulative_refuted += 10;
        tree.cumulative_exclusions += 15;
        tree.refuted -= 30;
        tree.exclusions -= 60;
        assert_eq!(
            rates.sample(Some(31), tree, 2.),
            [Some(10.5), Some(5.), Some(7.5)]
        );
        assert_eq!(rates.sample(Some(31), tree, 5.), [Some(0.); 3]);
        assert_eq!(rates.sample(Some(30), tree, 0.001), [None; 3]);
        tree.cumulative_refuted = 0;
        assert_eq!(rates.sample(Some(30), tree, 1.), [None; 3]);
        tree.cumulative_refuted = 1;
        assert_eq!(
            rates.sample(Some(30), tree, 2.),
            [Some(0.), Some(0.5), Some(0.)]
        );
        assert_eq!(rates.sample(Some(30), tree, 0.), [None; 3]);
        assert_eq!(rates.sample(None, tree, 1.), [None; 3]);
        assert_eq!(rates.sample(Some(30), tree, 1.), [None; 3]);
    }

    #[test]
    fn unchanged_snapshots_are_omitted_but_a_clear_is_published() {
        let mut cache = SnapshotCache::default();
        let sample = json!({"root_pass":[{"rule":"Capacity"}],"history":[{"wall":0.0}]});
        let mut first = sample.clone();
        cache.omit_unchanged(&mut first);
        assert_eq!(first, sample);
        let mut second = sample.clone();
        cache.omit_unchanged(&mut second);
        assert!(second.get("root_pass").is_none());
        assert_eq!(second["history"], sample["history"]);
        let mut clear = json!({"root_pass":[]});
        cache.omit_unchanged(&mut clear);
        assert_eq!(clear["root_pass"], json!([]));
        cache.omit_unchanged(&mut clear);
        assert!(clear.get("root_pass").is_none());
    }

    #[test]
    fn memory_indicator_only_appears_for_denials_or_waits() {
        let mut tree = frontier::Metrics {
            bytes: 3 * 524_288,
            proof_limits: 6,
            ..Default::default()
        };
        assert_eq!(memory_indicator(tree), "");
        tree.memory_pending = 2;
        assert_eq!(
            memory_indicator(tree),
            " · Memory 1.50 MiB (0 denied, 2 waiting)"
        );
        tree.limited = 7;
        assert_eq!(
            memory_indicator(tree),
            " · Memory 1.50 MiB (7 denied, 2 waiting)"
        );
        tree.memory_pending = 0;
        assert_eq!(
            memory_indicator(tree),
            " · Memory 1.50 MiB (7 denied, 0 waiting)"
        );
    }

    #[test]
    fn compact_counters_keep_the_table_exact() {
        for (n, expected) in [
            (0, "0"),
            (999, "999"),
            (1024, "1K"),
            (999_999, "1M"),
            (100_000_000, "100M"),
            (999_499_999, "999M"),
            (999_500_000, "1B"),
            (650_941_255_680, "651B"),
            (u64::MAX, "18E"),
        ] {
            assert_eq!(compact_flips(n), expected);
        }
        assert_eq!(flips_with_rate(0, 0.), "0");
        assert_eq!(flips_with_rate(315_124_699_136, 120.), "315B 2.6B/s");
        assert_eq!(flips_with_rate(36_000_000, 30.), "36M 1.2M/s");
        assert_eq!(flips_with_rate(2_400_000_000, 2.), "2.4B 1.2B/s");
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
