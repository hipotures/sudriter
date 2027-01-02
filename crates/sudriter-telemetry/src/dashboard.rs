//! Dataset declarations double as a type contract for the dashboard.
use super::*;
const KPI: &[(&str, &str)] = &[
    ("best", "Found ≤"),
    ("lower", "Proof ≥"),
    ("gap", "Gap"),
    ("target", "Target"),
    ("verdict", "Verdict"),
    ("stage", "Stage"),
    ("engine", "Engine"),
    ("flips", "Flips"),
    ("total_flips", "Σ Flips"),
];
pub const EXCHANGE: [(&str, &str); 5] = [
    ("dispatched", "Tasks to GPU"),
    ("candidates", "Candidates to CPU"),
    ("lifted", "Lift chunks"),
    ("gpu_lifts", "GPU lifts started"),
    ("lift_hits", "Parent models"),
];

fn dataset(id: &str, mode: &str, fields: &str) -> Value {
    let dimensions = fields
        .split_ascii_whitespace()
        .map(|name| {
            let percent = name.ends_with("_pct");
            let ty = match name {
                _ if percent || name == "new_per_min" => "number",
                "time" => "time",
                "shape" | "basis" | "phase" | "gpu" | "check" | "event" | "kind" | "rule"
                | "verdict" | "stage" | "residual_rank" | "engine" | "flips" | "total_flips"
                | "this_run" | "all_runs" | "result" | "action" | "reason" | "activity" => "string",
                "wall" | "solve_ms" | "verify_ms" | "time_ms" | "raw" | "zstd" | "share"
                | "yield_sec" | "emit_rate" | "verify_rate" | "ratio" | "flip_rate" | "lean"
                | "budget_used" | "page_ram" | "read_mib" | "cpu" | "cuda" | "memory"
                | "expanded_s" | "refuted_s" | "exclusions_s"
                | "total_s" | "last_s" | "drain_s" | "worker_s" | "plateau_s" => "number",
                _ => "integer",
            };
            let mut d = json!({"id":name,"type":ty});
            if name == "time_ms" {
                d["label"] = json!("Time");
            } else if name == "shape" && id == "root_pass" {
                d["label"] = json!("a × b × c");
            } else if name == "yield_sec" {
                d["label"] = json!("Yield");
            } else if name == "ran_count" {
                d["label"] = json!("Calls");
            } else if id == "proof_storage" && ty == "number" {
                d["label"] = json!(match name {
                    "budget_used" => "Frontier MiB",
                    "page_ram" => "Page RAM MiB",
                    _ => "Read MiB",
                });
                d["unit"] = json!("MiB");
            } else if id == "root_coverage" {
                d["label"] = json!(match name {
                    "root_settled" => "Settled",
                    "models_a" => "A",
                    "models_b" => "B",
                    "models_c" => "C",
                    "feasible_a" => "Rank A",
                    "feasible_b" => "Rank B",
                    "feasible_c" => "Rank C",
                    "root_fibers" => "Fibers",
                    _ => name,
                });
            } else if id == "exchange" {
                let (_, label) = EXCHANGE.iter().find(|(field, _)| *field == name).unwrap();
                d["label"] = json!(label);
            } else if id == "analysis" {
                d["label"] = json!(match name {
                    "seed_terms" => "Map seed terms",
                    "cpu_residuals" => "CPU residuals",
                    "cuda_windows" => "CUDA windows",
                    "sat_windows" => "SAT proposals",
                    _ => name,
                });
            } else if id == "revalidation" {
                d["label"] = json!(match name {
                    "interval_s" => "Interval (s)",
                    "drain_s" => "Drain (s)",
                    "last_s" => "Last (s)",
                    "total_s" => "Total (s)",
                    "live_before" => "Live before",
                    "live_after" => "Live after",
                    "models" => "New models",
                    "covers" => "Invalidated covers",
                    _ => name,
                });
            } else if id == "orbit_propagate" {
                d["label"] = json!(match name {
                    "depth_limit" => "Depth limit",
                    "queued" => "Queued",
                    "completed" => "Completed",
                    "skipped" => "Skipped",
                    "worker_s" => "Worker CPU (s)",
                    "blockers" => "Blockers",
                    "closed_open" => "Closed open",
                    "parent_models" => "Parent models",
                    "covers" => "Invalidated covers",
                    "cancelled_open" => "Cancelled open",
                    _ => name,
                });
            } else if matches!(
                id,
                "proof_frontier" | "proof_frontier_v2" | "frontier_summary"
            ) {
                d["label"] = json!(match name {
                    "max_depth" => "Max depth",
                    "cache_hits" => "Cache hits",
                    "witnesses" => "With model",
                    "refuted" => "Refuted",
                    "memory_pending" => "Waiting for memory",
                    "proof_limits" => "Proof limits",
                    "limited" if id == "proof_frontier_v2" => "Memory denials",
                    "limited" => "Memory skips",
                    _ => name,
                });
            }
            if ty == "time" {
                d["domain"] = json!("temporal")
            }
            if ty == "number" {
                d["precision"] = json!(if name == "memory" {
                    2
                } else if id.starts_with("rule_") && name == "wall" {
                    9
                } else {
                    4
                });
                d["domain"] = json!("continuous")
            }
            if ty == "integer" {
                d["domain"] = json!("discrete");
                d["min"] = json!(0);
                d["quantization"] = json!(1)
            }
            if matches!(
                name,
                "warmup_end"
                    | "exact_end"
                    | "limit_end"
                    | "decision_end"
                    | "open_bound"
                    | "other_end"
                    | "gap"
                    | "cpu"
                    | "cuda"
                    | "expanded_s"
                    | "refuted_s"
                    | "exclusions_s"
                    | "sat_hit"
                    | "unsat_proven"
                    | "ratio"
                    | "emit_rate"
                    | "verify_rate"
                    | "share"
                    | "yield_sec"
                    | "lean"
                    | "best"
                    | "target"
                    | "zstd"
                    | "raw"
                    | "verify_ms"
                    | "solve_ms"
                    | "depth_limit"
                    | "changed_masks"
                    | "unique_structures"
                    | "new_per_min"
            ) || percent {
                d["nullable"] = json!(true)
            }
            let unit = match name {
                "wall" | "plateau_s" => "s",
                "solve_ms" | "verify_ms" | "time_ms" => "ms",
                "raw" | "zstd" => "kB",
                "share" | "lean" => "%",
                _ if percent => "%",
                "new_per_min" => "/min",
                "yield_sec" => "cuts/s",
                "flip_rate" => "flips/s",
                "cpu" | "cuda" => "M/s",
                "expanded_s" | "refuted_s" | "exclusions_s" => "/s",
                "memory" => "MiB",
                "verify_rate" => "cells/s",
                "emit_rate" => "MB/s",
                _ => "",
            };
            if !unit.is_empty() {
                d["unit"] = json!(unit)
            }
            d
        })
        .collect::<Vec<_>>();
    json!({"id":id,"mode":mode,"dimensions":dimensions})
}
pub const CUTS: [&str; 10] = [
    "LabelCut",
    "SpanCut",
    "Weights1C",
    "Labels2A",
    "Capacity",
    "Tight",
    "Cross",
    "Profile",
    "RQ",
    "Q4",
];
fn chart(
    id: &str,
    title: &str,
    data: &str,
    x: &str,
    left: &str,
    right: &str,
    ys: &[&str],
) -> Value {
    let mut series = vec![];
    for (i, &y) in ys.iter().enumerate() {
        let marker = matches!(y, "warmup_end" | "sat_hit" | "unsat_proven");
        let t = if marker {
            "scatter"
        } else if x != "wall" || id == "frontier" {
            "bar"
        } else {
            "line"
        };
        let mut s = json!({"name":y,"type":t,"datasetIndex":0,"encode":{"x":x,"y":y}});
        if id == "frontier" {
            s["stack"] = json!("cells")
        }
        if id == "frontier_trend" {
            s["step"] = json!("end");
            s["showSymbol"] = json!(false);
            s["lineStyle"] = json!({"width": if y == "live_open" { 3 } else { 2 }});
            s["name"] = json!(match y {
                "live_open" => "Live open",
                "dirty_open" => "Dirty / uncollected",
                "open" => "Total unclosed",
                _ => y,
            });
        }
        if id == "frontier_speed" {
            // Each sample measures the interval ending at this timestamp.
            s["step"] = json!("start");
            s["connectNulls"] = json!(false);
            s["symbolSize"] = json!(4);
            s["name"] = json!(match y {
                "expanded_s" => "Expanded/s",
                "refuted_s" => "Refuted/s",
                "exclusions_s" => "Exclusions/s",
                _ => y,
            });
        }
        if id == "bounds" {
            s["step"] = json!("end");
            s["name"] = json!(if y == "best" {
                "Upper · found"
            } else {
                "Lower · proved"
            });
            s["lineStyle"] = json!({"width":3});
        }
        if !right.is_empty() && i + 1 == ys.len() {
            s["yAxisIndex"] = json!(1)
        }
        series.push(s)
    }
    let mut axes = vec![json!({"type":"value","name":left,"min":0})];
    if matches!(id, "bounds" | "frontier" | "frontier_trend" | "hist") {
        axes[0]["minInterval"] = json!(1)
    }
    if !right.is_empty() {
        axes.push(json!({"type":"value","position":"right","name":right,"min":0}))
    }
    let axis = if x == "wall" {
        json!({"type":"value","name":"s"})
    } else {
        json!({"type":"category"})
    };
    let mut option = json!({"xAxis":axis,"yAxis":axes,"series":series});
    if id == "frontier_trend" {
        option["legend"] = json!({
            "selected": {
                "Live open": true,
                "Dirty / uncollected": false,
                "Total unclosed": false
            }
        });
    }
    json!({"id":id,"title":title,"kind":"chart","datasets":[data],"option":option})
}
fn bounds() -> Value {
    let mut w = chart(
        "bounds",
        "Exact rank is proved when the two lines meet",
        "history",
        "wall",
        "Rank",
        "",
        &["best", "lower"],
    );
    w["datasets"] = json!(["history", "milestones"]);
    let series = w["option"]["series"].as_array_mut().unwrap();
    for (field, name, symbol, size) in [
        ("warmup_end", "Warmup ended", "circle", 9),
        ("open_bound", "CPU queue empty", "triangle", 12),
        ("exact_end", "Exact", "diamond", 21),
        ("decision_end", "Decided", "rect", 14),
        ("limit_end", "Time limit", "pin", 26),
        ("other_end", "Stopped", "roundRect", 12),
    ] {
        series.push(json!({"type":"scatter","name":name,"symbol":symbol,"symbolSize":size,
            "clip":false,"datasetIndex":1,"encode":{"x":"wall","y":field,"tooltip":["wall",field]}}));
    }
    w
}
fn timeline() -> Value {
    json!({"id":"timeline","title":"Root work · starts and local cuts, including nested calls",
    "kind":"chart","datasets":["rule_calls","rule_cuts"],"option":{
    "xAxis":{"type":"value","name":"s","min":0},
    "yAxis":{"type":"category","axisLabel":{"interval":0}},
    "series":[
       {"type":"scatter","name":"Started","symbol":"circle","symbolSize":14,"datasetIndex":0,
        "encode":{"x":"wall","y":"rule","tooltip":["rule","wall","count","span_us"]}},
       {"type":"scatter","name":"Local cut","symbol":"diamond","symbolSize":10,"datasetIndex":1,
        "encode":{"x":"wall","y":"rule","tooltip":["rule","wall","count","span_us"]}}
    ]}})
}
pub fn definition(cadence: u64, seconds: u64) -> Value {
    definition_for(cadence, seconds, true)
}

// Visualis checks each reused dataset against every ancestor. Keep the
// original thirteen dimensions stable, even if an intermediate run skipped
// analysis. Some histories started on the short-lived combined schema.
const PROFILE_FIELDS: &str = "wall sample_terms plateau_s profiled tight one_extra two_extra tight_a tight_b tight_c minimum_masks minimum_tight minimum_one_extra";
const MOTION_FIELDS: &str = "observations unique_structures new_per_min revisit_pct distance_from_start changed_masks \
    walk_comparisons walk_unchanged walk_returns walk_aba walk_ababa interval_comparisons interval_observations same_pct return_pct aba_pct ababa_pct";

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub enum ProfileLayout {
    #[default]
    Split,
    Combined,
}

impl ProfileLayout {
    pub fn from_definition(def: &Value) -> Option<Self> {
        let prior = def["datasets"].as_array()?.iter().find(|d| d["id"] == "analysis_profile")?;
        Some(if prior["dimensions"].as_array()?.iter().any(|d| d["id"] == "walk_comparisons") {
            Self::Combined
        } else {
            Self::Split
        })
    }

    pub fn insert(self, datasets: &mut Value, mut row: Value) {
        if self == Self::Split {
            let mut motion = json!({"wall":row["wall"]});
            for field in MOTION_FIELDS.split_ascii_whitespace() {
                motion[field] = row.as_object_mut().unwrap().remove(field).expect("motion field");
            }
            datasets["analysis_motion"] = json!([motion]);
        }
        datasets["analysis_profile"] = json!([row]);
    }
}

fn motion_chart(
    dataset_id: &str,
    id: &str,
    title: &str,
    description: &str,
    axes: (&str, &str),
    fields: &[(&str, &str, bool)],
    denominator: Option<&str>,
) -> Value {
    let ys: Vec<_> = fields.iter().map(|x| x.0).collect();
    let mut widget = chart(id, title, dataset_id, "wall", axes.0, axes.1, &ys);
    widget["description"] = json!(description);
    let opt = &mut widget["option"];
    if axes.1 == "%" {
        opt["yAxis"][1]["max"] = json!(100);
    }
    for (i, &(field, name, visible)) in fields.iter().enumerate() {
        opt["legend"]["selected"][name] = json!(visible);
        let line = &mut opt["series"][i];
        line["name"] = json!(name);
        line["step"] = json!(if denominator.is_some() { "start" } else { "end" });
        line["connectNulls"] = json!(false);
        line["symbolSize"] = json!(4);
        line["encode"]["tooltip"] = match denominator {
            Some(n) if i == 0 => json!(["wall", n, field]),
            _ => json!(["wall", field]),
        };
    }
    widget
}

pub fn add_analysis_panel(def: &mut Value, seconds: u64, layout: ProfileLayout) {
    def["datasets"].as_array_mut().unwrap().push(dataset(
        "analysis",
        "snapshot",
        "seed_terms cpu_residuals cuda_windows sat_windows",
    ));
    def["widgets"].as_array_mut().unwrap().push(json!({
        "id":"analysis","kind":"table","title":"Tensor map usage",
        "datasets":["analysis"],
        "description":"Map seed length and selections guided by contraction ranks in this run. SAT proposals are counted before size and duplicate checks. Counts measure use, not improvements."
    }));
    let datasets = def["datasets"].as_array_mut().unwrap();
    let motion = match layout {
        ProfileLayout::Split => {
            datasets.push(dataset("analysis_profile", "append", PROFILE_FIELDS));
            datasets.push(dataset("analysis_motion", "append", &format!("wall {MOTION_FIELDS}")));
            "analysis_motion"
        }
        ProfileLayout::Combined => {
            datasets.push(dataset("analysis_profile", "append", &format!("{PROFILE_FIELDS} {MOTION_FIELDS}")));
            "analysis_profile"
        }
    };
    let lines = [
        ("tight", "Zero excess", true),
        ("one_extra", "One extra", false),
        ("two_extra", "Two extra", false),
        ("tight_a", "Zero on A", false),
        ("tight_b", "Zero on B", false),
        ("tight_c", "Zero on C", false),
        ("minimum_tight", "Zero at minimum rank", true),
        ("minimum_one_extra", "One at minimum rank", true),
    ];
    let mut profile = chart(
        "activation_counts",
        "Excess active terms in verified decompositions",
        "analysis_profile",
        "wall",
        "Masks",
        "",
        &lines.map(|(field, _, _)| field),
    );
    let cadence = if seconds == 0 {
        "First and final samples only.".to_string()
    } else {
        format!("Sampled every {seconds} s and at start and finish.")
    };
    profile["description"] = json!(format!("{cadence} Latest verified sample at the best length. Minimum refers to the lowest positive rank on each axis. These counts can move in either direction."));
    let option = &mut profile["option"];
    option["yAxis"][0]["minInterval"] = json!(1);
    for (i, (field, name, visible)) in lines.into_iter().enumerate() {
        option["legend"]["selected"][name] = json!(visible);
        let series = &mut option["series"][i];
        series["name"] = json!(name);
        series["step"] = json!("end");
        series["showSymbol"] = json!(false);
        series["encode"]["tooltip"] = json!(["wall","sample_terms","profiled","minimum_masks",field]);
    }
    def["widgets"].as_array_mut().unwrap().extend([
        profile,
        json!({"id":"plateau","kind":"kpi","title":"Seconds at best length this run",
            "datasets":["analysis_profile"],"field":"plateau_s","reduce":"last"}),
    ]);
    def["widgets"].as_array_mut().unwrap().extend([
        motion_chart(
            motion, "structure_count", "Verified decompositions this run",
            "Initial model, improvements and verified CUDA samples at the best length. Reordering terms counts as the same decomposition.",
            ("Models", ""),
            &[("unique_structures", "Unique models", true), ("observations", "All samples", false)],
            None,
        ),
        motion_chart(
            motion, "structure_novelty", "New and repeated verified models",
            "Each interval compares candidates across all sampled walks. Several walks can report the same best model.",
            ("New/min", "%"),
            &[("new_per_min", "New models/min", true), ("revisit_pct", "Seen before", true)],
            Some("interval_observations"),
        ),
        motion_chart(
            motion, "structure_distance", "Masks with changed active counts",
            "Each point compares the latest verified model with the first or previous profile of this run. Only masks common to both profiles count.",
            ("Masks", ""),
            &[("distance_from_start", "Since start", true), ("changed_masks", "Since previous profile", true)],
            None,
        ),
        motion_chart(
            motion, "walk_returns", "Returns within the same CUDA walk",
            "32 warps per full or local population. A return revisits a different batch endpoint among the last eight in that walk. A-B-A includes A-B-A-B-A. Replacing a walk clears its history.",
            ("%", ""),
            &[("return_pct", "Return within 8", true), ("same_pct", "Same endpoint", true),
              ("aba_pct", "A-B-A", true), ("ababa_pct", "A-B-A-B-A", true)],
            Some("interval_comparisons"),
        ),
    ]);
    def["layout"][1]["panels"].as_array_mut().unwrap().extend([
        json!({"title":"Tensor analysis","columns":2,"widgets":["analysis","plateau","activation_counts"]}),
        json!({"title":"Search dynamics","columns":2,"widgets":["structure_count","structure_novelty","structure_distance","walk_returns"]}),
    ]);
}

pub fn add_revalidation_panel(def: &mut Value) {
    def["datasets"].as_array_mut().unwrap().push(dataset(
        "revalidation",
        "snapshot",
        "interval_s stage passes total_s drain_s last_s live_before live_after models covers",
    ));
    def["widgets"].as_array_mut().unwrap().push(json!({
        "id":"revalidation","kind":"table","title":"Periodic revalidation",
        "datasets":["revalidation"],
        "description":"Passes counts completed checks in this run. Total and last include waiting for CPU tasks to drain. Live counts, new models and invalidated covers describe the latest pass. Restore is excluded."
    }));
    let panels = def["layout"][1]["panels"].as_array_mut().unwrap();
    let index = panels.iter().position(|p| p["title"] == "Proof frontier").unwrap();
    panels.insert(index + 1, json!({
        "title":"Revalidation","columns":1,"widgets":["revalidation"]
    }));
}

pub fn add_orbit_propagate_panel(def: &mut Value) {
    def["datasets"].as_array_mut().unwrap().push(dataset(
        "orbit_propagate",
        "snapshot",
        "depth_limit queued completed skipped worker_s blockers closed_open parent_models covers cancelled_open",
    ));
    def["widgets"].as_array_mut().unwrap().push(json!({
        "id":"orbit_propagate","kind":"table","title":"Incremental orbit propagation",
        "datasets":["orbit_propagate"],
        "description":"Runs asynchronously on worker threads when a live node receives a new basis-independent witness. Depth limit empty means all depths. Blockers record verified feasible directions without allocating new nodes."
    }));
    let panels = def["layout"][1]["panels"].as_array_mut().unwrap();
    let index = panels.iter().position(|p| p["title"] == "Proof frontier").unwrap();
    panels.insert(index + 1, json!({
        "title":"Orbit propagation","columns":1,"widgets":["orbit_propagate"]
    }));
}

pub fn definition_for(cadence: u64, seconds: u64, grid: bool) -> Value {
    let mut widgets: Vec<_> = KPI.iter().map(|&(field,title)| {
        let data = match field {
            "gap" | "verdict" | "stage" => "decision",
            "engine" | "flips" | "total_flips" => "flip_summary",
            _ => "progress",
        };
        json!({"id":field,"kind":"kpi","title":title,"datasets":[data],"field":field,"reduce":"last"})
    }).collect();
    let mut fields = vec!["open"];
    fields.extend(CUTS);
    widgets.extend([
 json!({"id":"result","kind":"kpi","title":"Result","datasets":["outcome"],"field":"result","reduce":"last"}),
 bounds(),
 timeline(),
 chart("frontier_trend","Open frontier nodes","frontier_history_v2","wall","Nodes","",&["live_open","dirty_open","open"]),
 chart("frontier_speed","Frontier throughput","frontier_rates","wall","Events/s","",&["expanded_s","refuted_s","exclusions_s"]),
 json!({"id":"root_coverage","kind":"table","title":"Root directions and feasible span ranks","datasets":["root_coverage"],
 "description":"Settled includes verified models and refutations. A, B and C count feasible directions. Rank measures their span on each axis. Fibers counts distinct completed lift problems for this target."}),
 json!({"id":"tree","kind":"table","title":"Current frontier","datasets":["frontier_summary"],
 "description":"Closed includes retained models and refutations. One refutation can exclude several directions. Collection can reduce graph counts. Reclaimed memory includes released lift reservations and is cumulative per target."}),
 json!({"id":"storage","kind":"table","title":"Proof storage","datasets":["proof_storage"],
 "description":"Frontier is the budget used. Page RAM counts compressed pages and the decoded cache. Reads and hits count on-demand proof page requests in this segment, excluding checkpoint loading. Evicted counts detached closed nodes removed across segments."}),
 json!({"id":"child_rules","kind":"table","title":"Current frontier · child nodes, root revisits and nested calls","datasets":["descendant_rules"],
 "description":"Includes work restored for this target. Prunes count local cuts. Successful lifts appear as parent models in the CPU ↔ GPU table."}),
 json!({"id":"bridge","kind":"table","title":"CPU ↔ GPU and lifts","datasets":["exchange_totals"]}),
 json!({"id":"root_decisions","kind":"table","title":"Initial root pass only · direct rule probes for this target","datasets":["root_pass"],
 "description":"Skipped applies only to the initial root. A rule can still run on a smaller quotient, inside another rule or when a child refutation reaches the parent. Resume may show the saved root decisions."}),
 chart("frontier","Current grid by winning rule","progress","wall","Cells","",&fields),
 chart("cost","Root work · inclusive rule time and local cuts per second","rule_cost","rule","Share %","Cuts/s",&["share","yield_sec"]),
 chart("walk","Flip rate and cumulative lifts","walks","wall","M flips/s","Lifts",&["cpu","cuda","lifts"]),
 chart("hist","Best residual rank per lift","histogram","residual_rank","Lifts","",&["hits"]),
 chart("sizes","Certificate transport","progress","wall","kB","",&["raw","zstd"]),
 chart("timing","Search and checking time","progress","wall","ms","",&["solve_ms","verify_ms"]),
 json!({"id":"score","kind":"table","title":"Certificate and formalization","datasets":["proof"]}),
 json!({"id":"jobs","kind":"table","title":"Constructive targets","datasets":["targets"]}),
 json!({"id":"counts","kind":"table","title":"Exact flip counts","datasets":["flip_counts"]}),
 json!({"id":"breakdown","kind":"table","title":"All root passes · totals including nested calls","datasets":["rule_totals"]})
 ]);
    let mut run = json!({"cadence_s":cadence});
    if seconds > 0 {
        run["budget_s"] = json!(seconds)
    }
    let description = concat!(
        "The shortest verified decomposition gives an upper bound. The lower bound is the number of terms proved necessary. ",
        "Gap is their difference. EXACT means both agree. SAT and UNSAT decide the requested target. A timeout leaves it unresolved. ",
        "Root decisions describe direct probes on the initial tensor. A skipped probe can run later on a quotient or in a nested call. ",
        "Frontier counters include child work, root revisits and lifts for the current target, including restored work. ",
        "Closed nodes include models and refutations. Exclusions count parent directions ruled out by child refutations. ",
        "Frontier rates use work since the preceding sample. Each run and target starts with a fresh baseline. ",
        "Timeline markers group root pass events by rule in 100 ms intervals. The time is the first event and the span covers the first to last event in microseconds. ",
        "Engine identifies the flip backend. Flips shows the count and average per second for this run. Σ Flips includes all previous runs in this chain. ",
        "K, M, B and T denote thousands, millions, billions and trillions. ",
        "Root totals include nested calls and local cuts across targets and runs. Shares use the sum of inclusive rule times. ",
        "Lean coverage counts rule files with checked theorems."
    );
    // Visualis caps columns at the widget count and stretches the last widget
    // across unused columns. Keep the two rule tables last after one full row.
    let mut definition = json!({"run":run,"description":description,
 "datasets":[dataset("progress","append",&format!("time shape nnz basis phase event target best lower wall threads gpu raw zstd check solve_ms verify_ms flip_rate lifts warmup_end sat_hit unsat_proven {}",fields.join(" "))),
 dataset("history","append","wall best lower warmup_end sat_hit unsat_proven"),
 dataset("milestones","append","wall warmup_end open_bound exact_end decision_end limit_end other_end"),
 dataset("rule_calls","append","wall rule count span_us"),dataset("rule_cuts","append","wall rule count span_us"),
 dataset("outcome","snapshot","result"),
 dataset("rule_cost","snapshot","rule calls hits time_ms share yield_sec"),
 dataset("root_pass","snapshot","rule action shape target reason"),
 dataset("descendant_rules","snapshot","rule ran_count prunes time_ms"),
 dataset("frontier_history","append","wall open refuted exclusions"),
 dataset("frontier_history_v2","append","wall open live_open dirty_open refuted exclusions"),
 dataset("frontier_rates","append","wall expanded_s refuted_s exclusions_s"),
 dataset("root_coverage","snapshot","root_settled models_a models_b models_c feasible_a feasible_b feasible_c root_fibers"),
 dataset("proof_storage","snapshot","budget_used pages page_ram reads read_mib hits evicted"),
 dataset("frontier_summary","snapshot","expanded open closed witnesses refuted max_depth cache_hits exclusions restored proof_limits"),
 dataset("proof_frontier","snapshot","expanded open closed max_depth cache_hits exclusions restored memory limited"),
 dataset("proof_frontier_v2","snapshot","expanded open closed witnesses refuted max_depth cache_hits exclusions restored memory limited memory_pending proof_limits"),
 dataset("exchange","snapshot",&EXCHANGE.map(|(field, _)| field).join(" ")),
 dataset("exchange_totals","snapshot","activity count"),
 dataset("decision","snapshot","gap verdict stage"),
 dataset("walks","append","wall cpu cuda lifts"),
 dataset("flip_summary","snapshot","engine flips total_flips"),
 dataset("flip_counts","snapshot","engine this_run all_runs"),
 dataset("rule_totals","snapshot","rule calls hits time_ms share yield_sec"),dataset("histogram","snapshot","residual_rank hits"),
 dataset("proof","snapshot","ratio emit_rate verify_rate lean"),dataset("targets","snapshot","kind attempts")],
 "widgets":widgets,"layout":[{"title":"Sudriter","panels":[{"title":"Result","columns":1,"widgets":["result"]}]},
 {"title":"Search","panels":[
 {"title":"Rank bounds","columns":3,"widgets":KPI.iter().map(|x|x.0).collect::<Vec<_>>()},
 {"title":"Convergence","columns":2,"widgets":["bounds","frontier_trend"]},
 {"title":"Proof frontier","columns":2,"widgets":["frontier_speed","root_coverage","tree","storage"]},
 {"title":"Current target","columns":3,"widgets":["counts","jobs","bridge","child_rules","root_decisions"]},
 {"title":"CPU reductions","columns":1,"widgets":["timeline"]},
 {"title":"Mixed projections","columns":1,"widgets":["frontier"]},
 {"title":"Rule efficiency","columns":2,"widgets":["cost","breakdown"]},
 {"title":"Construction and lifting","columns":2,"widgets":["walk","hist"]},
 {"title":"Evidence","columns":2,"widgets":["timing","sizes","score"]}]}]});
    if !grid {
        definition["widgets"]
            .as_array_mut()
            .unwrap()
            .retain(|w| w["id"] != "frontier");
        definition["layout"][1]["panels"]
            .as_array_mut()
            .unwrap()
            .retain(|p| p["widgets"][0] != "frontier");
    }
    definition
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn revalidation_is_an_optional_snapshot_for_both_layouts() {
        for grid in [false, true] {
            let mut def = definition_for(5, 120, grid);
            assert!(!def.to_string().contains("revalidation"));
            add_revalidation_panel(&mut def);
            let dataset = def["datasets"].as_array().unwrap().last().unwrap();
            assert_eq!(dataset["id"], "revalidation");
            assert_eq!(dataset["mode"], "snapshot");
            let dims = dataset["dimensions"].as_array().unwrap();
            for (name, ty) in [
                ("passes", "integer"),
                ("stage", "string"),
                ("last_s", "number"),
                ("live_before", "integer"),
                ("live_after", "integer"),
            ] {
                assert!(dims.iter().any(|d| d["id"] == name && d["type"] == ty));
            }
            assert!(def["layout"][1]["panels"].as_array().unwrap().iter()
                .any(|panel| panel["widgets"] == json!(["revalidation"])));
        }
    }

    #[test]
    fn orbit_propagate_is_an_optional_snapshot_for_both_layouts() {
        for grid in [false, true] {
            let mut def = definition_for(5, 120, grid);
            assert!(!def.to_string().contains("orbit_propagate"));
            add_orbit_propagate_panel(&mut def);
            let dataset = def["datasets"].as_array().unwrap().last().unwrap();
            assert_eq!(dataset["id"], "orbit_propagate");
            assert_eq!(dataset["mode"], "snapshot");
            let dims = dataset["dimensions"].as_array().unwrap();
            for (name, ty) in [
                ("depth_limit", "integer"),
                ("queued", "integer"),
                ("completed", "integer"),
                ("worker_s", "number"),
                ("blockers", "integer"),
                ("closed_open", "integer"),
                ("covers", "integer"),
                ("cancelled_open", "integer"),
            ] {
                assert!(dims.iter().any(|d| d["id"] == name && d["type"] == ty));
            }
            assert!(dims
                .iter()
                .any(|d| d["id"] == "depth_limit" && d["nullable"] == json!(true)));
            assert!(def["layout"][1]["panels"].as_array().unwrap().iter()
                .any(|panel| panel["widgets"] == json!(["orbit_propagate"])));
        }
    }

    #[test]
    fn frontier_charts_keep_history_and_separate_counts_from_rates() {
        let def = definition_for(5, 120, false);
        let find = |group: &str, id: &str| {
            def[group]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["id"] == id)
                .unwrap()
        };
        assert_eq!(
            find("datasets", "frontier_history"),
            &dataset("frontier_history", "append", "wall open refuted exclusions")
        );
        assert_eq!(
            find("datasets", "frontier_history_v2"),
            &dataset(
                "frontier_history_v2",
                "append",
                "wall open live_open dirty_open refuted exclusions"
            )
        );
        let trend = &find("widgets", "frontier_trend");
        assert_eq!(trend["datasets"], json!(["frontier_history_v2"]));
        assert_eq!(
            trend["option"]["legend"]["selected"],
            json!({
                "Live open": true,
                "Dirty / uncollected": false,
                "Total unclosed": false
            })
        );
        let series = trend["option"]["series"].as_array().unwrap();
        assert_eq!(series.len(), 3);
        for (i, (field, name)) in [
            ("live_open", "Live open"),
            ("dirty_open", "Dirty / uncollected"),
            ("open", "Total unclosed"),
        ]
        .iter()
        .enumerate()
        {
            assert_eq!(series[i]["encode"]["y"], *field);
            assert_eq!(series[i]["name"], *name);
            assert_eq!(series[i]["step"], "end");
        }
        let rates = find("datasets", "frontier_rates");
        assert_eq!(rates["mode"], "append");
        let speed = &find("widgets", "frontier_speed")["option"]["series"];
        assert_eq!(speed.as_array().unwrap().len(), 3);
        for (i, field) in ["expanded_s", "refuted_s", "exclusions_s"]
            .iter()
            .enumerate()
        {
            let dimension = &rates["dimensions"][i + 1];
            assert_eq!(dimension["id"], *field);
            assert_eq!(dimension["type"], "number");
            assert_eq!(dimension["nullable"], true);
            assert_eq!(speed[i]["encode"]["y"], *field);
            assert_eq!(speed[i]["connectNulls"], false);
        }
        assert_eq!(find("datasets", "root_coverage")["mode"], "snapshot");
    }
}
