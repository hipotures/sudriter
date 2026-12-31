//! Dataset declarations double as a type contract for the dashboard.
use super::*;
const KPI: &[(&str, &str)] = &[
    ("best", "Best"),
    ("lower", "Lower"),
    ("gap", "Gap"),
    ("target", "Target"),
    ("verdict", "Verdict"),
    ("stage", "Stage"),
    ("engine", "Engine"),
    ("flips", "Flips"),
    ("total_flips", "Σ Flips"),
];
fn dataset(id: &str, mode: &str, fields: &str) -> Value {
    let dimensions = fields
        .split_ascii_whitespace()
        .map(|name| {
            let ty = match name {
                "time" => "time",
                "shape" | "basis" | "phase" | "gpu" | "check" | "event" | "kind" | "rule"
                | "verdict" | "stage" | "residual_rank" | "engine" | "flips" | "total_flips"
                | "this_run" | "all_runs" => "string",
                "wall" | "solve_ms" | "verify_ms" | "time_ms" | "raw" | "zstd" | "share"
                | "yield_sec" | "emit_rate" | "verify_rate" | "ratio" | "flip_rate" | "lean"
                | "cpu" | "cuda" => "number",
                _ => "integer",
            };
            let mut d = json!({"id":name,"type":ty});
            if name == "time_ms" {
                d["label"] = json!("Time");
            } else if name == "yield_sec" {
                d["label"] = json!("Yield");
            }
            if ty == "time" {
                d["domain"] = json!("temporal")
            }
            if ty == "number" {
                d["precision"] = json!(4);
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
                    | "gap"
                    | "cpu"
                    | "cuda"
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
            ) {
                d["nullable"] = json!(true)
            }
            let unit = match name {
                "wall" => "s",
                "solve_ms" | "verify_ms" | "time_ms" => "ms",
                "raw" | "zstd" => "kB",
                "share" | "lean" => "%",
                "yield_sec" => "cuts/s",
                "flip_rate" => "flips/s",
                "cpu" | "cuda" => "M/s",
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
        if id == "bounds" && !marker {
            s["step"] = json!("end")
        }
        if !right.is_empty() && i + 1 == ys.len() {
            s["yAxisIndex"] = json!(1)
        }
        series.push(s)
    }
    let mut axes = vec![json!({"type":"value","name":left,"min":0})];
    if matches!(id, "bounds" | "frontier" | "hist") {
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
    json!({"id":id,"title":title,"kind":"chart","datasets":[data],"option":{"xAxis":axis,"yAxis":axes,"series":series}})
}
pub fn definition(cadence: u64, seconds: u64) -> Value {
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
 chart("bounds","Best verified decomposition and proven lower bound","history","wall","Rank","",&["best","lower","warmup_end","sat_hit","unsat_proven"]),
 chart("frontier","Current grid by winning rule","progress","wall","Cells","",&fields),
 chart("cost","Inclusive rule time and yield","rule_totals","rule","Share %","Cuts/s",&["share","yield_sec"]),
 chart("walk","Flip rate and cumulative lifts","walks","wall","M flips/s","Lifts",&["cpu","cuda","lifts"]),
 chart("hist","Best residual rank per lift","histogram","residual_rank","Lifts","",&["hits"]),
 chart("sizes","Certificate transport","progress","wall","kB","",&["raw","zstd"]),
 chart("timing","Search and checking time","progress","wall","ms","",&["solve_ms","verify_ms"]),
 json!({"id":"score","kind":"table","title":"Certificate and formalization","datasets":["proof"]}),
 json!({"id":"jobs","kind":"table","title":"Constructive targets","datasets":["targets"]}),
 json!({"id":"counts","kind":"table","title":"Exact flip counts","datasets":["flip_counts"]}),
 json!({"id":"breakdown","kind":"table","title":"Rule totals","datasets":["rule_totals"]})
 ]);
    let mut run = json!({"cadence_s":cadence});
    if seconds > 0 {
        run["budget_s"] = json!(seconds)
    }
    json!({"run":run,"description":"Best is the length of the shortest verified decomposition. Lower is the proven rank bound. Gap is their difference. EXACT means the bounds meet. SAT and UNSAT decide only the requested target. A timeout leaves the target unresolved. Engine identifies the flip backend. Flips shows the count and average per second for this run. Σ Flips includes all previous runs in this chain. K, M, B and T denote thousands, millions, billions and trillions. The exact counts table separates CPU and GPU work. The rate chart uses intervals between samples. Rule totals add calls, exclusions and inclusive time across budgets and runs. Shares use the sum of measured rule times. Open includes pending cells. Lean coverage counts rule files with checked theorems.",
 "datasets":[dataset("progress","append",&format!("time shape nnz basis phase event target best lower wall threads gpu raw zstd check solve_ms verify_ms flip_rate lifts warmup_end sat_hit unsat_proven {}",fields.join(" "))),
 dataset("history","append","wall best lower warmup_end sat_hit unsat_proven"),
 dataset("decision","snapshot","gap verdict stage"),
 dataset("walks","append","wall cpu cuda lifts"),
 dataset("flip_summary","snapshot","engine flips total_flips"),
 dataset("flip_counts","snapshot","engine this_run all_runs"),
 dataset("rule_totals","snapshot","rule calls hits time_ms share yield_sec"),dataset("histogram","snapshot","residual_rank hits"),
 dataset("proof","snapshot","ratio emit_rate verify_rate lean"),dataset("targets","snapshot","kind attempts")],
 "widgets":widgets,"layout":[{"title":"Sudriter","panels":[
 {"title":"Rank bounds","columns":3,"widgets":KPI.iter().map(|x|x.0).collect::<Vec<_>>()},
 {"title":"Convergence","columns":1,"widgets":["bounds"]},
 {"title":"Mixed projections","columns":1,"widgets":["frontier"]},
 {"title":"Rule efficiency","columns":2,"widgets":["cost","breakdown"]},
 {"title":"Construction and lifting","columns":2,"widgets":["walk","hist","counts","jobs"]},
 {"title":"Evidence","columns":2,"widgets":["timing","sizes","score"]}]}]})
}
