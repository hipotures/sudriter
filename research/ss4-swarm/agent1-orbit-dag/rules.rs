// Access private frontier fields by compiling the production module under a
// separate crate root. All solver and verifier files stay read-only.
#![allow(dead_code)]
#[path = "../../../crates/sudriter-core/src/f2.rs"]
mod f2;
pub use f2::*;
#[path = "../../../crates/sudriter-core/src/frontier/geometry.rs"]
mod geometry;
mod graph {
    pub fn varint(x: usize) -> usize {
        (usize::BITS - x.leading_zeros()).max(1).div_ceil(7) as usize
    }
}
mod common;
mod group;
mod proof;
use common::{State, file, read_states};
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::io::Write;
use std::sync::atomic::Ordering::Relaxed;
use std::time::{Duration, Instant};
fn tensor(s: State) -> TensorF2 {
    let t = TensorF2 {
        dims: [s.dim(0), s.dim(1), 16],
        bits: s.product().into_iter().map(u32::from).collect(),
    };
    let raw = generate::ss(4).unwrap();
    let mut m = raw;
    for a in 0..2 {
        let map = common::basis(&s.0[a])
            .into_iter()
            .map(u32::from)
            .collect::<Vec<_>>();
        m = m.map(a, &map);
    }
    assert_eq!(m, t);
    let mut t = t;
    for a in 0..3 {
        let sup = t.support(a);
        assert!(!sup.is_empty());
        if sup.len() != t.dims[a] {
            t = t.map(
                a,
                &sup.iter()
                    .map(|x| 1 << x.trailing_zeros())
                    .collect::<Vec<_>>(),
            )
        }
    }
    assert!(t.dims[2] >= t.dims[0].max(t.dims[1]));
    if t.dims[0] > t.dims[1] {
        return t.permute([1, 0, 2]);
    }
    if t.dims[0] == t.dims[1] {
        let q = t.permute([1, 0, 2]);
        if q.bits < t.bits {
            return q;
        }
    }
    t
}
fn which(p: &Step) -> &'static str {
    use Step::*;
    match p {
        Flat(_) => "Flat",
        Packing(_, _) => "Packing",
        PairPacking(_) => "PairPacking",
        Contract(_, _) => "Contraction",
        Dual(_, _) | SubspaceDual(_, _) => "Capacity",
        Span(_) => "SpanCut",
        Weight(_) => "1C",
        Labels(_) => "Labels2A",
        Four(_) => "Q4",
        Restricted(_, _) => "RQ",
        Swap(_, s) | Project(_, _, s) => which(s),
        Cover(_, _, _) => "Quotient",
        Grid(_) => "MixedGrid",
        Flag(_) => "Flag",
        Multiplicity(_) => "Multiplicity",
        TightCover(_) => "TightCover",
    }
}
fn outcome(t: &TensorF2, r: usize, x: &RuleOutcome, check: bool) -> &'static str {
    match x {
        RuleOutcome::Excluded(p) => {
            if check {
                sudriter_cert::verify(t, r, p).unwrap();
            }
            which(p)
        }
        RuleOutcome::Model(w) => {
            assert!(w.len() <= r && t.verified(w));
            "Model"
        }
        RuleOutcome::Open => "Open",
    }
}
fn budget(nodes: usize, ms: u64) -> Budget {
    let mut b = Budget::new(nodes, Duration::from_millis(ms));
    b.frontier = true;
    b.branch_stop = Some(Default::default());
    b
}
fn report_one(
    id: usize,
    s: State,
    r: usize,
    ms: u64,
    verify: bool,
    leaf_only: bool,
) -> (String, &'static str, &'static str, bool, [u64; N], [u64; N]) {
    let t = tensor(s);
    let [a, b, c] = t.dims;
    let nodes = if r <= c + 5 { 32768 } else { 8192 };
    let mut line = format!("{id},{a},{b},{c},{r}");
    let leaf = if r <= 21 {
        let bd = budget(nodes, ms);
        let mut st = NodeState::new(t.clone(), r);
        let result = rules::leaf(&mut st, &bd);
        if bd.expired() {
            "Timeout"
        } else {
            outcome(&t, r, &result, verify)
        }
    } else {
        "NA"
    };
    let bd = budget(nodes, ms);
    let mut st = NodeState::new(t.clone(), r);
    let result = if leaf_only {
        rules::leaf(&mut st, &bd)
    } else {
        rules::solve(&mut st, &bd)
    };
    let timed = bd.expired();
    let name = outcome(&t, r, &result, verify);
    let mut kids = 0;
    let mut h = 0;
    let mut ax = 2;
    if let RuleOutcome::Excluded(Step::Cover(aa, m, v)) = &result {
        kids = v.len();
        ax = *aa;
        h = *m;
    }
    line.push_str(&format!(
        ",{leaf},{name},{},{ax},{h},{kids},{}",
        timed as u8,
        bd.stats.visited.load(Relaxed)
    ));
    let calls = std::array::from_fn(|i| bd.stats.calls[i].load(Relaxed));
    let wins = std::array::from_fn(|i| bd.stats.wins[i].load(Relaxed));
    for n in calls.iter().chain(&wins) {
        line.push_str(&format!(",{n}"));
    }
    let mut top = [0; N];
    if let Some(obs) = bd.stats.root_pass.get() {
        for (id, m) in obs.observations() {
            top[id as usize] = if m == Some(rules::RootAction::Entered) {
                1
            } else {
                0
            };
        }
    }
    for k in top {
        line.push_str(&format!(",{k}"))
    }
    (line, leaf, name, timed, calls, wins)
}
include!("harvest.rs");
fn geometry_check() {
    let mut n = 0;
    for path in [
        "states2.csv",
        "states3.csv",
        "sample4.csv",
        "leaves4-reps.csv",
    ] {
        for s in read_states(path) {
            let mut p = s;
            let a = usize::from(p.dim(1) < 10);
            let j = 9 - p.dim(a);
            let x = p.0[a][j];
            p.0[a][j] = 0;
            let mut t = generate::ss(4).unwrap();
            let mut d = 0;
            for k in 0..2 {
                let b = common::basis(&p.0[k])
                    .into_iter()
                    .map(u32::from)
                    .collect::<Vec<_>>();
                t = t.map(k, &b);
                if a == k {
                    d = sudriter_cert::image(&b, x as u32);
                }
            }
            assert_eq!(geometry::child(&t, a, d).0, tensor(s));
            n += 1;
        }
    }
    println!("compared_production_children={n} mismatches=0");
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let path = &args[1];
    if path == "cross" {
        return geometry_check();
    }
    if path == "proof" {
        return proof::generate_proof();
    }
    if path == "harvest" {
        return harvest(
            &args[2],
            args[3].parse().unwrap(),
            args[4].parse().unwrap(),
            args[5].parse().unwrap(),
            args[6].parse().unwrap(),
            &args[7],
        );
    }
    let r: usize = args[2].parse().unwrap();
    let mut cases = if path == "first" {
        vec![
            common::FIRST,
            State::default().child(0, 19),
            State::default().child(0, 20),
            State::default().child(0, 40),
            State::default().child(0, 184),
        ]
    } else {
        read_states(path)
    };
    let take: usize = args[3].parse().unwrap();
    let offset: usize = args[4].parse().unwrap();
    let step: usize = args[5].parse().unwrap();
    let ms: u64 = args[6].parse().unwrap();
    let out = &args[7];
    let verify = args[8] == "verify";
    let leaf_only = args.get(9).is_some_and(|s| s == "leaf");
    let jobs = cases
        .drain(..)
        .enumerate()
        .skip(offset)
        .step_by(step)
        .take(take)
        .collect::<Vec<_>>();
    let start = Instant::now();
    let results = jobs
        .par_iter()
        .map(|&(i, s)| report_one(i + 1, s, r, ms, verify, leaf_only))
        .collect::<Vec<_>>();
    let mut header = String::from("id,a,b,c,r,leaf,outcome,timeout,cover_axis,mask,width,visited");
    for prefix in ["calls", "wins", "entered"] {
        for name in NAMES {
            header.push_str(&format!(",{prefix}_{name}"));
        }
    }
    let mut f = file(out, &header);
    let mut leaves = BTreeMap::new();
    let mut names = BTreeMap::new();
    let (mut timeout, mut c, mut w) = (0, [0u64; N], [0u64; N]);
    for (line, l, n, t, calls, wins) in results {
        writeln!(f, "{line}").unwrap();
        *leaves.entry(l).or_insert(0usize) += 1;
        *names.entry(n).or_insert(0usize) += 1;
        timeout += t as usize;
        for i in 0..N {
            c[i] += calls[i];
            w[i] += wins[i];
        }
    }
    println!(
        "cases={} cap={r} timeouts={timeout} seconds={:.4} verification={} workers={}",
        jobs.len(),
        start.elapsed().as_secs_f64(),
        verify as u8,
        rayon::current_num_threads()
    );
    println!("leaf={leaves:?} frontier={names:?}");
    for i in 0..N {
        if c[i] != 0 {
            println!("{}_calls={} {}_wins={}", NAMES[i], c[i], NAMES[i], w[i]);
        }
    }
}
