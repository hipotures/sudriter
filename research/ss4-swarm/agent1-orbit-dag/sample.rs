mod common;
use common::*;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
fn main() {
    let reps = read_states("reps3.csv");
    let mut groups = BTreeMap::<(usize, usize, String, usize), Vec<(usize, D)>>::new();
    for path in ["open4A.csv", "open4B7.csv", "open4B8.csv"] {
        for line in std::fs::read_to_string(path).unwrap().lines().skip(1) {
            let t = line.split(',').collect::<Vec<_>>();
            let id = t[0].parse::<usize>().unwrap();
            let s = reps[id - 1];
            let short = s.dim(0).min(s.dim(1));
            let axis = t[1].parse::<usize>().unwrap();
            let x = t[2].parse::<D>().unwrap();
            let output = t[8].parse::<usize>().unwrap();
            groups
                .entry((short, axis, t[3].to_owned(), output))
                .or_default()
                .push((id, x));
        }
    }
    let mut out = file(
        "sample4.csv",
        &format!("{HEADER},G3,axis,x,previous_leaf,raw_C,population"),
    );
    let mut unique = BTreeSet::new();
    for ((a, p, f, c), v) in groups {
        let n = v.len().min(12);
        println!(
            "short={a} axis={p} leaf={f} output={c} population={} sampled={n}",
            v.len()
        );
        for i in 0..n {
            let (id, x) = v[(2 * i + 1) * v.len() / (2 * n)];
            let s = reps[id - 1];
            let b = p ^ usize::from(s.dim(0) > s.dim(1));
            let m = free(&s.0[b]);
            let mut y = 0;
            let mut pos = 0;
            for k in 0..10 {
                if m >> k & 1 != 0 {
                    y |= ((x >> pos) & 1) << k;
                    pos += 1;
                }
            }
            let t = s.child(b, y);
            unique.insert(t);
            writeln!(out, "{},{id},{p},{x},{f},{c},{}", t.csv(), v.len()).unwrap();
        }
    }
    println!("sample_distinct_states={}", unique.len());
}
