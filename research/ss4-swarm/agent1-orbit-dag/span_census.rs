mod common;
mod spans;
use common::*;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
fn main() {
    let all = read_states("reps3.csv");
    let mut f = file("span3.csv", "G_id,axis,width,mask,min_fail,fail,worst_k");
    let mut tally = BTreeMap::new();
    let mut possible = BTreeSet::new();
    for (i, &s) in all.iter().enumerate() {
        let swap = s.dim(0) > s.dim(1);
        let mut t = s.product();
        let (mut a, mut b) = (s.dim(0), s.dim(1));
        if swap {
            t = (0..a * b).map(|k| t[(k % a) * b + k / a]).collect();
            std::mem::swap(&mut a, &mut b);
        }
        let low = spans::low(&t, a, b);
        let mut done = 0;
        for (axis, d) in low.iter().enumerate() {
            let width = d.len() / 2;
            let fail = (1..d.len()).filter(|&x| d[x] > 4).collect::<Vec<_>>();
            let worst = d[1..].iter().max().unwrap();
            let mut best = (usize::MAX, 0);
            for h in 1..d.len() {
                let n = fail
                    .iter()
                    .filter(|&&x| (h & x).count_ones() % 2 == 1)
                    .count();
                best = best.min((n, h));
                if n == 0 {
                    break;
                }
            }
            if best.0 == 0 {
                done |= 1 << axis;
                possible.insert(i + 1);
            }
            writeln!(
                f,
                "{},{axis},{width},{},{},{},{worst}",
                i + 1,
                best.1,
                best.0,
                fail.len()
            )
            .unwrap();
        }
        *tally.entry((a, b, done)).or_insert(0usize) += 1;
    }
    println!("span_closed={} shapes={tally:?}", possible.len());
    let mut ok = BTreeSet::new();
    for depth in [2, 1] {
        let mut links = BTreeMap::new();
        for row in std::fs::read_to_string(&format!("edges{depth}.csv"))
            .unwrap()
            .lines()
            .skip(1)
        {
            let vals = row
                .split(',')
                .map(|s| s.parse::<usize>().unwrap())
                .collect::<Vec<_>>();
            links
                .entry((vals[0], vals[1]))
                .or_insert(vec![])
                .push((vals[2], vals[6]));
        }
        let mut best = BTreeMap::new();
        for row in std::fs::read_to_string(&format!("covers{depth}.csv"))
            .unwrap()
            .lines()
            .skip(1)
        {
            let v = row
                .split(',')
                .map(|s| s.parse::<usize>().unwrap())
                .collect::<Vec<_>>();
            let m = v[2];
            let outside = links[&(v[0], v[1])]
                .iter()
                .filter(|(x, id)| !possible.contains(id) && (m & x).count_ones() % 2 == 1)
                .map(|e| e.1)
                .collect::<BTreeSet<_>>();
            let item = (outside.len(), v[7], v[1], v[2]);
            let p = best.entry(v[0]).or_insert(item);
            *p = (*p).min(item);
        }
        if depth == 2 {
            for line in std::fs::read_to_string("reps2.csv")
                .unwrap()
                .lines()
                .skip(1)
            {
                let t = line
                    .split(',')
                    .map(|s| s.parse::<usize>().unwrap())
                    .collect::<Vec<_>>();
                let pair = best[&t[9]];
                if pair.0 == 0 {
                    ok.insert(t[8]);
                }
                if (17..=22).contains(&t[8]) {
                    println!("G2={} best={pair:?}", t[8]);
                }
            }
            println!("closed_G2={}", ok.len());
            possible = ok.clone();
        } else {
            println!("T1_best={best:?}");
        }
    }
}
