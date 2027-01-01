#[allow(dead_code)]
#[path = "core.rs"]
mod ss;
use ss::*;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt::Write as _;

// One flip at a shared factor keeps the quotient fixed.
fn search(
    mut start: Model,
    limit: usize,
    mut dirs: Option<&mut BTreeSet<u16>>,
) -> (Model, usize, bool) {
    start.sort_unstable();
    let expected = evaluate(&start);
    let mut seen = HashSet::new();
    let mut todo = vec![start.clone()];
    seen.insert(start.clone());
    let mut best = start;
    let mut done = 0;
    while let Some(t) = todo.pop() {
        done += 1;
        assert_eq!(evaluate(&t), expected);
        if let Some(h) = dirs.as_deref_mut() {
            for u in &t {
                h.insert(u[2]);
                for v in &t {
                    if u[2] != v[2] {
                        h.insert(u[2] ^ v[2]);
                    }
                }
            }
        }
        if t.len() < best.len() {
            best = t.clone();
        }
        if t.len() <= 30 {
            return (best, done, false);
        }
        if done >= limit {
            return (best, done, false);
        }
        for i in 0..t.len() {
            for j in i + 1..t.len() {
                let Some(a) = (0..3).find(|&a| t[i][a] == t[j][a]) else {
                    continue;
                };
                let diff = (0..3).filter(|&k| t[i][k] != t[j][k]).collect::<Vec<_>>();
                if diff.len() <= 1 {
                    let mut v = t.clone();
                    let last = v.remove(j);
                    if let Some(&k) = diff.first() {
                        v[i][k] ^= last[k];
                    } else {
                        v.remove(i);
                    }
                    v.sort_unstable();
                    if seen.insert(v.clone()) {
                        todo.push(v);
                    }
                    continue;
                }
                for b in [(a + 1) % 3, (a + 2) % 3] {
                    let c = 3 - a - b;
                    let mut v = t.clone();
                    v[i][b] ^= v[j][b];
                    v[j][c] ^= v[i][c];
                    debug_assert_ne!(v[i][b], 0);
                    debug_assert_ne!(v[j][c], 0);
                    v.sort_unstable();
                    if seen.insert(v.clone()) {
                        todo.push(v);
                    }
                }
            }
        }
    }
    (best, done, true)
}
fn main() {
    let limit = 5000;
    let (_, orb) = orbits(2, &gl());
    let mut rows = "witness,direction,rep,before,after,visited,closed\n".to_string();
    let mut summary = BTreeMap::new();
    let mut closed = 0;
    let mut visited = 0;
    let mut found = BTreeSet::new();
    let mut masks = Vec::new();
    for (m, t) in models().iter().enumerate() {
        let mut dirs = BTreeSet::new();
        {
            let (u, count, ex) = search(t.clone(), limit, Some(&mut dirs));
            assert!(ex && u.len() == 32);
            println!("Model {} original states {} possible affected directions {} unchanged directions {}",m+1,count,dirs.len(),65535-dirs.len());
        }
        for x in dirs {
            let r = orb[x as usize];
            let q = quotient(t, 2, x);
            let n = reduce(q.clone()).len();
            let (v, count, ex) = search(q, limit, None);
            assert_eq!(evaluate(&v), qtable(primary(), 2, x));
            writeln!(rows, "{},{x},{r},{n},{},{count},{ex}", m + 1, v.len()).unwrap();
            *summary.entry((r, n, v.len())).or_insert(0) += 1;
            closed += ex as usize;
            visited += count;
            masks.push(x);
            if v.len() <= 30 && found.insert(r) {
                let name = format!("c-{r}-q{x}.json");
                std::fs::write(name, format!("{v:?}\n")).unwrap();
            }
        }
    }
    assert_eq!(closed, masks.len());
    std::fs::write("flips.csv", rows).unwrap();
    println!(
        "C searches {} cap {} explored {} closed {} shortened classes {}",
        masks.len(),
        limit,
        visited,
        closed,
        found.len()
    );
    for ((r, n, k), num) in summary {
        println!("Class {r} initial {n} best {k} searches {num}");
    }
}
