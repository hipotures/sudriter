#[path = "core.rs"]
mod ss;
use ss::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
fn histogram<T: Ord>(x: impl IntoIterator<Item = T>) -> BTreeMap<T, usize> {
    let mut h = BTreeMap::new();
    for y in x {
        *h.entry(y).or_default() += 1;
    }
    h
}
fn main() {
    let p = primary();
    let mut ms = models().to_vec();
    let group = gl();
    println!(
        "Witnesses {} terms {} products {} GL size {}",
        ms.len(),
        ms[0].len(),
        p.len() * p[0].len(),
        group.len()
    );
    for m in 0..2 {
        let t = ms[m]
            .iter()
            .map(|&[a, b, c]| [b, a, tr(c)])
            .collect::<Model>();
        assert_eq!(evaluate(&t), p);
        ms.push(t);
    }
    let mut rows = "axis,rep,orbit_size,best_terms,witness,direction\n".to_string();
    let mut census = "mask_dual_rep,mask_count,orbits,trace_mask,rep,intersection\n".to_string();
    let mut table =
        "rep,orbit_size,matrix_rank,trace,contraction_rank,lower,upper,witness,direction\n"
            .to_string();
    let mut validation = 0;
    for a in 0..3 {
        let (reps, orb) = orbits(a, &group);
        let mut best = BTreeMap::new();
        let mut raw = Vec::new();
        let mut flat = BTreeSet::new();
        for (m, t) in ms.iter().enumerate() {
            // Every one-step drop requires deletion or a newly equal pair in the quotient.
            let mut directions: BTreeSet<_> = t.iter().map(|u| u[a]).collect();
            for u in t {
                for v in t {
                    if u[a] != v[a] && (0..3).any(|b| b != a && u[b] == v[b]) {
                        directions.insert(u[a] ^ v[a]);
                    }
                }
            }
            for x in directions {
                let q = reduce(quotient(t, a, x));
                assert_eq!(evaluate(&q), qtable(p, a, x));
                let rep = orb[x as usize];
                let info = (q.len(), m + 1, x);
                let b = best.entry(rep).or_insert(info);
                *b = (*b).min(info);
                raw.push(info.0);
                if info.0 <= 30 {
                    flat.insert(x);
                }
                validation += 1;
            }
        }
        let sizes = histogram(orb.iter().copied());
        println!(
            "Axis {} orbits {} raw {:?} distinct short {}",
            a,
            reps.len(),
            histogram(raw),
            flat.len()
        );
        let mut short = Vec::new();
        for &rep in &reps {
            let &(n, m, x) = best.get(&rep).unwrap_or(&(32, 1, rep));
            let (g, h) = group
                .iter()
                .copied()
                .find(|&g| act(x, a, g) == rep)
                .unwrap();
            let q = reduce(quotient(&ms[m - 1], a, x));
            let mut qrep = q
                .iter()
                .map(|v| std::array::from_fn(|k| act(v[k], k, (g, h))))
                .collect::<Model>();
            qrep = quotient(&qrep, a, rep);
            assert_eq!(qrep.len(), n);
            assert_eq!(evaluate(&qrep), qtable(p, a, rep));
            validation += 1;
            writeln!(rows, "{a},{rep},{},{n},{m},{x}", sizes[&rep]).unwrap();
            if n <= 30 {
                short.push(rep);
            }
        }
        let good = (1..orb.len())
            .filter(|&x| short.contains(&orb[x]))
            .map(|x| x as u16)
            .collect::<Vec<_>>();
        println!(
            "Axis {} short reps {:?} good directions {} span {}",
            a,
            short,
            good.len(),
            rank(good.iter().copied())
        );
        if a < 2 {
            for subset in [&flat.iter().copied().collect::<Vec<_>>(), &good] {
                let h = histogram((1..1024).map(|l| subset.iter().filter(|&&x| dot(x, l)).count()));
                println!(
                    "Axis {} masks {} short min {} max {}",
                    a,
                    h.values().sum::<usize>(),
                    h.first_key_value().unwrap().0,
                    h.last_key_value().unwrap().0
                );
            }
            continue;
        }
        assert_eq!(reps.len(), 33);
        assert_eq!(rank((1..=u16::MAX).filter(|&x| orb[x as usize] == 1)), 16);
        let mut cr = vec![0; 65536];
        for l in 1..=u16::MAX {
            cr[l as usize] = rank(contraction(&p, l));
            assert!(cr[l as usize] >= 4);
        }
        for &r in &reps {
            let &(n, m, x) = best.get(&r).unwrap_or(&(32, 1, r));
            let mr = rank((0..4).map(|i| (r >> (4 * i)) & 15));
            let wt = dot(r, ID) as u8;
            let s = cr[tr(r) as usize];
            writeln!(table, "{r},{},{mr},{wt},{s},24,{n},{m},{x}", sizes[&r]).unwrap();
        }
        let mut cover_counts = Vec::new();
        for &r in &reps {
            let mask = tr(r);
            let mut hit = BTreeMap::new();
            for x in 1..=u16::MAX {
                if dot(x, mask) {
                    *hit.entry(orb[x as usize]).or_insert(0) += 1usize;
                }
                assert_eq!(cr[tr(x) as usize], cr[tr(orb[x as usize]) as usize]);
            }
            assert_eq!(hit.values().sum::<usize>(), 32768);
            for &q in &reps {
                writeln!(
                    census,
                    "{r},{},{},{},{q},{}",
                    sizes[&r],
                    hit.len(),
                    (mask == ID) as u8,
                    hit.get(&q).copied().unwrap_or(0)
                )
                .unwrap();
            }
            for _ in 0..sizes[&r] {
                cover_counts.push(hit.len());
            }
            if mask == ID {
                println!(
                    "Trace cover orbits {} reps {:?}",
                    hit.len(),
                    hit.keys().collect::<Vec<_>>()
                );
            }
        }
        println!(
            "C masks {} orbits touched {:?} contraction ranks {:?}",
            cover_counts.len(),
            histogram(cover_counts),
            histogram(cr)
        );
        println!(
            "C quotient upper bounds {:?}",
            histogram(reps.iter().map(|r| best.get(r).map(|b| b.0).unwrap_or(32)))
        );
    }
    println!("Verified quotient products {} failures 0", validation);
    std::fs::write("axes.csv", rows).unwrap();
    std::fs::write("c-covers.csv", census).unwrap();
    std::fs::write("c-bounds.csv", table).unwrap();
}
