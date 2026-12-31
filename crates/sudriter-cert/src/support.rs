//! Short-axis inequalities. Every excluded direction has either a proof
//! or a checked transport to a previously excluded representative.
use super::*;
use crate::{image, quotient_map};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Multiplicity {
    pub units: Vec<(u32, Step)>,
    pub conflicts: Vec<(u32, u32, Step)>,
    pub masks: Vec<u32>,
    pub price: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TightCover {
    pub banned: Vec<(u32, Step)>,
    pub images: Vec<(u32, Vec<u32>)>,
    pub maps: [Vec<u32>; 3],
}
pub(super) fn multiplicity(t: &TensorF2, r: usize, w: &Multiplicity, d: usize) -> Result<()> {
    let a = t.dims[0];
    ensure!(
        r >= 2 && (3..=6).contains(&a) && t.bits.iter().any(|&v| v != 0),
        "multiplicity parameters"
    );
    let n = 1u32 << a;
    let mut unit = 0u64;
    for (x, p) in &w.units {
        ensure!(valid(*x, a) && unit >> x & 1 == 0, "unit direction");
        check(&t.quotient(0, *x), r - 2, p, d + 1)?;
        unit |= 1 << x;
    }
    if !w.masks.is_empty() {
        ensure!(
            w.conflicts.is_empty() && w.price <= w.masks.len() && w.masks.len() < n as usize,
            "dual form"
        );
        let mut score = 0;
        for &h in &w.masks {
            ensure!(valid(h, a), "price mask");
            score += rank(t.contraction(0, h));
        }
        let mut bound = w.price * r;
        for x in 1..n {
            let load = w.masks.iter().filter(|&&h| parity(h, x) != 0).count();
            if load > w.price {
                ensure!(unit >> x & 1 == 1, "missing unit bound");
                bound += load - w.price;
            }
        }
        ensure!(score > bound, "dual has no gap");
        return Ok(());
    }
    // Every possible summand forces full length, since its deletion
    // already needs r-1 terms. Each such direction occurs at most once.
    let all = u64::MAX >> (64 - n) & !1;
    ensure!(unit == all && w.price == 0, "missing exact-length premise");
    let mut blocked = [0u64; 64];
    for (x, y, p) in &w.conflicts {
        ensure!(
            x < y && valid(*x, a) && valid(*y, a) && blocked[*x as usize] >> y & 1 == 0,
            "pair directions"
        );
        let z = image(&quotient_map(a, *x), *y);
        check(&t.quotient(0, *x).quotient(0, z), r - 2, p, d + 1)?;
        blocked[*x as usize] |= 1 << y;
        blocked[*y as usize] |= 1 << x;
    }
    let possible = (1..n)
        .filter(|&x| (unit & !blocked[x as usize]).count_ones() as usize >= r)
        .count();
    ensure!(possible < r, "support still feasible");
    Ok(())
}
pub(super) fn tight_cover(t: &TensorF2, r: usize, w: &TightCover, d: usize) -> Result<()> {
    let n = t.dims[0];
    ensure!(
        (2..=6).contains(&n) && r > 0 && t.bits.len() <= 64,
        "cover parameters"
    );
    let mut forbidden = 0u64;
    for (x, p) in &w.banned {
        ensure!(
            valid(*x, n) && forbidden >> x & 1 == 0,
            "duplicate or invalid representative"
        );
        check(&t.quotient(0, *x), r - 1, p, d + 1)?;
        forbidden |= 1 << x;
    }
    let mut space = crate::classes::Basis::default();
    for m in t.slices() {
        space.add(m as u64);
    }
    for (from, map) in &w.images {
        ensure!(
            valid(*from, n)
                && forbidden >> from & 1 == 1
                && map.len() == n
                && map.iter().all(|&x| valid(x, n))
                && rank(map.iter().copied()) == n,
            "transport matrix"
        );
        let target = image(map, *from);
        ensure!(forbidden >> target & 1 == 0, "duplicate transport");
        let mut augmented = space;
        for m in t.map(0, map).slices() {
            ensure!(
                !augmented.add(m as u64),
                "transport does not preserve slices"
            )
        }
        forbidden |= 1 << target;
    }
    let mut supports = Vec::new();
    let mut lower = 0;
    for map in &w.maps {
        ensure!(
            !map.is_empty()
                && map.len() < n
                && map.iter().all(|&x| valid(x, n))
                && rank(map.iter().copied()) == map.len(),
            "invalid kernel map"
        );
        let q = t.map(0, map);
        let k = q.support(2).len();
        if supports.is_empty() {
            lower = k;
        }
        ensure!(k == lower, "different support ranks");
        let b = q.support(1);
        for v in &supports {
            let v: &Vec<u32> = v;
            ensure!(
                rank(v.iter().chain(&b).copied()) == v.len() + b.len(),
                "overlapping factors"
            );
        }
        supports.push(b);
    }
    ensure!(
        (1..1 << n).all(|x| forbidden >> x & 1 == 1 || w.maps.iter().any(|m| image(m, x) == 0)),
        "uncovered vector"
    );
    ensure!(
        2 * lower > r && 3 * lower + 2 > 2 * r,
        "insufficient tightness"
    );
    Ok(())
}
