//! General shared-input splits, including unlike blocks. A projection X
//! on C selects a whole block iff applying X to every B slice preserves
//! their span in A x C. Then the complementary projection selects the
//! other block on *both* B and C. This condition is linear in X.
use super::{ORDERS, dual, independent, product};
use crate::{check_entries, sat_lns::SubProblem, seeds::compress};
use std::time::Instant;
use sudriter_cert::image;
use sudriter_core::{TensorF2, Term, ones, parity};

// Pack one equation on X as c words of c bits each. Stop elimination as
// soon as only scalar maps are possible, the usual random-input case.
type Equation = [u32; 32];

fn add(pivots: &mut [Equation], mut row: Equation, c: usize) -> bool {
    for k in 0..c {
        while row[k] != 0 {
            let pivot = &mut pivots[k * c + row[k].trailing_zeros() as usize];
            if pivot[k] == 0 {
                *pivot = row;
                return true;
            }
            for j in k..c {
                row[j] ^= pivot[j];
            }
        }
    }
    false
}

fn projection(t: &TensorF2, end: Instant) -> Option<Vec<u32>> {
    let [_, b, c] = t.dims;
    let columns = t.permute([0, 2, 1]).bits;
    let basis = independent(&columns);
    if basis.len() != b {
        return None;
    }
    let inverse = dual(&basis.iter().map(|&i| columns[i]).collect::<Vec<_>>())?;
    let mut pivots = vec![[0; 32]; c * c];
    // Exactly one of any pair of complementary projections has X[0,0]=0.
    pivots[0][0] = 1;
    let mut free = c * c - 1;
    for (i, &col) in columns.iter().enumerate() {
        if Instant::now() >= end {
            return None;
        }
        if basis.binary_search(&i).is_ok() {
            continue;
        }
        // Every relation among the B vectors T[a, :, k] must still
        // hold after applying X. Each relation gives b binary equations.
        let coeff = image(&inverse, col);
        for j in 0..b {
            let mut eq = [0; 32];
            eq[i % c] = t.bits[i / c * b + j];
            for index in ones(coeff) {
                let r = basis[index];
                eq[r % c] ^= t.bits[r / c * b + j];
            }
            free -= usize::from(add(&mut pivots, eq, c));
            if free == 0 {
                return None;
            }
        }
    }
    // Back-substitute a bounded set of basis vectors. Squaring also
    // turns a projector plus a commuting nilpotent into a projector.
    for f in (0..c * c).filter(|&i| pivots[i][i / c] == 0).take(16) {
        if Instant::now() >= end {
            return None;
        }
        let mut x = vec![0; c];
        x[f / c] = 1 << (f % c);
        for i in (0..f).rev() {
            let bit = x
                .iter()
                .zip(pivots[i])
                .fold(0, |v, (&a, b)| v ^ parity(a, b));
            x[i / c] |= bit << (i % c);
        }
        for _ in 0..=5 {
            let square: Vec<_> = x
                .iter()
                .map(|&row| ones(row).fold(0, |v, i| v ^ x[i]))
                .collect();
            if square == x {
                if x.iter().any(|&v| v != 0) && x.iter().enumerate().any(|(i, &v)| v != 1 << i) {
                    return Some(x);
                }
                break;
            }
            x = square;
        }
    }
    None
}

fn solve(part: &TensorF2, end: Instant) -> Option<Vec<Term>> {
    if Instant::now() >= end {
        return None;
    }
    let raw = part.terms();
    let sub = SubProblem::project(&raw, &(0..raw.len()).collect::<Vec<_>>());
    if sub.is_zero() {
        return None;
    }
    let small = product(&sub.compact, end).unwrap_or_else(|| compress(sub.compact.terms()));
    let terms = sub.lift_and_merge(&small);
    part.verified(&terms).then_some(terms)
}

pub(super) fn compose(t: &TensorF2, end: Instant) -> Option<Vec<Term>> {
    for order in ORDERS {
        let [_, b, c] = order.map(|d| t.dims[d]);
        // Swapping the two split modes gives the dual system. Solve the
        // smaller one, once per choice of the shared input.
        if c < 2 || c > b || (c == b && order[1] > order[2]) {
            continue;
        }
        if Instant::now() >= end {
            return None;
        }
        let u = t.permute(order);
        let Some(x) = projection(&u, end) else {
            continue;
        };
        let left = u.map(2, &x);
        let mut right = u;
        for (r, &l) in right.bits.iter_mut().zip(&left.bits) {
            *r ^= l;
        }
        let (Some(mut out), Some(rest)) = (solve(&left, end), solve(&right, end)) else {
            continue;
        };
        out.extend(rest);
        for v in &mut out {
            let w = *v;
            for i in 0..3 {
                v[order[i]] = w[i];
            }
        }
        if Instant::now() < end && check_entries(t, &out) {
            return Some(out);
        }
    }
    None
}
