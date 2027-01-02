use super::classes::{Classes, with_classes};
use crate::{TensorF2, parity, rank, valid};
use anyhow::{Result, ensure};
use rayon::prelude::*;
#[path = "support.rs"]
mod support;
pub use support::{Multiplicity, TightCover};
/// One occurrence of each distinguished vector is necessary only conditionally.
/// A deleted vector always has an explicit local contradiction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Grid {
    pub masks: [u32; 2],
    pub cells: Vec<Option<Step>>,
    pub removals: Vec<(u8, u16)>,
    pub conflict: u8,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Step {
    Flat(u8),
    Packing(u8, u8),
    PairPacking(u8),
    PuncturedCode(u8),
    MixedDistancePacking(u8),
    Contract(u8, u32),
    Dual(u8, Vec<(u32, u16)>),
    SubspaceDual(u8, Vec<u128>),
    Span(u8),
    Weight(u8),
    Labels(Vec<u8>),
    Four(Vec<u8>),
    Restricted(Vec<(u8, u32, Step)>, Vec<u8>),
    Swap(u8, Box<Step>),
    Project(u8, Vec<u32>, Box<Step>),
    Cover(u8, u32, Vec<Step>),
    Grid(Grid),
    Flag(u32),
    Multiplicity(Box<Multiplicity>),
    TightCover(Box<TightCover>),
    BasisPricing(u8, u8),
    SubcodeSpectrum(u8, u8),
    HigherRankPricing(u8),
    TriplePacking(u8),
    MultiPuncture(u8),
    SplitCompatibility(u8),
    InverseTriple(u8, Box<crate::inverse_triple::Witness>),
    FactorRankCoverage(u8, Box<crate::factor_rank_coverage::Witness>),
    KoszulPacking(u8, Box<crate::koszul_packing::Witness>),
    DisjointSupport(u8, Box<crate::disjoint_support::Witness>),
    WeightDistribution(u8, Box<crate::weight_distribution::Witness>),
    IntegerCuts(u8, Box<crate::integer_cuts::Witness>),
    SharedProducts(u8, crate::shared_products::Witness),
    OrbitTransport(u8, Box<crate::orbit_transport::Witness>),
    PencilDual(u8, Box<crate::pencil_dual::Witness>),
    SubspaceConflict(u8, Box<crate::subspace_conflict::Witness>),
    SimultaneousLifts(Box<crate::simultaneous_lifts::Witness>),
    HyperedgeConflict(u8, Box<crate::hyperedge_conflict::Witness>),
    OutputTransfer(Box<crate::output_transfer::Witness>),
    SkewAugmentation(Box<crate::skew_augmentation::Witness>),
    MovingSkew(Box<crate::moving_skew::Witness>),
    MovingProducts(Box<crate::moving_products::Witness>),
    AnisotropicKrawtchouk(u8, Box<crate::anisotropic_krawtchouk::Witness>),
    CoupledConductors(Box<crate::coupled_conductors::Witness>),
    ProjectionMoments(Box<crate::projection_moments::Witness>),
    OrbitResidual(Box<crate::orbit_residual::Witness>),
}
impl Step {
    /// Counts verified grid and cover premises, excluding transported copies.
    pub fn cells(&self) -> usize {
        match self {
            Self::FactorRankCoverage(_, w) => w.child.cells(),
            Self::OrbitTransport(_, w) => w.reps.iter().map(|r| 1 + r.proof.cells()).sum(),
            Self::SubspaceConflict(_, w) => w.reps.iter().map(|r| 1 + r.proof.cells()).sum(),
            Self::HyperedgeConflict(_, w) => w.reps.iter().map(|r| 1 + r.proof.cells()).sum(),
            Self::OutputTransfer(w) => w.children.iter().map(|c| 1 + c.cells()).sum(),
            Self::MovingProducts(w) => w.children.iter().map(|c| 1 + c.cells()).sum(),
            Self::CoupledConductors(w) => w.children.iter().map(|c| 1 + c.cells()).sum(),
            Self::Swap(_, p) | Self::Project(_, _, p) => p.cells(),
            Self::Cover(_, _, v) => v.iter().map(|p| 1 + p.cells()).sum(),
            Self::Grid(g) => g.cells.iter().flatten().map(|p| 1 + p.cells()).sum(),
            Self::TightCover(w) => w.banned.iter().map(|(_, p)| p.cells()).sum(),
            Self::Restricted(v, _) => v.iter().map(|(_, _, p)| p.cells()).sum(),
            Self::Multiplicity(w) => w
                .units
                .iter()
                .map(|(_, p)| p.cells())
                .chain(w.conflicts.iter().map(|(_, _, p)| p.cells()))
                .sum(),
            _ => 0,
        }
    }

    pub fn name(&self) -> &'static str {
        match self {
            Self::Flat(_) => "Concision",
            Self::Packing(..)
            | Self::PairPacking(_)
            | Self::PuncturedCode(_)
            | Self::MixedDistancePacking(_) => "Packing",
            Self::BasisPricing(..) => "BasisPricing",
            Self::SubcodeSpectrum(..) => "SubcodeSpectrum",
            Self::HigherRankPricing(..) => "HigherRankPricing",
            Self::TriplePacking(..) => "TriplePacking",
            Self::MultiPuncture(..) => "MultiPuncture",
            Self::SplitCompatibility(..) => "SplitCompatibility",
            Self::InverseTriple(..) => "InverseTriple",
            Self::FactorRankCoverage(..) => "FactorRankCoverage",
            Self::KoszulPacking(..) => "KoszulPacking",
            Self::DisjointSupport(..) => "DisjointSupport",
            Self::WeightDistribution(..) => "WeightDistribution",
            Self::IntegerCuts(..) => "IntegerCuts",
            Self::SharedProducts(..) => "SharedProducts",
            Self::OrbitTransport(..) => "OrbitTransport",
            Self::PencilDual(..) => "PencilDual",
            Self::SubspaceConflict(..) => "SubspaceConflict",
            Self::SimultaneousLifts(..) => "SimultaneousLifts",
            Self::HyperedgeConflict(..) => "HyperedgeConflict",
            Self::OutputTransfer(..) => "OutputTransfer",
            Self::SkewAugmentation(..) => "SkewAugmentation",
            Self::MovingSkew(..) => "MovingSkew",
            Self::MovingProducts(..) => "MovingProducts",
            Self::AnisotropicKrawtchouk(..) => "AnisotropicKrawtchouk",
            Self::CoupledConductors(..) => "CoupledConductors",
            Self::ProjectionMoments(..) => "ProjectionMoments",
            Self::OrbitResidual(..) => "OrbitResidual",
            Self::Contract(..) => "Contraction",
            Self::Dual(..) | Self::SubspaceDual(..) => "Capacity",
            Self::Span(_) => "SpanCut",
            Self::Weight(_) => "1C",
            Self::Labels(_) => "Labels2A",
            Self::Four(_) => "Q4",
            Self::Restricted(..) => "RQ",
            Self::Swap(_, child) => child.name(),
            Self::Project(..) => "Projection",
            Self::Cover(..) => "Quotient",
            Self::Flag(_) => "Flag",
            Self::Multiplicity(_) => "Multiplicity",
            Self::TightCover(_) => "TightCover",
            Self::Grid(g) => {
                if g.conflict >= 2 {
                    "Tight"
                } else {
                    "Cross"
                }
            }
        }
    }
}
pub fn directions(n: usize, h: u32) -> Vec<u32> {
    (1..1 << n).filter(|&x| parity(x, h) == 1).collect()
}
pub fn low_span(t: &TensorF2, cap: usize) -> Option<usize> {
    let [a, b, c] = t.dims;
    if c > 18 || a * b > 128 || cap < c || cap - c >= 6 || (1usize << (cap - c)) > cap {
        return None;
    }
    let mut p = [0u32; 32];
    let mut k = 0;
    let mut rows = [0; 32];
    let mut basis = [[0u32; 32]; 18];
    for (i, row) in t.bits.chunks_exact(b).enumerate() {
        for (j, &word) in row.iter().enumerate() {
            for bit in crate::ones(word) {
                basis[bit][i] |= 1 << j;
            }
        }
    }
    for j in 1usize..1 << c {
        let slice = &basis[j.trailing_zeros() as usize];
        let mut x = 0;
        let mut y = 0;
        let mut ok = true;
        for (i, r) in rows[..a].iter_mut().enumerate() {
            *r ^= slice[i];
            if *r != 0 && *r != x && *r != y && *r != x ^ y {
                if x == 0 {
                    x = *r
                } else if y == 0 {
                    y = *r
                } else {
                    ok = false
                }
            }
        }
        if ok && super::insert(&mut p, (j ^ (j >> 1)) as u32) {
            k += 1
        }
    }
    Some(k)
}
pub fn valid_classes(t: &TensorF2) -> bool {
    valid_class_shape(t.dims)
}
pub fn valid_class_shape([a, b, _]: [usize; 3]) -> bool {
    a.saturating_add(b) <= 16 && a * b <= 64
}
pub fn verify(t: &TensorF2, r: usize, p: &Step) -> Result<()> {
    t.validate()?;
    ensure!(r < t.bits.len(), "coordinate upper bound");
    check(t, r, p, 0)
}
fn check(t: &TensorF2, r: usize, p: &Step, depth: usize) -> Result<()> {
    ensure!(depth <= crate::MAX_DEPTH, "proof depth");
    ensure!(r < t.bits.len(), "coordinate upper bound");
    let axis = |a: &u8| -> Result<usize> {
        ensure!(*a < 3, "axis");
        Ok(*a as usize)
    };
    match p {
        Step::Flat(a) => ensure!(t.support(axis(a)?).len() > r, "flattening"),
        Step::PairPacking(a) => crate::pair_packing::verify(t, axis(a)?, r)?,
        Step::PuncturedCode(a) => crate::coding::verify(t, axis(a)?, r, true)?,
        Step::MixedDistancePacking(a) => crate::coding::verify(t, axis(a)?, r, false)?,
        Step::BasisPricing(a, n) => crate::coding::pricing::verify(t, axis(a)?, r, *n)?,
        Step::SubcodeSpectrum(a, n) => crate::coding::pricing::spectrum::verify(t, axis(a)?, r, *n)?,
        Step::HigherRankPricing(a) => crate::higher::verify(t, axis(a)?, r)?,
        Step::TriplePacking(a) => crate::triple::verify(t, axis(a)?, r)?,
        Step::MultiPuncture(a) => crate::multi::verify(t, axis(a)?, r)?,
        Step::SplitCompatibility(a) => crate::split_compatibility::verify(t, axis(a)?, r)?,
        Step::InverseTriple(a, w) => crate::inverse_triple::verify(t, axis(a)?, r, w)?,
        Step::FactorRankCoverage(a, w) => crate::factor_rank_coverage::verify(t, axis(a)?, r, w)?,
        Step::KoszulPacking(a, w) => crate::koszul_packing::verify(t, axis(a)?, r, w)?,
        Step::DisjointSupport(a, w) => crate::disjoint_support::verify(t, axis(a)?, r, w)?,
        Step::WeightDistribution(a, w) => crate::weight_distribution::verify(t, axis(a)?, r, w)?,
        Step::IntegerCuts(a, w) => crate::integer_cuts::verify(t, axis(a)?, r, w)?,
        Step::SharedProducts(a, w) => crate::shared_products::verify(t, axis(a)?, r, w)?,
        Step::OrbitTransport(a, w) => {
            crate::orbit_transport::verify(t, axis(a)?, r, w, depth, check)?
        }
        Step::PencilDual(a, w) => crate::pencil_dual::verify(t, axis(a)?, r, w)?,
        Step::SubspaceConflict(a, w) => {
            crate::subspace_conflict::verify(t, axis(a)?, r, w, depth, check)?
        }
        Step::SimultaneousLifts(w) => crate::simultaneous_lifts::verify(t, r, w)?,
        Step::HyperedgeConflict(a, w) => {
            crate::hyperedge_conflict::verify(t, axis(a)?, r, w, depth, check)?
        }
        Step::OutputTransfer(w) => {
            crate::output_transfer::verify(t, r, w, depth, check)?
        }
        Step::SkewAugmentation(w) => {
            crate::skew_augmentation::verify(t, r, w)?
        }
        Step::MovingSkew(w) => {
            crate::moving_skew::verify(t, r, w)?
        }
        Step::MovingProducts(w) => {
            crate::moving_products::verify(t, r, w, depth, check)?
        }
        Step::AnisotropicKrawtchouk(a, w) => {
            crate::anisotropic_krawtchouk::verify(t, axis(a)?, r, w)?
        }
        Step::CoupledConductors(w) => {
            crate::coupled_conductors::verify(t, r, w, depth, check)?
        }
        Step::ProjectionMoments(w) => {
            crate::projection_moments::verify(t, r, w)?
        }
        Step::OrbitResidual(w) => {
            crate::orbit_residual::verify(t, r, w)?
        }
        Step::Packing(a, k) => {
            let a = axis(a)?;
            let n = t.dims[a];
            let k = *k as usize;
            ensure!(n <= 16 && k <= r && r - k < 32, "packing shape");
            // After deleting k coordinates the balls of radius one around
            // all 2^n words must still be disjoint, even for shorter models.
            ensure!(
                (0..=r - k).all(|m| (1u64 << m) < (1u64 << n) * (m + 1) as u64),
                "packing space"
            );
            ensure!(
                (1..1u32 << n)
                    .into_par_iter()
                    .all(|h| rank(t.contraction(a, h)) >= k + 3),
                "packing distance"
            );
        }
        Step::SubspaceDual(..) => crate::wide::verify(&t.clone().into(), r, p)?,
        Step::Flag(x) => {
            ensure!(t.dims[0] > 1 && valid(*x, t.dims[0]), "flag direction");
            let q = t.quotient(0, *x);
            let [_, b, c] = t.ranks();
            let [_, u, v] = q.ranks();
            ensure!(b + v > r + u || c + u > r + v, "insufficient support loss");
        }
        Step::Multiplicity(w) => support::multiplicity(t, r, w, depth)?,
        Step::TightCover(w) => support::tight_cover(t, r, w, depth)?,
        Step::Contract(a, h) => {
            let a = axis(a)?;
            ensure!(
                valid(*h, t.dims[a]) && rank(t.contraction(a, *h)) > r,
                "contraction"
            )
        }
        Step::Dual(a, weights) => {
            let a = axis(a)?;
            let n = t.dims[a];
            ensure!(
                n <= 12 && !weights.is_empty() && weights.len() <= 4095,
                "dual shape"
            );
            let mut score = 0u64;
            let mut prev = 0;
            for &(h, w) in weights {
                ensure!(h > prev && valid(h, n) && w > 0, "dual term");
                prev = h;
                score += u64::from(w) * rank(t.contraction(a, h)) as u64;
            }
            let uniform =
                weights.len() == (1 << n) - 1 && weights.iter().all(|&(_, w)| w == weights[0].1);
            let max = if uniform {
                u64::from(weights[0].1) << (n - 1)
            } else {
                (1..1 << n)
                    .map(|x| {
                        weights
                            .iter()
                            .map(|&(h, w)| u64::from(w) * u64::from(parity(h, x)))
                            .sum::<u64>()
                    })
                    .max()
                    .unwrap()
            };
            ensure!(score > max * r as u64, "dual inequality")
        }
        Step::Swap(a, child) => {
            ensure!(*a < 2, "axis swap");
            let mut order = [0, 1, 2];
            order.swap(2, *a as usize);
            check(&t.permute(order), r, child, depth + 1)?
        }
        Step::Project(a, map, child) => {
            let a = axis(a)?;
            ensure!(
                !map.is_empty()
                    && map.len() < t.dims[a]
                    && map.iter().all(|&x| valid(x, t.dims[a]))
                    && rank(map.iter().copied()) == map.len(),
                "projection"
            );
            check(&t.map(a, map), r, child, depth + 1)?
        }
        Step::Cover(a, h, children) => {
            let a = axis(a)?;
            let n = t.dims[a];
            ensure!(
                r > 0
                    && (2..=11).contains(&n)
                    && valid(*h, n)
                    && rank(t.contraction(a, *h)) > 0
                    && children.len() == 1 << (n - 1),
                "cover"
            );
            directions(n, *h)
                .into_par_iter()
                .zip(children.par_iter())
                .try_for_each(|(x, child)| check(&t.quotient(a, x), r - 1, child, depth + 1))?;
        }
        Step::Span(k) => {
            let c = t.dims[2];
            ensure!(
                t.support(2).len() == c
                    && low_span(t, r) == Some(*k as usize)
                    && (*k as usize) + (1 << (r - c)) <= r,
                "span"
            )
        }
        Step::Weight(k) => {
            ensure!(
                valid_classes(t)
                    && r < t.bits.len()
                    && with_classes(t, &[vec![], vec![]], |s| s.dim <= r
                        && r - s.dim <= 5
                        && s.initial.len == *k as usize
                        && s.initial.len + s.upper(0, (1 << (r - s.dim)) - 1) < r),
                "weight"
            )
        }
        Step::Labels(trace) | Step::Four(trace) => {
            ensure!(valid_classes(t) && r < t.bits.len(), "label shape");
            with_classes(t, &[vec![], vec![]], |s| {
                if matches!(p, Step::Four(_)) {
                    ensure!(s.dim + 4 == r, "Q4 dimension")
                }
                verify_trace(s, r, trace)
            })?
        }
        Step::Restricted(bans, trace) => {
            ensure!(valid_classes(t) && r > 0, "restricted shape");
            let mut deny = [vec![], vec![]];
            for (a, x, w) in bans {
                let a = axis(a)?;
                ensure!(
                    a < 2 && t.dims[a] > 1 && valid(*x, t.dims[a]) && !deny[a].contains(x),
                    "support"
                );
                check(&t.quotient(a, *x), r - 1, w, depth + 1)?;
                deny[a].push(*x);
            }
            with_classes(t, &deny, |s| verify_trace(s, r.min(s.ambient()), trace))?
        }
        Step::Grid(g) => check_grid(t, r, g, depth)?,
    }
    Ok(())
}

fn check_grid(t: &TensorF2, r: usize, g: &Grid, depth: usize) -> Result<()> {
    ensure!(
        r >= 2 && (0..2).all(|a| (2..=9).contains(&t.dims[a]) && valid(g.masks[a], t.dims[a])),
        "grid parameters"
    );
    let vs: [Vec<_>; 2] = std::array::from_fn(|a| directions(t.dims[a], g.masks[a]));
    let [m, n] = vs.each_ref().map(Vec::len);
    ensure!(g.cells.len() == m * n, "grid size");
    let rows: Vec<_> = vs[0].iter().map(|&x| t.quotient(0, x)).collect();
    let validate = |(i, w): (usize, &Option<Step>)| -> Result<()> {
        if let Some(p) = w {
            check(&rows[i / n].quotient(1, vs[1][i % n]), r - 2, p, depth + 1)?
        }
        Ok(())
    };
    if depth == 0 {
        g.cells.par_iter().enumerate().try_for_each(validate)?
    } else {
        g.cells.iter().enumerate().try_for_each(validate)?
    }
    let closed = |a: usize, i: usize, j: usize| {
        g.cells[if a == 0 { i * n + j } else { j * n + i }].is_some()
    };
    let unique = |a: usize, i: usize| (0..vs[1 - a].len()).any(|j| closed(a, i, j));
    let mut live = vs.each_ref().map(|v| vec![true; v.len()]);
    let k: [usize; 2] = std::array::from_fn(|a| rank(t.contraction(a, g.masks[a])));
    let in_space = |a: usize, x: u32| {
        // Columns of the opposite contraction live on this axis.
        let rows = t.contraction(1 - a, g.masks[1 - a]);
        let cols = (0..t.dims[2]).map(|b| {
            rows.iter()
                .enumerate()
                .fold(0, |v, (i, &s)| v | (((s >> b) & 1) << i))
        });
        rank(cols.chain([x])) == k[1 - a]
    };
    for &(a, i) in &g.removals {
        let (a, i) = (a as usize, i as usize);
        ensure!(a < 2 && i < live[a].len() && live[a][i], "direction index");
        let b = 1 - a;
        let mut open = 0;
        for (j, &active) in live[b].iter().enumerate() {
            if active && !closed(a, i, j) {
                ensure!(unique(b, j), "missing multiplicity premise");
                open += 1
            }
        }
        ensure!(
            open + 1 < k[b] || open + 1 == k[b] && !in_space(a, vs[a][i]),
            "invalid neighbor bound"
        );
        live[a][i] = false;
    }
    ensure!(g.conflict < 4, "invalid conflict");
    let a = (g.conflict % 2) as usize;
    let b = 1 - a;
    let mut count = 0;
    for (i, &on) in live[a].iter().enumerate() {
        if on {
            ensure!(unique(a, i), "unbounded direction");
            count += 1
        }
    }
    if g.conflict < 2 {
        ensure!(count < k[a], "contraction capacity")
    } else {
        ensure!(count == k[a], "not tight");
        let rows = t.contraction(a, g.masks[a]);
        let active =
            rows.iter().enumerate().fold(
                0,
                |s, (i, r)| if (g.masks[b] >> i) & 1 != 0 { s ^ r } else { s },
            );
        ensure!(active != 0, "inactive tight space");
        ensure!(
            vs[b]
                .iter()
                .enumerate()
                .all(|(i, &y)| !live[b][i] || !in_space(b, y)),
            "compatible tight factor"
        )
    }
    Ok(())
}

/// Check a partition certificate. No choice of split, exit, cutoff or heuristic
/// is made here. Each tag discharges one branch or the entire remaining suffix.
/// Run codes cover adjacent chambers with the same affine mass inequality.
fn verify_trace(s: &Classes, goal: usize, trace: &[u8]) -> Result<()> {
    if s.dim > goal {
        ensure!(trace == [7], "dimension conflict");
        return Ok(());
    }
    ensure!(goal - s.dim <= 5, "gap");
    let full = 1usize << (goal - s.dim);
    if trace == [6] {
        ensure!(s.joint + full <= goal, "joint bound");
        return Ok(());
    }
    let mut stream = trace.iter().copied();
    let mut sub = [0; 32];
    ensure!(
        partition(s, goal, full, &mut sub, 1, 0, &s.initial, &mut stream)
            && stream.next().is_none(),
        "invalid label proof"
    );
    Ok(())
}
#[allow(clippy::too_many_arguments)]
fn partition(
    s: &Classes,
    goal: usize,
    full: usize,
    h: &mut [u64; 32],
    size: usize,
    start: usize,
    basis: &crate::classes::Basis,
    stream: &mut impl Iterator<Item = u8>,
) -> bool {
    let mut run = 0usize;
    let mut terminal = false;
    for i in start..=s.choices.len() {
        // A run has a fixed interval and a single pointwise bound. Check
        // its count witnesses directly, without choosing any child subspace.
        if run == 0 {
            if terminal {
                return basis.len + s.upper(i, full - size) < goal;
            }
            let Some(tag) = stream.next() else {
                return false;
            };
            if (8..16).contains(&tag) {
                terminal = true;
                let Some(end) = s.heavy.checked_sub(usize::from(tag - 8)) else {
                    return false;
                };
                if end <= i || size >= full {
                    return false;
                }
                run = end - i;
            } else if tag >= 64 {
                run = usize::from(tag - 63);
                if i + run > s.choices.len() || size >= full {
                    return false;
                }
            } else {
                if tag == 0 {
                    return basis.len + s.upper(i, full - size) < goal;
                }
                if tag == 5 {
                    if size == 1 || s.heavy.saturating_sub(i) > 192 {
                        return false;
                    }
                    let mut groups = [(0u64, 0usize); 192];
                    let n = s.heavy.saturating_sub(i);
                    for (p, label) in groups[..n].iter_mut().zip(&s.choices[i..]) {
                        *p = (
                            h[..size].iter().map(|&x| x ^ label.key).min().unwrap(),
                            usize::from(label.len) - 1,
                        );
                    }
                    groups[..n].sort_unstable();
                    let mut bins = [0; 192];
                    let mut len = 0;
                    for entries in groups[..n].chunk_by(|x, y| x.0 == y.0) {
                        if entries[0].0 != 0 {
                            bins[len] = entries.iter().map(|p| p.1).sum::<usize>();
                            len += 1
                        }
                    }
                    bins[..len].sort_unstable_by(|a, b| b.cmp(a));
                    return basis.len + full - size
                        + bins[..len.min(full / size - 1)].iter().sum::<usize>()
                        < goal;
                }
                if i == s.choices.len() || size >= full {
                    return false;
                }
                let x = s.choices[i];
                if (16..32).contains(&tag) {
                    let j = usize::from(tag - 16);
                    if j >= size {
                        return false;
                    }
                    let q = h[j] ^ x.key;
                    if q != 0 && s.lookup(q).is_none_or(|v| usize::from(v.index) >= i) {
                        return false;
                    }
                    continue;
                }
                if h[..size].contains(&x.key) {
                    return false;
                }
                let outside = s.upper(i + 1, full - size * 2);
                if (32..=48).contains(&tag) {
                    let n = (tag - 32) as usize;
                    if n > size {
                        return false;
                    }
                    let mut sum = basis.len + outside + (size - n) * x.len as usize;
                    for &v in &h[..n] {
                        if let Some(c) = s.lookup(v ^ x.key) {
                            sum += c.len as usize
                        }
                    }
                    // A completion with x first cannot contain any earlier label outside H.
                    if sum >= goal {
                        return false;
                    }
                    continue;
                }
                if tag != 3 && tag != 4 {
                    return false;
                }
                let mut next = *basis;
                for j in 0..size {
                    h[size + j] = x.key ^ h[j];
                    if let Some(y) = s.lookup(h[size + j]) {
                        next.extend(s.words(y))
                    }
                }
                if tag == 3 {
                    if next.len + outside >= goal {
                        return false;
                    }
                } else if !partition(s, goal, full, h, 2 * size, i + 1, &next, stream) {
                    return false;
                }
                continue;
            }
        }
        run -= 1;
        let x = s.choices[i];
        let mut sum = basis.len + s.upper(i + 1, full - size * 2) + size * (x.len as usize);
        for &v in &h[1..size] {
            let z = v ^ x.key;
            if z == 0 {
                sum = 0;
                break;
            }
            sum -= x.len as usize;
            if let Some(y) = s.lookup(z) {
                if (y.index as usize) < i {
                    sum = 0;
                    break;
                }
                sum += y.len as usize;
            }
            if sum < goal {
                break;
            }
        }
        if sum >= goal {
            return false;
        }
    }
    false
}
