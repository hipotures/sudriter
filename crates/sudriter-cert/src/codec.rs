//! SDT v2. One checksummed zstd frame followed by a skippable frame
//! carrying a SHA-256 transport digest. The inner header binds the input.
use super::*;
use anyhow::{Context, Result, bail, ensure};
use sha2::{Digest, Sha256};
use std::io::{Read, Write};

pub const MAX_BYTES: usize = 16 << 20;
pub const MAX_DEPTH: usize = 48;
/// Count the expanded tree, including slots for absent grid witnesses.
pub const MAX_OBJECTS: usize = 262_144;
const MAX_GRID_CELLS: u32 = 65_536;
const TRAILER: [u8; 8] = [0x50, 0x2a, 0x4d, 0x18, 32, 0, 0, 0];

/// Bound the read itself even when file metadata is stale or unavailable.
pub fn read_certificate(path: impl AsRef<std::path::Path>) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    std::fs::File::open(path)?
        .take((MAX_BYTES + 1) as u64)
        .read_to_end(&mut bytes)?;
    ensure!(bytes.len() <= MAX_BYTES, "oversized proof");
    Ok(bytes)
}

#[derive(Default)]
struct Objects(usize);
impl Objects {
    fn charge(&mut self, n: usize) -> Result<()> {
        ensure!(n <= MAX_OBJECTS - self.0, "proof object limit");
        self.0 += n;
        Ok(())
    }
}
fn binding(t: &TensorF2, r: usize) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"sudriter-v2");
    h.update(t.dims.map(|x| x as u8));
    h.update((r as u64).to_le_bytes());
    for x in &t.bits {
        h.update(x.to_le_bytes())
    }
    h.finalize().into()
}
fn wide_binding(t: &wide::Tensor, r: usize) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"sudriter-v2-u128");
    h.update(t.dims.map(|n| n as u8));
    h.update((r as u64).to_le_bytes());
    for x in &t.bits {
        h.update(x.to_le_bytes());
    }
    h.finalize().into()
}
struct Output<W> {
    out: W,
    size: usize,
    objects: Objects,
}
impl<W: Write> Output<W> {
    fn put(&mut self, buf: &[u8]) -> Result<()> {
        self.size += buf.len();
        ensure!(self.size <= MAX_BYTES, "raw proof exceeds policy");
        self.out.write_all(buf)?;
        Ok(())
    }
    fn int(&mut self, mut x: usize) -> Result<()> {
        let mut a = [0u8; 10];
        let mut k = 0;
        while x >= 128 {
            a[k] = x as u8 | 128;
            k += 1;
            x >>= 7
        }
        a[k] = x as u8;
        self.put(&a[..=k])
    }
    fn list(&mut self, xs: &[u8]) -> Result<()> {
        self.int(xs.len())?;
        self.put(xs)
    }
    fn vectors(&mut self, v: &[u32]) -> Result<()> {
        self.int(v.len())?;
        for &x in v {
            self.int(x as usize)?;
        }
        Ok(())
    }
    fn premises(&mut self, v: &[(u32, Step)], d: usize) -> Result<()> {
        self.int(v.len())?;
        for (x, p) in v {
            self.int(*x as usize)?;
            self.node(p, d + 1)?;
        }
        Ok(())
    }
    fn node(&mut self, p: &Step, d: usize) -> Result<()> {
        self.objects.charge(1)?;
        self.charged_node(p, d)
    }
    fn charged_node(&mut self, p: &Step, d: usize) -> Result<()> {
        ensure!(d <= MAX_DEPTH, "excessive proof depth");
        match p {
            Step::Flat(a) => self.put(&[1, *a])?,
            Step::Packing(a, k) => self.put(&[17, *a, *k])?,
            Step::PairPacking(a) => self.put(&[18, *a])?,
            Step::PuncturedCode(a) => self.put(&[19, *a])?,
            Step::MixedDistancePacking(a) => self.put(&[20, *a])?,
            Step::BasisPricing(a, n) => self.put(&[21, *a, *n])?,
            Step::SubcodeSpectrum(a, n) => self.put(&[22, *a, *n])?,
            Step::HigherRankPricing(a) => self.put(&[23, *a])?,
            Step::TriplePacking(a) => self.put(&[24, *a])?,
            Step::MultiPuncture(a) => self.put(&[25, *a])?,
            Step::SplitCompatibility(a) => self.put(&[26, *a])?,
            Step::InverseTriple(a, w) => {
                ensure!(*a < 3, "invalid axis");
                self.put(&[27, *a])?;
                self.list(&w.pack()?)?;
            }
            Step::FactorRankCoverage(a, w) => {
                ensure!(*a < 3, "invalid axis");
                self.put(&[28, *a])?;
                self.list(&w.pack()?)?;
                self.node(&w.child, d + 1)?;
            }
            Step::KoszulPacking(a, w) => {
                ensure!(*a < 3, "invalid axis");
                self.put(&[29, *a])?;
                self.list(&w.pack()?)?;
            }
            Step::DisjointSupport(a, w) => {
                ensure!(*a < 3, "invalid axis");
                self.put(&[30, *a])?;
                self.list(&w.pack()?)?;
            }
            Step::WeightDistribution(a, w) => {
                ensure!(*a < 3, "invalid axis");
                self.put(&[31, *a])?;
                self.list(&w.pack()?)?;
            }
            Step::IntegerCuts(a, w) => {
                ensure!(*a < 3, "invalid axis");
                self.put(&[32, *a])?;
                self.list(&w.pack()?)?;
            }
            Step::SharedProducts(a, w) => {
                ensure!(*a < 3, "invalid axis");
                self.put(&[33, *a])?;
                self.list(w.bytes())?;
            }
            Step::OrbitTransport(a, w) => {
                ensure!(*a < 3, "invalid axis");
                self.put(&[34, *a])?;
                self.list(&w.pack_meta()?)?;
                for rep in &w.reps {
                    self.node(&rep.proof, d + 1)?;
                }
            }
            Step::PencilDual(a, w) => {
                ensure!(*a < 3, "invalid axis");
                self.put(&[35, *a])?;
                self.list(&w.pack()?)?;
            }
            Step::SubspaceConflict(a, w) => {
                ensure!(*a < 3, "invalid axis");
                self.put(&[36, *a])?;
                self.list(&w.pack_meta()?)?;
                for rep in &w.reps {
                    self.node(&rep.proof, d + 1)?;
                }
            }
            Step::SimultaneousLifts(w) => {
                self.put(&[37])?;
                self.list(&w.pack()?)?;
            }
            Step::HyperedgeConflict(a, w) => {
                ensure!(*a < 3, "invalid axis");
                self.put(&[38, *a])?;
                self.list(&w.pack_meta()?)?;
                for rep in &w.reps {
                    self.node(&rep.proof, d + 1)?;
                }
            }
            Step::OutputTransfer(w) => {
                let pidx = crate::output_transfer::perm_index(w.perm)?;
                self.put(&[39, pidx])?;
                self.list(&w.pack_meta()?)?;
                for child in &w.children {
                    self.node(child, d + 1)?;
                }
            }
            Step::SkewAugmentation(w) => {
                let pidx = crate::output_transfer::perm_index(w.perm)?;
                self.put(&[40, pidx])?;
                self.list(&w.pack()?)?;
            }
            Step::MovingSkew(w) => {
                let pidx = crate::output_transfer::perm_index(w.perm)?;
                self.put(&[41, pidx])?;
                self.list(&w.pack()?)?;
            }
            Step::MovingProducts(w) => {
                let pidx = crate::output_transfer::perm_index(w.perm)?;
                self.put(&[42, pidx])?;
                self.list(&w.pack_meta()?)?;
                for child in &w.children {
                    self.node(child, d + 1)?;
                }
            }
            Step::AnisotropicKrawtchouk(a, w) => {
                ensure!(*a < 3, "invalid axis");
                self.put(&[43, *a])?;
                self.list(&w.pack()?)?;
            }
            Step::CoupledConductors(w) => {
                let pidx = crate::output_transfer::perm_index(w.perm)?;
                self.put(&[44, pidx])?;
                self.list(&w.pack_meta()?)?;
                for child in &w.children {
                    self.node(child, d + 1)?;
                }
            }
            Step::ProjectionMoments(w) => {
                let pidx = crate::output_transfer::perm_index(w.perm)?;
                self.put(&[45, pidx])?;
                self.list(&w.pack()?)?;
            }
            Step::OrbitResidual(w) => {
                let pidx = crate::output_transfer::perm_index(w.perm)?;
                self.put(&[46, pidx])?;
                self.list(&w.pack()?)?;
            }
            Step::SubspaceDual(axis, masks) => {
                ensure!((1..=8).contains(&masks.len()), "mask family size");
                self.put(&[16, *axis, masks.len() as u8])?;
                for mask in masks {
                    self.put(&mask.to_le_bytes())?;
                }
            }
            Step::Flag(x) => {
                self.put(&[13])?;
                self.int(*x as usize)?;
            }
            Step::Multiplicity(w) => {
                self.put(&[14])?;
                self.premises(&w.units, d)?;
                self.int(w.conflicts.len())?;
                for (x, y, p) in &w.conflicts {
                    self.int(*x as usize)?;
                    self.int(*y as usize)?;
                    self.node(p, d + 1)?;
                }
                self.vectors(&w.masks)?;
                self.int(w.price)?;
            }
            Step::TightCover(w) => {
                self.put(&[15])?;
                self.premises(&w.banned, d)?;
                self.int(w.images.len())?;
                for (x, m) in &w.images {
                    self.int(*x as usize)?;
                    self.vectors(m)?;
                }
                for m in &w.maps {
                    self.vectors(m)?;
                }
            }
            Step::Contract(a, h) => {
                self.put(&[2, *a])?;
                self.int(*h as usize)?
            }
            Step::Dual(a, v) => {
                self.put(&[3, *a])?;
                self.int(v.len())?;
                for &(h, w) in v {
                    self.int(h as usize)?;
                    self.int(w as usize)?
                }
            }
            Step::Span(k) => self.put(&[4, *k])?,
            Step::Weight(k) => self.put(&[5, *k])?,
            Step::Labels(v) => {
                self.put(&[6])?;
                self.list(v)?
            }
            Step::Four(v) => {
                self.put(&[7])?;
                self.list(v)?
            }
            Step::Restricted(xs, v) => {
                self.put(&[8])?;
                self.int(xs.len())?;
                for (a, x, child) in xs {
                    self.put(&[*a])?;
                    self.int(*x as usize)?;
                    self.node(child, d + 1)?
                }
                self.list(v)?
            }
            Step::Swap(a, child) => {
                self.put(&[12, *a])?;
                self.node(child, d + 1)?
            }
            Step::Project(a, map, child) => {
                self.put(&[9, *a])?;
                self.int(map.len())?;
                for &x in map {
                    self.int(x as usize)?
                }
                self.node(child, d + 1)?
            }
            Step::Cover(a, h, v) => {
                self.put(&[10, *a])?;
                self.int(*h as usize)?;
                self.int(v.len())?;
                for child in v {
                    self.node(child, d + 1)?
                }
            }
            Step::Grid(g) => {
                ensure!(g.cells.len() <= MAX_GRID_CELLS as usize, "grid size");
                self.objects.charge(g.cells.len())?;
                self.put(&[11, g.conflict])?;
                for h in g.masks {
                    self.int(h as usize)?
                }
                self.int(g.cells.len())?;
                for child in &g.cells {
                    if let Some(c) = child {
                        self.charged_node(c, d + 1)?
                    } else {
                        self.put(&[0])?
                    }
                }
                self.int(g.removals.len())?;
                for &(a, i) in &g.removals {
                    self.int((i as usize) * 2 + a as usize)?
                }
            }
        }
        Ok(())
    }
}
/// Emission is intentionally separate from semantic verification.
pub fn encode(t: &TensorF2, r: usize, p: &Step) -> Result<(Vec<u8>, usize)> {
    t.validate()?;
    encode_bound(binding(t, r), p)
}
pub fn encode_input(t: &wide::Tensor, r: usize, p: &Step) -> Result<(Vec<u8>, usize)> {
    t.validate()?;
    if let Some(t) = t.narrow() {
        return encode(&t, r, p);
    }
    encode_bound(wide_binding(t, r), p)
}
fn encode_bound(digest: [u8; 32], p: &Step) -> Result<(Vec<u8>, usize)> {
    let mut encoder = zstd::stream::Encoder::new(Vec::new(), 1)?;
    encoder.include_checksum(true)?;
    let mut w = Output {
        out: encoder,
        size: 0,
        objects: Objects::default(),
    };
    w.put(b"SDT\x02")?;
    w.put(&[FieldSpec::F2.tag()])?;
    w.put(&digest)?;
    w.node(p, 0)?;
    let mut bytes = w.out.finish()?;
    let hash = Sha256::digest(&bytes);
    bytes.extend(TRAILER);
    bytes.extend(hash);
    ensure!(bytes.len() <= MAX_BYTES, "compressed proof exceeds policy");
    Ok((bytes, w.size))
}
struct Input<'a> {
    bytes: &'a [u8],
    objects: Objects,
}
impl<'a> Input<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let (x, y) = self.bytes.split_at_checked(n).context("truncated proof")?;
        self.bytes = y;
        Ok(x)
    }
    fn byte(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }
    fn int(&mut self, limit: u32) -> Result<u32> {
        let mut x = 0u64;
        for i in 0..5 {
            let b = self.byte()?;
            x |= ((b & 127) as u64) << (7 * i);
            if b < 128 {
                ensure!((i == 0 || b != 0) && x <= limit as u64, "bad integer");
                return Ok(x as u32);
            }
        }
        bail!("oversized varint")
    }
    fn list(&mut self) -> Result<Vec<u8>> {
        let n = self.int(MAX_BYTES as u32)?;
        Ok(self.take(n as usize)?.to_vec())
    }
    fn vectors(&mut self, limit: u32) -> Result<Vec<u32>> {
        (0..self.int(limit)?).map(|_| self.int(63)).collect()
    }
    fn premises(&mut self, d: usize) -> Result<Vec<(u32, Step)>> {
        (0..self.int(63)?)
            .map(|_| Ok((self.int(63)?, self.node(d + 1)?)))
            .collect()
    }
    fn node(&mut self, d: usize) -> Result<Step> {
        self.objects.charge(1)?;
        self.charged_node(d)
    }
    fn charged_node(&mut self, d: usize) -> Result<Step> {
        ensure!(d <= MAX_DEPTH, "excessive proof depth");
        let key = self.byte()?;
        Ok(match key {
            1 => Step::Flat(self.byte()?),
            17 => Step::Packing(self.byte()?, self.byte()?),
            18 => Step::PairPacking(self.byte()?),
            19 => Step::PuncturedCode(self.byte()?),
            20 => Step::MixedDistancePacking(self.byte()?),
            21 => Step::BasisPricing(self.byte()?, self.byte()?),
            22 => Step::SubcodeSpectrum(self.byte()?, self.byte()?),
            23 => Step::HigherRankPricing(self.byte()?),
            24 => Step::TriplePacking(self.byte()?),
            25 => Step::MultiPuncture(self.byte()?),
            26 => Step::SplitCompatibility(self.byte()?),
            27 => {
                let a = self.byte()?;
                ensure!(a < 3, "invalid axis");
                let len = self.int(crate::inverse_triple::MAX_BYTES as u32)?;
                Step::InverseTriple(a, crate::inverse_triple::Witness::unpack(self.take(len as usize)?)?)
            }
            28 => {
                let a = self.byte()?;
                ensure!(a < 3, "invalid axis");
                let len = self.int(crate::factor_rank_coverage::MAX_BYTES as u32)?;
                let buf = self.take(len as usize)?;
                let child = self.node(d + 1)?;
                Step::FactorRankCoverage(a, crate::factor_rank_coverage::Witness::unpack(buf, child)?)
            }
            29 => {
                let a = self.byte()?;
                ensure!(a < 3, "invalid axis");
                let len = self.int(crate::koszul_packing::MAX_BYTES as u32)?;
                Step::KoszulPacking(a, crate::koszul_packing::Witness::unpack(self.take(len as usize)?)?)
            }
            30 => {
                let a = self.byte()?;
                ensure!(a < 3, "invalid axis");
                let len = self.int(crate::disjoint_support::MAX_BYTES as u32)?;
                Step::DisjointSupport(a, crate::disjoint_support::Witness::unpack(self.take(len as usize)?)?)
            }
            31 => {
                let a = self.byte()?;
                ensure!(a < 3, "invalid axis");
                let len = self.int(crate::weight_distribution::MAX_BYTES as u32)?;
                Step::WeightDistribution(a, crate::weight_distribution::Witness::unpack(self.take(len as usize)?)?)
            }
            32 => {
                let a = self.byte()?;
                ensure!(a < 3, "invalid axis");
                let len = self.int(crate::integer_cuts::MAX_BYTES as u32)?;
                Step::IntegerCuts(a, crate::integer_cuts::Witness::unpack(self.take(len as usize)?)?)
            }
            33 => {
                let a = self.byte()?;
                ensure!(a < 3, "invalid axis");
                let len = self.int(crate::shared_products::MAX_BYTES as u32)?;
                let proof = std::str::from_utf8(self.take(len as usize)?)?;
                Step::SharedProducts(a, crate::shared_products::Witness::new(proof.to_owned())?)
            }
            34 => {
                let a = self.byte()?;
                ensure!(a < 3, "invalid axis");
                let len = self.int(crate::orbit_transport::MAX_BYTES as u32)?;
                let buf = self.take(len as usize)?;
                let (mask, actions, headers) = crate::orbit_transport::Witness::unpack_meta(buf)?;
                let mut reps = Vec::with_capacity(headers.len());
                for (rep_axis, x) in headers {
                    let proof = self.node(d + 1)?;
                    reps.push(crate::orbit_transport::Rep {
                        axis: rep_axis,
                        x,
                        proof,
                    });
                }
                Step::OrbitTransport(
                    a,
                    Box::new(crate::orbit_transport::Witness {
                        mask,
                        actions,
                        reps,
                    }),
                )
            }
            35 => {
                let a = self.byte()?;
                ensure!(a < 3, "invalid axis");
                let len = self.int(crate::pencil_dual::MAX_BYTES as u32)?;
                Step::PencilDual(
                    a,
                    crate::pencil_dual::Witness::unpack(self.take(len as usize)?)?,
                )
            }
            36 => {
                let a = self.byte()?;
                ensure!(a < 3, "invalid axis");
                let len = self.int(crate::subspace_conflict::MAX_BYTES as u32)?;
                let buf = self.take(len as usize)?;
                let (actions, headers, conclusion) =
                    crate::subspace_conflict::Witness::unpack_meta(buf)?;
                let mut reps = Vec::with_capacity(headers.len());
                for meta in headers {
                    let proof = self.node(d + 1)?;
                    reps.push(crate::subspace_conflict::Rep { meta, proof });
                }
                Step::SubspaceConflict(
                    a,
                    Box::new(crate::subspace_conflict::Witness {
                        actions,
                        reps,
                        conclusion,
                    }),
                )
            }
            37 => {
                let len = self.int(crate::simultaneous_lifts::MAX_BYTES as u32)?;
                Step::SimultaneousLifts(crate::simultaneous_lifts::Witness::unpack(
                    self.take(len as usize)?,
                )?)
            }
            38 => {
                let a = self.byte()?;
                ensure!(a < 3, "invalid axis");
                let len = self.int(crate::hyperedge_conflict::MAX_BYTES as u32)?;
                let buf = self.take(len as usize)?;
                let (actions, headers, phi, root) =
                    crate::hyperedge_conflict::Witness::unpack_meta(buf)?;
                let mut reps = Vec::with_capacity(headers.len());
                for meta in headers {
                    let proof = self.node(d + 1)?;
                    reps.push(crate::subspace_conflict::Rep { meta, proof });
                }
                Step::HyperedgeConflict(
                    a,
                    Box::new(crate::hyperedge_conflict::Witness {
                        actions,
                        reps,
                        phi,
                        root,
                    }),
                )
            }
            39 => {
                let pidx = self.byte()?;
                let perm = crate::output_transfer::perm_from_index(pidx)?;
                let len = self.int(crate::output_transfer::MAX_BYTES as u32)?;
                let buf = self.take(len as usize)?;
                let (meta, num_children) =
                    crate::output_transfer::Witness::unpack_meta(perm, buf)?;
                let mut children = Vec::with_capacity(num_children);
                for _ in 0..num_children {
                    children.push(self.node(d + 1)?);
                }
                Step::OutputTransfer(Box::new(crate::output_transfer::Witness {
                    perm: meta.perm,
                    degree: meta.degree,
                    poly: meta.poly,
                    masks: meta.masks,
                    transfers: meta.transfers,
                    free: meta.free,
                    mode: meta.mode,
                    children,
                }))
            }
            40 => {
                let pidx = self.byte()?;
                let perm = crate::output_transfer::perm_from_index(pidx)?;
                let len = self.int(crate::skew_augmentation::MAX_BYTES as u32)?;
                Step::SkewAugmentation(crate::skew_augmentation::Witness::unpack(
                    perm,
                    self.take(len as usize)?,
                )?)
            }
            41 => {
                let pidx = self.byte()?;
                let perm = crate::output_transfer::perm_from_index(pidx)?;
                let len = self.int(crate::moving_skew::MAX_BYTES as u32)?;
                Step::MovingSkew(crate::moving_skew::Witness::unpack(
                    perm,
                    self.take(len as usize)?,
                )?)
            }
            42 => {
                let pidx = self.byte()?;
                let perm = crate::output_transfer::perm_from_index(pidx)?;
                let len = self.int(crate::moving_products::MAX_BYTES as u32)?;
                let buf = self.take(len as usize)?;
                let (meta, num_children) =
                    crate::moving_products::Witness::unpack_meta(perm, buf)?;
                ensure!(
                    num_children <= crate::moving_products::MAX_CHILDREN,
                    "moving products child count exceeds limit"
                );
                let mut children = Vec::with_capacity(num_children);
                for _ in 0..num_children {
                    children.push(self.node(d + 1)?);
                }
                Step::MovingProducts(Box::new(crate::moving_products::Witness {
                    perm: meta.perm,
                    v: meta.v,
                    powers: meta.powers,
                    a_polys: meta.a_polys,
                    b_polys: meta.b_polys,
                    probes: meta.probes,
                    transfers: meta.transfers,
                    child: meta.child,
                    children,
                }))
            }
            43 => {
                let a = self.byte()?;
                ensure!(a < 3, "invalid axis");
                let len = self.int(crate::anisotropic_krawtchouk::MAX_BYTES as u32)?;
                Step::AnisotropicKrawtchouk(
                    a,
                    crate::anisotropic_krawtchouk::Witness::unpack(self.take(len as usize)?)?,
                )
            }
            44 => {
                let pidx = self.byte()?;
                let perm = crate::output_transfer::perm_from_index(pidx)?;
                let len = self.int(crate::coupled_conductors::MAX_BYTES as u32)?;
                let buf = self.take(len as usize)?;
                let (meta, num_children) =
                    crate::coupled_conductors::Witness::unpack_meta(perm, buf)?;
                ensure!(
                    num_children <= crate::coupled_conductors::MAX_TOTAL_PROOFS,
                    "coupled conductors child count exceeds limit"
                );
                let mut children = Vec::with_capacity(num_children);
                for _ in 0..num_children {
                    children.push(self.node(d + 1)?);
                }
                Step::CoupledConductors(Box::new(crate::coupled_conductors::Witness {
                    perm: meta.perm,
                    p_blocks: meta.p_blocks,
                    n: meta.n,
                    t: meta.t,
                    a_masks: meta.a_masks,
                    b_masks: meta.b_masks,
                    groups: meta.groups,
                    children,
                }))
            }
            45 => {
                let pidx = self.byte()?;
                let perm = crate::output_transfer::perm_from_index(pidx)?;
                let len = self.int(crate::projection_moments::MAX_BYTES as u32)?;
                Step::ProjectionMoments(crate::projection_moments::Witness::unpack(
                    perm,
                    self.take(len as usize)?,
                )?)
            }
            46 => {
                let pidx = self.byte()?;
                let perm = crate::output_transfer::perm_from_index(pidx)?;
                let len = self.int(crate::orbit_residual::MAX_BYTES as u32)?;
                Step::OrbitResidual(crate::orbit_residual::Witness::unpack(
                    perm,
                    self.take(len as usize)?,
                )?)
            }
            16 => {
                let a = self.byte()?;
                let n = self.byte()?;
                ensure!((1..=8).contains(&n), "mask family size");
                let mut masks = Vec::new();
                for _ in 0..n {
                    masks.push(u128::from_le_bytes(self.take(16)?.try_into()?));
                }
                Step::SubspaceDual(a, masks)
            }
            2 => Step::Contract(self.byte()?, self.int(u32::MAX)?),
            3 => {
                let a = self.byte()?;
                let mut v = vec![];
                for _ in 0..self.int(4095)? {
                    v.push((self.int(4095)?, self.int(65535)? as u16))
                }
                Step::Dual(a, v)
            }
            4 => Step::Span(self.byte()?),
            5 => Step::Weight(self.byte()?),
            6 => Step::Labels(self.list()?),
            7 => Step::Four(self.list()?),
            12 => Step::Swap(self.byte()?, Box::new(self.node(d + 1)?)),
            13 => Step::Flag(self.int(u32::MAX)?),
            14 => {
                let units = self.premises(d)?;
                let mut conflicts = vec![];
                for _ in 0..self.int(1953)? {
                    conflicts.push((self.int(63)?, self.int(63)?, self.node(d + 1)?));
                }
                Step::Multiplicity(Box::new(Multiplicity {
                    units,
                    conflicts,
                    masks: self.vectors(63)?,
                    price: self.int(63)? as usize,
                }))
            }
            15 => {
                let banned = self.premises(d)?;
                let mut images = vec![];
                for _ in 0..self.int(63)? {
                    images.push((self.int(63)?, self.vectors(6)?));
                }
                let maps = [self.vectors(6)?, self.vectors(6)?, self.vectors(6)?];
                Step::TightCover(Box::new(TightCover {
                    banned,
                    images,
                    maps,
                }))
            }
            8 => {
                let mut b = vec![];
                for _ in 0..self.int(65535)? {
                    b.push((self.byte()?, self.int(u32::MAX)?, self.node(d + 1)?))
                }
                Step::Restricted(b, self.list()?)
            }
            9 => {
                let a = self.byte()?;
                let mut m = vec![];
                for _ in 0..self.int(32)? {
                    m.push(self.int(u32::MAX)?)
                }
                Step::Project(a, m, Box::new(self.node(d + 1)?))
            }
            10 => {
                let a = self.byte()?;
                let h = self.int(2047)?;
                let mut v = vec![];
                for _ in 0..self.int(1024)? {
                    v.push(self.node(d + 1)?)
                }
                Step::Cover(a, h, v)
            }
            11 => {
                let conflict = self.byte()?;
                let masks = [self.int(511)?, self.int(511)?];
                let n = self.int(MAX_GRID_CELLS)? as usize;
                // Reserve all slots before allocating. A nested grid cannot
                // spend the budget already assigned to its parent's cells.
                self.objects.charge(n)?;
                ensure!(n <= self.bytes.len(), "truncated proof");
                let mut cells = Vec::with_capacity(n);
                for _ in 0..n {
                    cells.push(if self.bytes.first() == Some(&0) {
                        self.byte()?;
                        None
                    } else {
                        Some(self.charged_node(d + 1)?)
                    })
                }
                let mut removals = vec![];
                for _ in 0..self.int(512)? {
                    let x = self.int(511)?;
                    removals.push(((x & 1) as u8, (x >> 1) as u16))
                }
                Step::Grid(Grid {
                    masks,
                    cells,
                    removals,
                    conflict,
                })
            }
            _ => bail!("unknown proof opcode"),
        })
    }
}
/// Internal checkpoint opcodes, without a certificate header. The caller
/// must supply the original input and verify the completed proof separately.
pub fn checkpoint_steps(p: &Step) -> Result<Vec<u8>> {
    let mut w = Output {
        out: Vec::new(),
        size: 0,
        objects: Objects::default(),
    };
    w.node(p, 0)?;
    Ok(w.out)
}

pub fn read_checkpoint_steps(bytes: &[u8]) -> Result<Step> {
    ensure!(bytes.len() <= MAX_BYTES, "oversized checkpoint steps");
    let mut input = Input {
        bytes,
        objects: Objects::default(),
    };
    let p = input.node(0)?;
    ensure!(input.bytes.is_empty(), "trailing checkpoint steps");
    Ok(p)
}

pub fn decode(t: &TensorF2, r: usize, input: &[u8]) -> Result<(Step, usize)> {
    t.validate()?;
    decode_bound(binding(t, r), input)
}
/// Check storage integrity only. A matching checksum says nothing about
/// the bound or validity of the proof inside the compressed frame.
pub fn checked_frame(input: &[u8]) -> Result<&[u8]> {
    ensure!(
        (41..=MAX_BYTES).contains(&input.len()),
        "invalid proof length"
    );
    let (z, trailer) = input.split_at(input.len() - 40);
    ensure!(
        trailer[..8] == TRAILER && Sha256::digest(z)[..] == trailer[8..],
        "transport digest mismatch"
    );
    Ok(z)
}

fn decode_bound(digest: [u8; 32], input: &[u8]) -> Result<(Step, usize)> {
    let z = checked_frame(input)?;
    let mut decoder = zstd::stream::read::Decoder::with_buffer(z)?.single_frame();
    decoder.window_log_max(24)?;
    let mut buf = vec![];
    decoder
        .by_ref()
        .take(MAX_BYTES as u64 + 1)
        .read_to_end(&mut buf)?;
    ensure!(
        buf.len() <= MAX_BYTES && decoder.finish().is_empty(),
        "extra or oversized frame"
    );
    let mut c = Input {
        bytes: &buf,
        objects: Objects::default(),
    };
    ensure!(
        c.take(4)? == b"SDT\x02" && c.byte()? == FieldSpec::F2.tag() && c.take(32)? == digest,
        "wrong tensor, cap or version"
    );
    let proof = c.node(0)?;
    ensure!(c.bytes.is_empty(), "unconsumed proof steps");
    Ok((proof, buf.len()))
}
pub fn verify_bytes(t: &TensorF2, r: usize, input: &[u8]) -> Result<(Step, usize)> {
    let (p, n) = decode(t, r, input)?;
    verify(t, r, &p)?;
    Ok((p, n))
}
pub fn verify_input(t: &wide::Tensor, r: usize, bytes: &[u8]) -> Result<(Step, usize)> {
    t.validate()?;
    if let Some(t) = t.narrow() {
        return verify_bytes(&t, r, bytes);
    }
    let (p, n) = decode_bound(wide_binding(t, r), bytes)?;
    wide::verify(t, r, &p)?;
    Ok((p, n))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packing_opcodes_are_distinct_and_require_complete_payloads() -> Result<()> {
        let mut w = Output {
            out: Vec::new(),
            size: 0,
            objects: Objects::default(),
        };
        w.node(&Step::Packing(1, 2), 0)?;
        w.node(&Step::PairPacking(0), 0)?;
        assert_eq!(w.out, [17, 1, 2, 18, 0]);
        let mut input = Input {
            bytes: &[18],
            objects: Objects::default(),
        };
        assert_eq!(input.node(0).unwrap_err().to_string(), "truncated proof");
        Ok(())
    }

    #[test]
    fn sparse_nested_grids_charge_each_slot_once_before_allocation() -> Result<()> {
        let grid = |cells| {
            Step::Grid(Grid {
                masks: [1, 1],
                cells,
                removals: vec![],
                conflict: 0,
            })
        };
        // One outer grid, three slots, two slots in the inner grid.
        let p = grid(vec![
            None,
            Some(Step::Flat(0)),
            Some(grid(vec![None, None])),
        ]);
        let writer = |room: usize| Output {
            out: Vec::new(),
            size: 0,
            objects: Objects(MAX_OBJECTS - room),
        };
        let mut w = writer(6);
        w.node(&p, 0)?;
        assert_eq!(w.objects.0, MAX_OBJECTS);
        let reader = |room: usize| Input {
            bytes: &w.out,
            objects: Objects(MAX_OBJECTS - room),
        };
        let mut r = reader(6);
        assert_eq!(r.node(0)?, p);
        assert!(r.bytes.is_empty());
        assert_eq!(r.objects.0, MAX_OBJECTS);

        assert_eq!(
            writer(5).node(&p, 0).unwrap_err().to_string(),
            "proof object limit"
        );
        let mut short = reader(5);
        assert_eq!(short.node(0).unwrap_err().to_string(), "proof object limit");
        // Rejection precedes consumption of any nested cell.
        assert_eq!(short.bytes, &[0, 0, 0, 0]);
        Ok(())
    }

    #[test]
    fn full_size_grids_share_one_budget_across_cover_branches() {
        // Wire data from a producer without an object limit. Each block
        // represents 65,536 empty cells and an empty removal list.
        let mut bytes = vec![10, 0, 1, 4];
        for _ in 0..4 {
            bytes.extend([11, 0, 1, 1, 0x80, 0x80, 4]);
            bytes.resize(bytes.len() + 65_536 + 1, 0);
        }
        let mut r = Input {
            bytes: &bytes,
            objects: Objects::default(),
        };
        assert_eq!(r.node(0).unwrap_err().to_string(), "proof object limit");
        assert_eq!(r.bytes.len(), 65_536 + 1);
    }

    #[test]
    fn rejects_reserved_header_even_with_valid_digests() -> Result<()> {
        let t = TensorF2 {
            dims: [1, 1, 1],
            bits: vec![1],
        };
        let (proof, _) = encode(&t, 0, &Step::Flat(0))?;
        verify_bytes(&t, 0, &proof)?;
        let mut bytes = zstd::decode_all(&proof[..proof.len() - 40])?;
        bytes[4] = FieldSpec::Fp(3).tag();
        let mut bad = zstd::encode_all(&bytes[..], 1)?;
        let sha = Sha256::digest(&bad);
        bad.extend(TRAILER);
        bad.extend(sha);
        assert!(verify_bytes(&t, 0, &bad).is_err());
        Ok(())
    }
}
