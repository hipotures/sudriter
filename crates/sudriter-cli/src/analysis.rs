//! Reusable contraction data for constructive search, independent of cap and session.
use super::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, io::Read, path::Path};
use sudriter_search::analysis::Guide;

const VERSION: u32 = 1;
const FULL_BITS: usize = 16;
const SUPPORT_LIMIT: usize = 4096;
const MAX_GROUPS: usize = 128;
const MAX_BYTES: u64 = 32 << 20;

#[derive(Args)]
pub struct Analyze {
    tensor: PathBuf,
    /// Atomically create a new map file. Defaults to stdout.
    #[arg(long)]
    out: Option<PathBuf>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Map {
    version: u32,
    field: String,
    dims: [usize; 3],
    tensor_sha256: String,
    flattening_ranks: [usize; 3],
    axes: [Axis; 3],
    seed: Vec<wide::Term>,
    checksum: String,
    // Optional run data is for inspection only. Never use it to seed a search.
    #[serde(default, rename = "snapshot", skip_serializing)]
    _snapshot: Option<serde::de::IgnoredAny>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Axis {
    exhaustive: bool,
    // Pairs of (mask, rank), including zero contractions of nonzero masks.
    contractions: Vec<(u128, u8)>,
    rank_counts: Vec<usize>,
    minimum_basis: Vec<u128>,
    minimum_positive_rank: Option<usize>,
    supports_scanned: usize,
    column_spaces: Families,
    row_spaces: Families,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Families {
    total: usize,
    groups: Vec<Group>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Group {
    support_basis: Vec<u128>,
    masks: Vec<u128>,
    span_basis: Vec<u128>,
    subspace_with_zero: bool,
}

fn digest(value: &impl Serialize) -> Result<String> {
    Ok(format!("{:x}", Sha256::digest(serde_json::to_vec(value)?)))
}

#[derive(Default)]
struct Basis(BTreeMap<u32, u128>);

impl Basis {
    fn insert(&mut self, mut x: u128) -> bool {
        for (&p, &row) in &self.0 {
            if x >> p & 1 != 0 {
                x ^= row;
            }
        }
        if x == 0 {
            return false;
        }
        let pivot = x.trailing_zeros();
        for row in self.0.values_mut() {
            if *row >> pivot & 1 != 0 {
                *row ^= x;
            }
        }
        self.0.insert(pivot, x);
        true
    }
    fn of(rows: &[u128]) -> Vec<u128> {
        let mut b = Self::default();
        for &row in rows {
            b.insert(row);
        }
        b.0.into_values().collect()
    }
}

fn transpose(rows: &[u128], width: usize) -> Vec<u128> {
    let mut cols = vec![0; width];
    for (i, &row) in rows.iter().enumerate() {
        for j in wide::ones(row) {
            cols[j] |= 1u128 << i;
        }
    }
    cols
}

fn directions(n: usize) -> Vec<u128> {
    if n <= FULL_BITS {
        return (1..1u128 << n).collect();
    }
    let mut masks = Vec::new();
    for i in 0..n {
        masks.push(1u128 << i);
        for j in 0..i {
            masks.push((1u128 << i) | (1u128 << j));
        }
    }
    masks
}

fn families(groups: BTreeMap<Vec<u128>, Vec<u128>>) -> Families {
    let total = groups.len();
    let mut entries: Vec<_> = groups.into_iter().collect();
    entries.sort_by_key(|(_, m)| std::cmp::Reverse(m.len()));
    let groups = entries
        .into_iter()
        .take(MAX_GROUPS)
        .map(|(support_basis, masks)| {
            let span_basis = Basis::of(&masks);
            // Distinct nonzero points exhaust their span iff the counts agree.
            let subspace_with_zero =
                1usize.checked_shl(span_basis.len() as u32) == Some(masks.len() + 1);
            Group {
                support_basis,
                masks,
                span_basis,
                subspace_with_zero,
            }
        })
        .collect();
    Families { total, groups }
}

fn remaining_axes(axis: usize) -> [usize; 2] {
    // wide::Tensor::contraction leaves the other axes in input order.
    [[1, 2], [0, 2], [0, 1]][axis]
}

impl Axis {
    fn build(t: &wide::Tensor, a: usize) -> Self {
        let n = t.dims[a];
        let [b, c] = remaining_axes(a);
        let mut rank_counts = vec![0; t.dims[b].min(t.dims[c]) + 1];
        let contractions: Vec<_> = directions(n)
            .into_iter()
            .map(|h| {
                let r = wide::rank(t.contraction(a, h));
                rank_counts[r] += 1;
                (h, r as u8)
            })
            .collect();

        // Greedy minimum-weight independent set in the sampled vector matroid.
        let mut order = contractions.clone();
        order.sort_unstable_by_key(|&(h, r)| (r, h.count_ones(), h));
        let mut basis = Basis::default();
        let minimum_basis = order
            .into_iter()
            .filter_map(|(h, _)| basis.insert(h).then_some(h))
            .take(n)
            .collect();
        let minimum_positive_rank = (1..rank_counts.len()).find(|&r| rank_counts[r] != 0);
        let mut left = BTreeMap::<_, Vec<_>>::new();
        let mut right = BTreeMap::<_, Vec<_>>::new();
        let mut supports_scanned = 0;
        for &(h, r) in &contractions {
            if Some(r as usize) != minimum_positive_rank {
                continue;
            }
            let rows = t.contraction(a, h);
            let cols = transpose(&rows, t.dims[c]);
            left.entry(Basis::of(&cols)).or_default().push(h);
            right.entry(Basis::of(&rows)).or_default().push(h);
            supports_scanned += 1;
            if supports_scanned == SUPPORT_LIMIT {
                break;
            }
        }
        Self {
            exhaustive: n <= FULL_BITS,
            contractions,
            rank_counts,
            minimum_basis,
            minimum_positive_rank,
            supports_scanned,
            column_spaces: families(left),
            row_spaces: families(right),
        }
    }

    // Expand the selected dual basis into rank-one terms in the original coordinates.
    fn seed(&self, t: &wide::Tensor, a: usize) -> Result<Vec<wide::Term>> {
        let [b, c] = remaining_axes(a);
        let inv =
            generate::wide_inverse(&self.minimum_basis).context("dependent contraction basis")?;
        let mut seed = Vec::new();
        for (&h, x) in self.minimum_basis.iter().zip(transpose(&inv, t.dims[a])) {
            let mut rows = t.contraction(a, h);
            while let Some(&v) = rows.iter().find(|&&v| v != 0) {
                let mut term = [0; 3];
                term[a] = x;
                term[c] = v;
                let pivot = v.trailing_zeros();
                for (i, row) in rows.iter_mut().enumerate() {
                    if *row >> pivot & 1 != 0 {
                        *row ^= v;
                        term[b] |= 1u128 << i;
                    }
                }
                seed.push(term);
            }
        }
        ensure!(t.verified(&seed), "basis decomposition failed verification");
        Ok(seed)
    }
}

impl Map {
    fn build(t: &wide::Tensor) -> Result<Self> {
        let axes = std::array::from_fn(|a| Axis::build(t, a));
        let mut seed = t.terms();
        for (a, axis) in axes.iter().enumerate() {
            let candidate = axis.seed(t, a)?;
            if candidate.len() < seed.len() {
                seed = candidate;
            }
        }
        let mut map = Self {
            version: VERSION,
            field: "f2".into(),
            dims: t.dims,
            tensor_sha256: digest(t)?,
            flattening_ranks: t.ranks(),
            axes,
            seed,
            checksum: String::new(),
            _snapshot: None,
        };
        map.checksum = digest(&map)?;
        Ok(map)
    }
    fn guide(&mut self, t: &wide::Tensor) -> Result<Guide> {
        ensure!(
            self.version == VERSION,
            "unsupported analysis version {}",
            self.version
        );
        ensure!(
            self.field == "f2" && self.dims == t.dims && self.tensor_sha256 == digest(t)?,
            "analysis belongs to a different tensor or basis"
        );
        let expected = std::mem::take(&mut self.checksum);
        let actual = digest(&self)?;
        self.checksum = expected;
        ensure!(self.checksum == actual, "analysis checksum mismatch");
        ensure!(self.seed.len() <= t.bits.len(), "oversized analysis seed");
        for (a, axis) in self.axes.iter().enumerate() {
            ensure!(
                axis.exhaustive == (t.dims[a] <= FULL_BITS)
                    && axis
                        .contractions
                        .iter()
                        .map(|x| x.0)
                        .eq(directions(t.dims[a])),
                "invalid analysis mask list on axis {a}"
            );
        }
        let families = self.axes.each_ref().map(|axis| {
            axis.column_spaces
                .groups
                .iter()
                .chain(&axis.row_spaces.groups)
                .filter(|group| group.masks.len() > 1)
                .map(|group| group.masks.clone())
                .collect()
        });
        Guide::new(
            t,
            self.seed.clone(),
            self.axes.each_ref().map(|x| x.contractions.clone()),
            families,
        )
    }
}

fn load(path: &Path) -> Result<Map> {
    let mut data = Vec::new();
    fs::File::open(path)?
        .take(MAX_BYTES + 1)
        .read_to_end(&mut data)?;
    ensure!(
        data.len() as u64 <= MAX_BYTES,
        "analysis file exceeds 32 MiB"
    );
    serde_json::from_slice(&data).context("invalid analysis JSON")
}

pub struct Export {
    map: Map,
    interval_s: u64,
}

impl Export {
    pub fn prepare(
        t: &wide::Tensor,
        path: Option<&Path>,
        interval_s: u64,
    ) -> Result<(Self, Guide)> {
        let mut map = match path {
            Some(path) => load(path)?,
            None => Map::build(t)?,
        };
        let counts = map.axes.each_ref().map(|x| x.contractions.len());
        let guide = map.guide(t)?;
        let source = path.map_or_else(
            || "Built analysis in memory".into(),
            |p| format!("Loaded analysis {}", p.display()),
        );
        eprintln!(
            "{source} ({counts:?} contractions, verified seed of {} terms, interval {interval_s} s)",
            guide.seed.len()
        );
        Ok((Self { map, interval_s }, guide))
    }

    pub fn finish(&self, dir: &Path, id: &str, verdict: &Value, guide: &Guide) -> Value {
        let mut summary = json!(guide.stats());
        summary["interval_s"] = json!(self.interval_s);
        summary["profile"] = json!(guide.finish_profile());
        let folder = dir.join("analysis");
        let path = folder.join(format!("{id}.json"));
        // Export failures must not discard a resumable frontier or a proof.
        let write = || -> Result<()> {
            #[derive(Serialize)]
            struct Report<'a> {
                #[serde(flatten)]
                map: &'a Map,
                snapshot: Value,
            }
            let report = Report {
                map: &self.map,
                snapshot: json!({"experiment_id":id, "verdict":verdict,
                    "analysis":summary, "model":guide.sample_terms()}),
            };
            let data = serde_json::to_vec(&report)?;
            ensure!(data.len() as u64 <= MAX_BYTES, "analysis exceeds 32 MiB");
            fs::create_dir_all(&folder)?;
            atomic(&path, &data, false)
        };
        match write() {
            Ok(()) => {
                eprintln!("Saved analysis {}", path.display());
                summary["file"] = json!(path);
            }
            Err(err) => {
                eprintln!("Could not save analysis {}: {err:#}", path.display());
                summary["export_error"] = json!(err.to_string());
            }
        }
        summary
    }
}

impl Analyze {
    pub fn run(self) -> Result<()> {
        let t: wide::Tensor = serde_json::from_slice(&fs::read(&self.tensor)?)?;
        let view = std::env::var_os("VISUALIS_SPOOL")
            .map(|_| {
                sudriter_telemetry::View::gate(&format!(
                    "Analyze {} · contraction ranks and support spaces",
                    generator::label(&t)
                ))
            })
            .transpose()?;
        if let Some(v) = &view {
            v.event("running")?;
        }
        let result = (|| -> Result<()> {
            let map = Map::build(&t)?;
            let bytes = serde_json::to_vec(&map)?;
            ensure!(bytes.len() as u64 <= MAX_BYTES, "analysis exceeds 32 MiB");
            if let Some(path) = self.out {
                atomic(&path, &bytes, false)
                    .with_context(|| format!("create analysis {}", path.display()))?;
                println!(
                    "{}",
                    json!({"analysis":path,"version":VERSION,"dims":map.dims,"seed_terms":map.seed.len(),
                    "directions":map.axes.each_ref().map(|x| x.contractions.len()), "exhaustive":map.axes.each_ref().map(|x| x.exhaustive)})
                );
            } else {
                println!("{}", std::str::from_utf8(&bytes)?);
            }
            Ok(())
        })();
        if let Some(v) = view {
            v.event(if result.is_ok() {
                "completed"
            } else {
                "failed"
            })?;
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ss4_spectrum_and_support_subspaces() -> Result<()> {
        let t = generate::ss(4)?.into();
        let map = Map::build(&t)?;
        assert_eq!(map.flattening_ranks, [10, 10, 16]);
        assert_eq!(
            map.axes.each_ref().map(|x| x.contractions.len()),
            [1023, 1023, 65535]
        );
        let c = &map.axes[2];
        assert_eq!(
            c.rank_counts,
            [0, 0, 0, 0, 226, 0, 4145, 6160, 24892, 20320, 9792]
        );
        for side in [&c.column_spaces, &c.row_spaces] {
            assert_eq!(side.total, 16);
            for g in &side.groups[..15] {
                assert_eq!(
                    (g.masks.len(), g.span_basis.len(), g.support_basis.len()),
                    (15, 4, 4)
                );
                assert!(g.subspace_with_zero);
            }
            assert_eq!(side.groups[15].masks, [0x8421]);
        }
        let mut restored: Map = serde_json::from_slice(&serde_json::to_vec(&map)?)?;
        assert!(t.verified(&restored.guide(&t)?.seed));
        Ok(())
    }

    #[test]
    fn zero_and_high_bits_have_bounded_coverage_and_valid_bases() -> Result<()> {
        for t in [
            wide::Tensor {
                dims: [2, 3, 4],
                bits: vec![0; 6],
            },
            wide::Tensor {
                dims: [2, 2, 128],
                bits: vec![1, 1u128 << 127, 0, 3],
            },
            wide::Tensor {
                dims: [33, 1, 1],
                bits: vec![1; 33],
            },
        ] {
            let map = Map::build(&t)?;
            for (i, a) in map.axes.iter().enumerate() {
                let n = t.dims[i];
                assert_eq!(a.exhaustive, n <= 16);
                assert_eq!(
                    a.contractions.len(),
                    if a.exhaustive {
                        (1 << n) - 1
                    } else {
                        n * (n + 1) / 2
                    }
                );
                assert_eq!(wide::rank(a.minimum_basis.iter().copied()), n);
                assert!(t.verified(&a.seed(&t, i)?));
            }
            let mut copy: Map = serde_json::from_slice(&serde_json::to_vec(&map)?)?;
            copy.guide(&t)?;
        }
        Ok(())
    }

    #[test]
    fn reject_changed_tensor_version_corruption_and_resealed_false_seed() -> Result<()> {
        let t: wide::Tensor = generate::ss(2)?.into();
        let mut other = t.clone();
        other.bits[0] ^= 1;
        assert!(Map::build(&t)?.guide(&other).is_err());
        let mut map = Map::build(&t)?;
        map.version += 1;
        assert!(map.guide(&t).is_err());
        let mut map = Map::build(&t)?;
        map.axes[0].contractions[0].1 ^= 1;
        assert!(map.guide(&t).is_err());
        let mut map = Map::build(&t)?;
        map.seed.clear();
        map.checksum.clear();
        map.checksum = digest(&map)?;
        assert!(map.guide(&t).is_err());
        Ok(())
    }
}
