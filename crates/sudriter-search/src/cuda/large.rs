//! Exact local coordinates for device walks on wide decompositions.
//! A window has at most 32 terms, so every factor space fits a warp word.
//! Build echelon bases of the factors, never discard high coordinates.
use super::*;
use crate::WideRequest;
use sudriter_core::wide;

#[derive(Default)]
struct Basis(Vec<u128>);
impl Basis {
    fn encode(&mut self, mut x: u128) -> u32 {
        let mut y = 0;
        for (i, &pivot) in self.0.iter().enumerate() {
            if x >> pivot.trailing_zeros() & 1 != 0 {
                x ^= pivot;
                y |= 1 << i;
            }
        }
        if x != 0 {
            y |= 1 << self.0.len();
            self.0.push(x);
        }
        y
    }
    fn decode(&self, x: u32) -> Result<u128> {
        ensure!(
            wide::valid(u128::from(x), self.0.len()),
            "device returned a vector outside the selected span"
        );
        Ok(sudriter_core::ones(x).fold(0, |v, i| v ^ self.0[i]))
    }
}

struct Window {
    axes: [Basis; 3],
    indices: Vec<usize>,
    terms: Vec<Term>,
}
impl Window {
    fn select(terms: &[wide::Term], rng: &mut Rng, guide: Option<&crate::analysis::Guide>) -> Self {
        let n = terms.len();
        let mut indices = guide
            .and_then(|g| g.window(terms, 32, rng, false))
            .unwrap_or_else(|| vec![rng.below(n)]);
        let start = indices[0];
        // Grow a connected neighbourhood using equality of factors only.
        // Close two-factor overlaps before sampling unrelated terms.
        if n > 32 {
            for axis in 0..3 {
                if indices.len() == 32 {
                    break;
                }
                let mut next = None;
                let mut seen = 0;
                for (j, w) in terms.iter().enumerate() {
                    if w[axis] == terms[start][axis] && !indices.contains(&j) {
                        seen += 1;
                        if rng.below(seen) == 0 {
                            next = Some(j);
                        }
                    }
                }
                if let Some(j) = next {
                    indices.push(j);
                }
            }
            loop {
                let before = indices.len();
                for (j, w) in terms.iter().enumerate() {
                    if indices.len() == 32 {
                        break;
                    }
                    if indices.contains(&j) {
                        continue;
                    }
                    let shared = (0..3)
                        .filter(|&a| indices.iter().any(|&i| w[a] == terms[i][a]))
                        .count();
                    if shared >= 2 {
                        indices.push(j);
                    }
                }
                if before == indices.len() || indices.len() == 32 {
                    break;
                }
            }
        }
        if indices.len() < 8 || rng.coin() {
            while indices.len() < n.min(32) {
                let j = rng.below(n);
                if !indices.contains(&j) {
                    indices.push(j);
                }
            }
        }
        indices.sort_unstable();
        let mut axes: [Basis; 3] = Default::default();
        let compact = indices
            .iter()
            .map(|&i| std::array::from_fn(|a| axes[a].encode(terms[i][a])))
            .collect();
        Self {
            axes,
            indices,
            terms: compact,
        }
    }
    fn restore(&self, parent: &[wide::Term], local: &[Term]) -> Result<Vec<wide::Term>> {
        let mut w = parent.to_vec();
        for &i in self.indices.iter().rev() {
            w.swap_remove(i);
        }
        for &[x, y, z] in local {
            w.push([
                self.axes[0].decode(x)?,
                self.axes[1].decode(y)?,
                self.axes[2].decode(z)?,
            ]);
        }
        Ok(w)
    }
}
pub(super) fn search(gpu: &Cuda, req: WideRequest<'_>) -> Result<Vec<wide::Term>> {
    verify::run(
        req.seed.to_vec(),
        |model| req.publish(model),
        |best, checks| {
            gpu.ctx.bind_to_thread()?;
            let stream = gpu.ctx.new_stream()?;
            let mut harvest = Harvest::new(gpu, WARPS)?;
            let mut last = Instant::now();
            let mut rng = Rng::new(req.activity.walk_salt ^ req.activity.gpu_batches.load(Relaxed));
            while best.len() > req.target && best.len() > 1 && !req.expired(last) {
                let previous = best.len();
                checks.collect(best)?;
                if best.len() <= req.target || best.len() < 2 {
                    break;
                }
                if best.len() < previous {
                    last = Instant::now();
                }
                let window = Window::select(best, &mut rng, req.activity.analysis.as_ref());
                let n = window.terms.len();
                if n == best.len() {
                    req.activity.full.fetch_add(1, Relaxed);
                } else {
                    req.activity.residuals.fetch_add(1, Relaxed);
                }
                let mut pop =
                    Population::new(&stream, vec![window.terms.clone()], &mut rng, WARPS)?;
                if req.expired(last) {
                    break;
                }
                harvest.run(
                    &stream,
                    gpu,
                    &mut pop,
                    &mut rng,
                    256,
                    n - 1,
                    false,
                    req.activity,
                )?;
                let (index, row) = pop
                    .records
                    .as_chunks::<RECORD>()
                    .0
                    .iter()
                    .enumerate()
                    .min_by_key(|(_, r)| r[1])
                    .unwrap();
                if (row[1] as usize) < n {
                    let terms = pop.read_best(&stream, index)?;
                    checks.submit(window.restore(best, &terms)?)?;
                }
            }
            Ok(())
        },
    )
}

#[test]
fn compression_preserves_dependence_and_all_high_bits() {
    let mut basis = Basis::default();
    let a = (1 << 127) | 5;
    let b = (1 << 70) | 3;
    let x = basis.encode(a);
    let y = basis.encode(b);
    assert_eq!(basis.encode(a ^ b), x ^ y);
    assert_eq!(basis.decode(x ^ y).unwrap(), a ^ b);
    assert!(basis.decode(4).is_err());
    let t = sudriter_core::generate::wide_mm(10, 10, 10).unwrap();
    let initial = t.terms();
    let mut rng = Rng::new(1);
    for _ in 0..32 {
        let w = Window::select(&initial, &mut rng, None);
        let restored = w.restore(&initial, &w.terms).unwrap();
        assert!(wide::check_entries(&t, &restored));
    }
}
