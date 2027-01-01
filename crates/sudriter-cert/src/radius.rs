//! Count ordered collisions on every retained set of coordinates.
//! See Sudriter.Radius.summed for the two independent subset counts.
use crate::{
    TensorF2,
    higher::{census, dual::choose, geometry, prices},
};

mod refined;
#[derive(Clone, Copy)]
pub(crate) struct Ball {
    pub deleted: usize,
    pub radius: usize,
}

struct Bounds {
    demand: i128,
    // Coefficients of W4, 2 W4 + W5, and W4 + W5 + W6 respectively.
    a: i128,
    b: i128,
    c: i128,
}

impl Ball {
    fn demand(self, r: usize, n: usize) -> i128 {
        let m = r - self.deleted;
        let bins = 1i128 << (m - n);
        let errors: i128 = (0..=self.radius).map(|i| choose(m, i)).sum();
        let k = errors / bins;
        choose(r, self.deleted) * k * (2 * errors - bins * (k + 1))
    }

    fn coefficient(self, r: usize, w: usize) -> i128 {
        let m = r - self.deleted;
        let mut total = 0;
        for i in 0..=w.min(self.deleted) {
            let outer = choose(w, i) * choose(r - w, self.deleted - i);
            let d = w - i;
            if outer == 0 || d > 2 * self.radius {
                continue;
            }
            // The first error uses u positions of the remaining difference
            // and v outside. The second uses d-u of the difference and the
            // very same v outside.
            for u in 0..=d {
                for v in 0..=self.radius {
                    if u + v <= self.radius && d - u + v <= self.radius {
                        total += outer * choose(d, u) * choose(m - d, v)
                    }
                }
            }
        }
        total
    }

    fn bounds(self, r: usize, n: usize) -> Option<Bounds> {
        let c = self.coefficient(r, 6);
        let b = self.coefficient(r, 5) - c;
        let a = self.coefficient(r, 4) - 2 * b - c;
        if a < 0 || b < 0 || (7..=r).any(|w| self.coefficient(r, w) != 0) {
            return None;
        }
        Some(Bounds {
            demand: self.demand(r, n),
            a,
            b,
            c,
        })
    }

    pub fn eligible(self, t: &TensorF2, a: usize, r: usize) -> bool {
        if a >= 3 || !(6..=31).contains(&r) || self.deleted >= 4 || self.radius > 3 {
            return false;
        }
        let n = t.dims[a];
        let x = t.dims[(a + 1) % 3];
        let y = t.dims[(a + 2) % 3];
        (1..=16).contains(&n)
            && n + self.deleted <= r
            && x.min(y) >= 4
            && x + y <= 21
            && self.demand(r, n) > 0
    }

    pub fn excludes(self, t: &TensorF2, a: usize, r: usize, stop: &dyn Fn() -> bool) -> bool {
        if !self.eligible(t, a, r) || stop() {
            return false;
        }
        let t = t.permute([[1, 2, 0], [0, 2, 1], [0, 1, 2]][a]);
        self.bounds(r, t.dims[2]).and_then(|b| b.check(&t, r, stop)) == Some(true)
    }
}

// Use a constant price on each shortest basis. For every position the
// number of tight words through it is at most the maximum incidence J.
// This is the scale=J, D=J, inner=0 specialization of Higher.Table.
fn uniform(t: &TensorF2, hs: &[u32], k: usize, r: usize, stop: &dyn Fn() -> bool) -> Option<usize> {
    if hs.is_empty() {
        return Some(0);
    }
    let [a, b, _] = t.dims;
    if hs.len() * ((1 << k) - 1) * (1 << (k - 1)) > 10_000_000 {
        return None;
    }
    let mut through = vec![0u16; 1 << (a + b)];
    let mut peak = 0;
    for &h in hs {
        if stop() {
            return None;
        }
        prices::Slice::new(&t.contraction(2, h), k)?.pairs(b, |_, _, p| {
            through[p] += 1;
            peak = peak.max(through[p] as usize);
        });
    }
    Some(hs.len().min(r * peak / k))
}

// Distance-three projection. In the perfect case all nonzero bins are
// occupied by singletons. A pair must meet a singleton, forcing tight
// triples. The same split inequality works when there are too few bins.
fn projected(t: &TensorF2, m: usize, stop: &dyn Fn() -> bool) -> Option<bool> {
    let n = t.dims[2];
    let bins = 1usize << m.saturating_sub(n);
    if bins > m + 1 {
        return Some(false);
    }
    let c = census(t, 3, stop)?;
    let total = c.masks[3].len() + c.masks[4].len();
    let f = uniform(t, &c.masks[3], 3, m, stop)?;
    let k = 1 + 3 * (total + m);
    let tri = k * (k + 1) / 2;
    Some(3 * total + k * (3 * f) + tri * (bins - 1) < k * (m * (m - 1) / 2) + tri * m)
}

// A group of dimension d with seven or more inside positions leaves
// at least three independent internal words once the outside rank is
// >= r-4-d. Their opposite support must then fit the inside positions.
fn supported(
    t: &TensorF2,
    hs: &[u32],
    side: usize,
    r: usize,
    stop: &dyn Fn() -> bool,
) -> Option<usize> {
    let profile = geometry::profile(t, side, hs, 4)?;
    for group in &profile.groups {
        let d = group.need.len() - 1;
        if d == 1 {
            continue;
        }
        if d < 3 || group.need[2] < 7 || group.need[3] <= 4 + d || r <= 5 + d || stop() {
            return None;
        }
        let q = geometry::project(t, side, &group.space)?;
        if !projected(&q, r - 5 - d, stop)? {
            return None;
        }
    }
    Some(profile.groups.len().min(r * profile.membership / 4))
}

impl Bounds {
    fn cuts(&self, n4: usize, n5: usize, f: usize, g: usize, l: usize, z: usize) -> bool {
        self.a * f.min(l).min(z) as i128
            + self.b * (l + z + n5) as i128
            + self.c * ((n4 + n5 + g) as i128)
            < self.demand
    }

    fn check(&self, t: &TensorF2, r: usize, stop: &dyn Fn() -> bool) -> Option<bool> {
        let c = census(t, 4, stop)?;
        let hs = &c.masks[4];
        let six = &c.masks[6];
        let n4 = hs.len();
        let n5 = c.masks[5].len();
        let cuts = |f, g, l, z| self.cuts(n4, n5, f, g, l, z);
        if !cuts(0, 0, 0, 0) {
            return Some(false);
        }
        if cuts(n4, six.len(), n4, n4) {
            return Some(true);
        }
        let mut f = uniform(t, hs, 4, r, stop)?;
        let mut l = n4;
        let mut z = n4;
        let tried = !cuts(f, 0, l, z) && !hs.is_empty();
        if tried {
            l = supported(t, hs, 0, r, stop).unwrap_or(n4);
            z = supported(t, hs, 1, r, stop).unwrap_or(n4);
        }
        if stop() {
            return None;
        }
        let g = uniform(t, six, 6, r, stop)?;
        if cuts(f, g, l, z) {
            return Some(true);
        }
        if !tried && !hs.is_empty() {
            l = supported(t, hs, 0, r, stop).unwrap_or(n4);
            z = supported(t, hs, 1, r, stop).unwrap_or(n4);
            if cuts(f, g, l, z) {
                return Some(true);
            }
        }

        if f > 0 && f <= l.min(z) {
            if let Some(improved) = prices::tight(t, hs, 4, r, &[], stop) {
                f = f.min(improved);
            }
            if cuts(f, g, l, z) {
                return Some(true);
            }
        }
        if !cuts(f, 0, l, z) || stop() {
            return Some(false);
        }
        if self.c == 0 {
            return Some(false);
        }
        let max_g =
            (self.demand - 1 - self.a * f.min(l).min(z) as i128 - self.b * (l + z + n5) as i128)
                / self.c
                - (n4 + n5) as i128;
        let threshold = max_g as usize * 6 / r;
        let refined = refined::tight(t, six, r, threshold, stop)?;
        Some(cuts(f, refined, l, z))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TRIPLES: Ball = Ball {
        deleted: 0,
        radius: 3,
    };

    #[test]
    fn exact_coefficients_and_strict_inequality() {
        for r in 6..=31 {
            let b = TRIPLES.bounds(r, r - 1).unwrap();
            assert_eq!(b.a, (6 * r - 30) as i128);
            assert_eq!((b.b, b.c), (0, 20));
            let exact = Bounds {
                demand: b.a + 2 * b.c,
                ..b
            };
            assert!(!exact.cuts(1, 1, 1, 0, 1, 1));
            assert!(exact.cuts(1, 0, 1, 0, 1, 1));
            assert!(!exact.cuts(1, 0, 1, 1, 1, 1));
        }
        assert_eq!(TRIPLES.demand(24, 15), 8360);
        assert!(
            Ball {
                deleted: 1,
                radius: 3
            }
            .bounds(12, 7)
            .is_none()
        );
    }

    #[test]
    fn distance_cancellation_and_length_guards() {
        let mut t = TensorF2::zero([6, 6, 2]);
        for offset in [0, 2, 4] {
            for v in 1..4 {
                t.add([v << offset, v << offset, v]);
            }
        }
        assert!(!TRIPLES.excludes(&t, 2, 6, &|| true));
        assert!(!TRIPLES.excludes(&t, 3, 6, &|| false));
        assert!(!TRIPLES.excludes(&t, 2, usize::MAX, &|| false));
        assert!(!TRIPLES.excludes(&t, 2, 5, &|| false));
        assert!(!TRIPLES.excludes(&t, 2, 31, &|| false));
        let bad = t.map(2, &[1, 1]);
        assert!(!TRIPLES.excludes(&bad, 2, 6, &|| false));
        let short = t.map(0, &[1, 2, 4, 0]);
        assert!(!TRIPLES.excludes(&short, 2, 6, &|| false));
    }
}
