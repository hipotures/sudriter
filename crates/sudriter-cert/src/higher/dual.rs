//! Degree-six Delsarte bounds. Sample polynomials with three pairs of
//! consecutive integer roots. Check the actual binary transform on every
//! weight, so candidate selection is outside the trusted argument.
use std::sync::OnceLock;

#[derive(Clone, Copy, Debug)]
struct Weights([i128; 7], i128);

pub(crate) fn choose(n: usize, k: usize) -> i128 {
    if k > n {
        return 0;
    }
    (1..=k.min(n - k)).fold(1, |a, j| a * (n - j + 1) as i128 / j as i128)
}
pub(crate) fn kernel(r: usize, j: usize, i: usize) -> i128 {
    (0..=i.min(j))
        .map(|a| (-1i128).pow(a as u32) * choose(j, a) * choose(r - j, i - a))
        .sum()
}
fn weights(r: usize) -> &'static [Weights] {
    static CACHE: [OnceLock<Vec<Weights>>; 32] = [const { OnceLock::new() }; 32];
    CACHE[r].get_or_init(|| {
        let mut out = vec![];
        let matrix: Vec<[i128; 7]> = (0..=r)
            .map(|j| std::array::from_fn(|i| kernel(r, j, i)))
            .collect();
        let inverse: [[i128; 32]; 7] =
            std::array::from_fn(|i| std::array::from_fn(|j| kernel(r, i, j)));
        for a in 1..r {
            for b in a + 2..r {
                for c in b + 2..r {
                    let mut w = [0; 7];
                    for j in 0..=r {
                        let p = [a, b, c]
                            .into_iter()
                            .map(|x| {
                                let v = j as i128 - x as i128;
                                v * (v - 1)
                            })
                            .product::<i128>();
                        for i in 0..7 {
                            w[i] += p * inverse[i][j]
                        }
                    }
                    if w[6] <= 0 || w[5] < w[6] || w[4] < 2 * w[5] {
                        continue;
                    }
                    let transform =
                        |k: &[i128; 7]| w.iter().zip(k).map(|(x, y)| x * y).sum::<i128>();
                    if matrix.iter().all(|k| transform(k) >= 0) {
                        out.push(Weights(w, transform(&matrix[0])))
                    }
                }
            }
        }
        out
    })
}

// x=2W4+W5, y=2W4+W5+W6. Use W4<=x/2. Bounds for x and y
// are independent, since both coefficients of x and y are nonnegative.
pub(super) fn excludes(n: usize, r: usize, x: usize, y: usize) -> bool {
    if !(6..=31).contains(&r) || r <= n {
        return false;
    }
    weights(r).iter().any(|&Weights(w, zero)| {
        let upper = w[0]
            + (w[4] - 2 * w[5]) * (x / 2) as i128
            + (w[5] - w[6]) * x as i128
            + w[6] * y as i128;
        zero > (1i128 << (r - n)) * upper
    })
}
