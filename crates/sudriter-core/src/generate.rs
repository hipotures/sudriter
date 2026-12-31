//! Coordinate generators independent of decision procedures.
use super::{TensorF2, wide};
use anyhow::{Result, bail, ensure};

#[derive(Clone, Copy)]
pub enum Layout<'a> {
    Full,
    Symmetric,
    Upper,
    Mask(&'a [bool]),
}

fn indices(
    axis: &str,
    rows: usize,
    cols: usize,
    kind: Layout<'_>,
) -> Result<(usize, Vec<Option<usize>>)> {
    ensure!(
        (1..=128).contains(&rows) && (1..=128).contains(&cols),
        "{axis} matrix {rows}×{cols} requires dimensions in 1..=128"
    );
    if let Layout::Mask(v) = kind {
        ensure!(v.len() == rows * cols, "invalid mask length")
    }
    if matches!(kind, Layout::Symmetric) {
        ensure!(rows == cols, "symmetry requires a square matrix")
    }
    let mut keys = vec![None; rows * cols];
    let mut count = 0;
    for i in 0..rows {
        for j in 0..cols {
            let k = i * cols + j;
            match kind {
                Layout::Upper if i > j => (),
                Layout::Symmetric if i > j => keys[k] = keys[j * cols + i],
                Layout::Mask(v) if !v[k] => (),
                _ => {
                    keys[k] = Some(count);
                    count += 1;
                }
            }
        }
    }
    ensure!(
        (1..=128).contains(&count),
        "{axis} matrix {rows}×{cols} has {count} independent coordinates. Each tensor axis supports 1 to 128."
    );
    Ok((count, keys))
}

pub fn product(
    m: usize,
    n: usize,
    p: usize,
    left: Layout<'_>,
    right: Layout<'_>,
    output: Layout<'_>,
) -> Result<TensorF2> {
    wide_product(m, n, p, left, right, output)?
        .narrow()
        .ok_or_else(|| anyhow::anyhow!("use wide_product for axes with more than 32 coordinates"))
}
pub fn wide_product(
    m: usize,
    n: usize,
    p: usize,
    left: Layout<'_>,
    right: Layout<'_>,
    output: Layout<'_>,
) -> Result<wide::Tensor> {
    ensure!(
        !matches!(output, Layout::Symmetric),
        "use a mask to select output entries"
    );
    let (a, x) = indices("left", m, n, left)?;
    let (b, y) = indices("right", n, p, right)?;
    let (c, z) = indices("output", m, p, output)?;
    let mut t = wide::Tensor {
        dims: [a, b, c],
        bits: vec![0; a * b],
    };
    for i in 0..m {
        for j in 0..n {
            for k in 0..p {
                if let (Some(u), Some(v), Some(w)) = (x[i * n + j], y[j * p + k], z[i * p + k]) {
                    t.bits[u * b + v] ^= 1 << w;
                }
            }
        }
    }
    Ok(t)
}
use Layout::*;
pub fn wide_mm(m: usize, n: usize, p: usize) -> Result<wide::Tensor> {
    wide_product(m, n, p, Full, Full, Full)
}
pub fn mm(m: usize, n: usize, p: usize) -> Result<TensorF2> {
    product(m, n, p, Full, Full, Full)
}
pub fn ss(n: usize) -> Result<TensorF2> {
    product(n, n, n, Symmetric, Symmetric, Full)
}
pub fn us(n: usize) -> Result<TensorF2> {
    product(n, n, n, Upper, Symmetric, Full)
}
pub fn uu(n: usize) -> Result<TensorF2> {
    product(n, n, n, Upper, Upper, Upper)
}
pub fn masked_mm(
    m: usize,
    n: usize,
    p: usize,
    a: &[bool],
    b: &[bool],
    c: &[bool],
) -> Result<TensorF2> {
    product(m, n, p, Mask(a), Mask(b), Mask(c))
}
pub type Maps = [Vec<u32>; 3];
pub fn inverse(rows: &[u32]) -> Option<Vec<u32>> {
    let rows = rows.iter().copied().map(u128::from).collect::<Vec<_>>();
    if rows.len() > 32 {
        return None;
    }
    wide_inverse(&rows).map(|v| v.into_iter().map(|x| x as u32).collect())
}
pub fn wide_inverse(rows: &[u128]) -> Option<Vec<u128>> {
    let n = rows.len();
    if !(1..=128).contains(&n) || rows.iter().any(|&v| !wide::valid(v, n)) {
        return None;
    }
    let mut a = rows.to_vec();
    let mut b: Vec<_> = (0..n).map(|i| 1u128 << i).collect();
    for i in 0..n {
        let j = (i..n).find(|j| a[*j] >> i & 1 != 0)?;
        a.swap(i, j);
        b.swap(i, j);
        for k in 0..n {
            if k != i && a[k] >> i & 1 != 0 {
                a[k] ^= a[i];
                b[k] ^= b[i];
            }
        }
    }
    Some(b)
}
fn splitmix(s: &mut u64) -> u32 {
    *s = s.wrapping_add(0x9e3779b97f4a7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    (z ^ (z >> 31)) as u32
}
pub fn dense(t: TensorF2, seed: u64) -> Result<(TensorF2, Maps, Maps)> {
    t.validate()?;
    let (t, m, i) = wide_dense(t.into(), seed)?;
    let narrow = |m: wide::Maps| m.map(|r| r.into_iter().map(|x| x as u32).collect());
    Ok((t.narrow().unwrap(), narrow(m), narrow(i)))
}
pub fn wide_dense(
    mut t: wide::Tensor,
    mut seed: u64,
) -> Result<(wide::Tensor, wide::Maps, wide::Maps)> {
    t.validate()?;
    let mut maps: wide::Maps = Default::default();
    let mut inv: wide::Maps = Default::default();
    for (a, n) in t.dims.into_iter().enumerate() {
        ensure!(
            n >= 3,
            "dense invertible maps require at least three coordinates per axis"
        );
        for _ in 0..100_000 {
            let v: Vec<_> = (0..n)
                .map(|_| {
                    (0..n.div_ceil(32)).fold(0u128, |x, i| {
                        x | (u128::from(splitmix(&mut seed)) << (32 * i))
                    }) & (u128::MAX >> (128 - n))
                })
                .collect();
            let mut cols = [0u32; 128];
            for &row in &v {
                for i in wide::ones(row) {
                    cols[i] += 1
                }
            }
            if v.iter().any(|x| x.count_ones() < 2)
                || cols[..n].iter().any(|&x| x < 2)
                || 2 * cols.iter().sum::<u32>() < (n * n) as u32
            {
                continue;
            }
            if let Some(w) = wide_inverse(&v) {
                t = t.map(a, &v);
                maps[a] = v;
                inv[a] = w;
                break;
            }
        }
        if maps[a].is_empty() {
            bail!("dense generator exhausted its rejection budget")
        }
    }
    Ok((t, maps, inv))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn large_basis_roundtrip_and_rejection() {
        let t = wide_mm(7, 6, 10).unwrap();
        let (mut dense, _, inverse) = wide_dense(t.clone(), 137).unwrap();
        assert_ne!(dense, t);
        for (a, rows) in inverse.iter().enumerate() {
            dense = dense.map(a, rows);
        }
        assert_eq!(dense, t);
        let e = wide_mm(12, 12, 12).unwrap_err().to_string();
        assert!(e.contains("left matrix 12×12") && e.contains("144"));
    }
}
