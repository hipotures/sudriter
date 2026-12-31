//! Coordinate generators independent of decision procedures.
use super::{TensorF2, ones};
use anyhow::{Result, bail, ensure};

#[derive(Clone, Copy)]
pub enum Layout<'a> {
    Full,
    Symmetric,
    Upper,
    Mask(&'a [bool]),
}

fn indices(rows: usize, cols: usize, kind: Layout<'_>) -> Result<(usize, Vec<Option<usize>>)> {
    ensure!(
        (1..=32).contains(&rows) && (1..=32).contains(&cols),
        "unsupported matrix dimensions"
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
        (1..=32).contains(&count),
        "each tensor mode must have 1 to 32 independent coordinates"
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
    ensure!(
        !matches!(output, Layout::Symmetric),
        "use a mask to select output entries"
    );
    let (a, x) = indices(m, n, left)?;
    let (b, y) = indices(n, p, right)?;
    let (c, z) = indices(m, p, output)?;
    let mut t = TensorF2::zero([a, b, c]);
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
    let n = rows.len();
    if !(1..=32).contains(&n) || rows.iter().any(|&v| !super::valid(v, n)) {
        return None;
    }
    let mut a = rows.to_vec();
    let mut b: Vec<_> = (0..n).map(|i| 1u32 << i).collect();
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
pub fn dense(mut t: TensorF2, mut seed: u64) -> Result<(TensorF2, Maps, Maps)> {
    t.validate()?;
    let mut maps: Maps = Default::default();
    let mut inv: Maps = Default::default();
    for (a, n) in t.dims.into_iter().enumerate() {
        ensure!(
            n >= 3,
            "dense invertible maps require at least three coordinates per axis"
        );
        for _ in 0..100_000 {
            let v: Vec<_> = (0..n)
                .map(|_| splitmix(&mut seed) & (u32::MAX >> (32 - n)))
                .collect();
            let mut cols = [0u32; 32];
            for &row in &v {
                for i in ones(row) {
                    cols[i] += 1
                }
            }
            if v.iter().any(|x| x.count_ones() < 2)
                || cols[..n].iter().any(|&x| x < 2)
                || 2 * cols.iter().sum::<u32>() < (n * n) as u32
            {
                continue;
            }
            if let Some(w) = inverse(&v) {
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
