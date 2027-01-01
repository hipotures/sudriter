// For an additional quotient, a matrix of rank three becomes rank two exactly
// on the seven directions of its support. Rank one becomes zero on one.
type D = u16;
type R = [D; 16];
fn add(b: &mut R, mut x: D) -> bool {
    while x != 0 {
        let i = x.trailing_zeros() as usize;
        if b[i] == 0 {
            b[i] = x;
            return true;
        }
        x ^= b[i];
    }
    false
}
fn dimension(b: &R) -> usize {
    b.iter().filter(|&&w| w != 0).count()
}
fn mask_rows(t: &[D], a: usize, b: usize) -> [[D; 10]; 16] {
    let mut m = [[0; 10]; 16];
    for i in 0..a {
        for j in 0..b {
            let mut x = t[i * b + j];
            while x != 0 {
                m[x.trailing_zeros() as usize][i] |= 1 << j;
                x &= x - 1;
            }
        }
    }
    m
}
fn span(rows: &[D]) -> Vec<D> {
    let mut rows_echelon = [0; 16];
    let mut list = vec![0];
    for &v in rows {
        if add(&mut rows_echelon, v) {
            for j in 0..list.len() {
                list.push(list[j] ^ v);
            }
        }
    }
    list
}
fn transpose_rows(v: &[D; 10]) -> [D; 10] {
    let mut out = [0; 10];
    for (i, &w) in v.iter().enumerate() {
        let mut x = w;
        while x != 0 {
            out[x.trailing_zeros() as usize] |= 1 << i;
            x &= x - 1;
        }
    }
    out
}
pub fn low(t: &[D], a: usize, b: usize) -> [Vec<usize>; 2] {
    let unit = mask_rows(t, a, b);
    let mut rows = [0; 10];
    let mut base = [0; 16];
    let mut dirs = [vec![vec![]; 1 << a], vec![vec![]; 1 << b]];
    let mut bad = [vec![false; 1 << a], vec![false; 1 << b]];
    for j in 1usize..=65535 {
        let mask = (j ^ (j >> 1)) as D;
        let delta = &unit[j.trailing_zeros() as usize];
        for i in 0..a {
            rows[i] ^= delta[i];
        }
        let mut basis = [0; 16];
        let mut k = 0;
        for &v in &rows[..a] {
            k += usize::from(add(&mut basis, v));
            if k > 3 {
                break;
            }
        }
        if k > 3 {
            continue;
        }
        assert!(k > 0);
        if k <= 2 {
            add(&mut base, mask);
        }
        if k == 1 || k == 3 {
            let col = transpose_rows(&rows);
            for (p, s) in [span(&col[..b]), span(&rows[..a])].into_iter().enumerate() {
                assert_eq!(s.len(), 1 << k);
                for x in s.into_iter().skip(1) {
                    if k == 1 {
                        bad[p][x as usize] = true;
                    } else {
                        dirs[p][x as usize].push(mask);
                    }
                }
            }
        }
    }
    std::array::from_fn(|p| {
        dirs[p]
            .iter()
            .enumerate()
            .map(|(x, extra)| {
                if bad[p][x] {
                    return 17;
                }
                let mut basis = base;
                for &m in extra {
                    add(&mut basis, m);
                }
                dimension(&basis)
            })
            .collect()
    })
}
