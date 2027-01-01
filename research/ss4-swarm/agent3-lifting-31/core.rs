// The SS4 models use upper triangular entries in row-major order.
// In C the entry (i,j) uses bit 4i+j. All operations are over F2.
pub type Term = [u16; 3];
pub type Model = Vec<Term>;
pub type Table = [[u16; 10]; 10];
pub const D: [usize; 3] = [10, 10, 16];
pub const ID: u16 = 0x8421;

pub fn dot(a: u16, b: u16) -> bool {
    (a & b).count_ones() % 2 == 1
}
pub fn mm(a: u16, b: u16) -> u16 {
    let mut out = 0;
    for i in 0..4 {
        let mut row = 0;
        for k in 0..4 {
            if a >> (4 * i + k) & 1 == 1 {
                row ^= (b >> (4 * k)) & 15;
            }
        }
        out |= row << (4 * i);
    }
    out
}
pub fn tr(a: u16) -> u16 {
    let mut out = 0;
    for i in 0..4 {
        for j in 0..4 {
            out |= ((a >> (4 * i + j)) & 1) << (4 * j + i);
        }
    }
    out
}
pub fn symbasis() -> [u16; 10] {
    let mut basis = [0; 10];
    let mut k = 0;
    for i in 0..4 {
        for j in i..4 {
            basis[k] = (1 << (4 * i + j)) | (1 << (4 * j + i));
            k += 1;
        }
    }
    basis
}
pub fn pack(m: u16) -> u16 {
    let mut out = 0;
    let mut k = 0;
    for i in 0..4 {
        for j in i..4 {
            out |= ((m >> (4 * i + j)) & 1) << k;
            k += 1;
        }
    }
    out
}
pub fn primary() -> Table {
    let s = symbasis();
    std::array::from_fn(|i| std::array::from_fn(|j| mm(s[i], s[j])))
}
pub fn evaluate(t: &[Term]) -> Table {
    std::array::from_fn(|i| {
        std::array::from_fn(|j| {
            t.iter()
                .filter(|v| v[0] >> i & 1 == 1 && v[1] >> j & 1 == 1)
                .fold(0, |p, v| p ^ v[2])
        })
    })
}
pub fn read_model(text: &str) -> Model {
    let v = text
        .split(|c: char| !c.is_ascii_digit())
        .filter(|w| !w.is_empty())
        .map(|w| w.parse::<u16>().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(v.len(), 96);
    let t = v
        .chunks_exact(3)
        .map(|p| [p[0], p[1], p[2]])
        .collect::<Model>();
    assert!(t
        .iter()
        .all(|v| (0..3).all(|a| v[a] != 0 && (v[a] as u32) < 1 << D[a])));
    assert_eq!(
        evaluate(&t),
        primary(),
        "Wrong witness or coordinate system"
    );
    t
}
pub fn models() -> [Model; 2] {
    [
        read_model(include_str!("../../../tests/ss4-model.json")),
        read_model(include_str!("../../../tests/ss4-model-2.json")),
    ]
}
pub fn project(v: u16, x: u16) -> u16 {
    assert_ne!(x, 0);
    if v & (x & x.wrapping_neg()) != 0 {
        v ^ x
    } else {
        v
    }
}
pub fn quotient(m: &[Term], a: usize, x: u16) -> Model {
    m.iter()
        .filter_map(|&t| {
            let mut u = t;
            u[a] = project(u[a], x);
            (u[a] != 0).then_some(u)
        })
        .collect()
}
pub fn qtable(mut p: Table, a: usize, x: u16) -> Table {
    let h = x.trailing_zeros() as usize;
    for i in 0..10 {
        for j in 0..10 {
            match a {
                0 if i != h && x >> i & 1 != 0 => p[i][j] ^= p[h][j],
                1 if j != h && x >> j & 1 != 0 => p[i][j] ^= p[i][h],
                2 => p[i][j] = project(p[i][j], x),
                _ => (),
            }
        }
    }
    if a == 0 {
        p[h] = [0; 10];
    }
    if a == 1 {
        for row in p.iter_mut() {
            row[h] = 0;
        }
    }
    p
}
pub fn rank(rows: impl IntoIterator<Item = u16>) -> usize {
    let mut basis = [0; 16];
    let mut n = 0;
    for mut x in rows {
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            if basis[i] == 0 {
                basis[i] = x;
                n += 1;
                break;
            }
            x ^= basis[i];
        }
    }
    n
}
pub fn invert(m: u16) -> Option<u16> {
    let mut rows: [u16; 4] = std::array::from_fn(|i| ((m >> (4 * i)) & 15) | (16 << i));
    for i in 0..4 {
        let k = (i..4).find(|&j| rows[j] >> i & 1 != 0)?;
        rows.swap(k, i);
        for j in 0..4 {
            if j != i && rows[j] >> i & 1 != 0 {
                rows[j] ^= rows[i];
            }
        }
    }
    let b = (0..4).fold(0, |p, i| p | ((rows[i] >> 4) << (4 * i)));
    assert_eq!(mm(m, b), ID);
    assert_eq!(mm(b, m), ID);
    Some(b)
}

pub fn gl() -> Vec<(u16, u16)> {
    let gl = (1..=u16::MAX)
        .filter_map(|a| invert(a).map(|b| (a, b)))
        .collect::<Vec<_>>();
    assert_eq!(gl.len(), 20160);
    gl
}
pub fn dual(x: u16, g: u16) -> u16 {
    let mut y = 0;
    for (i, s) in symbasis().into_iter().enumerate() {
        if dot(pack(mm(mm(g, s), tr(g))), x) {
            y |= 1 << i;
        }
    }
    y
}
pub fn act(x: u16, a: usize, g: (u16, u16)) -> u16 {
    match a {
        0 => dual(x, g.1),
        1 => dual(x, tr(g.0)),
        2 => mm(mm(g.0, x), g.1),
        _ => unreachable!(),
    }
}
pub fn orbits(a: usize, group: &[(u16, u16)]) -> (Vec<u16>, Vec<u16>) {
    let mut reps = vec![];
    let mut orb = vec![0; 1 << D[a]];
    for x in 1..orb.len() {
        if orb[x] != 0 {
            continue;
        }
        let x = x as u16;
        reps.push(x);
        for &g in group {
            let y = act(x, a, g) as usize;
            assert!(y >= x as usize);
            assert!(orb[y] == 0 || orb[y] == x);
            orb[y] = x;
        }
    }
    (reps, orb)
}
// Find any two terms equal on two axes and merge. The order is deterministic.
pub fn reduce(mut terms: Model) -> Model {
    'again: loop {
        for i in 0..terms.len() {
            for j in i + 1..terms.len() {
                let mut k = None;
                let mut two = false;
                for a in 0..3 {
                    if terms[i][a] != terms[j][a] {
                        if k.is_some() {
                            two = true;
                            break;
                        }
                        k = Some(a);
                    }
                }
                if two {
                    continue;
                }
                let v = terms.remove(j);
                if let Some(a) = k {
                    terms[i][a] ^= v[a];
                } else {
                    terms.remove(i);
                }
                continue 'again;
            }
        }
        return terms;
    }
}
pub fn contraction(p: &Table, lambda: u16) -> [u16; 10] {
    std::array::from_fn(|i| (0..10).fold(0, |z, j| z | ((dot(p[i][j], lambda) as u16) << j)))
}
