use super::*;
pub fn prove_coordinates(g: &Group) {
    let mut max = 0;
    let mut tt = 0;
    for z in &g.all {
        if z.u == 0x8421 {
            continue;
        }
        let d = 10
            - rank((0..10).map(|i| {
                let p = mul(z.u, unpack(1 << i));
                p ^ tr(p)
            }));
        if d > max {
            max = d;
            tt = 0
        }
        if d == max {
            tt += 1;
        }
    }
    let mut piv = [0u64; 40];
    let mut rk = 0;
    for j in 0..10 {
        for u in 0..4 {
            let mut r = 0u64;
            for i in 0..10 {
                let p = mul(unpack(1 << i), unpack(1 << j));
                r |= (((p >> (4 * u)) & 15) as u64) << (4 * i);
            }
            while r != 0 {
                let k = r.trailing_zeros() as usize;
                if piv[k] == 0 {
                    piv[k] = r;
                    rk += 1;
                    break;
                }
                r ^= piv[k];
            }
        }
    }
    println!("max_symmetric_dimension={max} extremal_maps={tt} reverse_block_rank={rk}");
    assert!(max < 8 && rk > 20);
}
pub fn compact(s: State) -> u64 {
    let mut v = s.dim(0) as u64;
    let mut n = 0;
    for &w in s.0.iter().flatten() {
        if w != 0 {
            n += 1;
            v = (v << 10) | u64::from(w);
        }
    }
    assert_eq!(n, 4);
    v
}
