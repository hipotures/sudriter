use super::*;
pub fn refine(costs: &mut [usize]) {
    let mut fail = BTreeMap::<(usize, usize), Vec<u16>>::new();
    let mut total = BTreeMap::new();
    let mut tally = BTreeMap::new();
    for path in ["open4A.csv", "open4B7.csv", "open4B8.csv"] {
        for line in std::fs::read_to_string(path).unwrap().lines().skip(1) {
            let t = line.split(',').collect::<Vec<_>>();
            let id = t[0].parse::<usize>().unwrap();
            let axis = t[1].parse::<usize>().unwrap();
            let x = t[2].parse::<u16>().unwrap();
            assert_eq!(t[5], "0");
            assert_eq!(costs[id], 0);
            let j = total.entry((id, axis)).or_insert(0u16);
            *j += 1;
            assert_eq!(*j, x);
            *tally.entry(t[3].to_owned()).or_insert(0usize) += 1;
            if t[3] == "Open" {
                fail.entry((id, axis)).or_default().push(x);
            }
        }
    }
    let mut out = file("custom3.csv", "G_id,axis,width,failed,min_open,mask,ties");
    let mut best = BTreeMap::new();
    for (&(id, a), &m) in &total {
        let f = fail.entry((id, a)).or_default();
        let mut v = (usize::MAX, 0, 0);
        for h in 1..=m {
            let z = f.iter().filter(|&&x| dot(x, h)).count();
            if z < v.0 {
                v = (z, h, 1);
            } else if z == v.0 {
                v.2 += 1;
            }
        }
        let w = (m + 1) / 2;
        writeln!(out, "{id},{a},{w},{},{},{},{}", f.len(), v.0, v.1, v.2).unwrap();
        let item = (v.0, w, a, v.1);
        let b = best.entry(id).or_insert(item);
        *b = (*b).min(item);
    }
    let mut n = 0;
    for (&id, &(z, w, _, _)) in &best {
        if z == 0 {
            costs[id] = 1 + w as usize;
            n += 1;
        }
    }
    println!(
        "custom_masks_closed={n} still_open={} leaf_counts={tally:?}",
        best.len() - n
    );
}
