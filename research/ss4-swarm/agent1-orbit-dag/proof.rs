use super::*;
use crate::common::{FIRST, HEADER, dirs, dot};
use crate::group::Group;
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
const SIGNATURE: &str = "SS4_GL_DAG_V1";

fn cover(
    s: State,
    axis: usize,
    mask: u16,
    edges: &mut String,
    pid: usize,
    group: &Group,
    ids: &HashMap<State, usize>,
) -> usize {
    let mut n = 0;
    for x in dirs(&s.0[axis]) {
        if !dot(mask, x) {
            continue;
        }
        let q = s.child(axis, x);
        let (p, g) = if pid == 0 {
            let (y, u) = group
                .all
                .iter()
                .enumerate()
                .map(|(i, a)| (a.img[0][x as usize], i))
                .min()
                .unwrap();
            (State::default().child(0, y), (u, false))
        } else {
            group.canon(q)
        };
        assert_eq!(group.map(q, g), p);
        let a = &group.all[g.0];
        writeln!(
            edges,
            "E {pid} {x} {} {} {} {}",
            ids[&p], a.u, a.v, g.1 as usize
        )
        .unwrap();
        n += 1;
    }
    assert_eq!(n, 1 << (s.dim(axis) - 1));
    n
}
fn replay_cover(t: &TensorF2, a: usize, m: u32) -> Step {
    let mut proofs = vec![];
    for x in directions(t.dims[a], m) {
        let mut st = NodeState::new(t.quotient(a, x), 20);
        let b = budget(8192, 512);
        let RuleOutcome::Excluded(p) = rules::leaf(&mut st, &b) else {
            panic!("missing leaf a={a} m={m} x={x}")
        };
        proofs.push(p);
    }
    Step::Cover(a as u8, m, proofs)
}
fn hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for v in bytes {
        write!(s, "{v:02x}").unwrap();
    }
    s
}
pub(super) fn generate_proof() {
    common::verify_products();
    let g = Group::new(false);
    let r2 = read_states("reps2.csv");
    let r3 = read_states("reps3.csv");
    let mut parents = vec![(0, State::default(), 0usize, 40u16), (1, FIRST, 0, 256)];
    let easy = [19, 20, 40, 184]
        .into_iter()
        .enumerate()
        .map(|(i, x)| (2 + i, State::default().child(0, x)))
        .collect::<Vec<_>>();
    for line in std::fs::read_to_string("proof-plan.csv")
        .unwrap()
        .lines()
        .skip(1)
    {
        let r = line
            .split(',')
            .map(|x| x.parse::<usize>().unwrap())
            .collect::<Vec<_>>();
        parents.push((100 + r[0], r2[r[0] - 1], r[1], r[2] as u16));
    }
    let ids3 = std::fs::read_to_string("proof-targets.csv")
        .unwrap()
        .lines()
        .skip(1)
        .map(|s| s.parse::<usize>().unwrap())
        .collect::<BTreeSet<_>>();
    let mut hints = BTreeMap::new();
    for row in std::fs::read_to_string("rules3-retry.csv")
        .unwrap()
        .lines()
        .skip(1)
    {
        let t = row.split(',').collect::<Vec<_>>();
        if t[6] == "Quotient" {
            let a = t[8].parse::<usize>().unwrap();
            let m = t[9].parse::<u32>().unwrap();
            hints.insert(t[0].parse::<usize>().unwrap(), (a, m, false));
        }
    }
    for row in std::fs::read_to_string("custom3.csv")
        .unwrap()
        .lines()
        .skip(1)
    {
        let t = row
            .split(',')
            .map(|s| s.parse::<usize>().unwrap())
            .collect::<Vec<_>>();
        if t[4] == 0 {
            let item = (t[1], t[5] as u32, true);
            let best = hints.entry(t[0]).or_insert(item);
            *best = (*best).min(item);
        }
    }
    let mut ids = HashMap::new();
    let mut out = format!("{SIGNATURE}\n");
    for &(id, s, a, m) in &parents {
        assert!(ids.insert(s, id).is_none());
        writeln!(out, "C {id} {} {a} {m}", s.csv().replace(',', " ")).unwrap();
    }
    let mut encoded_size = 0;
    for &(id, s) in &easy {
        assert!(ids.insert(s, id).is_none());
        let (bytes, _) = sudriter_cert::encode(&tensor(s), 23, &Step::PairPacking(2)).unwrap();
        encoded_size += bytes.len();
        writeln!(out, "S {id} {} {}", s.csv().replace(',', " "), hex(&bytes)).unwrap();
    }
    let targets = ids3.iter().copied().collect::<Vec<_>>();
    let results = targets
        .par_iter()
        .map(|&id| {
            let s = r3[id - 1];
            let t = tensor(s);
            let (a, m, custom) = hints[&id];
            let proof = replay_cover(&t, a, m);
            let (bytes, raw) = sudriter_cert::encode(&t, 21, &proof).unwrap();
            let Step::Cover(_, _, ref v) = proof else {
                unreachable!()
            };
            let mut n = [0usize; 3];
            for p in v {
                n[match p {
                    Step::Span(_) => 0,
                    Step::Four(_) => 1,
                    _ => 2,
                }] += 1;
            }
            (id, s, a, m, custom, n, bytes, raw)
        })
        .collect::<Vec<_>>();
    let mut leaves = [0; 3];
    let mut users = 0;
    let mut table = file(
        "sdt-parts.csv",
        &format!("{HEADER},G3,axis,mask,custom,span,q4,other,bytes,raw"),
    );
    for (id, s, a, m, custom, n, bytes, raw) in results {
        encoded_size += bytes.len();
        for j in 0..3 {
            leaves[j] += n[j];
        }
        users += custom as usize;
        assert!(ids.insert(s, 1000 + id).is_none());
        writeln!(
            out,
            "S {} {} {}",
            1000 + id,
            s.csv().replace(',', " "),
            hex(&bytes)
        )
        .unwrap();
        writeln!(
            table,
            "{},{id},{a},{m},{},{},{},{},{},{raw}",
            s.csv(),
            custom as u8,
            n[0],
            n[1],
            n[2],
            bytes.len()
        )
        .unwrap();
    }
    let mut nedges = 0;
    for &(id, s, a, m) in &parents {
        nedges += cover(s, a, m, &mut out, id, &g, &ids);
    }
    std::fs::write("SS4-rank25.dag", &out).unwrap();
    println!(
        "nodes={} references={nedges} external_covers={} sdt_proofs={} custom_masks={users}",
        ids.len(),
        parents.len(),
        easy.len() + ids3.len()
    );
    println!(
        "SpanCut={} Q4={} other={} sdt_bytes={encoded_size} archive_bytes={}",
        leaves[0],
        leaves[1],
        leaves[2],
        out.len()
    );
}
