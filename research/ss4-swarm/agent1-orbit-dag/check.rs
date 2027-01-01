// Independent top-level checker. No calls to the solver, orbit engine, census,
// archived tables, recommended masks or the generator. Each S line carries a
// complete SDT v2 object bound to the reconstructed tensor and target.
use rayon::prelude::*;
use sudriter_cert::{Step, TensorF2, verify_bytes};
include!("top.rs");
impl Node {
    fn tensor(&self) -> TensorF2 {
        let [a, b] = self.basis.each_ref().map(|r| r.len());
        let mut t = TensorF2::zero([a, b, 16]);
        for i in 0..a {
            for j in 0..b {
                let s = symmetric(self.basis[0][i]);
                let w = symmetric(self.basis[1][j]);
                t.bits[i * b + j] = word(product(s, w)) as u32;
            }
        }
        if a > b { t.permute([1, 0, 2]) } else { t }
    }
}
fn verify_sdt(p: &Node) -> [usize; 4] {
    let Payload::Sdt(ref bytes) = p.rule else {
        return [0; 4];
    };
    assert!(p.depth == 1 || p.depth == 3);
    let t = p.tensor();
    let (proof, _) = verify_bytes(&t, 24 - p.depth, bytes).unwrap();
    let mut n = [0; 4];
    match proof {
        Step::PairPacking(2) => {
            assert_eq!(p.depth, 1);
            n[0] += 1;
        }
        Step::Cover(_, _, v) => {
            assert_eq!(p.depth, 3);
            n[1] += 1;
            for step in v {
                match step {
                    Step::Span(_) => n[2] += 1,
                    Step::Four(_) => n[3] += 1,
                    _ => panic!("unexpected leaf rule"),
                }
            }
        }
        _ => panic!("unexpected certificate form"),
    }
    n
}
fn main() {
    let path = env::args()
        .nth(1)
        .unwrap_or_else(|| "SS4-rank25.dag".into());
    let data = fs::read_to_string(path).unwrap();
    let (nodes, arcs) = parse(&data);
    let (edges, products, swaps) = verify_graph(&nodes, &arcs);
    if env::args().nth(2).as_deref() == Some("reject") {
        rejection_checks(&data);
        return;
    }
    let counts = nodes
        .values()
        .collect::<Vec<_>>()
        .par_iter()
        .map(|p| verify_sdt(p))
        .reduce(|| [0; 4], |a, b| std::array::from_fn(|i| a[i] + b[i]));
    println!(
        "nodes={} references={edges} swaps={swaps} basis_products={products}",
        nodes.len()
    );
    println!(
        "PairPacking={} SDT_covers={} SpanCut={} Q4={}",
        counts[0], counts[1], counts[2], counts[3]
    );
    println!("verified_lower_bound=25 field_order=2 input_dimensions=10x10x16");
}
fn rejection_checks(data: &str) {
    // Isolate deliberate malformed inputs from normal verification.
    let old = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let mut count = 0;
    for i in 0..7 {
        let result = std::panic::catch_unwind(|| {
            let (mut n, mut a) = parse(data);
            let e = &mut a.get_mut(&0).unwrap();
            match i {
                0 => {
                    e.pop().unwrap();
                }
                1 => e[0] = e[1],
                2 => e[0].target = 0,
                3 => e[0].u = 0,
                4 => e[0].swap ^= 1,
                5 => n.get_mut(&0).unwrap().rule = Payload::Cover(0, 1),
                6 => {
                    let leaf = n
                        .values_mut()
                        .find(|p| matches!(p.rule, Payload::Sdt(_)))
                        .unwrap();
                    if let Payload::Sdt(b) = &mut leaf.rule {
                        b[4] ^= 1;
                    }
                    verify_sdt(leaf);
                }
                _ => unreachable!(),
            }
            verify_graph(&n, &a);
        });
        if result.is_err() {
            count += 1;
        }
    }
    std::panic::set_hook(old);
    assert_eq!(count, 7);
    println!("corrupt_inputs=7 rejected={count} accepted=0");
}
