//! Integration fixture for replaying a proof outside the solver process.
//! Force two complete levels before allowing a flattening to close a leaf.
pub use super::lifting::{Chunk, lift_gray as lift_chunk};
use super::{graph::*, scheduler::Scheduler, *};

/// Allow only the root to fit. The pressure pass may still find a model
/// without adding children. Only integration fixtures use this limit.
pub fn limit_to_root(state: &FrontierState, t: &TensorF2, cap: usize) {
    let root = Snapshot::new(t.clone(), cap);
    state.limit.store(root.metrics.bytes as usize, Relaxed);
}

pub fn branched() -> (TensorF2, usize, Step, u64) {
    fn visit(engine: &mut Scheduler<'_>, id: Id, depth: usize, hits: &mut u64) {
        if engine.graph.nodes[id].refuted() {
            *hits += 1;
            return;
        }
        let node = &engine.graph.nodes[id];
        if depth == 2 {
            let p = Step::Flat(0);
            sudriter_cert::verify(&node.tensor, node.cap, &p).unwrap();
            let bytes = sudriter_cert::encode(&node.tensor, node.cap, &p).unwrap().0;
            engine.settle(id, Phase::Refuted(Recipe::Local(bytes)));
            return;
        }
        let n = node.tensor.dims[0];
        let h = (1 << n) - 1;
        for x in directions(n, h) {
            let edge = engine.connect(id, 0, x).unwrap();
            visit(engine, edge.to, depth + 1, hits);
        }
        engine.settle(id, Phase::Refuted(Recipe::Cover(0, h)));
    }
    let mut t = TensorF2::zero([4, 4, 4]);
    for i in 0..4 {
        t.add([1 << i; 3]);
    }
    let mut engine = Scheduler::new(Snapshot::new(t.clone(), 3), 1 << 20, None);
    let mut hits = 0;
    visit(&mut engine, 0, 0, &mut hits);
    assert_eq!(hits, engine.graph.metrics.cache_hits);
    (t, 3, engine.graph.evidence(0).unwrap(), hits)
}
