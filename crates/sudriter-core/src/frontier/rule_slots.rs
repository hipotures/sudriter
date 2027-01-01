//! Only the JSON manifest contains positional rule arrays. Older manifests
//! end immediately after Packing. Packed graph blocks contain no rule slots.
use super::{N, rules::RootAction};
use serde::{Deserialize, Deserializer};

const LEGACY: usize = 18;

#[derive(Deserialize)]
#[serde(untagged)]
enum Slots<T> {
    Current([T; N]),
    ThirtyOne([T; 31]),
    Thirty([T; 30]),
    TwentyNine([T; 29]),
    TwentyEight([T; 28]),
    TwentySeven([T; 27]),
    TwentySix([T; 26]),
    TwentyFive([T; 25]),
    TwentyFour([T; 24]),
    TwentyThree([T; 23]),
    TwentyTwo([T; 22]),
    TwentyOne([T; 21]),
    Twenty([T; 20]),
    Legacy([T; LEGACY]),
}

impl<T: Copy + Default> Slots<T> {
    fn expand(self) -> [T; N] {
        match self {
            Self::Current(a) => a,
            Self::ThirtyOne(old) => {
                let mut a = [T::default(); N];
                a[..31].copy_from_slice(&old);
                a
            }
            Self::Thirty(old) => {
                let mut a = [T::default(); N];
                a[..30].copy_from_slice(&old);
                a
            }
            Self::TwentyNine(old) => {
                let mut a = [T::default(); N];
                a[..29].copy_from_slice(&old);
                a
            }
            Self::TwentyEight(old) => {
                let mut a = [T::default(); N];
                a[..28].copy_from_slice(&old);
                a
            }
            Self::TwentySeven(old) => {
                let mut a = [T::default(); N];
                a[..27].copy_from_slice(&old);
                a
            }
            Self::TwentySix(old) => {
                let mut a = [T::default(); N];
                a[..26].copy_from_slice(&old);
                a
            }
            Self::TwentyFive(old) => {
                let mut a = [T::default(); N];
                a[..25].copy_from_slice(&old);
                a
            }
            Self::TwentyFour(old) => {
                let mut a = [T::default(); N];
                a[..24].copy_from_slice(&old);
                a
            }
            Self::TwentyThree(old) => {
                let mut a = [T::default(); N];
                a[..23].copy_from_slice(&old);
                a
            }
            Self::TwentyTwo(old) => {
                let mut a = [T::default(); N];
                a[..22].copy_from_slice(&old);
                a
            }
            Self::TwentyOne(old) => {
                let mut a = [T::default(); N];
                a[..21].copy_from_slice(&old);
                a
            }
            Self::Twenty(old) => {
                let mut a = [T::default(); N];
                a[..20].copy_from_slice(&old);
                a
            }
            Self::Legacy(old) => {
                let mut a = [T::default(); N];
                a[..LEGACY].copy_from_slice(&old);
                a
            }
        }
    }
}

pub(super) fn counts<'de, D: Deserializer<'de>>(d: D) -> Result<[u64; N], D::Error> {
    if !d.is_human_readable() {
        return Deserialize::deserialize(d);
    }
    Slots::deserialize(d).map(Slots::expand)
}

type Pass = ([usize; 3], [Option<RootAction>; N]);
pub(super) fn pass<'de, D: Deserializer<'de>>(d: D) -> Result<Option<Pass>, D::Error> {
    if !d.is_human_readable() {
        return Deserialize::deserialize(d);
    }
    let saved = Option::<([usize; 3], Slots<Option<RootAction>>)>::deserialize(d)?;
    Ok(saved.map(|(dims, slots)| (dims, slots.expand())))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        TensorF2,
        frontier::{
            FrontierState, Snapshot, geometry,
            graph::{Edge, Node, Phase},
        },
    };
    use serde_json::json;

    fn fixture() -> (TensorF2, Snapshot) {
        let mut t = TensorF2::zero([3; 3]);
        for x in [1, 2, 4] {
            t.add([x; 3]);
        }
        let mut g = Snapshot::new(t.clone(), 2);
        let child = Node::new(geometry::child(&t, 0, 1).0, 1);
        g.nodes.push(child);
        g.nodes[0].phase = Phase::Generate {
            axis: 0,
            h: 1,
            next: 2,
        };
        g.nodes[0].insert_edge(Edge {
            axis: 0,
            x: 1,
            to: 1,
        });
        g.metrics.open = 2;
        g.metrics.max_depth = 1;
        g.metrics.bytes = g.nodes.iter().map(|n| n.bytes() as u64).sum();
        g.totals.calls = std::array::from_fn(|i| i as u64 + 1);
        g.totals.cuts = std::array::from_fn(|i| i as u64);
        g.totals.ns = std::array::from_fn(|i| i as u64 * 100);
        g.root_pass = Some((t.dims, [Some(RootAction::Entered); N]));
        (t, g)
    }

    #[test]
    fn legacy_manifest_resumes_with_original_cover_and_zero_new_slots() {
        let (t, g) = fixture();
        let mut data = serde_json::to_value(&g).unwrap();
        for field in ["calls", "cuts", "ns"] {
            data["totals"][field]
                .as_array_mut()
                .unwrap()
                .truncate(LEGACY);
        }
        data["root_pass"][1]
            .as_array_mut()
            .unwrap()
            .truncate(LEGACY);
        let saved: Snapshot = serde_json::from_slice(&serde_json::to_vec(&data).unwrap()).unwrap();
        let state = FrontierState::default();
        state.restore(saved, &t, 2).unwrap();
        let restored = state.take_snapshot().unwrap();
        assert_eq!(restored.nodes[0].edges, g.nodes[0].edges);
        assert_eq!(restored.nodes[1].tensor, g.nodes[1].tensor);
        assert!(matches!(
            restored.nodes[0].phase,
            Phase::Generate {
                axis: 0,
                h: 1,
                next: 2
            }
        ));
        let pass = restored.root_pass.unwrap().1;
        assert_eq!(&pass[..LEGACY], &[Some(RootAction::Entered); LEGACY]);
        assert_eq!(&pass[LEGACY..], &[None; N - LEGACY]);
        for (now, old) in [
            (restored.totals.calls, g.totals.calls),
            (restored.totals.cuts, g.totals.cuts),
            (restored.totals.ns, g.totals.ns),
        ] {
            assert_eq!(now[..LEGACY], old[..LEGACY]);
            assert_eq!(now[LEGACY..], [0; N - LEGACY]);
        }
        let mut invalid = data.clone();
        invalid["totals"]["calls"]
            .as_array_mut()
            .unwrap()
            .push(json!(19));
        assert!(serde_json::from_value::<Snapshot>(invalid).is_err());
        data["root_pass"][1].as_array_mut().unwrap().pop();
        assert!(serde_json::from_value::<Snapshot>(data).is_err());
    }

    #[test]
    fn current_slot_manifest_round_trips() {
        let (t, g) = fixture();
        let saved: Snapshot = serde_json::from_slice(&serde_json::to_vec(&g).unwrap()).unwrap();
        saved.validate(&t, 2, 1 << 20).unwrap();
        assert_eq!(saved.totals.calls, g.totals.calls);
        assert_eq!(saved.totals.cuts, g.totals.cuts);
        assert_eq!(saved.totals.ns, g.totals.ns);
        assert_eq!(saved.root_pass, g.root_pass);
    }

    #[test]
    fn earlier_coding_slots_keep_their_positions() {
        let (t, g) = fixture();
        for old in 20..N {
            let mut raw = serde_json::to_value(&g).unwrap();
            for name in ["calls", "cuts", "ns"] {
                raw["totals"][name].as_array_mut().unwrap().truncate(old);
            }
            raw["root_pass"][1].as_array_mut().unwrap().truncate(old);
            let loaded: Snapshot = serde_json::from_value(raw).unwrap();
            let state = FrontierState::default();
            state.restore(loaded, &t, 2).unwrap();
            let saved = state.take_snapshot().unwrap();
            assert_eq!(saved.nodes[0].edges, g.nodes[0].edges);
            assert_eq!(saved.nodes[1].tensor, g.nodes[1].tensor);
            for (a, b) in [(saved.totals.calls, g.totals.calls),
                (saved.totals.cuts, g.totals.cuts), (saved.totals.ns, g.totals.ns)] {
                assert_eq!(a[..old], b[..old]);
                assert!(a[old..].iter().all(|&x| x == 0));
            }
            let actions = saved.root_pass.unwrap().1;
            assert_eq!(actions[..old], g.root_pass.unwrap().1[..old]);
            assert!(actions[old..].iter().all(Option::is_none));
        }
    }
}

#[test]
fn old_unfinished_root_is_rechecked_by_the_new_registry() {
    use crate::{
        frontier::{Exchange, FrontierState, Incoming, Snapshot},
        *,
    };
    use std::{
        sync::Mutex,
        time::{Duration, Instant},
    };
    struct Capture(Mutex<Option<Step>>);
    impl Exchange for Capture {
        fn decide(&self, answer: RuleOutcome) -> anyhow::Result<()> {
            let RuleOutcome::Excluded(p) = answer else {
                panic!("expected a proof")
            };
            *self.0.lock().unwrap() = Some(p);
            Ok(())
        }
        fn enabled(&self) -> bool {
            false
        }
        fn improved_seed(&self, _: usize) -> Option<Vec<Term>> {
            None
        }
        fn observe(&self, _: Instant, _: Instant, _: u64, _: u64) {}
        fn send(&self, _: usize, _: &TensorF2, _: usize, _: Vec<Term>) -> bool {
            false
        }
        fn receive(&self) -> Option<Incoming> {
            None
        }
        fn exclude(&self, _: [Vec<u32>; 3]) {}
        fn lift(&self, _: usize) {}
    }
    let t = generate::ss(4).unwrap();
    // Serialized by the 18-rule Snapshot implementation at 6c22ca7.
    let saved: Snapshot =
        serde_json::from_slice(include_bytes!("../../tests/fixtures/legacy18.json")).unwrap();
    let state = FrontierState::default();
    state.restore(saved, &t, 24).unwrap();
    let capture = Capture(Mutex::new(None));
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(2)
        .build()
        .unwrap();
    let b = Budget::new(500_000, Duration::from_secs(8));
    state.run(&t, 24, &b, &pool, &capture, None).unwrap();
    let p = capture.0.into_inner().unwrap().unwrap();
    assert_eq!(p, Step::PuncturedCode(2));
    sudriter_cert::verify(&t, 24, &p).unwrap();
}
