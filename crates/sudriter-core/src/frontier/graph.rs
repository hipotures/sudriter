use super::*;
use anyhow::Context;
use rayon::prelude::*;
use std::{
    collections::{BTreeSet, HashSet, VecDeque},
    sync::OnceLock,
};
use sudriter_cert::{MAX_DEPTH, MAX_OBJECTS};

pub(super) type Id = usize;

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub(super) struct Edge {
    pub axis: usize,
    pub x: u32,
    pub to: Id,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) struct OrbitCoverData {
    pub axis: usize,
    pub h: u32,
    pub actions: Vec<sudriter_cert::orbit_transport::Action>,
    pub reps: Vec<(u8, u32)>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) struct OrbitState {
    pub axis: usize,
    pub h: u32,
    pub actions: Vec<sudriter_cert::orbit_transport::Action>,
    pub reps: Vec<(u8, u32)>,
    pub next: usize,
}

pub(super) fn orbit_charge(
    actions: &[sudriter_cert::orbit_transport::Action],
    reps: &[(u8, u32)],
) -> usize {
    64 + sudriter_cert::orbit_transport::meta_bytes(actions, reps) + reps.len() * 8
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum BranchKey {
    /// Quotient `axis` by `span(basis)` (canonical RREF, dim `k >= 1`), cap drop `delta >= 1`.
    Subspace { axis: u8, basis: Vec<u32>, delta: u8 },
}

impl BranchKey {
    pub(super) fn bytes(&self) -> usize {
        match self {
            Self::Subspace { basis, .. } => 24 + basis.len() * 4,
        }
    }

    pub(super) fn rep_meta(&self, parent_cap: usize) -> Result<sudriter_cert::subspace_conflict::RepMeta> {
        match self {
            Self::Subspace { axis, basis, delta } => {
                ensure!(*delta >= 1, "subspace branch delta must be >= 1");
                let child_cap = parent_cap
                    .checked_sub(*delta as usize)
                    .context("subspace branch cap underflow")?;
                Ok(sudriter_cert::subspace_conflict::RepMeta {
                    rep_axis: *axis,
                    basis: basis.clone(),
                    cap: u16::try_from(child_cap).context("subspace branch cap exceeds u16")?,
                })
            }
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub(super) struct BranchEdge {
    pub key: BranchKey,
    pub to: Id,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub(super) struct BlockMapWire {
    pub p: u8,
    pub q: u8,
    pub phi: Vec<u32>,
}

impl BlockMapWire {
    pub(super) fn from_cert(b: &sudriter_cert::subspace_conflict::BlockMap) -> Self {
        Self {
            p: b.p,
            q: b.q,
            phi: b.phi.clone(),
        }
    }

    pub(super) fn to_cert(&self) -> sudriter_cert::subspace_conflict::BlockMap {
        sudriter_cert::subspace_conflict::BlockMap {
            p: self.p,
            q: self.q,
            phi: self.phi.clone(),
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) struct SubspaceSplitState {
    pub axis: u8,
    pub actions: Vec<sudriter_cert::orbit_transport::Action>,
    /// `None` = Mode A (`BoundedDual`), `Some` = Mode B (`HighCostTree`).
    pub phi: Option<BlockMapWire>,
    pub candidates: Vec<BranchKey>,
    pub next: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) struct SubspaceConflictRecipe {
    pub axis: u8,
    pub actions: Vec<sudriter_cert::orbit_transport::Action>,
    /// Exact ordered subset of refuted `BranchKey`s used in the witness.
    pub reps: Vec<BranchKey>,
    /// Serialized `subspace_conflict::Conclusion`.
    #[serde(with = "certificate_bytes")]
    pub conclusion_bytes: Vec<u8>,
}

impl SubspaceConflictRecipe {
    pub(super) fn rep_metas(
        &self,
        parent_cap: usize,
    ) -> Result<Vec<sudriter_cert::subspace_conflict::RepMeta>> {
        self.reps.iter().map(|k| k.rep_meta(parent_cap)).collect()
    }
}

fn actions_charge(actions: &[sudriter_cert::orbit_transport::Action]) -> usize {
    actions
        .iter()
        .map(|a| 3 + a.rows.iter().map(|r| 1 + 4 * r.len()).sum::<usize>())
        .sum()
}

pub(super) fn split_state_charge(d: &SubspaceSplitState) -> usize {
    96 + actions_charge(&d.actions)
        + d.phi.as_ref().map_or(0, |p| 16 + p.phi.len() * 4)
        + d.candidates.iter().map(BranchKey::bytes).sum::<usize>()
}

pub(super) fn split_recipe_charge(r: &SubspaceConflictRecipe) -> usize {
    96 + actions_charge(&r.actions)
        + r.reps.iter().map(BranchKey::bytes).sum::<usize>()
        + r.conclusion_bytes.len()
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) enum Recipe {
    /// An independent SDT v2 certificate bound to the exact subproblem.
    Local(#[serde(with = "certificate_bytes")] Vec<u8>),
    /// The edges store child ids. Expand in checker order only on demand.
    Cover(usize, u32),
    Decisions(compact::Decisions),
    Paged(compact::Reference),
    OrbitCover(Box<OrbitCoverData>),
    Split(Box<SubspaceConflictRecipe>),
}

// Copy compressed SDT frames as byte slices. The legacy JSON reader
// still accepts arrays of decimal octets.
mod certificate_bytes {
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S: Serializer>(bytes: &[u8], s: S) -> Result<S::Ok, S::Error> {
        s.serialize_bytes(bytes)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<u8>, D::Error> {
        if d.is_human_readable() {
            Vec::<u8>::deserialize(d)
        } else {
            Ok(<&[u8]>::deserialize(d)?.to_vec())
        }
    }
}

// SDT v2 budgets count expanded occurrences, even for shared DAG nodes.
const HEADER: usize = 4 + 1 + 32;
// Search can stream larger covers. A serialized Cover opcode must still
// fit the SDT v2 decoder, including when nested in a cached premise.
pub(super) const MAX_COVER_CHILDREN: usize = 1024;
pub(super) fn varint(x: usize) -> usize {
    (usize::BITS - x.leading_zeros()).max(1).div_ceil(7) as usize
}

#[derive(Clone, Copy, Debug)]
struct Cost {
    bytes: usize,
    objects: usize,
    depth: usize,
}
impl Cost {
    fn root(bytes: usize) -> Self {
        Self {
            bytes,
            objects: 1,
            depth: 0,
        }
    }

    fn check(&self) -> Result<()> {
        ensure!(self.depth <= MAX_DEPTH, "proof depth limit");
        ensure!(self.objects <= MAX_OBJECTS, "proof object limit");
        ensure!(
            self.bytes <= sudriter_cert::MAX_BYTES - HEADER,
            "proof byte limit"
        );
        Ok(())
    }

    // Every premise is nested one level below its rule. A chain of
    // coordinate changes contributes one additional level per wrapper.
    fn add(&mut self, child: Self, (wrappers, bytes): (usize, usize)) -> Result<()> {
        self.bytes += child.bytes + bytes;
        self.objects += child.objects + wrappers;
        self.depth = self.depth.max(1 + wrappers + child.depth);
        self.check()
    }

    // Byte size comes from the actual codec. Account for nested local
    // premises here, including empty slots occupying a Step in a grid.
    fn local(p: &Step, depth: usize) -> Result<Self> {
        ensure!(depth <= MAX_DEPTH, "proof depth limit");
        let mut cost = Self::root(0);
        let mut visit = |child: &Step| cost.add(Self::local(child, depth + 1)?, (0, 0));
        match p {
            Step::FactorRankCoverage(_, w) => visit(&w.child)?,
            Step::OrbitTransport(_, w) => {
                for rep in &w.reps {
                    visit(&rep.proof)?;
                }
            }
            Step::SubspaceConflict(_, w) => {
                for rep in &w.reps {
                    visit(&rep.proof)?;
                }
            }
            Step::Swap(_, child) | Step::Project(_, _, child) => visit(child)?,
            Step::Cover(_, _, xs) => {
                for child in xs {
                    visit(child)?;
                }
            }
            Step::Restricted(xs, _) => {
                for (_, _, child) in xs {
                    visit(child)?;
                }
            }
            Step::Grid(g) => {
                for child in g.cells.iter().flatten() {
                    visit(child)?;
                }
                cost.objects += g.cells.iter().filter(|c| c.is_none()).count();
                cost.check()?;
            }
            Step::Multiplicity(w) => {
                for (_, child) in &w.units {
                    visit(child)?;
                }
                for (_, _, child) in &w.conflicts {
                    visit(child)?;
                }
            }
            Step::TightCover(w) => {
                for (_, child) in &w.banned {
                    visit(child)?;
                }
            }
            _ => (),
        }
        Ok(cost)
    }
}

/// Only closed nodes can supply a premise. Their phase and cover edges
/// never change. The summary is derived from evidence, never deserialized.
#[derive(Clone, Debug)]
pub(super) struct Summary {
    cost: Cost,
    projection: Option<rules::Projection>,
}
impl Summary {
    pub(super) fn local(p: &Step, size: usize) -> Result<Self> {
        let mut cost = Cost::local(p, 0)?;
        cost.bytes = size - HEADER;
        let projection = match p {
            Step::Project(j, map, _) => Some((*j, map.clone())),
            _ => None,
        };
        Ok(Self { cost, projection })
    }
}

impl Recipe {
    pub fn charge(&self) -> usize {
        match self {
            Self::Local(z) => z.len(),
            Self::Decisions(d) => d.charge(),
            Self::OrbitCover(d) => orbit_charge(&d.actions, &d.reps),
            Self::Split(r) => split_recipe_charge(r),
            Self::Cover(..) | Self::Paged(_) => 0,
        }
    }

    pub(super) fn prepare(t: &TensorF2, cap: usize, p: &Step) -> Option<(Self, Summary)> {
        let (bytes, _) = sudriter_cert::encode(t, cap, p).ok()?;
        // The SDT decoder enforces additional opcode-specific limits.
        let (decoded, size) = sudriter_cert::decode(t, cap, &bytes).ok()?;
        let summary = Summary::local(&decoded, size).ok()?;
        Some((compact::prepare(decoded, size, bytes).ok()?, summary))
    }

    pub(super) fn local(t: &TensorF2, cap: usize, p: &Step) -> Option<Self> {
        Self::prepare(t, cap, p).map(|(recipe, _)| recipe)
    }
}

pub(super) struct ProofBudget {
    restricted: Cost,
}
impl ProofBudget {
    fn charge(
        &mut self,
        e: Edge,
        depth: usize,
        transport: &geometry::Transport,
        summary: &Summary,
    ) -> Result<()> {
        let (wrappers, bytes) = transport.prefix_cost();
        ensure!(
            depth + 1 + wrappers + summary.cost.depth <= MAX_DEPTH,
            "proof depth limit"
        );
        self.restricted
            .add(summary.cost, (wrappers, bytes + 1 + varint(e.x as usize)))
    }

    pub(super) fn bans(t: &TensorF2, inputs: Vec<(Edge, Summary)>) -> Vec<rules::Ban> {
        let mut budget = Self::default();
        let mut bans = Vec::with_capacity(inputs.len());
        for (e, summary) in inputs {
            let (_, transport) = geometry::child(t, e.axis, e.x);
            if budget.charge(e, 2, &transport, &summary).is_err() {
                break;
            }
            bans.push((
                e.axis as u8,
                e.x,
                transport.leading_projection(summary.projection),
            ));
        }
        bans
    }
}
impl Default for ProofBudget {
    fn default() -> Self {
        // Restricted opcode and maximum encoded lengths for bans and trace.
        Self {
            restricted: Cost::root(1 + 3 + 4),
        }
    }
}
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub(super) enum Origin {
    Local,
    Device,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) enum Phase {
    Fresh,
    Revisit,
    Generate { axis: usize, h: u32, next: u64 },
    Waiting,
    Refuted(Recipe),
    Witness(Vec<Term>, Origin),
    GenerateOrbit(Box<OrbitState>),
    GenerateSplit(Box<SubspaceSplitState>),
}
/// Direction status is derived from the verified child, never stored as a
/// separate exclusion bit. Sharing a child cannot change this distinction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Direction {
    Open,
    Feasible,
    Excluded,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) struct Node {
    pub tensor: TensorF2,
    pub cap: usize,
    pub phase: Phase,
    #[serde(skip)]
    pub summary: OnceLock<Summary>,
    // At saturation the node allowance can still hold an independent
    // subset of verified directions. Never trust these hints from disk.
    #[serde(skip)]
    pub blockers: Option<Box<[[u32; 32]; 3]>>,
    pub edges: Vec<Edge>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub branches: Option<Box<Vec<BranchEdge>>>,
    pub revision: u64,
    pub queued_at: Option<u64>,
}
impl Node {
    pub fn new(tensor: TensorF2, cap: usize) -> Self {
        Self {
            tensor,
            cap,
            phase: Phase::Fresh,
            summary: OnceLock::new(),
            blockers: None,
            edges: vec![],
            branches: None,
            revision: 0,
            queued_at: None,
        }
    }
    pub(super) fn direction(&self) -> Direction {
        match self.phase {
            Phase::Witness(..) => Direction::Feasible,
            Phase::Refuted(_) => Direction::Excluded,
            _ => Direction::Open,
        }
    }

    pub fn closed(&self) -> bool {
        self.direction() != Direction::Open
    }
    pub fn refuted(&self) -> bool {
        self.direction() == Direction::Excluded
    }
    pub fn edge(&self, a: usize, x: u32) -> Option<Edge> {
        self.edges
            .binary_search_by_key(&(a, x), |e| (e.axis, e.x))
            .ok()
            .map(|i| self.edges[i])
    }

    pub fn insert_edge(&mut self, edge: Edge) {
        let key = (edge.axis, edge.x);
        // Consecutive directions in the same cover normally append.
        if self.edges.last().is_none_or(|e| (e.axis, e.x) < key) {
            self.edges.push(edge);
        } else {
            let i = self
                .edges
                .binary_search_by_key(&key, |e| (e.axis, e.x))
                .expect_err("duplicate quotient direction");
            self.edges.insert(i, edge);
        }
    }
    pub(super) fn branch_edges(&self) -> &[BranchEdge] {
        self.branches.as_deref().map_or(&[], Vec::as_slice)
    }
    pub(super) fn branch(&self, key: &BranchKey) -> Option<&BranchEdge> {
        let edges = self.branch_edges();
        edges
            .binary_search_by(|b| b.key.cmp(key))
            .ok()
            .map(|i| &edges[i])
    }
    pub(super) fn insert_branch(&mut self, edge: BranchEdge) {
        let vec = self.branches.get_or_insert_with(|| Box::new(Vec::new()));
        if vec.last().is_none_or(|b| b.key < edge.key) {
            vec.push(edge);
        } else {
            let i = vec
                .binary_search_by(|b| b.key.cmp(&edge.key))
                .expect_err("duplicate branch edge");
            vec.insert(i, edge);
        }
    }
    pub(super) fn branch_edge_bytes(key: &BranchKey) -> usize {
        BRANCH_EDGE_BYTES + key.bytes()
    }
    fn branch_bytes(&self) -> usize {
        self.branches
            .as_deref()
            .filter(|v| !v.is_empty())
            .map_or(0, |v| {
                24 + v.iter().map(|b| Self::branch_edge_bytes(&b.key)).sum::<usize>()
            })
    }
    fn base_charge(&self) -> usize {
        if self.closed() {
            CLOSED_BYTES
        } else {
            OPEN_BYTES
        }
    }
    fn layout_credit(&self) -> usize {
        OLD_NODE_BYTES - self.base_charge() + self.edges.len() * (OLD_EDGE_BYTES - EDGE_BYTES)
    }
    fn legacy_bytes(&self) -> usize {
        OLD_NODE_BYTES
            + self.tensor.bits.len() * 4
            + self.edges.len() * OLD_EDGE_BYTES
            + match &self.phase {
                Phase::Refuted(Recipe::Local(bytes)) => bytes.len(),
                Phase::Refuted(Recipe::Decisions(d)) => d.old_charge(),
                Phase::Witness(w, _) => w.len() * size_of::<Term>(),
                _ => 0,
            }
    }
    pub fn witness_reserve(&self) -> usize {
        self.cap * size_of::<Term>()
    }

    // Reserve the first witness before admitting a node. A refutation
    // permanently rules out that witness, so reuse its space for evidence.
    pub fn bytes(&self) -> usize {
        let payload = match &self.phase {
            Phase::Refuted(p) => p.charge(),
            Phase::GenerateOrbit(d) => orbit_charge(&d.actions, &d.reps) + self.witness_reserve(),
            Phase::GenerateSplit(d) => split_state_charge(d) + self.witness_reserve(),
            _ => self.witness_reserve(),
        };
        self.base_charge()
            + self.tensor.bits.len() * 4
            + self.edges.len() * Self::edge_bytes(self.cap.saturating_sub(1))
            + self.branch_bytes()
            + payload
    }

    // Only used while checking and migrating pre-compaction snapshots.
    fn legacy_reserve(&self) -> usize {
        match &self.phase {
            Phase::Refuted(Recipe::Decisions(d)) => {
                self.witness_reserve() + d.old_charge().saturating_sub(d.charge())
            }
            Phase::Refuted(_) => self.witness_reserve(),
            _ => 0,
        }
    }

    // Each edge can always carry one primary and one alternate model. The
    // latter is an emergency slot. Ordinary alternatives pay their own cost.
    pub fn edge_bytes(child_cap: usize) -> usize {
        EDGE_BYTES + Self::lift_reserve(child_cap)
    }

    pub fn lift_reserve(child_cap: usize) -> usize {
        2 * LiftJob::charge(child_cap)
    }
}
const OLD_NODE_BYTES: usize = 1024;
const OLD_EDGE_BYTES: usize = 256;

// On 64-bit hosts Node (including the page reference), Links and two
// hash slots total 352 B. Allow 64 B allocation overhead and 20% slack.
// Open nodes add 240 B for scheduling and queues, plus headroom for
// sparse blocker allocations and vector growth. Payloads are separate.
pub(super) const CLOSED_BYTES: usize = 512;
pub(super) const OPEN_BYTES: usize = 960;
// Two slots each for Edge and its reverse link, plus allocator slack.
pub(super) const EDGE_BYTES: usize = 160;
// Pure refutation BranchEdge carries zero LiftJob reservation.
pub(super) const BRANCH_EDGE_BYTES: usize = 96;

#[derive(Clone, Copy, Debug, Serialize, Deserialize, Hash, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum LiftSlot {
    Primary,
    Alternate,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) struct LiftJob {
    pub parent: Id,
    pub edge: Edge,
    pub terms: Vec<Term>,
    pub offset: u64,
    pub origin: Origin,
    #[serde(default)]
    pub slot: Option<LiftSlot>,
}
impl LiftJob {
    pub fn charge(len: usize) -> usize {
        192 + len * size_of::<Term>()
    }
    pub fn bytes(&self) -> usize {
        if self.slot.is_some() {
            0
        } else {
            Self::charge(self.terms.len())
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Snapshot {
    pub(super) version: u32,
    // Older manifests charged two lift slots even for a refuted child.
    #[serde(default)]
    pub(super) release_refuted_slots: bool,
    #[serde(default)]
    pub(super) compact_charges: bool,
    #[serde(default)]
    calibrated_layout: bool,
    #[serde(
        skip_deserializing,
        skip_serializing_if = "blocks::Pages::is_empty",
        serialize_with = "blocks::Pages::require_pack"
    )]
    pub(super) pages: blocks::Pages,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) blocks: Option<blocks::Index>,
    #[serde(skip)]
    pub(super) base: blocks::Base,
    pub(super) nodes: Vec<Node>,
    pub(super) lifts: VecDeque<LiftJob>,
    // Telemetry only. A digest is never evidence for a cut or a reason to
    // skip a proof or a lift after restoring an untrusted checkpoint.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub(super) completed_fibers: BTreeSet<[u8; 32]>,
    // Each reserved root job can permanently exchange its term storage
    // for a completed digest even when the frontier has no headroom.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub(super) retired_slots: BTreeSet<(usize, u32, LiftSlot)>,
    // Version 1 deferred a reference to a canonical witness. Verify those
    // references before converting them to ordinary primary lifts.
    #[serde(default, skip_serializing_if = "VecDeque::is_empty")]
    pub(super) deferred: VecDeque<(Id, Edge)>,
    pub(super) metrics: Metrics,
    pub(super) sequence: u64,
    pub(super) turn: u64,
    pub(super) totals: Totals,
    #[serde(default, serialize_with = "rule_slots::save_pass", deserialize_with = "rule_slots::pass")]
    pub(super) root_pass: Option<([usize; 3], [Option<rules::RootAction>; N])>,
}

impl Snapshot {
    pub(super) const FIBER_BYTES: usize = 128;
    pub(super) fn fiber_bytes(&self) -> usize {
        self.completed_fibers
            .len()
            .saturating_sub(self.retired_slots.len())
            .saturating_mul(Self::FIBER_BYTES)
    }

    pub(super) fn refresh_blocked(&mut self, axis: usize, mut basis: [u32; 32]) {
        let root = &self.nodes[0];
        if let Some(extra) = &root.blockers {
            for &v in &extra[axis] {
                sudriter_cert::insert(&mut basis, v);
            }
        }
        self.metrics.blocked_axes[axis] = geometry::blocked(&root.tensor, axis, &basis);
    }

    pub(super) fn root_progress(&mut self, basis: &mut [[u32; 32]; 3], e: Edge) {
        match self.nodes[e.to].direction() {
            Direction::Feasible => {
                self.metrics.root_feasible[e.axis] += 1;
                self.metrics.feasible_rank[e.axis] +=
                    u64::from(sudriter_cert::insert(&mut basis[e.axis], e.x));
                self.refresh_blocked(e.axis, basis[e.axis]);
            }
            Direction::Excluded => (),
            Direction::Open => return,
        }
        self.metrics.root_settled += 1;
    }

    pub(super) fn rebuild_root_progress(&mut self) -> [[u32; 32]; 3] {
        let mut basis = [[0; 32]; 3];
        self.metrics.root_fibers = self.completed_fibers.len() as u64;
        self.metrics.root_settled = 0;
        self.metrics.root_feasible = [0; 3];
        self.metrics.blocked_axes = [false; 3];
        self.metrics.feasible_rank = [0; 3];
        for i in 0..self.nodes[0].edges.len() {
            let e = self.nodes[0].edges[i];
            self.root_progress(&mut basis, e);
        }
        if self.nodes[0].blockers.is_some() {
            for (axis, rows) in basis.iter().enumerate() {
                self.refresh_blocked(axis, *rows);
            }
        }
        basis
    }
    pub(super) fn new(t: TensorF2, cap: usize) -> Self {
        let root = Node::new(t, cap);
        let metrics = Metrics {
            open: 1,
            live_open: 1,
            bytes: root.bytes() as u64,
            ..Default::default()
        };
        Self {
            version: 2,
            release_refuted_slots: false,
            compact_charges: true,
            calibrated_layout: true,
            pages: Default::default(),
            blocks: None,
            base: Default::default(),
            nodes: vec![root],
            lifts: VecDeque::new(),
            completed_fibers: BTreeSet::new(),
            retired_slots: BTreeSet::new(),
            deferred: VecDeque::new(),
            metrics,
            sequence: 0,
            turn: 0,
            totals: Default::default(),
            root_pass: None,
        }
    }
    pub(super) fn matches(&self, t: &TensorF2, cap: usize) -> bool {
        self.blocks.is_none()
            && matches!(self.version, 1 | 2)
            && self
                .nodes
                .first()
                .is_some_and(|n| n.tensor == *t && n.cap == cap)
    }

    pub(super) fn upgrade(&mut self, limit: usize) -> Result<()> {
        // Earlier checkpoints used insertion order. Edges are referenced
        // by their values, so reordering preserves jobs and transports.
        for node in &mut self.nodes {
            node.edges.sort_unstable_by_key(|e| (e.axis, e.x));
        }
        if self.version == 1 {
            let bytes = self
                .nodes
                .iter()
                .map(Node::bytes)
                .chain(self.lifts.iter().map(LiftJob::bytes))
                .fold(self.fiber_bytes(), usize::saturating_add);
            ensure!(
                bytes <= limit,
                "increase --frontier-mib to reserve witness and lift storage ({bytes} bytes)"
            );
            self.metrics.bytes = bytes as u64;
            self.version = 2;
            self.calibrated_layout = true;
            self.compact_charges = true;
        }
        if !self.calibrated_layout {
            let credit: u64 = self.nodes.iter().map(|n| n.layout_credit() as u64).sum();
            self.metrics.bytes -= credit;
            self.calibrated_layout = true;
            self.metrics.reclaim_progress = [0; 4];
            self.metrics.reclaim_limit = 0;
            self.metrics.reclaim_streak = 0;
            self.metrics.reclaim_stalled = false;
        }
        if !self.compact_charges {
            // Validate legacy counters before crediting old transport reservations.
            let credit: u64 = self.nodes.iter().map(|n| n.legacy_reserve() as u64).sum();
            self.metrics.bytes -= credit;
            if credit != 0 {
                self.metrics.reclaim_progress = [0; 4];
                self.metrics.reclaim_limit = 0;
                self.metrics.reclaim_streak = 0;
                self.metrics.reclaim_stalled = false;
            }
            self.compact_charges = true;
        }
        Ok(())
    }
    pub(super) fn masks(&self, id: Id) -> ([Vec<u32>; 3], [Vec<u32>; 3]) {
        let mut excluded: [Vec<u32>; 3] = Default::default();
        let mut feasible: [Vec<u32>; 3] = Default::default();
        for e in &self.nodes[id].edges {
            match self.nodes[e.to].direction() {
                Direction::Excluded => excluded[e.axis].push(e.x),
                Direction::Feasible => feasible[e.axis].push(e.x),
                Direction::Open => (),
            }
        }
        if let Some(extra) = &self.nodes[id].blockers {
            for (axis, rows) in extra.iter().enumerate() {
                feasible[axis].extend(rows.iter().copied().filter(|&x| x != 0));
                feasible[axis].sort_unstable();
                feasible[axis].dedup();
            }
        }
        (excluded, feasible)
    }

    /// Runtime insertion and restore validation both require unique keys.
    /// Counting just the recorded, refuted members proves coverage without
    /// constructing the full hyperplane or iterating over absent directions.
    pub(super) fn cover_refuted(&self, id: Id, a: usize, h: u32) -> bool {
        let node = &self.nodes[id];
        let width = 1usize << (node.tensor.dims[a] - 1);
        node.edges.len() >= width
            && node
                .edges
                .iter()
                .filter(|e| e.axis == a && parity(e.x, h) == 1 && self.nodes[e.to].refuted())
                .count()
                == width
    }

    pub(super) fn uses_v6(&self) -> bool {
        self.nodes.iter().any(|n| {
            matches!(
                n.phase,
                Phase::GenerateOrbit(_) | Phase::Refuted(Recipe::OrbitCover(_))
            )
        })
    }

    pub(super) fn uses_v7(&self) -> bool {
        self.nodes.iter().any(|n| {
            n.branches.is_some()
                || matches!(
                    n.phase,
                    Phase::GenerateSplit(_) | Phase::Refuted(Recipe::Split(_))
                )
        })
    }

    pub(super) fn orbit_cover_refuted(&self, id: Id, reps: &[(u8, u32)]) -> bool {
        let node = &self.nodes[id];
        reps.iter().all(|&(ra, rx)| {
            node.edge(ra as usize, rx)
                .is_some_and(|e| self.nodes[e.to].refuted())
        })
    }

    // Cache one bounded descriptor per immutable refutation. Check depth
    // on every use, even when a shared node was measured on a shorter path.
    pub(super) fn summary(&self, id: Id, depth: usize) -> Result<&Summary> {
        ensure!(depth <= MAX_DEPTH, "proof depth limit");
        let node = &self.nodes[id];
        if node.summary.get().is_none() {
            let summary = match &node.phase {
                Phase::Refuted(Recipe::Local(bytes)) => {
                    let (p, size) = sudriter_cert::decode(&node.tensor, node.cap, bytes)?;
                    Summary::local(&p, size)?
                }
                Phase::Refuted(Recipe::Decisions(d)) => Summary::local(&d.steps()?, d.size())?,
                Phase::Refuted(Recipe::Paged(_)) => anyhow::bail!("missing proof page summary"),
                Phase::Refuted(Recipe::Cover(a, h)) => Summary {
                    cost: self.measure_cover(id, *a, *h, depth)?,
                    projection: None,
                },
                Phase::Refuted(Recipe::OrbitCover(d)) => Summary {
                    cost: self.measure_orbit_cover(id, d, depth)?,
                    projection: None,
                },
                Phase::Refuted(Recipe::Split(r)) => Summary {
                    cost: self.measure_split(id, r, depth)?,
                    projection: None,
                },
                _ => anyhow::bail!("open premise"),
            };
            let _ = node.summary.set(summary);
        }
        let summary = node.summary.get().unwrap();
        ensure!(depth + summary.cost.depth <= MAX_DEPTH, "proof depth limit");
        Ok(summary)
    }

    fn measure_orbit_cover(&self, id: Id, d: &OrbitCoverData, depth: usize) -> Result<Cost> {
        let node = &self.nodes[id];
        let meta = sudriter_cert::orbit_transport::meta_bytes(&d.actions, &d.reps);
        ensure!(
            meta <= sudriter_cert::orbit_transport::MAX_BYTES,
            "orbit metadata limit"
        );
        let mut total = Cost::root(2 + varint(meta) + meta);
        for &(ra, rx) in &d.reps {
            let e = node
                .edge(ra as usize, rx)
                .context("incomplete orbit cover")?;
            let prefix = geometry::child(&node.tensor, ra as usize, rx)
                .1
                .prefix_cost();
            let child = self.summary(e.to, depth + 1 + prefix.0)?.cost;
            total.add(child, prefix)?;
        }
        Ok(total)
    }

    pub(super) fn orbit_cover_fits(&self, id: Id, d: &OrbitCoverData) -> bool {
        let Ok(cost) = self.measure_orbit_cover(id, d, 0) else {
            return false;
        };
        if cost.bytes + HEADER > sudriter_cert::MAX_BYTES * 99 / 100 {
            let n = &self.nodes[id];
            return self
                .expand_orbit_cover(id, d)
                .and_then(|p| sudriter_cert::encode(&n.tensor, n.cap, &p))
                .is_ok();
        }
        true
    }

    fn measure_split(&self, id: Id, r: &SubspaceConflictRecipe, depth: usize) -> Result<Cost> {
        let node = &self.nodes[id];
        let rep_metas = r.rep_metas(node.cap)?;
        let meta = sudriter_cert::subspace_conflict::meta_bytes_len(
            &r.actions,
            &rep_metas,
            r.conclusion_bytes.len(),
        );
        ensure!(
            meta <= sudriter_cert::subspace_conflict::MAX_BYTES,
            "subspace split metadata limit"
        );
        let mut total = Cost::root(2 + varint(meta) + meta);
        for key in &r.reps {
            let b = node.branch(key).context("incomplete subspace split")?;
            let prefix = geometry::branch_child(&node.tensor, key).1.prefix_cost();
            let child = self.summary(b.to, depth + 1 + prefix.0)?.cost;
            total.add(child, prefix)?;
        }
        Ok(total)
    }

    pub(super) fn split_fits(&self, id: Id, r: &SubspaceConflictRecipe) -> bool {
        let Ok(cost) = self.measure_split(id, r, 0) else {
            return false;
        };
        if cost.bytes + HEADER > sudriter_cert::MAX_BYTES * 99 / 100 {
            let n = &self.nodes[id];
            return self
                .expand_split(id, r)
                .and_then(|p| sudriter_cert::encode(&n.tensor, n.cap, &p))
                .is_ok();
        }
        true
    }

    fn measure_cover(&self, id: Id, a: usize, h: u32, depth: usize) -> Result<Cost> {
        let node = &self.nodes[id];
        let width = 1usize << (node.tensor.dims[a] - 1);
        ensure!(width <= MAX_COVER_CHILDREN, "cover exceeds SDT child limit");
        let mut total = Cost::root(2 + varint(h as usize) + varint(width));
        for x in directions(node.tensor.dims[a], h) {
            let e = node.edge(a, x).context("incomplete cover")?;
            let prefix = geometry::child(&node.tensor, a, x).1.prefix_cost();
            let child = self.summary(e.to, depth + 1 + prefix.0)?.cost;
            total.add(child, prefix)?;
        }
        Ok(total)
    }

    pub(super) fn cover_fits(&self, id: Id, a: usize, h: u32) -> bool {
        let Ok(cost) = self.measure_cover(id, a, h, 0) else {
            return false;
        };
        // Near the transport limit, also check the zstd frame and checksum.
        if cost.bytes + HEADER > sudriter_cert::MAX_BYTES * 99 / 100 {
            let n = &self.nodes[id];
            return self
                .expand_cover(id, a, h)
                .and_then(|p| sudriter_cert::encode(&n.tensor, n.cap, &p))
                .is_ok();
        }
        true
    }

    pub(super) fn evidence(&self, id: Id) -> Result<Step> {
        self.summary(id, 0)?;
        self.expand(id)
    }
    pub(super) fn premise(
        &self,
        id: Id,
        e: Edge,
        depth: usize,
        budget: &mut ProofBudget,
    ) -> Result<Step> {
        let (_, transport) = geometry::child(&self.nodes[id].tensor, e.axis, e.x);
        budget.charge(e, depth, &transport, self.summary(e.to, 0)?)?;
        Ok(transport.proof(self.expand(e.to)?))
    }

    // Only called on recipes that passed the depth, object and byte limits.
    fn expand(&self, id: Id) -> Result<Step> {
        let node = &self.nodes[id];
        match &node.phase {
            Phase::Refuted(Recipe::Local(bytes)) => {
                Ok(sudriter_cert::decode(&node.tensor, node.cap, bytes)?.0)
            }
            Phase::Refuted(Recipe::Decisions(d)) => d.expand(&node.tensor, node.cap),
            Phase::Refuted(Recipe::Paged(r)) => {
                r.expand(&self.pages.read(r.page)?, &node.tensor, node.cap)
            }
            Phase::Refuted(Recipe::Cover(a, h)) => self.expand_cover(id, *a, *h),
            Phase::Refuted(Recipe::OrbitCover(d)) => self.expand_orbit_cover(id, d),
            Phase::Refuted(Recipe::Split(r)) => self.expand_split(id, r),
            _ => anyhow::bail!("open premise"),
        }
    }
    fn expand_split(&self, id: Id, r: &SubspaceConflictRecipe) -> Result<Step> {
        let node = &self.nodes[id];
        let conclusion = sudriter_cert::subspace_conflict::unpack_conclusion(&r.conclusion_bytes)?;
        let mut reps = Vec::with_capacity(r.reps.len());
        for key in &r.reps {
            let b = node.branch(key).context("incomplete subspace split")?;
            let (_, transport) = geometry::branch_child(&node.tensor, key);
            let meta = key.rep_meta(node.cap)?;
            reps.push(sudriter_cert::subspace_conflict::Rep {
                meta,
                proof: transport.proof(self.expand(b.to)?),
            });
        }
        Ok(Step::SubspaceConflict(
            r.axis,
            Box::new(sudriter_cert::subspace_conflict::Witness {
                actions: r.actions.clone(),
                reps,
                conclusion,
            }),
        ))
    }
    fn expand_orbit_cover(&self, id: Id, d: &OrbitCoverData) -> Result<Step> {
        let node = &self.nodes[id];
        let mut reps = Vec::with_capacity(d.reps.len());
        for &(ra, rx) in &d.reps {
            let e = node
                .edge(ra as usize, rx)
                .context("incomplete orbit cover")?;
            let (_, transport) = geometry::child(&node.tensor, ra as usize, rx);
            reps.push(sudriter_cert::orbit_transport::Rep {
                axis: ra,
                x: rx,
                proof: transport.proof(self.expand(e.to)?),
            });
        }
        Ok(Step::OrbitTransport(
            d.axis as u8,
            Box::new(sudriter_cert::orbit_transport::Witness {
                mask: d.h,
                actions: d.actions.clone(),
                reps,
            }),
        ))
    }
    fn expand_cover(&self, id: Id, a: usize, h: u32) -> Result<Step> {
        let node = &self.nodes[id];
        ensure!(
            1usize << (node.tensor.dims[a] - 1) <= MAX_COVER_CHILDREN,
            "cover exceeds SDT child limit"
        );
        let children = directions(node.tensor.dims[a], h)
            .into_iter()
            .map(|x| {
                let e = node.edge(a, x).context("incomplete cover")?;
                let (_, transport) = geometry::child(&node.tensor, a, x);
                Ok(transport.proof(self.expand(e.to)?))
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(Step::Cover(a as u8, h, children))
    }

    /// The cap decreases strictly on every edge, precluding cycles.
    /// Count saved refutations independently of the telemetry counters.
    pub(super) fn validate(&self, t: &TensorF2, cap: usize, limit: usize) -> Result<u64> {
        ensure!(
            self.matches(t, cap) && !self.nodes[0].closed(),
            "invalid frontier root"
        );
        ensure!(cap <= t.bits.len(), "unbounded frontier cap");
        ensure!(
            self.version != 1 || !self.release_refuted_slots,
            "invalid lift accounting"
        );
        if let Some((mut dims, _)) = self.root_pass {
            let mut expected = t.dims;
            dims.sort_unstable();
            expected.sort_unstable();
            ensure!(dims == expected, "invalid root pass dimensions");
        }
        ensure!(
            self.metrics.bytes <= limit as u64,
            "saved frontier exceeds --frontier-mib"
        );
        ensure!(
            self.metrics.gpu_lifts <= self.metrics.lifted
                && self.metrics.lift_hits <= self.metrics.lifted
                && self.metrics.reopened == 0
                && [
                    self.turn,
                    self.sequence,
                    self.metrics.expanded,
                    self.metrics.cache_hits,
                    self.metrics.dispatched,
                    self.metrics.candidates,
                    self.metrics.lifted,
                    self.metrics.limited,
                    self.metrics.proof_limits
                ]
                .into_iter()
                .all(|n| n <= i64::MAX as u64),
            "invalid saved scheduler counters"
        );
        let mut incoming = vec![false; self.nodes.len()];
        incoming[0] = true;
        let (mut closed, mut bytes, mut depth, mut exclusions) = (
            0u64,
            self.fiber_bytes().saturating_add(self.pages.charge()),
            0,
            0,
        );
        let mut refuted = 0u64;
        for node in &self.nodes {
            node.tensor.validate()?;
            ensure!(
                node.queued_at
                    .is_none_or(|age| age < self.sequence && !node.closed()),
                "invalid saved work order"
            );
            ensure!(node.cap <= cap, "invalid node cap");
            if self.version != 1 && !self.calibrated_layout {
                bytes = bytes.saturating_add(node.layout_credit());
            }
            bytes = bytes.saturating_add(if self.version == 1 {
                node.legacy_bytes()
            } else if !self.compact_charges {
                node.bytes() + node.legacy_reserve()
            } else {
                node.bytes()
            });
            depth = depth.max(cap - node.cap);
            closed += u64::from(node.closed());
            refuted += u64::from(node.refuted());
            let mut seen = HashSet::new();
            for e in &node.edges {
                let child = self.nodes.get(e.to).context("invalid child id")?;
                ensure!(
                    e.axis < 3
                        && node.tensor.dims[e.axis] >= 2
                        && valid(e.x, node.tensor.dims[e.axis])
                        && seen.insert((e.axis, e.x))
                        && node.cap.checked_sub(1) == Some(child.cap),
                    "invalid quotient edge"
                );
                incoming[e.to] = true;
                if child.refuted() {
                    exclusions += 1;
                    if self.release_refuted_slots {
                        bytes -= Node::lift_reserve(child.cap);
                    }
                }
            }
            let mut prev_bkey: Option<&BranchKey> = None;
            for b in node.branch_edges() {
                let child = self.nodes.get(b.to).context("invalid branch child id")?;
                ensure!(
                    prev_bkey.is_none_or(|prev| prev < &b.key),
                    "unsorted or duplicate branch edge"
                );
                prev_bkey = Some(&b.key);
                match &b.key {
                    BranchKey::Subspace { axis, basis, delta } => {
                        let a = *axis as usize;
                        ensure!(
                            a < 3
                                && (2..=sudriter_cert::subspace_conflict::MAX_AXIS_DIM)
                                    .contains(&node.tensor.dims[a])
                                && (1..node.tensor.dims[a]).contains(&basis.len())
                                && basis.iter().all(|&v| valid(v, node.tensor.dims[a]))
                                && rank(basis.iter().copied()) == basis.len()
                                && sudriter_cert::subspace_conflict::rref_basis(
                                    node.tensor.dims[a],
                                    basis
                                ) == *basis
                                && *delta >= 1
                                && node.cap.checked_sub(*delta as usize) == Some(child.cap),
                            "invalid subspace branch edge"
                        );
                    }
                }
                incoming[b.to] = true;
                if child.refuted() {
                    exclusions += 1;
                }
            }
            match &node.phase {
                Phase::Fresh => ensure!(
                    node.edges.is_empty() && node.branch_edges().is_empty(),
                    "unvisited node with edges"
                ),
                Phase::Refuted(Recipe::Cover(a, h)) | Phase::Generate { axis: a, h, .. } => {
                    ensure!(
                        *a < 3
                            && node.tensor.dims[*a] >= 2
                            && node.cap > 0
                            && valid(*h, node.tensor.dims[*a])
                            && rank(node.tensor.contraction(*a, *h)) > 0,
                        "invalid mandatory cover"
                    );
                    let end = 1u64 << node.tensor.dims[*a];
                    let next = if let Phase::Generate { next, .. } = node.phase {
                        next
                    } else {
                        ensure!(
                            end / 2 <= MAX_COVER_CHILDREN as u64,
                            "cover exceeds SDT child limit"
                        );
                        end
                    };
                    ensure!((1..=end).contains(&next), "bad cover cursor");
                    // Sum distinct validated directions on this exact axis.
                    // A fabricated cursor near 2^32 costs only O(saved edges).
                    let mut present = 0u64;
                    for edge in node
                        .edges
                        .iter()
                        .filter(|e| e.axis == *a && u64::from(e.x) < next && parity(e.x, *h) == 1)
                    {
                        present += 1;
                        ensure!(
                            !node.refuted() || self.nodes[edge.to].refuted(),
                            "unproved cover edge"
                        );
                    }
                    ensure!(
                        present == geometry::prefix_count(*h, next),
                        "missing cover edge"
                    );
                }
                Phase::Refuted(Recipe::OrbitCover(d)) => {
                    ensure!(node.cap > 0, "invalid orbit cover cap");
                    for &(ra, rx) in &d.reps {
                        let edge = node
                            .edge(ra as usize, rx)
                            .context("missing orbit rep edge")?;
                        ensure!(self.nodes[edge.to].refuted(), "unproved orbit rep edge");
                    }
                }
                Phase::GenerateOrbit(d) => {
                    ensure!(
                        node.cap > 0 && d.next <= d.reps.len(),
                        "invalid orbit generator"
                    );
                    for &(ra, rx) in &d.reps[..d.next] {
                        ensure!(
                            node.edge(ra as usize, rx).is_some(),
                            "missing generated orbit rep edge"
                        );
                    }
                }
                Phase::GenerateSplit(d) => {
                    let axis = d.axis as usize;
                    ensure!(
                        node.cap >= 2 && axis < 3 && d.next <= d.candidates.len(),
                        "invalid split generator"
                    );
                    if let Some(ref phi) = d.phi {
                        let (p, q) = (phi.p as usize, phi.q as usize);
                        ensure!(
                            (1..=sudriter_cert::pencil_dual::MAX_BLOCK_DIM).contains(&p)
                                && (1..=sudriter_cert::pencil_dual::MAX_BLOCK_DIM).contains(&q)
                                && phi.phi.len() == p * q,
                            "invalid split block map"
                        );
                    }
                    let mut seen_cands = HashSet::with_capacity(d.candidates.len());
                    for key in &d.candidates {
                        ensure!(seen_cands.insert(key), "duplicate split candidate");
                        let meta = key.rep_meta(node.cap)?;
                        let ra = meta.rep_axis as usize;
                        ensure!(
                            ra < 3
                                && node.tensor.dims[ra] == node.tensor.dims[axis]
                                && (1..node.tensor.dims[ra]).contains(&meta.basis.len())
                                && meta.basis.iter().all(|&v| valid(v, node.tensor.dims[ra]))
                                && rank(meta.basis.iter().copied()) == meta.basis.len()
                                && sudriter_cert::subspace_conflict::rref_basis(
                                    node.tensor.dims[ra],
                                    &meta.basis
                                ) == meta.basis,
                            "invalid split candidate"
                        );
                    }
                    for key in &d.candidates[..d.next] {
                        ensure!(
                            node.branch(key).is_some(),
                            "missing generated split branch edge"
                        );
                    }
                }
                Phase::Refuted(Recipe::Split(r)) => {
                    ensure!(
                        node.cap >= 2 && (r.axis as usize) < 3 && !r.reps.is_empty(),
                        "invalid split recipe"
                    );
                    for key in &r.reps {
                        let b = node.branch(key).context("missing split rep branch edge")?;
                        ensure!(self.nodes[b.to].refuted(), "unproved split rep branch edge");
                    }
                }
                _ => (),
            }
        }
        let mut pending = HashSet::new();
        ensure!(
            self.retired_slots.len() <= self.completed_fibers.len(),
            "unfunded fiber credit"
        );
        for &(axis, x, slot) in &self.retired_slots {
            ensure!(
                self.version == 2
                    && self.nodes[0]
                        .edge(axis, x)
                        .is_some_and(|e| matches!(self.nodes[e.to].phase, Phase::Witness(..))),
                "missing feasible direction for a retired lift slot"
            );
            pending.insert((0, axis, x, slot));
        }
        for &(parent, edge) in &self.deferred {
            let n = self
                .nodes
                .get(parent)
                .context("invalid deferred lift parent")?;
            ensure!(
                n.edges.contains(&edge)
                    && matches!(self.nodes[edge.to].phase, Phase::Witness(..))
                    && pending.insert((parent, edge.axis, edge.x, LiftSlot::Primary)),
                "invalid or duplicate deferred lift"
            );
        }
        for lift in &self.lifts {
            let parent = self.nodes.get(lift.parent).context("invalid lift parent")?;
            if let Some(slot) = lift.slot {
                ensure!(
                    self.version == 2
                        && pending.insert((lift.parent, lift.edge.axis, lift.edge.x, slot)),
                    "invalid or duplicate reserved lift slot"
                );
            }
            ensure!(
                parent.edges.contains(&lift.edge)
                    && matches!(self.nodes[lift.edge.to].phase, Phase::Witness(..))
                    && lift.terms.len() < parent.cap
                    && lifting::valid_cursor(lift.terms.len(), lift.offset)
                    && parent
                        .tensor
                        .quotient(lift.edge.axis, lift.edge.x)
                        .verified(&lift.terms),
                "invalid lifted premise"
            );
            bytes = bytes.saturating_add(lift.bytes());
        }
        ensure!(bytes <= limit, "saved frontier exceeds --frontier-mib");
        ensure!(
            // Closed models and proofs are independently checked cache entries.
            // Detached open work is invalid.
            incoming
                .iter()
                .zip(&self.nodes)
                .all(|(&has_parent, n)| has_parent || (n.closed() && n.cap < cap))
                && self.metrics.closed == closed
                && self.metrics.open == self.nodes.len() as u64 - closed
                && self.metrics.max_depth == depth as u64
                && self.metrics.bytes == bytes as u64
                && self.metrics.exclusions == exclusions,
            "inconsistent frontier counters or orphaned nodes"
        );
        // All indices, shapes and allocations have been checked. Use the
        // caller's pool for independent quotient and storage checks. Leave
        // local proofs compressed until summary() or expand() needs them.
        // Only a verified root proof can raise the bound.
        self.nodes.par_iter().try_for_each(|node| -> Result<()> {
            for e in &node.edges {
                ensure!(
                    geometry::child(&node.tensor, e.axis, e.x).0 == self.nodes[e.to].tensor,
                    "quotient mismatch"
                );
            }
            for b in node.branch_edges() {
                ensure!(
                    geometry::branch_child(&node.tensor, &b.key).0 == self.nodes[b.to].tensor,
                    "subspace quotient mismatch"
                );
            }
            match &node.phase {
                Phase::Witness(w, _) => ensure!(
                    w.len() <= node.cap && node.tensor.verified(w),
                    "invalid stored witness"
                ),
                Phase::Refuted(Recipe::Local(z)) => {
                    sudriter_cert::checked_frame(z)?;
                }
                Phase::Refuted(Recipe::Decisions(d)) => d.check()?,
                Phase::Refuted(Recipe::Paged(r)) => ensure!(
                    self.compact_charges
                        && node.summary.get().is_some()
                        && self.pages.contains(r.page),
                    "unbound proof page"
                ),
                Phase::Refuted(Recipe::OrbitCover(d)) => {
                    sudriter_cert::orbit_transport::verify_cover_closure(
                        &node.tensor,
                        d.axis,
                        d.h,
                        &d.actions,
                        &d.reps,
                    )?;
                }
                Phase::GenerateOrbit(d) => {
                    sudriter_cert::orbit_transport::verify_cover_closure(
                        &node.tensor,
                        d.axis,
                        d.h,
                        &d.actions,
                        &d.reps,
                    )?;
                }
                Phase::GenerateSplit(d) => {
                    for action in &d.actions {
                        sudriter_cert::orbit_transport::check_action(&node.tensor, action)?;
                    }
                }
                Phase::Refuted(Recipe::Split(r)) => {
                    let rep_metas = r.rep_metas(node.cap)?;
                    sudriter_cert::subspace_conflict::verify_meta(
                        &node.tensor,
                        r.axis as usize,
                        node.cap,
                        &r.actions,
                        &rep_metas,
                        &r.conclusion_bytes,
                    )?;
                }
                _ => (),
            }
            Ok(())
        })?;
        Ok(refuted)
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn old_layout_is_validated_before_crediting_compaction() {
        let mut g = shared_leaf(1);
        g.nodes[0].phase = Phase::Waiting;
        g.metrics.max_depth = 1;
        g.metrics.closed = 1;
        g.metrics.exclusions = 2;
        g.metrics.bytes = g.nodes.iter().map(|n| n.bytes() as u64).sum();
        let t = g.nodes[0].tensor.clone();
        let cap = g.nodes[0].cap;
        let expected = g.metrics.bytes;
        g.calibrated_layout = false;
        assert!(g.validate(&t, cap, 1 << 24).is_err());
        g.metrics.bytes += g
            .nodes
            .iter()
            .map(|n| n.layout_credit() as u64)
            .sum::<u64>();
        g.validate(&t, cap, 1 << 24).unwrap();
        g.upgrade(1 << 24).unwrap();
        assert_eq!(g.metrics.bytes, expected);
        g.validate(&t, cap, 1 << 24).unwrap();
    }
    use super::*;

    #[test]
    fn resume_checks_wide_prefixes_from_recorded_edges_only() {
        let high = 1u32 << 31;
        let mut t = TensorF2::zero([2, 3, 32]);
        t.add([1, 1, high]);
        let mut g = Snapshot::new(t.clone(), 2);
        let generate = |next| Phase::Generate {
            axis: 2,
            h: high,
            next,
        };
        g.nodes[0].phase = generate(high as u64);
        assert!(g.validate(&t, 2, 1 << 20).is_ok());
        // Checkpoint order can predate sorted edges.
        for x in [high + 1, high] {
            let to = g.nodes.len();
            g.nodes.push(Node::new(geometry::child(&t, 2, x).0, 1));
            g.nodes[0].edges.push(Edge { axis: 2, x, to });
        }
        g.metrics.open = 3;
        g.metrics.max_depth = 1;
        g.metrics.bytes = g.nodes.iter().map(|n| n.bytes() as u64).sum();
        g.nodes[0].phase = generate(high as u64 + 2);
        let state = FrontierState::default();
        state.restore(g, &t, 2).unwrap();
        let mut g = state.take_snapshot().unwrap();
        assert_eq!(g.nodes[0].edge(2, high).unwrap().to, 2);
        assert_eq!(g.nodes[0].edge(2, high + 1).unwrap().to, 1);
        assert!(!g.cover_refuted(0, 2, high));
        assert!(!g.cover_fits(0, 2, high));
        for next in [high as u64 + 3, 1u64 << 32, (1u64 << 32) + 1] {
            g.nodes[0].phase = generate(next);
            assert!(g.validate(&t, 2, 1 << 20).is_err());
        }
    }

    #[test]
    fn only_a_complete_set_of_refuted_children_closes_the_selected_axis() {
        let mut g = shared_leaf(0);
        assert!(g.cover_refuted(0, 0, 1));
        assert!(!g.cover_refuted(0, 0, 2));
        assert!(!g.cover_refuted(0, 1, 1));
        g.nodes[1].phase = Phase::Waiting;
        assert!(!g.cover_refuted(0, 0, 1));
        let root = &mut g.nodes[0];
        root.insert_edge(Edge {
            axis: 0,
            x: 2,
            to: 1,
        });
        assert_eq!(root.edge(0, 2), Some(root.edges[1]));
    }

    // Both directions have the same concise quotient. Their projection
    // masks differ and include multi-byte SDT integers.
    fn shared_leaf(swaps: usize) -> Snapshot {
        let mut t = TensorF2::zero([2, 9, 32]);
        t.add([1, 1, 1 << 31]);
        t.add([2, 1 << 8, 1 << 31]);
        let child = geometry::child(&t, 0, 1).0;
        assert_eq!(child, geometry::child(&t, 0, 3).0);
        let mut local = Step::Flat(0);
        for _ in 0..swaps {
            local = Step::Swap(0, Box::new(local));
        }
        let mut leaf = Node::new(child, 0);
        leaf.phase = Phase::Refuted(Recipe::local(&leaf.tensor, 0, &local).unwrap());
        let mut graph = Snapshot::new(t, 1);
        graph.nodes.push(leaf);
        graph.nodes[0].phase = Phase::Refuted(Recipe::Cover(0, 1));
        for x in [1, 3] {
            graph.nodes[0].edges.push(Edge { axis: 0, x, to: 1 });
        }
        graph
    }

    #[test]
    fn resume_checks_storage_and_defers_decoding_until_first_use() {
        let mut t = TensorF2::zero([2; 3]);
        t.add([1; 3]);
        let mut g = Snapshot::new(t.clone(), 1);
        g.nodes[0].phase = Phase::Generate {
            axis: 0,
            h: 1,
            next: 4,
        };
        for x in [1, 3] {
            let mut child = Node::new(geometry::child(&t, 0, x).0, 0);
            // x=1 kills the only term. Its flattening claim is false, but
            // the encoding and tensor binding are both well formed.
            child.phase = Phase::Refuted(Recipe::local(&child.tensor, 0, &Step::Flat(0)).unwrap());
            let to = g.nodes.len();
            g.nodes.push(child);
            g.nodes[0].insert_edge(Edge { axis: 0, x, to });
        }
        g.metrics.max_depth = 1;
        g.metrics.closed = 2;
        g.metrics.exclusions = 2;
        g.metrics.bytes = g.nodes.iter().map(|n| n.bytes() as u64).sum();

        let mut corrupt = g.clone();
        let Phase::Refuted(Recipe::Local(z)) = &mut corrupt.nodes[1].phase else {
            unreachable!()
        };
        z[0] ^= 1;
        assert!(corrupt.validate(&t, 1, 1 << 20).is_err());

        let state = FrontierState::default();
        state.restore(g, &t, 1).unwrap();
        let mut g = state.take_snapshot().unwrap();
        assert_eq!(g.metrics.restored_exclusions, 2);
        assert!(g.nodes[1].summary.get().is_none());
        let mut misbound = g.clone();
        misbound.nodes[1].phase = g.nodes[2].phase.clone();
        assert!(misbound.summary(1, 0).is_err());
        g.nodes[0].phase = Phase::Refuted(Recipe::Cover(0, 1));
        let p = g.evidence(0).unwrap();
        assert!(g.nodes[1].summary.get().is_some());
        assert!(sudriter_cert::verify(&t, 1, &p).is_err());
        let (bytes, _) = sudriter_cert::encode(&t, 1, &p).unwrap();
        assert!(sudriter_cert::verify_bytes(&t, 1, &bytes).is_err());
    }

    #[test]
    fn preflight_counts_transport_and_every_shared_leaf_occurrence() {
        let g = shared_leaf(0);
        let cost = g.summary(0, 0).unwrap().cost;
        assert!(g.nodes.iter().all(|node| node.summary.get().is_some()));
        assert_eq!((cost.depth, cost.objects), (3, 7));
        assert!(g.summary(0, MAX_DEPTH - cost.depth).is_ok());
        assert!(g.summary(0, MAX_DEPTH - cost.depth + 1).is_err());
        let proof = g.evidence(0).unwrap();
        let (bytes, raw) = sudriter_cert::encode(&g.nodes[0].tensor, 1, &proof).unwrap();
        assert_eq!(HEADER + cost.bytes, raw);
        sudriter_cert::verify_bytes(&g.nodes[0].tensor, 1, &bytes).unwrap();
        assert!(shared_leaf(MAX_DEPTH - 3).cover_fits(0, 0, 1));
        let over = shared_leaf(MAX_DEPTH - 2);
        assert!(!over.cover_fits(0, 0, 1));
        assert!(over.evidence(0).is_err());
    }

    #[test]
    fn restricted_premises_share_the_budget_including_cache_hits() {
        let g = shared_leaf(0);
        let mut budget = ProofBudget::default();
        let edges = &g.nodes[0].edges;
        budget.restricted.objects = MAX_OBJECTS - 3;
        g.premise(0, edges[0], 0, &mut budget).unwrap();
        assert_eq!(budget.restricted.objects, MAX_OBJECTS);
        assert!(g.premise(0, edges[1], 0, &mut budget).is_err());
        budget.restricted = Cost::root(sudriter_cert::MAX_BYTES - HEADER - 2);
        assert!(g.premise(0, edges[0], 0, &mut budget).is_err());
    }

    #[test]
    fn saved_lifts_require_a_unique_witness_edge_and_matching_root_axes() {
        let mut t = TensorF2::zero([2, 3, 4]);
        t.add([1, 2, 4]);
        let mut g = Snapshot::new(t.clone(), 1);
        let mut child = Node::new(geometry::child(&t, 0, 1).0, 0);
        child.phase = Phase::Witness(vec![], Origin::Local);
        let edge = Edge {
            axis: 0,
            x: 1,
            to: 1,
        };
        g.nodes.push(child);
        g.nodes[0].phase = Phase::Waiting;
        g.nodes[0].edges.push(edge);
        g.metrics.max_depth = 1;
        g.metrics.closed = 1;
        g.metrics.bytes = g.nodes.iter().map(|n| n.bytes() as u64).sum();
        g.root_pass = Some(([4, 3, 2], [None; N]));
        g.deferred.push_back((0, edge));
        let valid = |g: &Snapshot| g.validate(&t, 1, g.metrics.bytes as usize).is_ok();
        assert!(valid(&g));
        let mut legacy = g.clone();
        legacy.version = 1;
        // Legacy files omit these counters. Even fabricated modern values
        // cannot override the verified phases or create a memory wait.
        legacy.metrics.refuted = u64::MAX;
        legacy.metrics.memory_pending = u64::MAX;
        legacy.metrics.bytes = legacy.nodes.iter().map(|n| n.legacy_bytes() as u64).sum();
        assert!(valid(&legacy));
        let state = FrontierState::default();
        state.restore(legacy, &t, 1).unwrap();
        let upgraded = state.take_snapshot().unwrap();
        assert_eq!(upgraded.version, 2);
        assert_eq!(upgraded.metrics.witnesses, 1);
        assert_eq!(upgraded.metrics.refuted, 0);
        assert_eq!(upgraded.metrics.memory_pending, 0);
        assert!(valid(&upgraded));
        let migrated = scheduler::Scheduler::new(upgraded, 1 << 20, None);
        assert_eq!(migrated.graph.lifts[0].slot, Some(LiftSlot::Primary));
        assert!(migrated.graph.deferred.is_empty());
        assert!(valid(&migrated.graph));
        g.deferred.push_back((0, edge));
        assert!(!valid(&g));
        g.deferred.pop_back();
        g.deferred[0].1.x = 2;
        assert!(!valid(&g));
        g.deferred[0].1 = edge;
        g.root_pass = Some(([4, 3, 3], [None; N]));
        assert!(!valid(&g));
        g.root_pass = None;
        g.nodes[1].phase = Phase::Waiting;
        g.metrics.bytes += (OPEN_BYTES - CLOSED_BYTES) as u64;
        g.metrics.open += 1;
        g.metrics.closed -= 1;
        assert!(!valid(&g));
        g.deferred.clear();
        assert!(valid(&g));
    }
}
