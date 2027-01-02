module
public import Sudriter.SubspaceConflict
@[expose] public section

/-!
Certified Hyperedge Conflict & Chvátal–Gomory Cutting-Plane Refutation
(`HyperedgeConflict`, SDT v2 Opcode 38).

Generalizes `SubspaceConflict` (Opcode 36) with four sound extensions:
1. General `u_S ≥ 1` subspace hyperedge multiplicity caps (`∑_{x ∈ S} m(x) ≤ r - (cap + 1)`)
   for arbitrary subspace dimensions `k ≥ 1`, with finite fixpoint capacity propagation
   (`hi(x) ← min(hi(x), lo(x) + rem_S)`).
2. `OrbitSymmetry` root reduction via `OrbitTransport.map3_expand` / `VecSymStep`
   (sound without requiring `cost_φ` invariance).
3. `HyperedgeCover` leaves covering all active high-cost vectors `H_φ` (`lo x < hi x`) by
   `U1Clique`, general `Hyperedge` (`SubspaceBound`), and `Singleton` items.
4. `CgProof` leaves certifying exact integer Chvátal–Gomory cutting-plane refutation chains
   `[(deps, divisor)]` over base inequalities (`Total`, `PencilDual.Cut` including
   Contraction/Pencil/Block/InverseTriple, `SubspaceUb`, `SubspaceLb`, `Lo`, `Hi`) via
   Euclidean floor division (`Int.ediv_mul_le`, `Int.le_ediv_iff_mul_le`).
-/
noncomputable section
namespace Sudriter.HyperedgeConflict
open Finset Module Submodule
open scoped Classical

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-! ### Stage 1: Zero-Term Stripping & General `u_S ≥ 1` Subspace Hyperedge Bounds -/

/-- Drop rank-one terms whose first factor is `0 : Vec A`. -/
def stripZeroX (s : Finset ℕ) (p : ℕ → Product A B C) : Finset ℕ :=
  s.filter fun i => (p i).x ≠ 0

omit [Fintype B] [Fintype C] in
lemma stripZeroX_card_le (s : Finset ℕ) (p : ℕ → Product A B C) :
    (stripZeroX s p).card ≤ s.card :=
  card_le_card (filter_subset _ _)

omit [Fintype B] [Fintype C] in
lemma expand_stripZeroX (s : Finset ℕ) (p : ℕ → Product A B C) :
    expand (stripZeroX s p) p = expand s p := by
  funext a b c
  simp only [expand]
  apply sum_subset (filter_subset _ _)
  intro n hn hnot
  have hx0 : (p n).x = 0 := by
    by_contra hne
    exact hnot (mem_filter.mpr ⟨hn, hne⟩)
  simp [hx0]

omit [Fintype B] [Fintype C] in
lemma counts_stripZeroX_zero (s : Finset ℕ) (p : ℕ → Product A B C) :
    Shared.counts (stripZeroX s p) p 0 = 0 := by
  unfold Shared.counts stripZeroX
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  have h1 := (mem_filter.mp hi).1
  have h2 := (mem_filter.mp hi).2
  exact (mem_filter.mp h1).2 h2

omit [Fintype B] [Fintype C] in
lemma counts_stripZeroX_ne_zero (s : Finset ℕ) (p : ℕ → Product A B C)
    {v : Vec A} (hv : v ≠ 0) :
    Shared.counts (stripZeroX s p) p v = Shared.counts s p v := by
  unfold Shared.counts stripZeroX
  congr 1
  ext i
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hi, _⟩, hxv⟩; exact ⟨hi, hxv⟩
  · rintro ⟨hi, hxv⟩; exact ⟨⟨hi, hxv ▸ hv⟩, hxv⟩

/-- Capacity upper bound `u_S = r - (cap + 1)` of a transported subspace bound. -/
def subspaceCap {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)}
    (b : SubspaceConflict.SubspaceBound A B C T qf reps) (r : ℕ) : ℕ :=
  r - (b.cap + 1)

/-- Remaining hyperedge capacity `rem_S = u_S - ∑_{x ∈ S} lo(x)` under lower bounds `lo`. -/
def subspaceRem {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)}
    (b : SubspaceConflict.SubspaceBound A B C T qf reps) (r : ℕ) (lo : Vec A → ℕ) : ℕ :=
  subspaceCap b r - ∑ y : Vec A, if y ∈ b.S then lo y else 0

/-- General `u_S ≥ 0` hyperedge capacity bound: `∑_{x ∈ S} m(x) ≤ r - (cap + 1)`. -/
theorem subspace_sum_le_cap
    {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)}
    (validReps : ∀ p ∈ reps, SubspaceConflict.subQuotExclusion T qf p.2 p.1)
    (b : SubspaceConflict.SubspaceBound A B C T qf reps)
    {s : Finset ℕ} {p : ℕ → Product A B C} {r : ℕ}
    (eq : expand s p = T) (cap_r : s.card ≤ r) :
    (∑ x : Vec A, if x ∈ b.S then Shared.counts s p x else 0) ≤ subspaceCap b r := by
  have h := b.sum_mem_le validReps eq cap_r
  unfold subspaceCap
  omega

/-- Residual multiplicity sum inside `S` is bounded by `subspaceRem b r lo`. -/
theorem subspace_residual_sum_le
    {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)}
    (validReps : ∀ p ∈ reps, SubspaceConflict.subQuotExclusion T qf p.2 p.1)
    (b : SubspaceConflict.SubspaceBound A B C T qf reps)
    {s : Finset ℕ} {p : ℕ → Product A B C} {r : ℕ}
    (eq : expand s p = T) (cap_r : s.card ≤ r)
    {lo hi : Vec A → ℕ} (box : Shared.within lo hi (Shared.counts s p)) :
    (∑ x : Vec A, if x ∈ b.S then Shared.counts s p x - lo x else 0) ≤
      subspaceRem b r lo := by
  have hsum := subspace_sum_le_cap validReps b eq cap_r
  have hsplit :
      (∑ x : Vec A, if x ∈ b.S then Shared.counts s p x else 0) =
        (∑ x : Vec A, if x ∈ b.S then lo x else 0) +
        (∑ x : Vec A, if x ∈ b.S then Shared.counts s p x - lo x else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ b.S
    · simp only [hx, ↓reduceIte]
      have hlo := (box x).1
      omega
    · simp [hx]
  unfold subspaceRem
  omega

/-- Single-vector capacity tightening from a hyperedge `b`:
    for every `x ∈ b.S`, `m(x) ≤ lo(x) + rem_S`. -/
theorem subspace_propagate_hi
    {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)}
    (validReps : ∀ p ∈ reps, SubspaceConflict.subQuotExclusion T qf p.2 p.1)
    (b : SubspaceConflict.SubspaceBound A B C T qf reps)
    {s : Finset ℕ} {p : ℕ → Product A B C} {r : ℕ}
    (eq : expand s p = T) (cap_r : s.card ≤ r)
    {lo hi : Vec A → ℕ} (box : Shared.within lo hi (Shared.counts s p))
    {x : Vec A} (hx : x ∈ b.S) :
    Shared.counts s p x ≤ lo x + subspaceRem b r lo := by
  have hres := subspace_residual_sum_le validReps b eq cap_r box
  have hsingle : Shared.counts s p x - lo x ≤
      ∑ y : Vec A, if y ∈ b.S then Shared.counts s p y - lo y else 0 := by
    have h1 := Finset.single_le_sum
      (f := fun y : Vec A => if y ∈ b.S then Shared.counts s p y - lo y else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ x)
    simpa [hx] using h1
  have hlo := (box x).1
  omega

/-- One-step hyperedge capacity tightening `hi ↦ hi'`: every `hi' x` is bounded below
    either by `hi x` or by `lo x + rem_S` for a transported subspace `b` containing `x`. -/
def PropagateStep (T : TensorF2 A B C) (qf : SubspaceConflict.SubspaceQuotFamily A B C)
    (reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)) (r : ℕ)
    (lo hi hi' : Vec A → ℕ) : Prop :=
  ∀ x : Vec A, hi x ≤ hi' x ∨
    ∃ b : SubspaceConflict.SubspaceBound A B C T qf reps,
      x ∈ b.S ∧ lo x + subspaceRem b r lo ≤ hi' x

/-- Finite fixpoint closure of hyperedge capacity propagation. -/
inductive Propagated (T : TensorF2 A B C) (qf : SubspaceConflict.SubspaceQuotFamily A B C)
    (reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)) (r : ℕ)
    (lo : Vec A → ℕ) : (Vec A → ℕ) → (Vec A → ℕ) → Prop where
  | refl (hi : Vec A → ℕ) : Propagated T qf reps r lo hi hi
  | step {hi hi₁ hi₂ : Vec A → ℕ} :
      PropagateStep T qf reps r lo hi hi₁ →
      Propagated T qf reps r lo hi₁ hi₂ →
      Propagated T qf reps r lo hi hi₂

/-- Soundness of finite hyperedge capacity propagation: preserves `Shared.within`. -/
theorem Propagated.sound
    {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)} {r : ℕ}
    (validReps : ∀ p ∈ reps, SubspaceConflict.subQuotExclusion T qf p.2 p.1)
    {lo hi hi' : Vec A → ℕ}
    (hprop : Propagated T qf reps r lo hi hi')
    {s : Finset ℕ} {p : ℕ → Product A B C}
    (eq : expand s p = T) (cap_r : s.card ≤ r)
    (box : Shared.within lo hi (Shared.counts s p)) :
    Shared.within lo hi' (Shared.counts s p) := by
  induction hprop with
  | refl _ => exact box
  | step hstep _ ih =>
    apply ih
    intro x
    refine ⟨(box x).1, ?_⟩
    rcases hstep x with hle | ⟨b, hxS, hle⟩
    · exact (box x).2.trans hle
    · exact (subspace_propagate_hi validReps b eq cap_r box hxS).trans hle

/-- Valid initial per-vector upper bound `hi` on all nonzero vectors `x ≠ 0`.
    Allows `hi 0 = 0` since zero-vector terms are stripped at the root. -/
def validUpper (T : TensorF2 A B C) (qf : SubspaceConflict.SubspaceQuotFamily A B C)
    (reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)) (r : ℕ) (hi : Vec A → ℕ) : Prop :=
  ∀ x : Vec A, x ≠ 0 →
    r ≤ hi x ∨
    ∃ b : SubspaceConflict.SubspaceBound A B C T qf reps,
      x ∈ b.S ∧ subspaceCap b r ≤ hi x

lemma initial_box_nonzero
    {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)} {r : ℕ} {hi : Vec A → ℕ}
    (validReps : ∀ p ∈ reps, SubspaceConflict.subQuotExclusion T qf p.2 p.1)
    (hhi : validUpper T qf reps r hi)
    {s : Finset ℕ} {p : ℕ → Product A B C}
    (eq : expand s p = T) (cap_r : s.card ≤ r)
    (hzero : Shared.counts s p 0 = 0) :
    Shared.within (fun _ => 0) hi (Shared.counts s p) := by
  intro x
  refine ⟨Nat.zero_le _, ?_⟩
  by_cases hx : x = 0
  · subst hx
    rw [hzero]
    exact Nat.zero_le _
  · rcases hhi x hx with hr | ⟨b, hxS, hle⟩
    · have hcx : Shared.counts s p x ≤ s.card := card_le_card (filter_subset _ _)
      exact hcx.trans (cap_r.trans hr)
    · exact (b.count_le validReps eq cap_r hxS).trans hle

/-! ### Stage 2, Extension 2: `OrbitSymmetry` Root Reduction -/

/-- A single certified linear symmetry of `T` preserving mode `A` (allowing B/C swap)
    that sends `v₂ ↦ v₁`. Does not require `cost_φ` invariance or invertibility of `M0`. -/
inductive VecSymStep (T : TensorF2 A B C) : Vec A → Vec A → Prop where
  | direct {v₁ v₂ : Vec A}
      (M0 : A → A → K) (M1 : B → B → K) (M2 : C → C → K)
      (sym : OrbitTransport.map3 M0 M1 M2 T = T)
      (img : OrbitTransport.imageVec M0 v₂ = v₁) :
      VecSymStep T v₁ v₂
  | swapped {v₁ v₂ : Vec A}
      (M0 : A → A → K) (M1 : B → C → K) (M2 : C → B → K)
      (sym : OrbitTransport.map3 M0 M1 M2 (fun a c b => T a b c) = T)
      (img : OrbitTransport.imageVec M0 v₂ = v₁) :
      VecSymStep T v₁ v₂

/-- Transporting a decomposition along a `VecSymStep` preserves `T`, keeps `s` unchanged,
    and never decreases the multiplicity at the image vector `v₁`. -/
theorem VecSymStep.transport_decomp {T : TensorF2 A B C} {v₁ v₂ : Vec A}
    (step : VecSymStep T v₁ v₂)
    {s : Finset ℕ} {p : ℕ → Product A B C} (eq : expand s p = T) :
    ∃ p' : ℕ → Product A B C,
      expand s p' = T ∧ Shared.counts s p v₂ ≤ Shared.counts s p' v₁ := by
  cases step with
  | direct M0 M1 M2 sym img =>
    let p' : ℕ → Product A B C :=
      fun n => ⟨OrbitTransport.imageVec M0 (p n).x,
                OrbitTransport.imageVec M1 (p n).y,
                OrbitTransport.imageVec M2 (p n).z⟩
    refine ⟨p', ?_, ?_⟩
    · calc
        expand s p' = OrbitTransport.map3 M0 M1 M2 (expand s p) :=
          (OrbitTransport.map3_expand M0 M1 M2 s p).symm
        _ = T := by rw [eq, sym]
    · unfold Shared.counts
      apply card_le_card
      intro n hn
      have ⟨hns, hnx⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hns, by simp [p', hnx, img]⟩
  | swapped M0 M1 M2 sym img =>
    let psw : ℕ → Product A C B := fun n => ⟨(p n).x, (p n).z, (p n).y⟩
    have hsw : expand s psw = fun a c b => T a b c := by
      funext a c b
      rw [← eq]
      simp only [expand, psw]
      apply sum_congr rfl
      intro n _
      ring
    let p' : ℕ → Product A B C :=
      fun n => ⟨OrbitTransport.imageVec M0 (p n).x,
                OrbitTransport.imageVec M1 (p n).z,
                OrbitTransport.imageVec M2 (p n).y⟩
    refine ⟨p', ?_, ?_⟩
    · calc
        expand s p' = OrbitTransport.map3 M0 M1 M2 (expand s psw) :=
          (OrbitTransport.map3_expand M0 M1 M2 s psw).symm
        _ = T := by rw [hsw, sym]
    · unfold Shared.counts
      apply card_le_card
      intro n hn
      have ⟨hns, hnx⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hns, by simp [p', hnx, img]⟩

/-- Finite orbit reachability on mode-`A` vectors from a representative set `vReps`. -/
inductive VecReachable (T : TensorF2 A B C) (vReps : Set (Vec A)) : Vec A → Prop where
  | base {v : Vec A} : v ∈ vReps → VecReachable T vReps v
  | step {v₁ v₂ : Vec A} : VecReachable T vReps v₁ → VecSymStep T v₁ v₂ →
      VecReachable T vReps v₂

/-- Any decomposition using a reachable vector `v` can be symmetry-transported to a
    decomposition of `T` (of the same rank `≤ r`) using some representative `v₀ ∈ vReps`. -/
theorem VecReachable.transport_decomp {T : TensorF2 A B C} {vReps : Set (Vec A)}
    {v : Vec A} (reach : VecReachable T vReps v)
    {s : Finset ℕ} {p : ℕ → Product A B C}
    (eq : expand s p = T) (hpos : 1 ≤ Shared.counts s p v) :
    ∃ v₀ ∈ vReps, ∃ p' : ℕ → Product A B C,
      expand s p' = T ∧ 1 ≤ Shared.counts s p' v₀ := by
  induction reach generalizing p with
  | base hv => exact ⟨_, hv, p, eq, hpos⟩
  | step _ hstep ih =>
    obtain ⟨p₁, eq₁, hle⟩ := hstep.transport_decomp eq
    exact ih eq₁ (hpos.trans hle)

/-! ### Stage 2, Extension 3: `Leaf::HyperedgeCover` -/

/-- A single covering item for active high-cost vectors in `H_φ` (`lo x < hi x`):
    - `u1Clique`: pairwise-conflicting `u ≤ 1` clique with `lo = 0` on all vertices.
    - `hyperedge`: arbitrary transported subspace `b` (`u_S ≥ 1`) covering `verts ⊆ b.S`.
    - `singleton`: single vertex `v` bounded by `(hi v - lo v) * exc(v)`. -/
inductive CoverItem {D E : Type} [Fintype D] [Fintype E]
    (T : TensorF2 A B C) (qf : SubspaceConflict.SubspaceQuotFamily A B C)
    (reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)) (r : ℕ) (φ : Block.Map A D E)
    (lo hi : Vec A → ℕ) where
  | u1Clique (verts : Finset (Vec A)) (maxExc : ℕ)
      (hlo : ∀ x ∈ verts, lo x = 0)
      (hmax : ∀ x ∈ verts, SubspaceConflict.excess φ x ≤ maxExc)
      (hunit : ∀ x ∈ verts, hi x ≤ 1 ∨ SubspaceConflict.conflicts T qf reps r x x)
      (hpair : ∀ x ∈ verts, ∀ y ∈ verts, x ≠ y → SubspaceConflict.conflicts T qf reps r x y)
  | hyperedge (b : SubspaceConflict.SubspaceBound A B C T qf reps)
      (verts : Finset (Vec A)) (maxExc : ℕ)
      (hsub : ∀ x ∈ verts, x ∈ b.S)
      (hmax : ∀ x ∈ verts, SubspaceConflict.excess φ x ≤ maxExc)
  | singleton (v : Vec A)

/-- Covered vertex set of a `CoverItem`. -/
def CoverItem.verts {D E : Type} [Fintype D] [Fintype E]
    {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)} {r : ℕ} {φ : Block.Map A D E}
    {lo hi : Vec A → ℕ} : CoverItem T qf reps r φ lo hi → Finset (Vec A)
  | .u1Clique verts _ _ _ _ _ => verts
  | .hyperedge _ verts _ _ _ => verts
  | .singleton v => {v}

/-- Certified upper bound on residual excess `∑_{x ∈ verts} (m(x) - lo(x)) * exc(x)`. -/
def CoverItem.ub {D E : Type} [Fintype D] [Fintype E]
    {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)} {r : ℕ} {φ : Block.Map A D E}
    {lo hi : Vec A → ℕ} : CoverItem T qf reps r φ lo hi → ℕ
  | .u1Clique _ maxExc _ _ _ _ => maxExc
  | .hyperedge b _ maxExc _ _ => subspaceRem b r lo * maxExc
  | .singleton v => (hi v - lo v) * SubspaceConflict.excess φ v

/-- Every `CoverItem` soundly bounds the residual excess on its covered vertices. -/
theorem CoverItem.residual_le {D E : Type} [Fintype D] [Fintype E]
    {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)} {r : ℕ} {φ : Block.Map A D E}
    {lo hi : Vec A → ℕ}
    (validReps : ∀ p ∈ reps, SubspaceConflict.subQuotExclusion T qf p.2 p.1)
    (item : CoverItem T qf reps r φ lo hi)
    {s : Finset ℕ} {p : ℕ → Product A B C}
    (eq : expand s p = T) (cap_r : s.card ≤ r)
    (box : Shared.within lo hi (Shared.counts s p)) :
    ∑ x ∈ item.verts, (Shared.counts s p x - lo x) * SubspaceConflict.excess φ x ≤ item.ub := by
  cases item with
  | u1Clique verts maxExc hlo hmax hunit hpair =>
    simp only [CoverItem.verts, CoverItem.ub]
    have heq :
        (∑ x ∈ verts, (Shared.counts s p x - lo x) * SubspaceConflict.excess φ x) =
        ∑ x ∈ verts, Shared.counts s p x * SubspaceConflict.excess φ x := by
      apply sum_congr rfl
      intro x hx
      rw [hlo x hx, Nat.sub_zero]
    rw [heq]
    refine SubspaceConflict.clique_excess_le validReps eq cap_r φ verts maxExc hmax ?_ hpair
    intro x hx
    rcases hunit x hx with hhi1 | hself
    · exact (box x).2.trans hhi1
    · obtain ⟨b, hu1, hxS, _⟩ := hself
      exact (b.count_le validReps eq cap_r hxS).trans hu1
  | hyperedge b verts maxExc hsub hmax =>
    simp only [CoverItem.verts, CoverItem.ub]
    have h1 :
        ∑ x ∈ verts, (Shared.counts s p x - lo x) * SubspaceConflict.excess φ x ≤
        ∑ x ∈ verts, (Shared.counts s p x - lo x) * maxExc :=
      sum_le_sum fun x hx => Nat.mul_le_mul_left _ (hmax x hx)
    rw [← sum_mul] at h1
    have h2 : ∑ x ∈ verts, (Shared.counts s p x - lo x) ≤
        ∑ x : Vec A, if x ∈ b.S then Shared.counts s p x - lo x else 0 := by
      calc
        ∑ x ∈ verts, (Shared.counts s p x - lo x)
            = ∑ x ∈ verts, if x ∈ b.S then Shared.counts s p x - lo x else 0 := by
              apply sum_congr rfl
              intro x hx
              simp [hsub x hx]
        _ ≤ ∑ x : Vec A, if x ∈ b.S then Shared.counts s p x - lo x else 0 :=
              Finset.sum_le_sum_of_subset (subset_univ _)
    have h3 := subspace_residual_sum_le validReps b eq cap_r box
    exact h1.trans (Nat.mul_le_mul_right maxExc (h2.trans h3))
  | singleton v =>
    simp only [CoverItem.verts, CoverItem.ub, Finset.sum_singleton]
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (box v).2 (lo v))

/-- Complete `Leaf::HyperedgeCover` witness covering every active `x ∈ H_φ` (`lo x < hi x`)
    such that `∑_{x ∈ H_φ} lo(x) exc(x) + ∑_k ub(item_k) < F - r`. -/
structure HyperedgeCover {D E : Type} [Fintype D] [Fintype E]
    (T : TensorF2 A B C) (qf : SubspaceConflict.SubspaceQuotFamily A B C)
    (reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)) (r : ℕ) (φ : Block.Map A D E)
    (lo hi : Vec A → ℕ) where
  idxs : Finset ℕ
  items : ℕ → CoverItem T qf reps r φ lo hi
  cover : ∀ x ∈ SubspaceConflict.highCost φ, lo x < hi x →
    ∃ k ∈ idxs, x ∈ (items k).verts
  gap : r + (∑ x ∈ SubspaceConflict.highCost φ, lo x * SubspaceConflict.excess φ x) +
      (∑ k ∈ idxs, (items k).ub) < (Block.flat T φ).rank

/-- **Soundness of `Leaf::HyperedgeCover`**. -/
theorem hyperedgeCover_sound {D E : Type} [Fintype D] [Fintype E]
    {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)} {r : ℕ} {φ : Block.Map A D E}
    {lo hi : Vec A → ℕ}
    (validReps : ∀ p ∈ reps, SubspaceConflict.subQuotExclusion T qf p.2 p.1)
    (cov : HyperedgeCover T qf reps r φ lo hi)
    {s : Finset ℕ} {p : ℕ → Product A B C}
    (eq : expand s p = T) (cap_r : s.card ≤ r)
    (box : Shared.within lo hi (Shared.counts s p)) : False := by
  have hsurp := SubspaceConflict.block_surplus (p := p) φ cap_r
  rw [eq] at hsurp
  have hsplit :
      ∑ x ∈ SubspaceConflict.highCost φ, Shared.counts s p x * SubspaceConflict.excess φ x =
        (∑ x ∈ SubspaceConflict.highCost φ, lo x * SubspaceConflict.excess φ x) +
        (∑ x ∈ SubspaceConflict.highCost φ,
          (Shared.counts s p x - lo x) * SubspaceConflict.excess φ x) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have hlo := (box x).1
    rw [← add_mul, Nat.add_sub_of_le hlo]
  let U := cov.idxs.biUnion fun k => (cov.items k).verts
  have hsub_sum :
      ∑ x ∈ SubspaceConflict.highCost φ,
          (Shared.counts s p x - lo x) * SubspaceConflict.excess φ x ≤
        ∑ x ∈ U, (Shared.counts s p x - lo x) * SubspaceConflict.excess φ x := by
    have h1 :
        ∑ x ∈ SubspaceConflict.highCost φ,
            (Shared.counts s p x - lo x) * SubspaceConflict.excess φ x =
          ∑ x ∈ (SubspaceConflict.highCost φ).filter (fun x => x ∈ U),
            (Shared.counts s p x - lo x) * SubspaceConflict.excess φ x := by
      symm
      apply sum_subset (filter_subset _ _)
      intro x hxH hnot
      have hxnotU : x ∉ U := fun h => hnot (mem_filter.mpr ⟨hxH, h⟩)
      have hle : hi x ≤ lo x := by
        by_contra hgt
        obtain ⟨k, hk, hxk⟩ := cov.cover x hxH (Nat.lt_of_not_ge hgt)
        exact hxnotU (mem_biUnion.mpr ⟨k, hk, hxk⟩)
      have hm_le : Shared.counts s p x ≤ lo x := (box x).2.trans hle
      have hdiff0 : Shared.counts s p x - lo x = 0 := Nat.sub_eq_zero_of_le hm_le
      simp [hdiff0]
    rw [h1]
    exact sum_le_sum_of_subset (fun x hx => (mem_filter.mp hx).2)
  have hbiUnion_le :
      ∑ x ∈ U, (Shared.counts s p x - lo x) * SubspaceConflict.excess φ x ≤
        ∑ k ∈ cov.idxs, ∑ x ∈ (cov.items k).verts,
          (Shared.counts s p x - lo x) * SubspaceConflict.excess φ x := by
    have hgen : ∀ (ks : Finset ℕ),
        ∑ x ∈ ks.biUnion (fun k => (cov.items k).verts),
            (Shared.counts s p x - lo x) * SubspaceConflict.excess φ x ≤
          ∑ k ∈ ks, ∑ x ∈ (cov.items k).verts,
            (Shared.counts s p x - lo x) * SubspaceConflict.excess φ x := by
      intro ks
      induction ks using Finset.induction_on with
      | empty => simp
      | @insert k ks' hk ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hk]
        have h1 := Finset.sum_union_inter
          (s₁ := (cov.items k).verts)
          (s₂ := ks'.biUnion fun j => (cov.items j).verts)
          (f := fun x => (Shared.counts s p x - lo x) * SubspaceConflict.excess φ x)
        omega
    exact hgen cov.idxs
  have hitems_le :
      ∑ k ∈ cov.idxs, ∑ x ∈ (cov.items k).verts,
          (Shared.counts s p x - lo x) * SubspaceConflict.excess φ x ≤
        ∑ k ∈ cov.idxs, (cov.items k).ub :=
    sum_le_sum fun k _ => (cov.items k).residual_le validReps eq cap_r box
  have htot := hsub_sum.trans (hbiUnion_le.trans hitems_le)
  have hgap := cov.gap
  omega

/-! ### Stage 2, Extension 4: `Leaf::CgProof` (Certified Integer Chvátal–Gomory Chain) -/

/-- Exact integer linear inequality `∑_x coeff(x) * m(x) ≤ rhs`. -/
structure CgRow (A : Type) where
  coeff : Vec A → ℤ
  rhs : ℤ

/-- Satisfaction of a `CgRow` by a multiplicity vector `m : Vec A → ℤ`. -/
def CgRow.Holds (row : CgRow A) (m : Vec A → ℤ) : Prop :=
  (∑ x : Vec A, row.coeff x * m x) ≤ row.rhs

/-- Zero row `0 ≤ 0` (trivial fallback for out-of-bounds indices). -/
def CgRow.zero : CgRow A := ⟨fun _ => 0, 0⟩

omit [Fintype B] [Fintype C] in
lemma CgRow.zero_holds (m : Vec A → ℤ) : (CgRow.zero (A := A)).Holds m := by
  simp [CgRow.Holds, CgRow.zero]

/-- Certified base inequalities for `Leaf::CgProof`:
    - `total`: `∑_x m(x) ≤ r`
    - `pencil`: `-∑_x c.load(x) m(x) ≤ -c.demand(T)` (covers Contraction, 2-Slice Pencil,
      arbitrary `p × q` Block flattening `φ`, and InverseTriple)
    - `subspaceUb`: `∑_{x ∈ b.S} m(x) ≤ r - (b.cap + 1)`
    - `subspaceLb`: `-∑_{x ∉ b.S} m(x) ≤ -(b.cap + 1)`
    - `lo`: `-m(v) ≤ -lo(v)`
    - `hi`: `m(v) ≤ hi(v)` -/
inductive BaseCut (T : TensorF2 A B C) (qf : SubspaceConflict.SubspaceQuotFamily A B C)
    (reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)) (r : ℕ)
    (lo hi : Vec A → ℕ) where
  | total
  | pencil (c : PencilDual.Cut A B C) (valid : c.valid T)
  | subspaceUb (b : SubspaceConflict.SubspaceBound A B C T qf reps)
  | subspaceLb (b : SubspaceConflict.SubspaceBound A B C T qf reps)
  | lo (v : Vec A)
  | hi (v : Vec A)

/-- Convenience constructor for a `Block.Map` base cut inside `CgProof`. -/
def BaseCut.block {D E : Type} [Fintype D] [Fintype E]
    {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)} {r : ℕ}
    {lo hi : Vec A → ℕ} (φ : Block.Map A D E) : BaseCut T qf reps r lo hi :=
  .pencil (.block D E inferInstance inferInstance φ) trivial

/-- Integer `≤` row associated to a `BaseCut`. -/
def BaseCut.toCgRow {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)} {r : ℕ}
    {lo hi : Vec A → ℕ} : BaseCut T qf reps r lo hi → CgRow A
  | .total => ⟨fun _ => 1, (r : ℤ)⟩
  | .pencil c _ => ⟨fun x => -(c.load x : ℤ), -(c.demand T : ℤ)⟩
  | .subspaceUb b => ⟨fun x => if x ∈ b.S then 1 else 0, (subspaceCap b r : ℤ)⟩
  | .subspaceLb b => ⟨fun x => if x ∉ b.S then -1 else 0, -((b.cap + 1 : ℕ) : ℤ)⟩
  | .lo v => ⟨fun x => if x = v then -1 else 0, -(lo v : ℤ)⟩
  | .hi v => ⟨fun x => if x = v then 1 else 0, (hi v : ℤ)⟩

/-- Every `BaseCut` holds on the integer multiplicity vector `x ↦ (Shared.counts s p x : ℤ)`. -/
theorem BaseCut.holds
    {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)} {r : ℕ}
    {lo hi : Vec A → ℕ}
    (validReps : ∀ p ∈ reps, SubspaceConflict.subQuotExclusion T qf p.2 p.1)
    (cut : BaseCut T qf reps r lo hi)
    {s : Finset ℕ} {p : ℕ → Product A B C}
    (eq : expand s p = T) (cap_r : s.card ≤ r)
    (box : Shared.within lo hi (Shared.counts s p)) :
    cut.toCgRow.Holds (fun x => (Shared.counts s p x : ℤ)) := by
  cases cut with
  | total =>
    simp only [BaseCut.toCgRow, CgRow.Holds, one_mul]
    have hsum : ∑ x : Vec A, Shared.counts s p x ≤ r := by
      have hreg := Shared.regroup s p (fun _ => 1)
      simpa using hreg.symm.le.trans (by simpa using cap_r)
    exact_mod_cast hsum
  | pencil c hvalid =>
    simp only [BaseCut.toCgRow, CgRow.Holds]
    rw [← eq] at hvalid
    have hlow := PencilDual.Cut.lower s p c hvalid
    rw [eq] at hlow
    have hreg := Shared.regroup s p c.load
    have hnat : c.demand T ≤ ∑ x : Vec A, Shared.counts s p x * c.load x := by
      rw [← hreg]
      exact hlow
    have hcast :
        (∑ x : Vec A, -(c.load x : ℤ) * (Shared.counts s p x : ℤ)) =
        -((∑ x : Vec A, Shared.counts s p x * c.load x : ℕ) : ℤ) := by
      rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
      apply sum_congr rfl
      intro x _
      push_cast
      ring
    rw [hcast]
    omega
  | subspaceUb b =>
    simp only [BaseCut.toCgRow, CgRow.Holds]
    have hnat := subspace_sum_le_cap validReps b eq cap_r
    have hcast :
        (∑ x : Vec A, (if x ∈ b.S then (1 : ℤ) else 0) * (Shared.counts s p x : ℤ)) =
        ((∑ x : Vec A, if x ∈ b.S then Shared.counts s p x else 0 : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      apply sum_congr rfl
      intro x _
      split_ifs <;> simp
    rw [hcast]
    exact_mod_cast hnat
  | subspaceLb b =>
    simp only [BaseCut.toCgRow, CgRow.Holds]
    have hlow := b.lower_cut validReps eq
    have hreg := Shared.regroup s p (fun x => if x ∉ b.S then 1 else 0)
    have hnat : b.cap + 1 ≤ ∑ x : Vec A, if x ∉ b.S then Shared.counts s p x else 0 := by
      calc
        b.cap + 1 ≤ ∑ i ∈ s, (if (p i).x ∉ b.S then 1 else 0) := hlow
        _ = ∑ x : Vec A, Shared.counts s p x * (if x ∉ b.S then 1 else 0) := hreg
        _ = ∑ x : Vec A, if x ∉ b.S then Shared.counts s p x else 0 := by
              apply sum_congr rfl
              intro x _
              split_ifs <;> simp
    have hcast :
        (∑ x : Vec A, (if x ∉ b.S then (-1 : ℤ) else 0) * (Shared.counts s p x : ℤ)) =
        -((∑ x : Vec A, if x ∉ b.S then Shared.counts s p x else 0 : ℕ) : ℤ) := by
      rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
      apply sum_congr rfl
      intro x _
      split_ifs <;> simp
    rw [hcast]
    omega
  | lo v =>
    simp only [BaseCut.toCgRow, CgRow.Holds]
    have hsingle :
        (∑ x : Vec A, (if x = v then (-1 : ℤ) else 0) * (Shared.counts s p x : ℤ)) =
        -(Shared.counts s p v : ℤ) := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro x _ hxv; simp [hxv]
      · intro hv; exact (hv (mem_univ v)).elim
    rw [hsingle]
    have hlo := (box v).1
    omega
  | hi v =>
    simp only [BaseCut.toCgRow, CgRow.Holds]
    have hsingle :
        (∑ x : Vec A, (if x = v then (1 : ℤ) else 0) * (Shared.counts s p x : ℤ)) =
        (Shared.counts s p v : ℤ) := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro x _ hxv; simp [hxv]
      · intro hv; exact (hv (mem_univ v)).elim
    rw [hsingle]
    have hhi := (box v).2
    omega

/-- One Chvátal–Gomory derivation step: nonnegative integer multipliers `deps = [(idx, λ)]`
    and positive integer divisor `divisor > 0`. -/
structure CgStep where
  deps : List (ℕ × ℕ)
  divisor : ℕ
  pos : 0 < divisor

/-- Nonnegative linear combination of rows prior to dividing by `divisor`. -/
def cgComb (rows : List (CgRow A)) (deps : List (ℕ × ℕ)) : CgRow A :=
  { coeff := fun x =>
      (deps.map fun d => (d.2 : ℤ) * (rows.getD d.1 CgRow.zero).coeff x).sum
    rhs :=
      (deps.map fun d => (d.2 : ℤ) * (rows.getD d.1 CgRow.zero).rhs).sum }

/-- Apply one Chvátal–Gomory cut step using Euclidean floor division (`/ d` for `d > 0`). -/
def CgStep.apply (rows : List (CgRow A)) (st : CgStep) : CgRow A :=
  let comb := cgComb rows st.deps
  let d : ℤ := (st.divisor : ℤ)
  { coeff := fun x => comb.coeff x / d
    rhs := comb.rhs / d }

omit [Fintype B] [Fintype C] in
private lemma getD_holds {rows : List (CgRow A)} {m : Vec A → ℤ}
    (hbase : ∀ row ∈ rows, row.Holds m) (i : ℕ) :
    (rows.getD i CgRow.zero).Holds m := by
  simp only [List.getD]
  cases h : rows[i]? with
  | none => exact CgRow.zero_holds m
  | some row => exact hbase row (List.mem_of_getElem? h)

omit [Fintype B] [Fintype C] in
private lemma cgComb_holds {rows : List (CgRow A)} {m : Vec A → ℤ}
    (hbase : ∀ row ∈ rows, row.Holds m) (deps : List (ℕ × ℕ)) :
    (cgComb rows deps).Holds m := by
  induction deps with
  | nil =>
    simp [cgComb, CgRow.Holds]
  | cons d rest ih =>
    simp only [cgComb, CgRow.Holds, List.map_cons, List.sum_cons] at ih ⊢
    have hsplit :
        (∑ x : Vec A,
          ((d.2 : ℤ) * (rows.getD d.1 CgRow.zero).coeff x +
            (rest.map fun p => (p.2 : ℤ) * (rows.getD p.1 CgRow.zero).coeff x).sum) * m x) =
        (d.2 : ℤ) * (∑ x : Vec A, (rows.getD d.1 CgRow.zero).coeff x * m x) +
        (∑ x : Vec A,
          (rest.map fun p => (p.2 : ℤ) * (rows.getD p.1 CgRow.zero).coeff x).sum * m x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro x _
      ring
    rw [hsplit]
    have hd_holds : (rows.getD d.1 CgRow.zero).Holds m := getD_holds hbase d.1
    have hmul : (d.2 : ℤ) * (∑ x : Vec A, (rows.getD d.1 CgRow.zero).coeff x * m x) ≤
        (d.2 : ℤ) * (rows.getD d.1 CgRow.zero).rhs :=
      Int.mul_le_mul_of_nonneg_left hd_holds (Int.natCast_nonneg d.2)
    exact Int.add_le_add hmul ih

omit [Fintype B] [Fintype C] in
/-- **Soundness of a single Chvátal–Gomory cutting-plane step** via `Int.ediv_mul_le` and
    `Int.le_ediv_iff_mul_le`. -/
theorem cgStep_sound {rows : List (CgRow A)} {m : Vec A → ℤ}
    (hm : ∀ x : Vec A, 0 ≤ m x)
    (hbase : ∀ row ∈ rows, row.Holds m) (st : CgStep) :
    (st.apply rows).Holds m := by
  let comb := cgComb rows st.deps
  let d : ℤ := (st.divisor : ℤ)
  have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr st.pos
  have hd_ne : d ≠ 0 := Int.ne_of_gt hd_pos
  have hcomb : (∑ x : Vec A, comb.coeff x * m x) ≤ comb.rhs := cgComb_holds hbase st.deps
  have hmul_le : (∑ x : Vec A, (comb.coeff x / d) * m x) * d ≤ comb.rhs := by
    calc
      (∑ x : Vec A, (comb.coeff x / d) * m x) * d
          = ∑ x : Vec A, ((comb.coeff x / d) * d) * m x := by
            rw [Finset.sum_mul]
            apply sum_congr rfl
            intro x _
            ring
      _ ≤ ∑ x : Vec A, comb.coeff x * m x := by
            apply Finset.sum_le_sum
            intro x _
            exact Int.mul_le_mul_of_nonneg_right (Int.ediv_mul_le (comb.coeff x) hd_ne) (hm x)
      _ ≤ comb.rhs := hcomb
  show (∑ x : Vec A, (comb.coeff x / d) * m x) ≤ comb.rhs / d
  exact (Int.le_ediv_iff_mul_le hd_pos).mpr hmul_le

/-- Sequentially append derived CG cuts to the row table. -/
def evalCg (rows : List (CgRow A)) : List CgStep → List (CgRow A)
  | [] => rows
  | st :: rest => evalCg (rows ++ [st.apply rows]) rest

omit [Fintype B] [Fintype C] in
theorem evalCg_holds {rows : List (CgRow A)} {steps : List CgStep} {m : Vec A → ℤ}
    (hm : ∀ x : Vec A, 0 ≤ m x)
    (hbase : ∀ row ∈ rows, row.Holds m) :
    ∀ row ∈ evalCg rows steps, row.Holds m := by
  induction steps generalizing rows with
  | nil => exact hbase
  | cons st rest ih =>
    apply ih
    intro row hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hbase row h1
    · rw [List.mem_singleton.mp h2]
      exact cgStep_sound hm hbase st

/-- Complete `Leaf::CgProof` witness: base inequalities, CG derivation steps, and a
    final derived row `∑ A_x m_x ≤ B` with `∀ x, 0 ≤ A_x` and `B < 0`. -/
structure CgProof (T : TensorF2 A B C) (qf : SubspaceConflict.SubspaceQuotFamily A B C)
    (reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)) (r : ℕ)
    (lo hi : Vec A → ℕ) where
  base : List (BaseCut T qf reps r lo hi)
  steps : List CgStep
  final : CgRow A
  final_eq : (evalCg (base.map BaseCut.toCgRow) steps).getLast? = some final
  nonneg : ∀ x : Vec A, 0 ≤ final.coeff x
  neg_rhs : final.rhs < 0

/-- **Soundness of `Leaf::CgProof`**. -/
theorem cgProof_sound
    {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)} {r : ℕ}
    {lo hi : Vec A → ℕ}
    (validReps : ∀ p ∈ reps, SubspaceConflict.subQuotExclusion T qf p.2 p.1)
    (cg : CgProof T qf reps r lo hi)
    {s : Finset ℕ} {p : ℕ → Product A B C}
    (eq : expand s p = T) (cap_r : s.card ≤ r)
    (box : Shared.within lo hi (Shared.counts s p)) : False := by
  let m : Vec A → ℤ := fun x => (Shared.counts s p x : ℤ)
  have hm : ∀ x : Vec A, 0 ≤ m x := fun x => Int.natCast_nonneg _
  have hbase : ∀ row ∈ cg.base.map BaseCut.toCgRow, row.Holds m := by
    intro row hmem
    obtain ⟨cut, _, rfl⟩ := List.mem_map.mp hmem
    exact cut.holds validReps eq cap_r box
  have hfinal_mem : cg.final ∈ evalCg (cg.base.map BaseCut.toCgRow) cg.steps :=
    List.mem_of_getLast? cg.final_eq
  have hfinal_holds : (∑ x : Vec A, cg.final.coeff x * m x) ≤ cg.final.rhs :=
    evalCg_holds hm hbase cg.final hfinal_mem
  have hsum_nonneg : (0 : ℤ) ≤ ∑ x : Vec A, cg.final.coeff x * m x :=
    Finset.sum_nonneg fun x _ => Int.mul_nonneg (cg.nonneg x) (hm x)
  have hneg := cg.neg_rhs
  omega

/-! ### Stage 2: Generalized Hyperedge / CG Refutation Tree & Root -/

/-- Branch-and-bound refutation tree maintaining `(lo, hi)` multiplicity boxes, with
    sound hyperedge capacity propagation, general `m(v) ≤ k` vs `m(v) ≥ k + 1` branching,
    `HyperedgeCover` leaves, and `CgProof` leaves. -/
inductive HyperedgeTree {D E : Type} [Fintype D] [Fintype E]
    (T : TensorF2 A B C) (qf : SubspaceConflict.SubspaceQuotFamily A B C)
    (reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)) (r : ℕ) (φ : Block.Map A D E) :
    (Vec A → ℕ) → (Vec A → ℕ) → Prop where
  | infeasibleTotal {lo hi : Vec A → ℕ} (h : r < ∑ x : Vec A, lo x) :
      HyperedgeTree T qf reps r φ lo hi
  | infeasibleBox {lo hi : Vec A → ℕ} (x : Vec A) (h : hi x < lo x) :
      HyperedgeTree T qf reps r φ lo hi
  | infeasibleSubspace {lo hi : Vec A → ℕ}
      (b : SubspaceConflict.SubspaceBound A B C T qf reps)
      (h : r < (∑ x : Vec A, if x ∈ b.S then lo x else 0) + (b.cap + 1)) :
      HyperedgeTree T qf reps r φ lo hi
  | propagate {lo hi hi' : Vec A → ℕ}
      (hprop : Propagated T qf reps r lo hi hi')
      (next : HyperedgeTree T qf reps r φ lo hi') :
      HyperedgeTree T qf reps r φ lo hi
  | branch {lo hi : Vec A → ℕ} (v : Vec A) (k : ℕ)
      (left : HyperedgeTree T qf reps r φ lo (Function.update hi v (min (hi v) k)))
      (right : HyperedgeTree T qf reps r φ (Function.update lo v (max (lo v) (k + 1))) hi) :
      HyperedgeTree T qf reps r φ lo hi
  | hyperedgeCover {lo hi : Vec A → ℕ}
      (cov : HyperedgeCover T qf reps r φ lo hi) :
      HyperedgeTree T qf reps r φ lo hi
  | cgProof {lo hi : Vec A → ℕ}
      (cg : CgProof T qf reps r lo hi) :
      HyperedgeTree T qf reps r φ lo hi

/-- **Soundness of `HyperedgeTree`** by structural induction. -/
theorem hyperedgeTree_sound {D E : Type} [Fintype D] [Fintype E]
    {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)} {r : ℕ} {φ : Block.Map A D E}
    (validReps : ∀ p ∈ reps, SubspaceConflict.subQuotExclusion T qf p.2 p.1)
    {lo hi : Vec A → ℕ} (tree : HyperedgeTree T qf reps r φ lo hi)
    {s : Finset ℕ} {p : ℕ → Product A B C}
    (eq : expand s p = T) (cap_r : s.card ≤ r)
    (box : Shared.within lo hi (Shared.counts s p)) : False := by
  induction tree with
  | @infeasibleTotal lo hi h =>
    have hlo_le : ∑ x : Vec A, lo x ≤ ∑ x : Vec A, Shared.counts s p x :=
      sum_le_sum fun x _ => (box x).1
    have hlen : ∑ x : Vec A, Shared.counts s p x ≤ r := by
      have hreg := Shared.regroup s p (fun _ => 1)
      simpa using hreg.symm.le.trans (by simpa using cap_r)
    omega
  | @infeasibleBox lo hi x h =>
    have hx := box x
    omega
  | @infeasibleSubspace lo hi b h =>
    have hlo_le :
        (∑ x : Vec A, if x ∈ b.S then lo x else 0) ≤
        (∑ x : Vec A, if x ∈ b.S then Shared.counts s p x else 0) := by
      apply sum_le_sum
      intro x _
      split_ifs
      · exact (box x).1
      · exact le_rfl
    have hsum := b.sum_mem_le validReps eq cap_r
    omega
  | @propagate lo hi hi' hprop _ ih =>
    exact ih (hprop.sound validReps eq cap_r box)
  | @branch lo hi v k _ _ ih_left ih_right =>
    by_cases hle : Shared.counts s p v ≤ k
    · apply ih_left
      intro y
      by_cases hyv : y = v
      · subst hyv
        refine ⟨(box y).1, ?_⟩
        simp only [Function.update_self]
        exact le_min (box y).2 hle
      · simpa [hyv] using box y
    · have hgt : k + 1 ≤ Shared.counts s p v := Nat.lt_of_not_ge hle
      apply ih_right
      intro y
      by_cases hyv : y = v
      · subst hyv
        refine ⟨?_, (box y).2⟩
        simp only [Function.update_self]
        exact max_le (box y).1 hgt
      · simpa [hyv] using box y
  | @hyperedgeCover lo hi cov =>
    exact hyperedgeCover_sound validReps cov eq cap_r box
  | @cgProof lo hi cg =>
    exact cgProof_sound validReps cg eq cap_r box

/-- Root wrapper: either `Direct` (a single tree at `lo = 0`) or `OrbitSymmetry`
    (covering all active `H_φ` vectors with `hi x > 0` by symmetry orbits of `vReps`). -/
inductive Root {D E : Type} [Fintype D] [Fintype E]
    (T : TensorF2 A B C) (qf : SubspaceConflict.SubspaceQuotFamily A B C)
    (reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)) (r : ℕ) (φ : Block.Map A D E)
    (hi : Vec A → ℕ) : Prop where
  | direct (tree : HyperedgeTree T qf reps r φ (fun _ => 0) hi) :
      Root T qf reps r φ hi
  | orbitSymmetry
      (hF : r < (Block.flat T φ).rank)
      (vReps : Set (Vec A))
      (vReps_nz : ∀ v ∈ vReps, v ≠ 0)
      (cover : ∀ x ∈ SubspaceConflict.highCost φ, 0 < hi x → VecReachable T vReps x)
      (subtrees : ∀ v ∈ vReps,
        HyperedgeTree T qf reps r φ (Function.update (fun _ => 0) v 1) hi) :
      Root T qf reps r φ hi

/-- **Soundness of `Root` (including `OrbitSymmetry` root reduction)**. -/
theorem root_sound {D E : Type} [Fintype D] [Fintype E]
    {T : TensorF2 A B C} {qf : SubspaceConflict.SubspaceQuotFamily A B C}
    {reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)} {r : ℕ} {φ : Block.Map A D E}
    {hi : Vec A → ℕ}
    (validReps : ∀ p ∈ reps, SubspaceConflict.subQuotExclusion T qf p.2 p.1)
    (hhi : validUpper T qf reps r hi)
    (root : Root T qf reps r φ hi) : Exclusion T r := by
  rintro ⟨s, p, cap_r, heq⟩
  let s₀ := stripZeroX s p
  have eq₀ : expand s₀ p = T := (expand_stripZeroX s p).trans heq.symm
  have cap₀ : s₀.card ≤ r := (stripZeroX_card_le s p).trans cap_r
  have hzero₀ : Shared.counts s₀ p 0 = 0 := counts_stripZeroX_zero s p
  have box₀ : Shared.within (fun _ => 0) hi (Shared.counts s₀ p) :=
    initial_box_nonzero validReps hhi eq₀ cap₀ hzero₀
  cases root with
  | direct tree =>
    exact hyperedgeTree_sound validReps tree eq₀ cap₀ box₀
  | orbitSymmetry hF vReps vReps_nz cover subtrees =>
    have hsurp := SubspaceConflict.block_surplus (p := p) φ cap₀
    rw [eq₀] at hsurp
    have hpos_sum : 0 < ∑ x ∈ SubspaceConflict.highCost φ,
        Shared.counts s₀ p x * SubspaceConflict.excess φ x := by omega
    have hex : ∃ x ∈ SubspaceConflict.highCost φ, 0 < Shared.counts s₀ p x := by
      by_contra hnone
      have h0 : ∑ x ∈ SubspaceConflict.highCost φ,
          Shared.counts s₀ p x * SubspaceConflict.excess φ x = 0 := by
        apply sum_eq_zero
        intro x hx
        have hcx0 : Shared.counts s₀ p x = 0 := by
          by_contra hne
          exact hnone ⟨x, hx, Nat.pos_of_ne_zero hne⟩
        simp [hcx0]
      omega
    obtain ⟨x, hxH, hcx_pos⟩ := hex
    have hhi_pos : 0 < hi x := Nat.lt_of_lt_of_le hcx_pos (box₀ x).2
    have hreach : VecReachable T vReps x := cover x hxH hhi_pos
    obtain ⟨v₀, hv₀, p₁, eq₁, hpos₁⟩ := hreach.transport_decomp eq₀ hcx_pos
    let s₂ := stripZeroX s₀ p₁
    have eq₂ : expand s₂ p₁ = T := (expand_stripZeroX s₀ p₁).trans eq₁
    have cap₂ : s₂.card ≤ r := (stripZeroX_card_le s₀ p₁).trans cap₀
    have hzero₂ : Shared.counts s₂ p₁ 0 = 0 := counts_stripZeroX_zero s₀ p₁
    have box₂_raw : Shared.within (fun _ => 0) hi (Shared.counts s₂ p₁) :=
      initial_box_nonzero validReps hhi eq₂ cap₂ hzero₂
    have hpos₂ : 1 ≤ Shared.counts s₂ p₁ v₀ := by
      rw [counts_stripZeroX_ne_zero s₀ p₁ (vReps_nz v₀ hv₀)]
      exact hpos₁
    have box₂ : Shared.within (Function.update (fun _ => 0) v₀ 1) hi (Shared.counts s₂ p₁) := by
      intro y
      refine ⟨?_, (box₂_raw y).2⟩
      by_cases hyv : y = v₀
      · subst hyv
        simpa using hpos₂
      · simp [hyv]
    exact hyperedgeTree_sound validReps (subtrees v₀ hv₀) eq₂ cap₂ box₂

/-! ### Complete `HyperedgeConflict` Evidence & Main Soundness Theorem -/

/-- Complete zero-trust evidence for `HyperedgeConflict` (SDT v2 Opcode 38) on mode `A`. -/
structure Evidence (T : TensorF2 A B C) (r : ℕ) where
  qf : SubspaceConflict.SubspaceQuotFamily A B C
  reps : Set (SubspaceConflict.SubspaceDir A B C × ℕ)
  validReps : ∀ p ∈ reps, SubspaceConflict.subQuotExclusion T qf p.2 p.1
  hi : Vec A → ℕ
  validHi : validUpper T qf reps r hi
  D : Type
  E : Type
  [instD : Fintype D]
  [instE : Fintype E]
  φ : Block.Map A D E
  root : @Root A B C _ _ _ D E instD instE T qf reps r φ hi

/-- **Main Soundness Theorem for `HyperedgeConflict` (SDT v2 Opcode 38)**. -/
theorem sound {T : TensorF2 A B C} {r : ℕ} (e : Evidence T r) : Exclusion T r := by
  let _ := e.instD
  let _ := e.instE
  exact root_sound e.validReps e.validHi e.root

end Sudriter.HyperedgeConflict
