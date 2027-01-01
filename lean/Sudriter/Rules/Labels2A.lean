module
public import Sudriter.Rules.Weights1C
@[expose] public section
namespace Sudriter
open Finset Module Submodule
variable {V ι κ : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Every unfinished chamber has an occupied label outside its current span. -/
theorem exterior (W : Set V) (S H : Submodule K V)
    (small : finrank K H < finrank K (span K W)) (inside : S ≤ H) :
    ∃ x ∈ W, S.mkQ x ∉ H.map S.mkQ := by
  by_contra! h
  apply small.not_ge
  apply finrank_mono
  apply span_le.mpr
  intro x hx
  obtain ⟨y,hy,eq⟩ := h x hx
  have E := inside ((Submodule.Quotient.eq S).mp eq.symm)
  simpa using H.add_mem E hy

/-- A fixed order suffices for a complete split, even in the presence of ties. -/
theorem labelCut (P : Prop) (s : Finset ι) (activeLabel : ι → Prop) (order : ι → ℕ)
    (coverage : P → ∃ x ∈ s, activeLabel x)
    (children : ∀ i ∈ s, P → activeLabel i →
      (∀ j ∈ s, activeLabel j → order i ≤ order j) → False) : ¬P := by
  classical
  intro p
  obtain ⟨x,hx,h⟩ := coverage p
  obtain ⟨i,hi,first⟩ := exists_min_image (s.filter activeLabel) order
    ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
  exact children i (mem_filter.mp hi).1 p (mem_filter.mp hi).2
    (fun j hj aj => first j (mem_filter.mpr ⟨hj,aj⟩))

/-- Every completion of dimension greater than the current chamber has
    a least exterior label in the finite table. The indexed products may
    be any spanning family, including a compressed one. -/
theorem firstExterior (W : Set V) (S H : Submodule K V)
    (small : finrank K H < finrank K (span K W)) (inside : S ≤ H)
    (s : Finset ι) (key : ι → V ⧸ S) (order : ι → ℕ)
    (index : ∀ x ∈ W, S.mkQ x ≠ 0 → ∃ i ∈ s, key i = S.mkQ x) :
    ∃ i ∈ s, key i ∈ (span K W).map S.mkQ ∧ key i ∉ H.map S.mkQ ∧
      ∀ j ∈ s, key j ∈ (span K W).map S.mkQ → key j ∉ H.map S.mkQ →
        order i ≤ order j := by
  classical
  let live := fun i => key i ∈ (span K W).map S.mkQ ∧ key i ∉ H.map S.mkQ
  obtain ⟨x,hx,out⟩ := exterior W S H small inside
  have nz : S.mkQ x ≠ 0 := by
    intro eq
    apply out
    rw [eq]
    exact (H.map S.mkQ).zero_mem
  obtain ⟨i,hi,eq⟩ := index x hx nz
  have ok : live i := by
    unfold live
    rw [eq]
    exact ⟨⟨x,subset_span hx,rfl⟩,out⟩
  obtain ⟨m,hm,least⟩ := exists_min_image (s.filter live) order
    ⟨i,mem_filter.mpr ⟨hi,ok⟩⟩
  obtain ⟨hs,hu,ho⟩ := mem_filter.mp hm
  exact ⟨m,hs,hu,ho,fun j hj h o => least j (mem_filter.mpr ⟨hj,h,o⟩)⟩

omit [FiniteDimensional K V] in
/-- The order check for an earlier occupied element of the new affine half. -/
theorem earlierNeighbor (H U : Submodule K V) (inside : H ≤ U)
    (x h : V) (hx : x ∈ U) (out : x ∉ H) (hh : h ∈ H) :
    x + h ∈ U ∧ x + h ∉ H := by
  refine ⟨U.add_mem hx (inside hh),fun he => out ?_⟩
  simpa using H.sub_mem he hh

/-- The affine budget counts a free unit per exterior point and charges the
    remaining dimensions to a bounded number of cosets. -/
theorem labels2A [DecidableEq κ] (W : Set V) (base : Submodule K V)
    (s : Finset ι) (pieces : ι → Submodule K V) (bucket : ι → κ) (bins : Finset κ)
    (cover : ∀ w ∈ W, w ∈ base ∨ ∃ i ∈ s, w ∈ base ⊔ pieces i)
    (maps : ∀ i ∈ s, bucket i ∈ bins) (mass : κ → ℕ)
    (bound : ∀ j ∈ bins,
      (∑ i ∈ s with bucket i = j, (finrank K (pieces i) - 1)) ≤ mass j) :
    finrank K (span K W) ≤ finrank K base + s.card + ∑ j ∈ bins, mass j := by
  have excess := sum_le_sum bound
  rw [sum_fiberwise_of_maps_to maps] at excess
  have le : (∑ i ∈ s, finrank K (pieces i)) ≤
      ∑ i ∈ s, (1 + (finrank K (pieces i) - 1)) := sum_le_sum fun i _ => by omega
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at le
  have b := classMass W base s pieces cover
  omega

theorem affineCount (H U : Submodule K V) (le : H ≤ U)
    [Fintype (U.map H.mkQ)] :
    Fintype.card (U.map H.mkQ) * 2 ^ finrank K H = 2 ^ finrank K U := by
  rw [binaryLabelCount H U le,← pow_add,Nat.sub_add_cancel (finrank_mono le)]
end Sudriter
