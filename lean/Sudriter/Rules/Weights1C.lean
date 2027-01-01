module
public import Sudriter.Rules.SpanCut
@[expose] public section
namespace Sudriter
open Finset Module Submodule
variable {V ι : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- The class table keeps a representative and those products whose
    differences increase the basis modulo the zero class. -/
theorem compressedSpan (base : Submodule K V) (original kept : Set V)
    (sub : kept ⊆ original) (rep : V) (saved : rep ∈ kept)
    (differences : ∀ x ∈ original, x - rep ∈ base ⊔ span K kept) :
    base ⊔ span K original = base ⊔ span K kept := by
  apply le_antisymm
  · refine sup_le le_sup_left (span_le.mpr ?_)
    intro x hx
    have h : rep ∈ base ⊔ span K kept := mem_sup_right (subset_span saved)
    simpa using (base ⊔ span K kept).add_mem (differences x hx) h
  · exact sup_le le_sup_left ((span_mono sub).trans le_sup_right)

/-- A compressed class contributes only its stored generators. The
    remainder of each product can already belong to the base. -/
theorem classMass (W : Set V) (base : Submodule K V) (s : Finset ι) (pieces : ι → Submodule K V)
    (cover : ∀ w ∈ W, w ∈ base ∨ ∃ i ∈ s, w ∈ base ⊔ pieces i) :
    finrank K (span K W) ≤ finrank K base + ∑ i ∈ s, finrank K (pieces i) := by
  classical
  induction s using Finset.induction_on generalizing base with
  | empty =>
    simp only [sum_empty,add_zero]
    apply finrank_mono
    apply span_le.mpr
    intro w hw
    simpa using cover w hw
  | @insert x s hx ih =>
    have le := ih (base ⊔ pieces x) (by
      intro w hw
      rcases cover w hw with h | ⟨i,hi,h⟩
      · exact Or.inl (mem_sup_left h)
      rcases mem_insert.mp hi with rfl | hs
      · exact Or.inl h
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp h
      exact Or.inr ⟨i,hs,mem_sup.mpr ⟨u,mem_sup_left hu,v,hv,rfl⟩⟩)
    rw [sum_insert hx]
    have := finrank_add_le_finrank_add_finrank base (pieces x)
    omega

/-- Descending order bounds any subsequence by the prefix of equal length. -/
theorem sortedMass (w : ℕ → ℕ) (desc : Antitone w) (pick : ℕ → ℕ)
    (inc : StrictMono pick) (n : ℕ) :
    ∑ i ∈ range n, w (pick i) ≤ ∑ i ∈ range n, w i :=
  sum_le_sum fun i _ => desc (inc.id_le i)

/-- A sorted prefix bound rules out a completion by any increasing
    subsequence of occupied classes of the prescribed length. -/
theorem prefixCut (W : Set V) (base : Submodule K V) (pieces : ℕ → Submodule K V)
    (w pick : ℕ → ℕ) (desc : Antitone w) (inc : StrictMono pick) (n r : ℕ)
    (cover : ∀ x ∈ W, x ∈ base ∨ ∃ i ∈ range n, x ∈ base ⊔ pieces (pick i))
    (bound : ∀ i ∈ range n, finrank K (pieces (pick i)) ≤ w (pick i))
    (gap : finrank K base + ∑ i ∈ range n, w i < r) :
    finrank K (span K W) < r := by
  have paid := (sum_le_sum bound).trans (sortedMass w desc pick inc n)
  exact lt_of_le_of_lt ((classMass W base (range n) (fun i => pieces (pick i)) cover).trans
    (Nat.add_le_add le_rfl paid)) gap
end Sudriter
