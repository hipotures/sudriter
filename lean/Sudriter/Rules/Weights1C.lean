module
public import Sudriter.Rules.SpanCut
@[expose] public section
namespace Sudriter
open Finset Module Submodule
variable {V ι : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The base must already include every occupied interior class. -/
theorem classMass (W : Set V) (base : Submodule K V) (s : Finset ι) (pieces : ι → Submodule K V)
    (cover : ∀ w ∈ W, w ∈ base ∨ ∃ i ∈ s, w ∈ pieces i) :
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
      · exact Or.inl (mem_sup_right h)
      exact Or.inr ⟨i,hs,h⟩)
    rw [sum_insert hx]
    have := finrank_add_le_finrank_add_finrank base (pieces x)
    omega

/-- Descending order bounds any subsequence by the prefix of equal length. -/
theorem sortedMass (w : ℕ → ℕ) (desc : Antitone w) (pick : ℕ → ℕ)
    (inc : StrictMono pick) (n : ℕ) :
    ∑ i ∈ range n, w (pick i) ≤ ∑ i ∈ range n, w i :=
  sum_le_sum fun i _ => desc (inc.id_le i)
end Sudriter
