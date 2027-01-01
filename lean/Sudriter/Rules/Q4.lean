module
public import Sudriter.Rules.Labels2A
@[expose] public section
namespace Sudriter
open Finset Module Submodule
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- At gap four a partition has fifteen nonzero points. No assumption on
    the length of the initial (unextended) cover enters this count. -/
theorem q4 (S U : Submodule K V) (le : S ≤ U) (gap : finrank K U = finrank K S + 4)
    [Fintype (U.map S.mkQ)] [DecidableEq (U.map S.mkQ)] :
    (univ.erase (0 : U.map S.mkQ)).card = 15 := by
  have e := card_erase_add_one (mem_univ (0 : U.map S.mkQ))
  rw [card_univ,binaryLabelCount S U le,gap,Nat.add_sub_cancel_left] at e
  omega

theorem q4Cut [Finite V] (S D : Submodule K V) (W : Set V) (incl : S ≤ span K W)
    (gap : finrank K (span K W) = finrank K S + 4)
    (zero : ∀ x ∈ W, x ∈ S → x ∈ D)
    (diff : ∀ x ∈ W, ∀ y ∈ W, x-y ∈ S → x-y ∈ D) :
    finrank K (span K W) ≤ finrank K D + 15 := by
  have e := spanCut S D W incl zero diff
  rw [gap,Nat.add_sub_cancel_left] at e
  omega

/-- In a gap-four chamber every occupied exterior label can be charged
    once against the first fifteen weights, even after class compression. -/
theorem q4Mass (S base : Submodule K V) (W : Set V) (incl : S ≤ span K W)
    (gap : finrank K (span K W) = finrank K S + 4)
    [Fintype ((span K W).map S.mkQ)] [DecidableEq ((span K W).map S.mkQ)]
    (n : ℕ) (label : ℕ → (span K W).map S.mkQ)
    (nz : ∀ i ∈ range n, label i ≠ 0) (inj : Set.InjOn label ↑(range n))
    (pieces : ℕ → Submodule K V) (w pick : ℕ → ℕ) (desc : Antitone w) (inc : StrictMono pick)
    (cover : ∀ x ∈ W, x ∈ base ∨ ∃ i ∈ range n, x ∈ base ⊔ pieces (pick i))
    (bound : ∀ i ∈ range n, finrank K (pieces (pick i)) ≤ w (pick i)) :
    finrank K (span K W) ≤ finrank K base + ∑ i ∈ range 15, w i := by
  have size : (range n).card ≤ (univ.erase (0 : (span K W).map S.mkQ)).card := by
    apply card_le_card_of_injOn label
    · intro i hi
      exact mem_erase.mpr ⟨nz i hi,mem_univ _⟩
    · exact inj
  rw [card_range,q4 S (span K W) incl gap] at size
  have le : ∑ i ∈ range n, w i ≤ ∑ i ∈ range 15, w i :=
    sum_le_sum_of_subset (range_mono size)
  by_contra! h
  exact (lt_irrefl _) (prefixCut W base pieces w pick desc inc n _ cover bound
    (lt_of_le_of_lt (Nat.add_le_add le_rfl le) h))
end Sudriter
