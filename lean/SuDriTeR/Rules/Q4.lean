module
public import SuDriTeR.Rules.Labels2A
@[expose] public section
namespace SuDriTeR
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
end SuDriTeR
