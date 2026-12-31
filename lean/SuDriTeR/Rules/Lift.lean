module
public import SuDriTeR.Core
@[expose] public section
namespace SuDriTeR
open Finset
variable {A B C : Type}

theorem liftResidual (T : TensorF2 A B C) (s u : Finset ℕ) (p : ℕ → Product A B C)
    (disjoint : Disjoint s u)
    (residual : T - expand s p = expand u p) :
    Fits T (s.card + u.card) := by
  refine ⟨s ∪ u,p,le_of_eq (card_union_of_disjoint disjoint),?_⟩
  rw [sub_eq_iff_eq_add.mp residual]
  funext i j k
  simp [expand,sum_union disjoint,add_comm]
end SuDriTeR
