module
public import Sudriter.Core
@[expose] public section
namespace Sudriter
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

/-- In the pivot chart the quotient rows are eᵢ − xᵢ eₚ. Equality there
    leaves a single kernel slice. Factoring its pivot row gives a parent
    model with the stated cap for any choice of the lifted factors. -/
theorem liftPivot (T : TensorF2 A B C) (r : ℕ) (pivot : A) (x : Vec A)
    (unit : x pivot = 1) (s u : Finset ℕ) (p : ℕ → Product A B C)
    (disjoint : Disjoint s u) (size : s.card + u.card ≤ r)
    (projected : ∀ i, i ≠ pivot → ∀ j k,
      T i j k - x i * T pivot j k = expand s p i j k - x i * expand s p pivot j k)
    (kernel : ∀ n ∈ u, (p n).x = x)
    (slice : ∀ j k, T pivot j k - expand s p pivot j k =
      ∑ n ∈ u, (p n).y j * (p n).z k) : Fits T r := by
  have residual : T - expand s p = expand u p := by
    funext i j k
    change T i j k - expand s p i j k = _
    have row : T i j k - x i * T pivot j k =
        expand s p i j k - x i * expand s p pivot j k := by
      by_cases h : i = pivot
      · subst i
        simp [unit]
      · exact projected i h j k
    calc
      _ = (T i j k - x i * T pivot j k) -
          (expand s p i j k - x i * expand s p pivot j k) +
          x i * (T pivot j k - expand s p pivot j k) := by ring
      _ = x i * (T pivot j k - expand s p pivot j k) := by rw [row,sub_self,zero_add]
      _ = expand u p i j k := by
        rw [slice j k, mul_sum]
        unfold expand
        apply sum_congr rfl
        intro n hn
        rw [kernel n hn, mul_assoc]
  obtain ⟨w,q,b,e⟩ := liftResidual T s u p disjoint residual
  exact ⟨w,q,b.trans size,e⟩
end Sudriter
