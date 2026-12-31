module
public import Sudriter.Rules.Contraction
@[expose] public section
noncomputable section
namespace Sudriter
open Finset Module Submodule
variable {A B C : Type} [Fintype A] [Fintype B]

theorem tightMember (s : Finset ℕ) (p : ℕ → Product A B C) (h : Vec A)
    (tight : (active s p h).card ≤ finrank K (colSpan (Contraction (expand s p) h)))
    {i : ℕ} (hi : i ∈ active s p h) : (p i).y ∈ colSpan (Contraction (expand s p) h) := by
  rw [Submodule.eq_of_le_of_finrank_le (contracted_le s p h) ((familyBound _ _).trans tight)]
  exact subset_span (Set.mem_image_of_mem _ hi)

theorem tightConflict (s : Finset ℕ) (p : ℕ → Product A B C) (h : Vec A) (g : Vec B)
    (tight : (active s p h).card ≤ finrank K (colSpan (Contraction (expand s p) h)))
    (none : ∀ i ∈ s, (p i).y ∈ colSpan (Contraction (expand s p) h) → dot g (p i).y = 0)
    (k : C) : dot g (fun j => Contraction (expand s p) h j k) = 0 := by
  unfold dot
  simp only [contract_sum,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have E := none i (mem_filter.mp hi).1 (tightMember s p h tight hi)
  have he : (∑ j, g j * (dot h (p i).x * (p i).y j * (p i).z k)) =
      dot h (p i).x * dot g (p i).y * (p i).z k := by
    simp [dot,mul_sum,mul_assoc,mul_left_comm,mul_comm]
  rw [he,E,mul_zero,zero_mul]
end Sudriter
