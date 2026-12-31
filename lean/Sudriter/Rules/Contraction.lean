module
public import Sudriter.Core
@[expose] public section
noncomputable section
namespace Sudriter
open Finset Module Submodule
variable {A B C : Type} [Fintype A]

def active (s : Finset ℕ) (p : ℕ → Product A B C) (h : Vec A) :=
  s.filter (fun n => dot h (p n).x ≠ 0)

theorem contract_sum (s : Finset ℕ) (p : ℕ → Product A B C) (h : Vec A) (j : B) (k : C) :
    Contraction (expand s p) h j k =
      ∑ n ∈ active s p h, dot h (p n).x * (p n).y j * (p n).z k := by
  simp only [Contraction, expand, mul_sum]
  rw [sum_comm]
  unfold active
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  have E : (∑ i, h i * ((p n).x i * (p n).y j * (p n).z k)) =
      dot h (p n).x * (p n).y j * (p n).z k := by
    simp [dot,sum_mul,mul_assoc]
  rw [E]
  by_cases e : dot h (p n).x = 0 <;> simp [e]

theorem contracted_le (s : Finset ℕ) (p : ℕ → Product A B C) (h : Vec A) :
    colSpan (Contraction (expand s p) h) ≤ familySpan (active s p h) (fun n => (p n).y) := by
  apply span_le.mpr
  rintro _ ⟨k,rfl⟩
  have E : (fun j => Contraction (expand s p) h j k) =
      ∑ n ∈ active s p h, (dot h (p n).x * (p n).z k) • (p n).y := by
    funext j
    simp [contract_sum,mul_comm,mul_left_comm,mul_assoc]
  change (fun j => Contraction (expand s p) h j k) ∈ familySpan (active s p h) (fun n => (p n).y)
  rw [E]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (subset_span (Set.mem_image_of_mem _ hi))

theorem contraction [Fintype B] (s : Finset ℕ) (p : ℕ → Product A B C) (h : Vec A) :
    finrank K (colSpan (Contraction (expand s p) h)) ≤ (active s p h).card :=
  (Submodule.finrank_mono (contracted_le s p h)).trans (familyBound _ _)
end Sudriter
