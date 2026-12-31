module
public import SuDriTeR.Core
@[expose] public section
noncomputable section
namespace SuDriTeR
open Finset Module Submodule
variable {A B C : Type}

def slices (T : TensorF2 A B C) : Submodule K (MatrixF2 A B) :=
  span K (Set.range fun k => fun i j => T i j k)

def products (p : ℕ → Product A B C) (i : ℕ) := simple (p i).x (p i).y

theorem slices_le (s : Finset ℕ) (p : ℕ → Product A B C) :
    slices (expand s p) ≤ familySpan s (products p) := by
  apply span_le.mpr
  rintro _ ⟨k,rfl⟩
  have E : (fun i j => expand s p i j k) = ∑ n ∈ s, (p n).z k • products p n := by
    funext i j
    simp [expand, products, simple, mul_comm]
  change (fun i j => expand s p i j k) ∈ familySpan s (products p)
  rw [E]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (subset_span (Set.mem_image_of_mem _ hi))

theorem concision [Fintype A] [Fintype B] {T : TensorF2 A B C} {r : ℕ}
    (h : r < finrank K (slices T)) : Exclusion T r := by
  rintro ⟨s,p,hs,rfl⟩
  exact h.not_ge ((Submodule.finrank_mono (slices_le s p)).trans
    ((familyBound s _).trans hs))

theorem swapLast {F : Type} [Field F] {T : Tensor F A B C} {r : ℕ}
    (h : Fits T r) : Fits (fun i k j => T i j k) r := by
  obtain ⟨s,p,w,rfl⟩ := h
  refine ⟨s,fun i => ⟨(p i).x,(p i).z,(p i).y⟩, w, ?_⟩
  funext i k j
  simp [expand, mul_right_comm]
theorem reverseAxes {F : Type} [Field F] {T : Tensor F A B C} {r : ℕ}
    (h : Fits T r) : Fits (fun k j i => T i j k) r := by
  obtain ⟨s,p,w,rfl⟩ := h
  refine ⟨s,fun i => ⟨(p i).z,(p i).y,(p i).x⟩, w, ?_⟩
  funext k j i
  simp [expand, mul_comm, mul_assoc]
end SuDriTeR
