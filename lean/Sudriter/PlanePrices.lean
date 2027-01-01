module
public import Sudriter.PlaneProjection
@[expose] public section
noncomputable section
namespace Sudriter.Plane
open Higher Finset Module Submodule
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

structure Offer (A : Type) where
  x : Vec A
  y : Vec A
  cost : ℕ
  need : ℕ

def visible (a : Offer A) (v : Vec A) := dot a.x v ≠ 0 ∨ dot a.y v ≠ 0

def load (s : Positions) (a : ℕ → Offer A) (v : Vec A) :=
  ∑ j ∈ s, if visible (a j) v then (a j).cost else 0

/-- A nonzero contraction forces a visible position. Its factor can
be any v seen by that mask. Each v gets a separate integer comparison. -/
structure Evidence (T : TensorF2 A B C) (r : ℕ) where
  h : Vec A
  force : 0 < finrank K (side T h)
  prices : ∀ v, dot h v ≠ 0 → ∃ (s : Positions) (a : ℕ → Offer A) (m : ℕ),
    (∀ j ∈ s, bound T (a j).x (a j).y (a j).need) ∧
    (∀ w, load s a w ≤ m) ∧
    load s a v + (r-1)*m < ∑ j ∈ s, (a j).cost * (a j).need

theorem sound {T : TensorF2 A B C} {r : ℕ} (a : Evidence T r) : Exclusion T r := by
  rintro ⟨s,p,hs,rfl⟩
  have pos := lt_of_lt_of_le a.force (contraction s p a.h)
  obtain ⟨i,hi⟩ := card_pos.mp pos
  obtain ⟨ins,odd⟩ := mem_filter.mp hi
  obtain ⟨J,c,m,proof,cap,strict⟩ := a.prices (p i).x odd
  let f := fun j k => if visible (c j) (p k).x then (c j).cost else 0
  have per (j) (hj : j ∈ J) : (c j).cost * (c j).need ≤ ∑ k ∈ s, f j k := by
    have e : active s p (c j).x ∪ active s p (c j).y =
        s.filter fun k => visible (c j) (p k).x := by
      ext k
      rw [mem_union,mem_filter]
      simp only [active,mem_filter,visible]
      tauto
    have need := unionBound s p _ _ (proof j hj)
    rw [e] at need
    unfold f
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_right _ need
  have h := sum_le_sum per
  rw [sum_comm] at h
  apply strict.not_ge
  refine h.trans ?_
  change ∑ k ∈ s, load J c (p k).x ≤ _
  rw [← add_sum_erase _ _ ins]
  apply Nat.add_le_add_left
  apply le_trans (sum_le_card_nsmul _ _ m (fun k _ => cap (p k).x))
  rw [smul_eq_mul,card_erase_of_mem ins]
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hs 1)

end Sudriter.Plane
