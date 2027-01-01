module
public import Sudriter.InnerInverse
@[expose] public section
noncomputable section
namespace Sudriter.Inverse
open Finset
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

structure Test (A : Type) where
  x : Vec A
  y : Vec A
  z : Vec A

def compatible (T : TensorF2 A B C) (e : Test A) :=
  ∃ G H L : Matrix C B K, G + H + L = 0 ∧
    (let X := slice T e.x; X*G*X = X) ∧ (let Y := slice T e.y; Y*H*Y = Y) ∧
    (let Z := slice T e.z; Z*L*Z = Z)

def demand (T : TensorF2 A B C) (e : Test A) :=
  (slice T e.x).rank + (slice T e.y).rank + (slice T e.z).rank

def hit (v h : Vec A) : ℕ := if dot h v ≠ 0 then 1 else 0
def load (e : Test A) (v : Vec A) := min 2 (hit v e.x + hit v e.y + hit v e.z)

theorem localBound (s : Finset ℕ) (p : ℕ → Product A B C) (e : Test A)
    (ok : compatible (expand s p) e) :
    demand (expand s p) e ≤ ∑ i ∈ s, load e (p i).x := by
  obtain ⟨G,H,L,rel,a,b,c⟩ := ok
  let all := fun i => dot e.x (p i).x ≠ 0 ∧ dot e.y (p i).x ≠ 0 ∧ dot e.z (p i).x ≠ 0
  let J := s.filter all
  have eq : J.card + (∑ i ∈ s, load e (p i).x) =
      (active s p e.x).card + (active s p e.y).card + (active s p e.z).card := by
    simp only [active,J,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold all load hit
    by_cases hx : dot e.x (p i).x = 0 <;> by_cases hy : dot e.y (p i).x = 0 <;>
      by_cases hz : dot e.z (p i).x = 0 <;> simp [hx,hy,hz]
  have r := three s J p e.x e.y e.z G H L rel
    (fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩)
    (fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2.1⟩)
    (fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2.2⟩) a b c
  rw [← eq] at r
  exact Nat.le_of_add_le_add_left r

structure Evidence (T : TensorF2 A B C) (r : ℕ) where
  rows : Finset ℕ
  tests : ℕ → Test A
  price : ℕ → ℕ
  peak : ℕ
  valid : ∀ j ∈ rows, compatible T (tests j)
  budget : ∀ v, ∑ j ∈ rows, price j * load (tests j) v ≤ peak
  gap : r * peak < ∑ j ∈ rows, price j * demand T (tests j)

theorem sound {T : TensorF2 A B C} {r : ℕ} (e : Evidence T r) : Exclusion T r := by
  rintro ⟨s,p,hs,rfl⟩
  apply e.gap.not_ge
  calc
    _ ≤ ∑ j ∈ e.rows, e.price j * ∑ i ∈ s, load (e.tests j) (p i).x :=
      sum_le_sum fun j hj => Nat.mul_le_mul_left _ (localBound s p _ (e.valid j hj))
    _ = ∑ i ∈ s, ∑ j ∈ e.rows, e.price j * load (e.tests j) (p i).x := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ s.card • e.peak := sum_le_card_nsmul _ _ _ (fun i _ => e.budget (p i).x)
    _ ≤ _ := Nat.mul_le_mul_right _ hs

end Sudriter.Inverse
