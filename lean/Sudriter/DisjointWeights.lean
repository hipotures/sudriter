module
public import Sudriter.ChargeGroups
@[expose] public section
noncomputable section
namespace Sudriter.DisjointWeights
open Module Finset Higher
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def Outside (T : TensorF2 A B C) (h : Labels A) (l : ℕ) :=
  l = 0 ∨ Section T (supportAt T h) (l-1)

theorem side (s : Positions) (p : ℕ → Product A B C) {r : ℕ}
    (hs : s.card ≤ r) (h : Labels A) {l : ℕ} (e : Outside (expand s p) h l) :
    finrank K (supportAt (expand s p) h) +
      (if r < (wordsOf s p h).card + l then 1 else 0) ≤ width s p h := by
  have lower := (sizes s p h).1
  split
  · rename_i high
    by_contra! contra
    have inside : uses s p h := supported s p (mem_filter.mpr
      ⟨mem_univ _,rfl,by omega⟩)
    have sub : wordsOf s p h ⊆ hitsInside s p (supportAt (expand s p) h) := by
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,inside i hi⟩
    have small := card_le_card sub
    rcases e with zero|sect
    · have hsub : wordsOf s p h ⊆ s := filter_subset _ _
      have := card_le_card hsub
      omega
    have := positionLimit s p hs sect
    omega
  · exact lower

structure Claim (T : TensorF2 A B C) (h : Labels A) (r v : ℕ) where
  left : ℕ
  right : ℕ
  first : Outside T h left
  second : Outside (flipBC T) h right
  gap : ∀ w ≤ r, finrank K (supportAt T h) +
      (if r < w + left then 1 else 0) + (if r < w + right then 1 else 0) ≤ w → v ≤ w

theorem weight (s : Positions) (p : ℕ → Product A B C) {r v : ℕ}
    (hs : s.card ≤ r) (h : Labels A) (e : Claim (expand s p) h r v) :
    v ≤ (wordsOf s p h).card := by
  apply e.gap (wordsOf s p h).card ((card_le_card (filter_subset _ _)).trans hs)
  have one := side s p hs h e.first
  have other := e.second
  rw [flipExpand] at other
  have two := side s (flipTerms p) hs h other
  rw [← flipExpand,← supportRankFlip] at two
  have total := (sizes s p h).2.2
  rw [show wordsOf s (flipTerms p) h = wordsOf s p h from rfl] at two
  omega

structure Evidence (T : TensorF2 A B C) (r : ℕ) where
  need : Labels A → ℕ
  checked : ∀ h, Claim T h r (need h)
  peak : ℕ
  budget : ∀ x, (∑ h : Labels A, if dot h.val x ≠ 0 then 1 else 0) ≤ peak
  gap : r * peak < ∑ h, need h

theorem sound {T : TensorF2 A B C} {r : ℕ} (e : Evidence T r) : Exclusion T r := by
  rintro ⟨s,p,hs,rfl⟩
  apply e.gap.not_ge
  apply (sum_le_sum (s:=univ) (fun h _ => weight s p hs h (e.checked h))).trans
  simp only [wordsOf,active,card_filter]
  rw [sum_comm]
  exact (sum_le_card_nsmul _ _ _ (fun i _ => e.budget (p i).x)).trans (Nat.mul_le_mul_right _ hs)

end Sudriter.DisjointWeights
