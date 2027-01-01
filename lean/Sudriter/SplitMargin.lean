module
public import Sudriter.Split
@[expose] public section
noncomputable section
namespace Sudriter
open Finset Module
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B]

def splitMargin (n r a b d : ℕ) : Prop :=
  ∀ x ≤ min a (r.choose 2), ∃ k ≤ r+1, ∃ j ≤ k,
    (r-2)*x + 3*(d-x) + 3*(k-j-1)*(b-x) + (k+1).choose 2 * (2^(r-n)-1) <
      x.choose 2 + k * (r.choose 2-x) + ((k+1).choose 2 - (j+1).choose 2) * (r-x)

def wordsOf (s : Positions) (p : ℕ → Product A B C) (h : Labels A) := active s p h.val

def mixedCaps (w : Labels A → Positions) (a b d : ℕ) :=
  weightCount w 2 ≤ a ∧ weightCount w 2 + weightCount w 3 ≤ b ∧
  weightCount w 2 + weightCount w 3 + weightCount w 4 ≤ d

theorem mixedFromCaps (T : TensorF2 A B C) (r a b d : ℕ)
    (distance : ∀ h : Labels A, 2 ≤ finrank K (colSpan (Contraction T h.val)))
    (caps : ∀ s p, s.card ≤ r → T = expand s p → mixedCaps (wordsOf s p) a b d)
    (margin : splitMargin (Fintype.card A) r a b d) : Exclusion T r := by
  classical
  rintro ⟨s,p,hs,rfl⟩
  obtain ⟨u,sub,sz⟩ := Infinite.exists_superset_card_eq s r hs
  have far (h : Labels A) : 2 ≤ (wordsOf s p h).card :=
    (distance h).trans (contraction s p h.val)
  have inc (h : Labels A) : wordsOf s p h ⊆ u := fun _ hi => sub (mem_filter.mp hi).1
  have eq (h : Labels A) : active s p h.val ∩ u = wordsOf s p h := inter_eq_left.mpr (inc h)
  have ch := activationChart s u p (fun h hn => by
    change 0 < (active s p (⟨h,hn⟩ : Labels A).val ∩ u).card
    rw [eq]
    exact lt_of_lt_of_le (by decide : 0 < 2) (far _))
  rw [funext eq,sz] at ch
  obtain ⟨c⟩ := ch
  obtain ⟨ha,hb,hd⟩ := caps s p hs rfl
  have limit := (splitEnergy c far inc 0 0 le_rfl).1
  rw [sz] at limit
  obtain ⟨k,_,j,jk,lt⟩ := margin _ (le_min ha limit)
  have h := (splitEnergy c far inc j k jk).2
  rw [sz] at h
  apply (not_le_of_gt lt) (h.trans _)
  let x := weightCount (wordsOf s p) 2
  let y := weightCount (wordsOf s p) 3
  let z := weightCount (wordsOf s p) 4
  have l : y ≤ b-x := by unfold x y; omega
  have m : y+z ≤ d-x := by unfold x y z; omega
  have key : (k-j)*(3*y) ≤ 3*y + 3*(k-j-1)*(b-x) := by
    have := Nat.mul_le_mul_right (3*y) (show k-j ≤ 1 + (k-j-1) by omega)
    nlinarith only [this,Nat.mul_le_mul_left (k-j-1) l]
  unfold y x at key
  unfold x y z at m
  omega

def rankCensus (T : TensorF2 A B C) (k : ℕ) :=
  (univ.filter fun h : Labels A => finrank K (colSpan (Contraction T h.val)) ≤ k).card

theorem rawMixedDistancePacking (T : TensorF2 A B C) (r : ℕ)
    (distance : ∀ h : Labels A, 2 ≤ finrank K (colSpan (Contraction T h.val)))
    (margin : splitMargin (Fintype.card A) r (rankCensus T 2) (rankCensus T 3)
      (rankCensus T 4)) : Exclusion T r := by
  apply mixedFromCaps T r _ _ _ distance _ margin
  rintro s p _ rfl
  unfold mixedCaps weightCount rankCensus
  simp only [card_filter,← sum_add_distrib]
  refine ⟨sum_le_sum ?_,sum_le_sum ?_,sum_le_sum ?_⟩ <;> intro h _ <;>
    have hle : finrank K (colSpan (Contraction (expand s p) h.val)) ≤
      (wordsOf s p h).card := contraction _ _ _ <;> split_ifs <;> omega
end Sudriter
