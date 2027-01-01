module
public import Sudriter.RadiusCharge
@[expose] public section
noncomputable section
namespace Sudriter.Radius
open Higher Finset Module Submodule
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- Tight fourth and sixth layers and a cap for words of weight five.
All coefficients used in the comparison are per ordered collision. -/
structure Evidence (T : TensorF2 A B C) (r d t : ℕ) where
  dist : ∀ h : Labels A, 4 ≤ finrank K (supportAt T h)
  few : d < 4
  short : ∀ i, 6 < i → i ≤ r → coefficient r d t i = 0
  l : ℕ
  z : ℕ
  f : ℕ
  g : ℕ
  left : fullCap T r l
  right : fullCap (flipBC T) r z
  four : costs T 4 r f
  six : costs T 6 r g
  a : ℕ
  b : ℕ
  c : ℕ
  first : coefficient r d t 4 = a+2*b+c
  second : coefficient r d t 5 = b+c
  third : coefficient r d t 6 = c
  strict : a * min f (min l z) + b * (l+z+(layer T 5).card) +
    c * ((layer T 4).card+(layer T 5).card+g) < demand r (Fintype.card A) d t

set_option maxHeartbeats 1400000 in
theorem sound {T : TensorF2 A B C} {r d t : ℕ} (a : Evidence T r d t) : Exclusion T r := by
  intro fits
  obtain ⟨s,p,hs,rfl,nz⟩ := trim fits
  have l := fullCount s p hs (fun i hi => (nz i hi).1) a.left
  have z := fullCount s (flipTerms p) hs (fun i hi => (nz i hi).2) (bound:=a.z)
    (by rw [← flipExpand]; exact a.right)
  have f := tightBound s p hs a.four
  have g := tightBound s p hs a.six
  let w := wordsOf s p
  let T := expand s p
  have far (h : Labels A) : 4 ≤ (w h).card := (a.dist h).trans (contraction s p h.val)
  have count := summed s p hs (fun h => a.few.trans_le (far h)) t
  have caps : weightCount w 4 ≤ min a.f (min a.l a.z) ∧
      2 * weightCount w 4 + weightCount w 5 ≤ a.l+a.z+(layer T 5).card ∧
      weightCount w 4 + weightCount w 5 + weightCount w 6 ≤
        (layer T 4).card+(layer T 5).card+a.g := by
    refine ⟨le_min (le_trans ?_ f) (le_min (le_trans ?_ l) (le_trans ?_ z)),
      le_trans ?_ (Nat.add_le_add (Nat.add_le_add l z) le_rfl),
      le_trans ?_ (Nat.add_le_add le_rfl g)⟩
    all_goals
      simp only [paid,weightCount,chosen,layer,filter_filter,card_filter,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro h _
      have flip := supportRankFlip (expand s p) h
      rw [flipExpand] at flip
      have hi : finrank K (supportAt (expand s p) h) ≤ (w h).card := contraction _ _ _
      have sz := sizes s p h
      have dist := a.dist h
      unfold w at *
      try unfold T at *
      split_ifs <;> omega
  apply a.strict.not_ge
  apply count.trans
  apply le_trans _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left a.a caps.1)
    (Nat.mul_le_mul_left a.b caps.2.1)) (Nat.mul_le_mul_left a.c caps.2.2))
  simp only [weightCount,card_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro h _
  have small : (w h).card ≤ r := (card_le_card (filter_subset _ _)).trans hs
  have := far h
  change coefficient r d t (w h).card ≤ _
  by_cases large : 6 < (w h).card
  · rw [a.short _ large small]; exact Nat.zero_le _
  rcases show (w h).card = 4 ∨ (w h).card = 5 ∨ (w h).card = 6 by omega with h|h|h <;>
    simp [h,a.first,a.second,a.third]
  omega

omit [Fintype C] in
/-- A distance-three projection can use every nonzero syndrome for a
singleton only if there are enough tight triples to meet all pairs. -/
theorem projectedNo {T : TensorF2 A B C} {r k f : ℕ}
    (dist : ∀ h : Labels A, 3 ≤ finrank K (supportAt T h))
    (cap : costs T 3 r f)
    (margin : 3*((layer T 3).card+(layer T 4).card)+k*(3*f)+
      (k+1).choose 2*(2^(r-Fintype.card A)-1) < k*r.choose 2+(k+1).choose 2*r) :
    Exclusion T r := by
  intro fits
  obtain ⟨s,p,hs,rfl⟩ := fits
  let w := wordsOf s p
  have far (h : Labels A) : 3 ≤ (w h).card := (dist h).trans (contraction s p h.val)
  have noTwo : weightCount w 2 = 0 := by
    apply card_eq_zero.mpr
    exact filter_false_of_mem (fun h _ => by have := far h; omega)
  have three : weightCount w 3 ≤ f := by
    apply le_trans _ (tightBound s p hs cap)
    apply card_le_card
    intro h hh
    have eq : (w h).card = 3 := (mem_filter.mp hh).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,le_antisymm
      ((contraction s p h.val).trans eq.le) (dist h)⟩,eq⟩
  have four : weightCount w 4 ≤ (layer (expand s p) 3).card+(layer (expand s p) 4).card := by
    simp only [weightCount,layer,card_filter,← sum_add_distrib]
    apply sum_le_sum
    intro h _
    have hi : finrank K (supportAt (expand s p) h) ≤ (w h).card := contraction _ _ _
    have := dist h
    split_ifs <;> omega
  obtain ⟨u,sub,len⟩ := Infinite.exists_superset_card_eq s _ hs
  have inc (h : Labels A) : w h ⊆ u := (filter_subset _ _).trans sub
  have eq (h : Labels A) : active s p h.val ∩ u = w h := inter_eq_left.mpr (inc h)
  have ch := activationChart s u p (fun h hn => by
    change 0 < (active s p (⟨h,hn⟩ : Labels A).val ∩ u).card
    rw [eq]
    exact lt_of_lt_of_le (by decide : 0 < 3) (far _))
  rw [funext eq,len] at ch
  obtain ⟨c⟩ := ch
  have e := (splitEnergy c (fun h => le_trans (by decide : 2 ≤ 3) (far h))
    inc 0 k (Nat.zero_le _)).2
  rw [len,noTwo] at e
  simp only [Nat.sub_zero,Nat.choose_zero_succ,mul_zero,zero_add,show Nat.choose 1 2 = 0 by decide] at e
  have := Nat.mul_le_mul_left k (Nat.mul_le_mul_left 3 three)
  omega

abbrev TripleEvidence (T : TensorF2 A B C) (r : ℕ) := Evidence T r 0 3

end Sudriter.Radius
