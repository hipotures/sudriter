module
public import Sudriter.Rules.MixedDistancePacking
@[expose] public section
noncomputable section
namespace Sudriter
open Finset Module
open scoped Classical
variable {H : Type} [Fintype H] {u : Positions} {w : H → Positions} {q : ℕ}

/-- Include the zero error. A difference of weight two admits the empty/full
pair, two singleton endpoints and two endpoints for each outside position. -/
theorem balancedCharge (c : Chart u w q) (far : ∀ h, 2 ≤ (w h).card)
    (inc : ∀ h, w h ⊆ u) (len : 3 ≤ u.card) :
    energyFloor (1 + u.card + u.card.choose 2) q ≤
      3 * (weightCount w 2 + weightCount w 3 + weightCount w 4) +
      (u.card - 3) * weightCount w 2 := by
  let E := insert ∅ (u.powersetCard 1 ∪ u.powersetCard 2)
  have shape (x) (hx : x ∈ E) : x ⊆ u ∧ x.card ≤ 2 := by
    rcases mem_insert.mp hx with rfl | hx
    · simp
    simp only [mem_union,mem_powersetCard] at hx
    grind
  have size : E.card = 1 + u.card + u.card.choose 2 := by
    have d : Disjoint (u.powersetCard 1) (u.powersetCard 2) := by
      rw [disjoint_left]
      simp only [mem_powersetCard]
      grind
    unfold E
    rw [card_insert_of_notMem (by simp [mem_powersetCard]),card_union_of_disjoint d,
      card_powersetCard,card_powersetCard,Nat.choose_one_right]
    omega
  let load := fun i => (E.filter fun x => c.syn x = i).card
  have mass : (∑ i, load i) = E.card :=
    (card_eq_sum_card_fiberwise (s:=E) (t:=univ) (f:=c.syn) (fun _ _ => mem_univ _)).symm
  have low := balancedEnergy univ load
  rw [mass,size,card_univ,Fintype.card_fin] at low
  let cross := fun h => ((w h) ×ˢ (u \ w h)).image (fun z => ({z.1,z.2} : Positions))
  let bill := fun h =>
    if (w h).card = 2 then insert ∅ (insert (w h) ((w h).powersetCard 1 ∪ cross h))
    else if (w h).card = 3 then (w h).powersetCard 1 ∪ (w h).powersetCard 2
    else if (w h).card = 4 then (w h).powersetCard 2 else ∅
  have hi := chartCharge c E (fun x hx => (shape x hx).1) bill (by
    intro h x y hx hy he
    obtain ⟨sub,sz⟩ := shape x hx
    have sy := (shape _ hy).2
    have d := diffSize x y
    rw [← he] at d
    have lo := far h
    have eq : x \ w h = x ∩ y := by
      rw [he]
      ext
      simp only [mem_sdiff,mem_symmDiff,mem_inter]
      tauto
    by_cases small : x ⊆ w h
    · have a := sdiff_eq_empty_iff_subset.mpr small
      rw [eq] at a
      rw [a,card_empty] at d
      by_cases two : (w h).card = 2
      · simp only [bill,two,ite_true,mem_insert,mem_union,mem_powersetCard]
        rcases show x.card = 0 ∨ x.card = 1 ∨ x.card = 2 by omega with z | z | z
        · exact .inl (card_eq_zero.mp z)
        · exact .inr (.inr (.inl ⟨small,z⟩))
        exact .inr (.inl (eq_of_subset_of_card_le small (by omega)))
      by_cases three : (w h).card = 3
      · simp [bill,three,mem_powersetCard,small]
        omega
      simp [bill,show (w h).card = 4 by omega,mem_powersetCard,small,show x.card = 2 by omega]
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp small))
    rw [eq] at pos
    have two : (w h).card = 2 := by omega
    have a : (x \ w h).card = 1 := by rw [eq]; omega
    have b : (x ∩ w h).card = 1 := by
      have := card_sdiff_add_card_inter x (w h)
      omega
    obtain ⟨i,ei⟩ := card_eq_one.mp b
    obtain ⟨j,ej⟩ := card_eq_one.mp a
    have mi := mem_inter.mp (show i ∈ x ∩ w h by simp [ei])
    have mj := mem_sdiff.mp (show j ∈ x \ w h by simp [ej])
    simp only [bill,two,ite_true,mem_insert,mem_union]
    refine .inr (.inr (.inr (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mi.2,
      mem_sdiff.mpr ⟨sub mj.1,mj.2⟩⟩,?_⟩)))
    change ({i,j} : Positions) = x
    rw [← singleton_union,← ei,← ej]
    ext; simp only [mem_union,mem_inter,mem_sdiff]; tauto)
  apply low.trans
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  apply hi.trans
  simp only [weightCount,card_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro h _
  by_cases two : (w h).card = 2
  · have a := card_insert_le ∅ (insert (w h) ((w h).powersetCard 1 ∪ cross h))
    have b := card_insert_le (w h) ((w h).powersetCard 1 ∪ cross h)
    have d := card_union_le ((w h).powersetCard 1) (cross h)
    rw [card_powersetCard,Nat.choose_one_right,two] at d
    have e : (cross h).card ≤ ((w h) ×ˢ (u \ w h)).card := card_image_le
    rw [card_product,card_sdiff_of_subset (inc h),two] at e
    simp [bill,two]
    omega
  by_cases three : (w h).card = 3
  · have := card_union_le ((w h).powersetCard 1) ((w h).powersetCard 2)
    rw [card_powersetCard,card_powersetCard,three] at this
    simp [bill,three]
    exact this
  by_cases four : (w h).card = 4
  · simp [bill,four,card_powersetCard]; decide
  simp [bill,two,three,four]

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def balancedMargin (n r a f : ℕ) (d : ℕ → ℕ) :=
  ∀ x ≤ a, 3 * (d x + f) + (r-3) * x < energyFloor (1+r+r.choose 2) (2^(r-n))

theorem balancedExclusion (T : TensorF2 A B C) (r a f : ℕ) (d : ℕ → ℕ)
    (len : 3 ≤ r) (distance : ∀ h, 2 ≤ finrank K (supportAt T h)) (two : twoLimit T a)
    (low : ∀ s p, T = expand s p → weightCount (wordsOf s p) 2 ≤ a →
      ((lowMasks T 3).filter fun h => (wordsOf s p h).card ≤ 4).card ≤ d (weightCount (wordsOf s p) 2))
    (tight : ∀ s p, T = expand s p → s.card ≤ r → (tightSet T s p).card ≤ f)
    (margin : balancedMargin (Fintype.card A) r a f d) : Exclusion T r := by
  rintro ⟨s,p,hs,rfl⟩
  let v := wordsOf s p
  have far (h : Labels A) : 2 ≤ (v h).card := (distance h).trans (contraction s p h.val)
  have le (h : Labels A) : finrank K (supportAt (expand s p) h) ≤ (v h).card :=
    contraction s p h.val
  have small : weightCount v 2 ≤ a := by
    rcases two with ⟨U,n,loss,b⟩ | ⟨V,m,closed,lim,b⟩
    · apply le_trans _ ((lossBound s p far 2 2 n U loss).trans b)
      apply card_le_card
      intro h hh
      have eq := (mem_filter.mp hh).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(le h).trans eq.le⟩,eq.le⟩
    exact (weightTwoClass s p far V closed m lim).trans b
  have total : weightCount v 2 + weightCount v 3 + weightCount v 4 ≤ d (weightCount v 2) + f := by
    apply le_trans _ (Nat.add_le_add (low s p rfl small) (tight s p rfl hs))
    simp only [v,weightCount,lowMasks,tightSet,filter_filter,card_filter,← sum_add_distrib]
    apply sum_le_sum
    intro h _
    have := le h
    unfold supportAt at this ⊢
    unfold v at this
    split_ifs <;> omega
  obtain ⟨u,sub,sz⟩ := Infinite.exists_superset_card_eq s r hs
  have inc (h : Labels A) : v h ⊆ u := fun _ hi => sub (mem_filter.mp hi).1
  have eq (h : Labels A) : active s p h.val ∩ u = v h := inter_eq_left.mpr (inc h)
  have ch := activationChart s u p (fun h hn => by
    change 0 < (active s p (⟨h,hn⟩ : Labels A).val ∩ u).card
    rw [eq]
    exact lt_of_lt_of_le (by decide : 0 < 2) (far _))
  rw [funext eq,sz] at ch
  obtain ⟨c⟩ := ch
  have hi := balancedCharge c far inc (sz.symm ▸ len)
  rw [sz] at hi
  exact (not_le_of_gt (margin _ small)) (hi.trans (Nat.add_le_add (Nat.mul_le_mul_left 3 total) le_rfl))
end Sudriter
