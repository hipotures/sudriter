module
public import Sudriter.Puncturing
@[expose] public section
noncomputable section
namespace Sudriter
open Finset
variable {H : Type} [Fintype H] {u : Positions} {w : H → Positions} {q : ℕ}

theorem doubleCharge (c : Chart u w q) (far : ∀ h, 2 ≤ (w h).card)
    (inc : ∀ h, w h ⊆ u) :
    (∑ i, ((u.powersetCard 2).filter fun x => c.syn x = i).card.choose 2) ≤
      (u.card - 2) * weightCount w 2 + 3 * weightCount w 4 := by
  classical
  let bill := fun h =>
    if (w h).card = 2 then ((w h) ×ˢ (u \ w h)).image (fun z => ({z.1,z.2} : Positions))
    else if (w h).card = 4 then (w h).powersetCard 2 else ∅
  have hi := chartCharge c (u.powersetCard 2) (fun _ hx => (mem_powersetCard.mp hx).1) bill (by
    intro h x y hx hy he
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
    have sy := (mem_powersetCard.mp hy).2
    have d := diffSize x y
    rw [← he] at d
    have lo := far h
    have eq : x \ w h = x ∩ y := by
      rw [he]
      ext
      simp only [mem_sdiff,mem_symmDiff,mem_inter]
      tauto
    by_cases two : (w h).card = 2
    · have a : (x \ w h).card = 1 := by rw [eq]; omega
      have b : (x ∩ w h).card = 1 := by
        have := card_sdiff_add_card_inter x (w h)
        omega
      obtain ⟨i,ei⟩ := card_eq_one.mp b
      obtain ⟨j,ej⟩ := card_eq_one.mp a
      have mi := mem_inter.mp (show i ∈ x ∩ w h by simp [ei])
      have mj := mem_sdiff.mp (show j ∈ x \ w h by simp [ej])
      simp only [bill,two,ite_true]
      refine mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mi.2,mem_sdiff.mpr ⟨sub mj.1,mj.2⟩⟩,?_⟩
      change ({i,j} : Positions) = x
      rw [← singleton_union,← ei,← ej]
      ext; simp only [mem_union,mem_inter,mem_sdiff]; tauto
    · have four : (w h).card = 4 := by omega
      have sub' : x ⊆ w h := sdiff_eq_empty_iff_subset.mp (by rw [eq,← card_eq_zero]; omega)
      simp [bill,four,mem_powersetCard,sub',sz])
  have cost : (∑ h, (bill h).card) ≤
      2 * ((u.card - 2) * weightCount w 2 + 3 * weightCount w 4) := by
    simp only [weightCount,card_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro h _
    by_cases two : (w h).card = 2
    · simp only [bill,two,ite_true]
      apply card_image_le.trans
      simp [card_product,card_sdiff_of_subset (inc h),two]
    by_cases four : (w h).card = 4
    · simp [bill,four,card_powersetCard]; decide
    simp [bill,two,four]
  exact Nat.le_of_mul_le_mul_left (hi.trans cost) (by decide : 0 < 2)

theorem singletonCount (c : Chart u w q) (far : ∀ h, 2 ≤ (w h).card) :
    u.card - weightCount w 2 ≤ ((u.powersetCard 1).image c.syn).card := by
  classical
  let E := u.powersetCard 1
  let S := E.image c.syn
  let load := fun i => (E.filter fun x => c.syn x = i).card
  have hi := chartCharge c E (fun _ hx => (mem_powersetCard.mp hx).1)
    (fun h => if (w h).card = 2 then (w h).powersetCard 1 else ∅) (by
      intro h x y hx hy he
      have a := (mem_powersetCard.mp hx).2
      have b := (mem_powersetCard.mp hy).2
      have d := diffSize x y
      rw [← he] at d
      have := far h
      simp only [show (w h).card = 2 by omega,ite_true]
      rw [he]
      refine mem_powersetCard.mpr ⟨fun i hi => mem_symmDiff.mpr (.inl ⟨hi,?_⟩),a⟩
      intro hy'
      have := card_pos.mpr (show (x ∩ y).Nonempty from ⟨i,mem_inter.mpr ⟨hi,hy'⟩⟩)
      omega)
  have cost : (∑ h, (if (w h).card = 2 then (w h).powersetCard 1 else ∅).card)
      ≤ 2 * weightCount w 2 := by
    rw [weightCount,card_filter,mul_sum]
    apply sum_le_sum
    intro h _
    split <;> simp_all only [card_powersetCard,Nat.choose_one_right,card_empty,mul_one,mul_zero,le_refl]
  have sub : (∑ i ∈ S, (load i).choose 2) ≤ ∑ i, (load i).choose 2 :=
    sum_le_sum_of_subset (subset_univ _)
  have mass : (∑ i ∈ S, load i) = E.card :=
    (card_eq_sum_card_fiberwise (s:=E) (t:=S) (f:=c.syn) (fun _ hx => mem_image_of_mem _ hx)).symm
  have low := binEnergy S load 1
  rw [mass,one_mul,show Nat.choose (1+1) 2 = 1 by decide,mul_one] at low
  have size : E.card = u.card := by simp [E,card_powersetCard]
  have both := hi.trans cost
  change 2 * (∑ i, (load i).choose 2) ≤ _ at both
  change _ ≤ S.card
  omega

theorem splitEnergy (c : Chart u w q) (far : ∀ h, 2 ≤ (w h).card)
    (inc : ∀ h, w h ⊆ u) (j k : ℕ) (jk : j ≤ k) :
    let a := weightCount w 2
    a ≤ u.card.choose 2 ∧
    a.choose 2 + k * (u.card.choose 2 - a) +
      ((k+1).choose 2 - (j+1).choose 2) * (u.card - a) ≤
    (u.card-2)*a + 3*weightCount w 4 + (k-j)*(3*weightCount w 3) +
      (k+1).choose 2 * (q-1) := by
  classical
  let D := u.powersetCard 2
  let S := (u.powersetCard 1).image c.syn
  let z := c.syn ∅
  let F := (univ.erase z) \ S
  let l := fun i => (D.filter fun x => c.syn x = i).card
  let e := fun i => (l i).choose 2
  have sub : S ⊆ univ.erase z := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨xs,sz⟩ := mem_powersetCard.mp hx
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro eq
    obtain ⟨h,hw⟩ := c.clash x ∅ xs (empty_subset _) (by intro a; simp [a] at sz) eq
    have ex : w h = x := hw.trans (by ext; simp [mem_symmDiff])

    have := far h
    rw [ex] at this
    omega
  have zero : l z = weightCount w 2 := by
    have eq : D.filter (fun x => c.syn x = z) =
        (univ.filter fun h => (w h).card = 2).image w := by
      ext x
      simp only [mem_filter,D,mem_powersetCard,mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨⟨xs,sz⟩,eq⟩
        obtain ⟨h,hw⟩ := c.clash x ∅ xs (empty_subset _) (by intro a; simp [a] at sz) eq
        have ex : w h = x := hw.trans (by ext; simp [mem_symmDiff])

        exact ⟨h,by rw [ex,sz],ex⟩
      · rintro ⟨h,sz,rfl⟩
        exact ⟨⟨inc h,sz⟩,c.zero _⟩
    unfold l
    rw [eq,card_image_of_injective _ c.unique]
    rfl
  have short : (∑ i ∈ S, l i) ≤ 3 * weightCount w 3 := by
    let G := univ.filter fun h => (w h).card = 3
    let R := D.filter fun x => c.syn x ∈ S
    have mass : (∑ i ∈ S, l i) = R.card := by
      rw [card_eq_sum_card_fiberwise (s:=R) (t:=S) (f:=c.syn) (fun _ hx => (mem_filter.mp hx).2)]
      apply sum_congr rfl
      intro i hi
      unfold l R
      congr 1
      ext
      simp only [mem_filter]
      grind
    rw [mass]
    have le : R ⊆ G.biUnion (fun h => (w h).powersetCard 2) := by
      intro x hx
      obtain ⟨xd,mem⟩ := mem_filter.mp hx
      obtain ⟨xs,sz⟩ := mem_powersetCard.mp xd
      obtain ⟨y,hy,eq⟩ := mem_image.mp mem
      obtain ⟨ys,sy⟩ := mem_powersetCard.mp hy
      obtain ⟨h,hw⟩ := c.clash x y xs ys (by rintro rfl; omega) eq.symm
      have d := diffSize x y
      rw [← hw] at d
      have := far h
      refine mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,by omega⟩,mem_powersetCard.mpr ⟨?_,sz⟩⟩
      rw [hw]
      intro i hi
      refine mem_symmDiff.mpr (.inl ⟨hi,?_⟩)
      intro iy
      have := card_pos.mpr (show (x ∩ y).Nonempty from ⟨i,mem_inter.mpr ⟨hi,iy⟩⟩)
      omega
    apply (card_le_card le).trans
    apply card_biUnion_le.trans
    have per : ∀ h ∈ G, ((w h).powersetCard 2).card = 3 := by
      intro h hh
      rw [card_powersetCard,(mem_filter.mp hh).2]; decide
    rw [sum_congr rfl per,sum_const,smul_eq_mul,mul_comm]
    exact le_rfl
  have partition (g : Fin q → ℕ) :
      (∑ i ∈ F, g i) + (∑ i ∈ S, g i) + g z = ∑ i, g i := by
    rw [sum_sdiff sub,sum_erase_add _ _ (mem_univ _)]
  have loads := partition l
  have mass : (∑ i, l i) = D.card :=
    (card_eq_sum_card_fiberwise (s:=D) (t:=univ) (f:=c.syn) (fun _ _ => mem_univ _)).symm
  rw [mass,zero,show D.card = u.card.choose 2 from card_powersetCard _ _] at loads
  have high := doubleCharge c far inc
  change (∑ i, e i) ≤ _ at high
  rw [← partition e,show e z = (weightCount w 2).choose 2 by simp [e,zero]] at high
  have count : F.card + S.card = q-1 := by
    rw [card_sdiff_add_card_eq_card sub,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have low := singletonCount c far
  change _ ≤ S.card at low
  have tri := Nat.choose_le_choose 2 (Nat.succ_le_succ jk)
  have m := Nat.mul_le_mul_right (k-j) short
  have a := binEnergy F l k
  have b := binEnergy S l j
  change _ ≤ (∑ i ∈ F, e i) + _ at a
  change _ ≤ (∑ i ∈ S, e i) + _ at b
  have h := Nat.mul_le_mul_left ((k+1).choose 2 - (j+1).choose 2) low
  refine ⟨by omega,?_⟩
  rw [show u.card.choose 2 - weightCount w 2 = (∑ i ∈ F, l i) + ∑ i ∈ S, l i by omega,← count]
  rw [Nat.mul_comm _ (k-j)] at m
  have key := Nat.sub_add_cancel jk
  have key' := Nat.sub_add_cancel tri
  nlinarith only [high,a,b,h,m,congrArg (· * ∑ i ∈ S, l i) key,congrArg (· * S.card) key']
end Sudriter
