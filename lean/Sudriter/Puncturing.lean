module
public import Sudriter.Syndromes
@[expose] public section
noncomputable section
namespace Sudriter
open Finset Module
variable {H : Type} [Fintype H] {u : Positions} {w : H → Positions} {q : ℕ}

def weightCount (w : H → Positions) (k : ℕ) := (univ.filter fun h => (w h).card = k).card

theorem shortEnergy (c : Chart u w q) (far : ∀ h, 3 ≤ (w h).card) :
    energyFloor (u.card + u.card.choose 2) (q-1) ≤
      3 * (univ.filter fun h => (w h).card ≤ 4).card := by
  classical
  let E := u.powersetCard 1 ∪ u.powersetCard 2
  have shape (x) (hx : x ∈ E) : x ⊆ u ∧ (x.card = 1 ∨ x.card = 2) := by
    simp only [E,mem_union,mem_powersetCard] at hx
    tauto
  have size : E.card = u.card + u.card.choose 2 := by
    have d : Disjoint (u.powersetCard 1) (u.powersetCard 2) := by
      rw [disjoint_left]
      simp only [mem_powersetCard]
      grind
    rw [card_union_of_disjoint d,card_powersetCard,card_powersetCard,Nat.choose_one_right]
  let bins := univ.erase (c.syn ∅)
  let load := fun i => (E.filter fun x => c.syn x = i).card
  have maps : ∀ x ∈ E, c.syn x ∈ bins := by
    intro x hx
    obtain ⟨inc,sz⟩ := shape x hx
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro eq
    obtain ⟨h,hw⟩ := c.clash x ∅ inc (empty_subset _) (by intro e; simp [e] at sz) eq
    have lo := far h
    rw [hw] at lo
    have := diffSize x ∅
    rw [card_empty] at this
    omega
  have mass : (∑ i ∈ bins, load i) = E.card :=
    (card_eq_sum_card_fiberwise (s:=E) (t:=bins) (f:=c.syn) maps).symm
  have low := balancedEnergy bins load
  have nb : bins.card = q-1 := by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rw [mass,size,nb] at low
  let bill := fun h =>
    if (w h).card = 3 then (w h).powersetCard 1 ∪ (w h).powersetCard 2
    else if (w h).card = 4 then (w h).powersetCard 2 else ∅
  have hi := chartCharge c E (fun x hx => (shape x hx).1) bill (by
    intro h x y hx hy he
    have a := (shape _ hx).2
    have b := (shape _ hy).2
    have d := diffSize x y
    rw [← he] at d
    have lo := far h
    have inc : x ⊆ w h := by
      rw [he]
      intro i hi
      refine mem_symmDiff.mpr (.inl ⟨hi,?_⟩)
      intro iy
      have := card_pos.mpr (show (x ∩ y).Nonempty from ⟨i,mem_inter.mpr ⟨hi,iy⟩⟩)
      omega
    by_cases three : (w h).card = 3
    · simp [bill,three,mem_powersetCard,inc,a]
    · have four : (w h).card = 4 := by omega
      simp [bill,four,mem_powersetCard,inc,show x.card = 2 by omega])
  have cost : (∑ h, (bill h).card) ≤ 6 * (univ.filter fun h => (w h).card ≤ 4).card := by
    rw [card_filter,mul_sum]
    apply sum_le_sum
    intro h _
    have := far h
    by_cases three : (w h).card = 3
    · simp only [bill,three,ite_true]
      have z := card_union_le ((w h).powersetCard 1) ((w h).powersetCard 2)
      rw [card_powersetCard,card_powersetCard,three] at z
      exact z
    · by_cases four : (w h).card = 4
      · simp [bill,four,card_powersetCard]; decide
      · simp [bill,three,four]
  have sub : (∑ i ∈ bins, (load i).choose 2) ≤ ∑ i, (load i).choose 2 :=
    sum_le_sum_of_subset (subset_univ _)
  have both := hi.trans cost
  change 2 * (∑ i, (load i).choose 2) ≤ _ at both
  omega

variable {A B C : Type} [Fintype A] [DecidableEq A]

theorem punctureEnergy (s u : Positions) (p : ℕ → Product A B C) (sub : s ⊆ u)
    (far : ∀ h : Labels A, 4 ≤ (active s p h.val).card) :
    u.card * energyFloor ((u.card-1) + (u.card-1).choose 2)
      (2 ^ (u.card-1-Fintype.card A) - 1) ≤
      3 * (u.card * weightCount (fun h : Labels A => active s p h.val) 4 +
        5 * weightCount (fun h : Labels A => active s p h.val) 5) := by
  classical
  let act := fun h : Labels A => active s p h.val
  let short := fun i (h : Labels A) => (act h ∩ u.erase i).card ≤ 4
  have atMost (i : ℕ) (hi : i ∈ u) :
      energyFloor ((u.card-1) + (u.card-1).choose 2) (2 ^ (u.card-1-Fintype.card A) - 1) ≤
        3 * (univ.filter (short i)).card := by
    have distance (h : Labels A) : 3 ≤ (act h ∩ u.erase i).card := by
      have a : act h ⊆ insert i (act h ∩ u.erase i) := by
        intro j hj
        by_cases e : j = i
        · exact mem_insert.mpr (.inl e)
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hj,mem_erase.mpr ⟨e,sub (mem_filter.mp hj).1⟩⟩)
      have := (far h).trans (card_le_card a)
      have := card_insert_le i (act h ∩ u.erase i)
      omega
    obtain ⟨c⟩ := activationChart s (u.erase i) p (fun h nz => lt_of_lt_of_le (by decide : 0 < 3) (distance ⟨h,nz⟩))
    have low := shortEnergy c distance
    rw [card_erase_of_mem hi] at low
    exact low
  have bound := sum_le_sum atMost
  rw [sum_const,smul_eq_mul,← mul_sum] at bound
  apply bound.trans
  apply Nat.mul_le_mul_left
  simp only [weightCount,card_filter]
  rw [sum_comm,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro h _
  change (∑ i ∈ u, if short i h then 1 else 0) ≤
    u.card * (if (act h).card = 4 then 1 else 0) + 5 * (if (act h).card = 5 then 1 else 0)
  rw [sum_boole, Nat.cast_id]
  have lo : 4 ≤ (act h).card := far h
  have inc : act h ⊆ u := fun _ hj => sub (mem_filter.mp hj).1
  by_cases four : (act h).card = 4
  · simpa [four] using (card_le_card (filter_subset (short · h) u))
  have small : u.filter (short · h) ⊆ act h := by
    intro i hi
    have sh := (mem_filter.mp hi).2
    by_contra out
    have incl : act h ⊆ u.erase i := fun j hj => mem_erase.mpr ⟨by rintro rfl; contradiction,inc hj⟩
    unfold short at sh
    rw [inter_eq_left.mpr incl] at sh
    omega
  by_cases five : (act h).card = 5
  · simpa [five] using card_le_card small
  have e : u.filter (short · h) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    have sh := (mem_filter.mp hi).2
    have eq : act h ∩ u.erase i = (act h).erase i := by
      ext j
      simp only [mem_erase,mem_inter]
      exact ⟨fun a => ⟨a.2.1,a.1⟩,fun a => ⟨a.2,a.1,inc a.2⟩⟩
    unfold short at sh
    rw [eq,card_erase_of_mem (small hi)] at sh
    omega
  rw [e,card_empty]
  exact Nat.zero_le _
end Sudriter
