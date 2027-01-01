import Sudriter.BalancedCharge

/-!
Double counting for two levels of integer pricing. H consists of eligible
labels and G of the tight labels in a hypothetical decomposition. The
positions are indices, so equal factor pairs may occur more than once.
-/
namespace Sudriter.TwoPass
open Finset
open scoped Classical

variable {α β : Type}

/-- Either the whole list fits, or the price at the first excluded index
gives a strict certificate. There is no assumption about sorting. -/
def cutoff (H : Finset α) (cost : α → ℕ) (money cap : ℕ) : Prop :=
  H.card ≤ cap ∨ ∃ c : ℕ, money + ∑ h ∈ H, (c - cost h) < (cap+1)*c

theorem countBound {H G : Finset α} {cost : α → ℕ} {money cap : ℕ}
    (sub : G ⊆ H) (paid : ∑ h ∈ G, cost h ≤ money)
    (test : cutoff H cost money cap) : G.card ≤ cap := by
  rcases test with trivialCap | ⟨c,strict⟩
  · exact (card_le_card sub).trans trivialCap
  have bound : G.card * c ≤ money + ∑ h ∈ H, (c - cost h) := by
    refine le_trans ?_ (Nat.add_le_add paid (sum_le_sum_of_subset sub))
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro h _
    omega
  by_contra! extra
  exact (not_le_of_gt strict) ((Nat.mul_le_mul_right c extra).trans bound)

noncomputable def through (G : Finset α) (W : α → Finset β) (i : β) :=
  G.filter fun h => i ∈ W h

/-- Each position spends at most S units even when used in many words. -/
theorem sharedBound (s : Finset β) (H G : Finset α) (W : α → Finset β)
    (D : β → ℕ) (cost : α → ℕ) (r S cap : ℕ)
    (size : s.card ≤ r) (sub : G ⊆ H) (within : ∀ h ∈ G, W h ⊆ s)
    (incidence : ∀ i ∈ s, (through G W i).card ≤ D i)
    (basis : ∀ h ∈ G, cost h ≤ ∑ i ∈ W h, S / D i)
    (test : cutoff H cost (r*S) cap) : G.card ≤ cap := by
  apply countBound sub _ test
  have localBound (h : α) (hh : h ∈ G) :
      cost h ≤ ∑ i ∈ s, if i ∈ W h then S / D i else 0 := by
    rw [← sum_filter]
    refine (basis h hh).trans (sum_le_sum_of_subset ?_)
    exact fun i hi => mem_filter.mpr ⟨within h hh hi,hi⟩
  refine (sum_le_sum localBound).trans ?_
  rw [sum_comm]
  apply le_trans _ (Nat.mul_le_mul_right S size)
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right (S / D i) (incidence i hi)).trans (Nat.mul_div_le S (D i))

/-- The first pass bounds the number of tight words through each fixed i.
An offer is any superset of the possible partner positions for a label.
The two basis inequalities are obligations of the finite matrix checks. -/
theorem twoPass (s : Finset β) (H G : Finset α) (W : α → Finset β)
    (labels : β → Finset α) (offer : β → α → Finset β)
    (D : β → ℕ) (inner : β → α → ℕ) (cost : α → ℕ) (r S cap : ℕ)
    (size : s.card ≤ r) (sub : G ⊆ H) (within : ∀ h ∈ G, W h ⊆ s)
    (admissible : ∀ i ∈ s, through G W i ⊆ labels i)
    (partners : ∀ i ∈ s, ∀ h ∈ through G W i, (W h).erase i ⊆ offer i h)
    (innerBasis : ∀ i ∈ s, ∀ h ∈ through G W i, inner i h ≤
      ∑ j ∈ (W h).erase i, S / (through (labels i) (offer i) j).card)
    (innerTest : ∀ i ∈ s, cutoff (labels i) (inner i) ((r-1)*S) (D i))
    (basis : ∀ h ∈ G, cost h ≤ ∑ i ∈ W h, S / D i)
    (test : cutoff H cost (r*S) cap) : G.card ≤ cap := by
  apply sharedBound s H G W D cost r S cap size sub within _ basis test
  intro i hi
  apply sharedBound (s.erase i) (labels i) (through G W i)
    (fun h => (W h).erase i) (fun j => (through (labels i) (offer i) j).card)
    (inner i) (r-1) S (D i) _ (admissible i hi) _ _ (innerBasis i hi) (innerTest i hi)
  · rw [card_erase_of_mem hi]
    omega
  · intro h hh
    exact erase_subset_erase i (within h (mem_filter.mp hh).1)
  intro j _
  apply card_le_card
  intro h hh
  obtain ⟨throughI,activeJ⟩ := mem_filter.mp hh
  exact mem_filter.mpr ⟨admissible i hi throughI,partners i hi h throughI activeJ⟩

end Sudriter.TwoPass

#print axioms Sudriter.TwoPass.countBound
#print axioms Sudriter.TwoPass.sharedBound
#print axioms Sudriter.TwoPass.twoPass
