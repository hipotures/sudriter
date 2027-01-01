module
public import Sudriter.HigherCaps
@[expose] public section
noncomputable section
namespace Sudriter.Radius
open Higher Finset Module Submodule
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def splitSum (r w : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ i ∈ range (w+1), w.choose i •
    ∑ j ∈ range (r-w+1), (r-w).choose j • f i j

/-- Count a family of subsets by the numbers of positions chosen inside
and outside a prescribed set. The same partition counts both errors
and punctures. -/
theorem partition (u t : Positions) (sub : t ⊆ u) (f : ℕ → ℕ → ℕ) :
    (∑ x ∈ u.powerset, f (t ∩ x).card (x \ t).card) = splitSum u.card t.card f := by
  let v := u \ t
  have parts (x : Positions) (h : x ∈ u.powerset) :
      (t ∩ x, x \ t) ∈ t.powerset ×ˢ v.powerset := by
    rw [mem_product]
    exact ⟨mem_powerset.mpr inter_subset_left,mem_powerset.mpr
      (fun _ hx => mem_sdiff.mpr ⟨mem_powerset.mp h (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)⟩
  have pair (x : Positions × Positions) (h : x ∈ t.powerset ×ˢ v.powerset) :
      x.1 ∪ x.2 ∈ u.powerset ∧ (t ∩ (x.1 ∪ x.2), (x.1 ∪ x.2) \ t) = x := by
    obtain ⟨a,c⟩ := mem_product.mp h
    have ha := mem_powerset.mp a
    have hc : x.2 ⊆ u \ t := mem_powerset.mp c
    refine ⟨mem_powerset.mpr (union_subset (ha.trans sub) (hc.trans sdiff_subset)),?_⟩
    apply Prod.ext <;> ext i <;> have ha' := @ha i <;> have hc' := @hc i <;>
      simp only [mem_inter,mem_union,mem_sdiff] at * <;> tauto
  calc
    _ = ∑ x ∈ t.powerset ×ˢ v.powerset, f x.1.card x.2.card := by
      apply sum_bij' (fun x _ => (t ∩ x, x \ t)) (fun x _ => x.1 ∪ x.2) parts
        (fun x hx => (pair x hx).1) _ (fun x hx => (pair x hx).2)
      · exact fun _ _ => rfl
      intro x _
      ext i
      simp only [mem_inter,mem_union,mem_sdiff]
      tauto
    _ = _ := by
      rw [sum_product]
      have eval (i : ℕ) := sum_powerset_apply_card (x:=v) (f i)
      simp only [eval]
      unfold splitSum
      rw [← card_sdiff_of_subset sub]
      exact sum_powerset_apply_card (fun i => ∑ j ∈ range (v.card+1), v.card.choose j • f i j)

def volume (m t : ℕ) :=
  ∑ i ∈ range (m+1), m.choose i • (if i ≤ t then 1 else 0 : ℕ)

def bill (m t w : ℕ) := splitSum m w fun i j =>
  if i+j ≤ t ∧ w-i+j ≤ t then 1 else 0

def coefficient (r d t w : ℕ) := splitSum r w fun i j =>
  if i+j = d then bill (r-d) t (w-i) else 0

def demand (r n d t : ℕ) :=
  r.choose d * (2 * energyFloor (volume (r-d) t) (2^(r-d-n)))

theorem collisions {H : Type} [Fintype H] {u : Positions} {w : H → Positions} {q : ℕ}
    (c : Chart u w q) (inside : ∀ h, w h ⊆ u) (t : ℕ) :
    2 * energyFloor (volume u.card t) q ≤ ∑ h, bill u.card t (w h).card := by
  let E := u.powerset.filter fun x => x.card ≤ t
  have size : E.card = volume u.card t := by
    rw [show E = _ from rfl,card_filter]
    exact sum_powerset_apply_card (fun i => if i ≤ t then 1 else (0 : ℕ))
  let load := fun i => (E.filter fun x => c.syn x = i).card
  have mass : (∑ i, load i) = E.card :=
    (card_eq_sum_card_fiberwise (s:=E) (t:=univ) (f:=c.syn) (fun _ _ => mem_univ _)).symm
  have low := balancedEnergy univ load
  rw [mass,size,card_univ,Fintype.card_fin] at low
  let cost := fun h => u.powerset.filter fun x =>
    (w h ∩ x).card + (x \ w h).card ≤ t ∧ (w h).card - (w h ∩ x).card + (x \ w h).card ≤ t
  have bound := chartCharge c E (fun _ hx => mem_powerset.mp (mem_filter.mp hx).1) cost (by
    intro h x y hx hy he
    have e : symmDiff (w h) x = y := by
      rw [he]
      ext
      simp only [mem_symmDiff]
      tauto
    have hi := diffSize (w h) x
    rw [e] at hi
    have hv := card_sdiff_add_card_inter x (w h)
    rw [inter_comm] at hv
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by omega⟩)
  apply (Nat.mul_le_mul_left 2 low).trans (bound.trans _)
  apply le_of_eq
  apply sum_congr rfl
  intro h _
  simp only [cost,card_filter]
  exact partition u (w h) (inside h)
    (fun i j => if i+j ≤ t ∧ (w h).card-i+j ≤ t then 1 else 0)

omit [Fintype B] [Fintype C] in
theorem summed (s : Positions) (p : ℕ → Product A B C) {r d : ℕ}
    (size : s.card ≤ r) (far : ∀ h : Labels A, d < (wordsOf s p h).card) (t : ℕ) :
    demand r (Fintype.card A) d t ≤ ∑ h : Labels A, coefficient r d t (wordsOf s p h).card := by
  obtain ⟨u,sub,len⟩ := Infinite.exists_superset_card_eq s _ size
  let w := wordsOf s p
  let fee := fun (x : Positions) (h : Labels A) =>
    bill (r-d) t ((w h).card - (w h ∩ x).card)
  have incl (h : Labels A) : w h ⊆ u := (filter_subset _ _).trans sub
  have rest (h : Labels A) (x : Positions) :
      (active s p h.val ∩ (u \ x)).card = (w h).card - (w h ∩ x).card := by
    have eq : active s p h.val ∩ (u \ x) = w h \ x := by
      ext i
      have ih := @incl h i
      change i ∈ w h ∩ (u \ x) ↔ _
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [eq]
    have := card_sdiff_add_card_inter (w h) x
    omega
  have per (x : Positions) (hx : x ∈ u.powersetCard d) :
      2 * energyFloor (volume (r-d) t) (2^(r-d-Fintype.card A)) ≤ ∑ h, fee x h := by
    obtain ⟨xs,xc⟩ := mem_powersetCard.mp hx
    obtain ⟨c⟩ := activationChart s (u \ x) p (fun h hn => by
      let g : Labels A := ⟨h,hn⟩
      change 0 < (active s p g.val ∩ (u \ x)).card
      rw [rest]
      have hfar : d < (w g).card := far g
      have := card_le_card (show w g ∩ x ⊆ x from inter_subset_right)
      omega)
    have bound := collisions c (fun _ => inter_subset_right) t
    simp only [card_sdiff_of_subset xs,len,xc,rest] at bound
    exact bound
  have total := sum_le_sum per
  rw [sum_const,card_powersetCard,len,smul_eq_mul,sum_comm] at total
  refine total.trans (le_of_eq ?_)
  apply sum_congr rfl
  intro h _
  let f := fun i j => if i+j = d then bill (r-d) t ((w h).card-i) else 0
  have bySize := partition u (w h) (incl h) f
  rw [len] at bySize
  change _ = splitSum r (w h).card f
  rw [← bySize]
  have eq : u.powersetCard d = u.powerset.filter fun x => x.card = d := by
    ext x
    simp [mem_powersetCard]
  rw [eq,sum_filter]
  apply sum_congr rfl
  intro x _
  have parts : (w h ∩ x).card + (x \ w h).card = x.card := by
    rw [inter_comm,add_comm,card_sdiff_add_card_inter]
  simp only [f,parts,fee]

end Sudriter.Radius
