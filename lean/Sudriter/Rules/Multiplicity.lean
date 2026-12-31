module
public import Sudriter.Rules.MixedGrid
public import Sudriter.Rules.Contraction
@[expose] public section
noncomputable section
namespace Sudriter
open Finset Module
variable {A B C D E : Type} [Fintype A] [Fintype B]

/-- Every deletion under a unit premise forces full length. The pair
    premise in mixedGrid rules out any second occurrence. -/
theorem unitLength (s : Finset ℕ) (p : ℕ → Product A B C) (r : ℕ)
    (u : D → Vec A) (v : E → Vec B)
    (cap : s.card ≤ r) (cut : Exclusion (Quotient (expand s p) u v) (r-2))
    (i : ℕ) (hi : i ∈ s) (kill : ∀ a, dot (u a) (p i).x = 0) : s.card = r := by
  obtain ⟨w,q,b,e⟩ := quotient_drop s {i} p u v (by
    intro n hn
    obtain rfl := mem_singleton.mp hn
    exact Or.inl kill)
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr hi),card_singleton] at b
  by_contra h
  exact cut ⟨w,q,by omega,e⟩

/-- Each unit vector can pay its own excess above the uniform price once. -/
theorem multiplicity (s H : Finset ℕ) (p : ℕ → Product A B C) (mask : ℕ → Vec A)
    (price r : ℕ) (units : Finset (Vec A)) (cap : s.card ≤ r)
    (one : ∀ i ∈ s, ∀ j ∈ s, (p i).x ∈ units → (p i).x = (p j).x → i = j)
    (paid : ∀ i ∈ s, price < (H.filter fun h => dot (mask h) (p i).x ≠ 0).card →
        (p i).x ∈ units) :
    (∑ h ∈ H, finrank K (colSpan (Contraction (expand s p) (mask h)))) ≤
      r * price + ∑ x ∈ units, ((H.filter fun h => dot (mask h) x ≠ 0).card - price) := by
  classical
  let w := fun x => (H.filter fun h => dot (mask h) x ≠ 0).card
  let excess := fun x => w x - price
  let I := s.filter fun i => price < w (p i).x
  let f := fun i => (p i).x
  have inj : Set.InjOn f (↑I : Set ℕ) := by
    intro i hi j hj eq
    obtain ⟨i1,i2⟩ := mem_filter.mp hi
    exact one i i1 j (mem_filter.mp hj).1 (paid i i1 i2) eq
  have sub : I.image f ⊆ units := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact paid i (mem_filter.mp h).1 (mem_filter.mp h).2
  have cost : (∑ i ∈ s, excess (f i)) ≤ ∑ x ∈ units, excess x := by
    rw [← sum_subset (show I ⊆ s from filter_subset _ _) (f := fun i => excess (f i))
      (by
        intro i hi hn
        have h : ¬price < w (f i) := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
        exact Nat.sub_eq_zero_of_le (le_of_not_gt h))]
    rw [← sum_image inj]
    exact sum_le_sum_of_subset sub
  calc
    _ ≤ ∑ h ∈ H, (active s p (mask h)).card :=
      sum_le_sum fun h _ => contraction s p (mask h)
    _ = ∑ i ∈ s, w (f i) := by
      simp only [active,card_filter,w,f]
      rw [sum_comm]
    _ ≤ ∑ i ∈ s, (price + excess (f i)) := sum_le_sum fun i _ => by unfold excess; omega
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ cap) cost

theorem pairConflict {X : Type} (s : Finset ℕ) (f : ℕ → X) (r : ℕ)
    (length : s.card = r) (one : Set.InjOn f (↑s : Set ℕ))
    (allowed : Finset X) (neighbors : X → Finset X)
    (cover : ∀ i ∈ s, f i ∈ allowed)
    (ok : ∀ i ∈ s, ∀ j ∈ s, f j ∈ neighbors (f i)) :
    r ≤ (allowed.filter fun x => r ≤ (neighbors x).card).card := by
  rw [← length]
  refine card_le_card_of_injOn f ?_ one
  intro i hi
  exact mem_filter.mpr ⟨cover i hi,card_le_card_of_injOn f (ok i hi) one⟩
end Sudriter
