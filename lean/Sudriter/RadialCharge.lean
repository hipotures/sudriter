module
public import Sudriter.BalancedCharge
@[expose] public section
noncomputable section
namespace Sudriter.WeightDual
open Finset
open scoped Classical

def sign (t x : Positions) : ℤ := (-1) ^ (t ∩ x).card

theorem sign_comm (t x : Positions) : sign t x = sign x t := by
  simp only [sign,inter_comm]

theorem sign_diff (t x y : Positions) :
    sign t (symmDiff x y) = sign t x * sign t y := by
  have eq : t ∩ symmDiff x y = symmDiff (t ∩ x) (t ∩ y) := by
    ext
    simp only [mem_inter, mem_symmDiff]
    tauto
  unfold sign
  rw [eq,← pow_add,← diffSize, pow_add, pow_mul]
  simp

/-- Translation by a word with negative sign cancels the character sum. -/
theorem character_nonneg (C : Finset Positions)
    (closed : ∀ x ∈ C, ∀ y ∈ C, symmDiff x y ∈ C) (t : Positions) :
    0 ≤ ∑ x ∈ C, sign t x := by
  by_cases all : ∀ x ∈ C, 0 ≤ sign t x
  · exact sum_nonneg all
  push Not at all
  obtain ⟨y,hy,neg⟩ := all
  have same : (∑ x ∈ C, sign t x) = ∑ x ∈ C, sign t (symmDiff x y) := by
    symm
    have inv (x : Positions) : symmDiff (symmDiff x y) y = x := by
      ext
      simp only [mem_symmDiff]
      tauto
    exact sum_bij' (fun x _ => symmDiff x y) (fun x _ => symmDiff x y)
      (fun x hx => closed x hx y hy) (fun x hx => closed x hx y hy)
      (fun x _ => inv x) (fun x _ => inv x) (fun _ _ => rfl)
  simp only [sign_diff,← sum_mul] at same
  by_contra! h
  exact (not_lt_of_ge (same.symm.le.trans h.le)) (mul_pos_of_neg_of_neg h neg)

theorem orthogonal (u x y : Positions) (xs : x ⊆ u) (ys : y ⊆ u) :
    ∑ t ∈ u.powerset, sign t x * sign t y = if x=y then 2^u.card else 0 := by
  simp only [← sign_diff]
  by_cases eq : x = y
  · subst y
    simp [sign,card_powerset]
  rw [ite_eq_right eq]
  let d := symmDiff x y
  have nz : d.Nonempty := by
    by_contra! h
    apply eq
    ext i
    have : i ∉ d := by simp [h]
    simp only [d, mem_symmDiff] at this
    tauto
  obtain ⟨i,hi⟩ := nz
  have iu : i ∈ u := (mem_symmDiff.mp hi).elim (fun h => xs h.1) (fun h => ys h.1)
  have toggle (t : Positions) : sign (symmDiff t {i}) d = -sign t d := by
    have bit : sign d {i} = -1 := by simp [sign,hi]
    rw [sign_comm,sign_diff,bit,sign_comm d t,mul_neg_one]
  refine sum_involution (fun t _ => symmDiff t {i}) ?_ ?_ ?_ ?_
  · intro t _
    change sign t d + sign (symmDiff t {i}) d = 0
    rw [toggle,add_neg_cancel]
  · intro t _ _ e
    have := Finset.ext_iff.mp e i
    simp [mem_symmDiff] at this
  · intro t ht
    apply mem_powerset.mpr
    intro j hj
    rcases mem_symmDiff.mp hj with h|h
    · exact mem_powerset.mp ht h.1
    simpa [mem_singleton.mp h.1] using iu
  intro t _
  ext
  simp only [mem_symmDiff]
  tauto

def transform (b : ℕ → ℤ) (r j : ℕ) : ℤ :=
  ∑ i ∈ range (j+1), j.choose i •
    ∑ k ∈ range (r-j+1), (r-j).choose k • ((-1:ℤ)^i * b (i+k))

theorem radial (u t : Positions) (sub : t ⊆ u) (b : ℕ → ℤ) :
    (∑ x ∈ u.powerset, sign t x * b x.card) = transform b u.card t.card := by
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
    _ = ∑ x ∈ t.powerset ×ˢ v.powerset, (-1:ℤ)^x.1.card * b (x.1.card+x.2.card) := by
      apply sum_bij' (fun x _ => (t ∩ x, x \ t)) (fun x _ => x.1 ∪ x.2) parts
        (fun x hx => (pair x hx).1) _ (fun x hx => (pair x hx).2)
      · intro x _
        simp only [sign]
        rw [inter_comm,add_comm,card_sdiff_add_card_inter]
      intro x _
      ext i
      simp only [mem_inter,mem_union,mem_sdiff]
      tauto
    _ = _ := by
      rw [sum_product]
      have eval (i : ℕ) := sum_powerset_apply_card (x:=v) (fun k => (-1:ℤ)^i * b (i+k))
      simp only [eval]
      unfold transform
      rw [← card_sdiff_of_subset sub]
      exact sum_powerset_apply_card (fun i => ∑ k ∈ range (v.card+1),
        v.card.choose k • ((-1:ℤ)^i * b (i+k)))

/-- Binary Delsarte inequality. The transform is checked on r+1 weights. -/
theorem dualBound (u : Positions) (C : Finset Positions) (sub : ∀ x ∈ C, x ⊆ u)
    (closed : ∀ x ∈ C, ∀ y ∈ C, symmDiff x y ∈ C)
    (b : ℕ → ℤ) (nonneg : ∀ j ≤ u.card, 0 ≤ transform b u.card j) :
    transform b u.card 0 * C.card ≤ (2:ℤ)^u.card * ∑ x ∈ C, b x.card := by
  let value := fun t => transform b u.card t.card * (∑ x ∈ C, sign t x)
  have first : value ∅ = transform b u.card 0 * C.card := by simp [value,sign]
  rw [← first]
  apply le_trans (b:=∑ t ∈ u.powerset, value t)
  · apply single_le_sum _ (mem_powerset.mpr (empty_subset u))
    exact fun t ht => mul_nonneg (nonneg _ (card_le_card (mem_powerset.mp ht)))
      (character_nonneg C closed t)
  apply le_of_eq
  unfold value
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  calc
    _ = ∑ t ∈ u.powerset, ∑ x ∈ u.powerset, sign t x * sign t c * b x.card := by
      apply sum_congr rfl
      intro t ht
      rw [← radial u t (mem_powerset.mp ht),sum_mul]
      exact sum_congr rfl (fun x _ => by ring)
    _ = _ := by
      rw [sum_comm,sum_eq_single_of_mem c (mem_powerset.mpr (sub c hc))]
      · rw [← sum_mul,orthogonal u c c (sub c hc) (sub c hc),ite_eq_left rfl]
      intro x hx ne
      rw [← sum_mul,orthogonal u x c (mem_powerset.mp hx) (sub c hc),ite_eq_right ne,zero_mul]



variable {A B C : Type} [Fintype A]

theorem activationBound (s : Positions) (p : ℕ → Product A B C) {r : ℕ}
    (size : s.card ≤ r) (far : ∀ h : Labels A, 0 < (wordsOf s p h).card)
    (b : ℕ → ℤ) (positive : ∀ j ≤ r, 0 ≤ transform b r j) :
    transform b r 0 * 2 ^ Fintype.card A ≤
    (2:ℤ)^r * (b 0 + ∑ h : Labels A, b (wordsOf s p h).card) := by
  let X := univ.image (active s p)
  have lin (h g : Vec A) :
      active s p (h-g) = symmDiff (active s p h) (active s p g) := by
    ext i
    have bit : ∀ a b : K, a-b ≠ 0 ↔ (a ≠ 0 ∧ ¬b ≠ 0) ∨ (b ≠ 0 ∧ ¬a ≠ 0) := by decide
    simp only [active,mem_symmDiff,mem_filter]
    simp only [show dot (h-g) (p i).x = dot h (p i).x - dot g (p i).x by
      simp [dot,sub_mul,sum_sub_distrib],bit]
    tauto
  have inj : Function.Injective (active s p) := by
    intro h g eq
    by_contra ne
    have a := far ⟨h-g,sub_ne_zero.mpr ne⟩
    simp [wordsOf,lin,eq] at a
  obtain ⟨u,sub,len⟩ := Infinite.exists_superset_card_eq s _ size
  have inc : ∀ x ∈ X, x ⊆ u := by
    intro x hx
    obtain ⟨h,_,rfl⟩ := mem_image.mp hx
    exact (filter_subset _ _).trans sub
  have closed : ∀ x ∈ X, ∀ y ∈ X, symmDiff x y ∈ X := by
    intro x hx y hy
    obtain ⟨h,_,rfl⟩ := mem_image.mp hx
    obtain ⟨g,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨h-g,mem_univ _,lin h g⟩
  have bound := dualBound u X inc closed b (by rw [len]; exact positive)
  unfold X at bound
  rw [len,card_image_of_injective _ inj,card_univ,sum_image inj.injOn] at bound
  have sep : (∑ h : Vec A, b (active s p h).card) =
      b 0 + ∑ h : Labels A, b (wordsOf s p h).card := by
    rw [← add_sum_erase _ _ (mem_univ (0 : Vec A))]
    congr 1
    · simp [active,dot]
    symm
    apply sum_bij' (fun h _ => h.val) (fun h hh => ⟨h,(mem_erase.mp hh).1⟩)
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun h _ => mem_erase.mpr ⟨h.property,mem_univ _⟩
    · exact fun _ _ => mem_univ _
  rw [sep] at bound
  simpa [Vec,K,ZMod.card] using bound

/-- An arithmetic certificate. Only the transform, signs and final strict
comparison matter. The way the coefficients were found is immaterial. -/
def margin (n r x y : ℕ) :=
  ∃ b : ℕ → ℤ, (∀ j ≤ r, 0 ≤ transform b r j) ∧ (∀ i, 6 < i → b i = 0) ∧
  2*b 5 ≤ b 4 ∧ b 6 ≤ b 5 ∧ 0 ≤ b 6 ∧
  (2:ℤ)^r * (b 0 + (b 4 - 2*b 5) * (↑(x/2) : ℤ) +
      (b 5 - b 6) * ↑x + b 6 * ↑y) < transform b r 0 * 2^n

theorem close (s : Positions) (p : ℕ → Product A B C) {r x y : ℕ}
    (size : s.card ≤ r) (far : ∀ h : Labels A, 4 ≤ (wordsOf s p h).card)
    (a : 2 * weightCount (wordsOf s p) 4 + weightCount (wordsOf s p) 5 ≤ x)
    (d : 2 * weightCount (wordsOf s p) 4 + weightCount (wordsOf s p) 5 +
      weightCount (wordsOf s p) 6 ≤ y) (m : margin (Fintype.card A) r x y) : False := by
  obtain ⟨b,pos,zero,b4,b5,b6,strict⟩ := m
  have bound := activationBound s p size (fun h => lt_of_lt_of_le (by decide : 0 < 4) (far h)) b pos
  apply strict.not_ge
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let w := wordsOf s p
  let f := weightCount w 4
  let g := weightCount w 5
  let z := weightCount w 6
  have eval : (∑ h : Labels A, b (w h).card) = b 4 * (f:ℤ) + b 5 * g + b 6 * z := by
    simp only [f,g,z,weightCount,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro h _
    have := far h
    change 4 ≤ (w h).card at this
    by_cases large : 6 < (w h).card
    · simp [zero _ large, show (w h).card ≠ 4 by omega, show (w h).card ≠ 5 by omega,
        show (w h).card ≠ 6 by omega]
    rcases show (w h).card = 4 ∨ (w h).card = 5 ∨ (w h).card = 6 by omega with h|h|h <;> simp [h]
  change 2*f+g ≤ x at a
  change 2*f+g+z ≤ y at d
  rw [eval]
  have h4 : (f:ℤ) ≤ ↑(x/2) := by omega
  have h5 : 2*(f:ℤ)+g ≤ x := by omega
  have h6 : 2*(f:ℤ)+g+z ≤ y := by omega
  calc
    _ = b 0 + (b 4-2*b 5)*f + (b 5-b 6)*(2*(f:ℤ)+g) + b 6*(2*(f:ℤ)+g+z) := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr b4)))
      (mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr b5))) (mul_le_mul_of_nonneg_left h6 b6)
end Sudriter.WeightDual
