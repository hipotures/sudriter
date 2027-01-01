import Sudriter.BalancedCharge

/-!
A finite binary code inequality and a conditional exclusion at length 26.
The hypotheses on the numbers of short words are proved separately in the
research note. They are explicit parameters, not trusted kernel facts.
-/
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

def prices : ℕ → ℤ
  | 0 => 1254
  | 1 => 446
  | 2 => 234
  | 3 => 101
  | 4 => 47
  | 5 => 15
  | 6 => 5
  | _ => 0

def partialSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => partialSum f n + f n

theorem partialSum_eq (f : ℕ → ℤ) (n : ℕ) :
    partialSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [partialSum, ih, sum_range_succ]

def value26 (j : ℕ) : ℤ :=
  partialSum (fun i => (Nat.fast_choose j i : ℤ) *
    partialSum (fun k => (Nat.fast_choose (26-j) k : ℤ) *
      ((-1:ℤ)^i * prices (i+k))) (26-j+1)) (j+1)

theorem value26_eq (j : ℕ) : value26 j = transform prices 26 j := by
  simp only [value26,partialSum_eq,transform,Nat.choose_eq_fast_choose,nsmul_eq_mul]

set_option maxHeartbeats 1000000 in
theorem weights26 : transform prices 26 0 = 3192000 ∧
    ∀ j ≤ 26, 0 ≤ transform prices 26 j := by
  have pos : ∀ j : Fin 27, 0 ≤ value26 j.val := by decide +kernel
  refine ⟨?_,fun j hj => ?_⟩
  · rw [← value26_eq]
    decide +kernel
  rw [← value26_eq]
  exact pos ⟨j,by omega⟩


def count (C : Finset Positions) (k : ℕ) := (C.filter fun x => x.card = k).card

/-- Only the two upper bounds and the distance remain to be supplied
from the tensor, in addition to the basic linear code hypotheses. -/
theorem impossible26 (u : Positions) (C : Finset Positions)
    (len : u.card = 26) (size : C.card = 65536) (empty : ∅ ∈ C)
    (sub : ∀ x ∈ C, x ⊆ u) (closed : ∀ x ∈ C, ∀ y ∈ C, symmDiff x y ∈ C)
    (distance : ∀ x ∈ C, x ≠ ∅ → 4 ≤ x.card)
    (five : 2*count C 4 + count C 5 ≤ 26)
    (six : 2*count C 4 + count C 5 + count C 6 ≤ 266) : False := by
  have lower := dualBound u C sub closed prices (by rw [len]; exact weights26.2)
  rw [len,size,weights26.1] at lower
  have eval : (∑ x ∈ C, prices x.card) =
      1254 + 47*(count C 4 : ℤ) + 15*count C 5 + 5*count C 6 := by
    have single : (∑ x ∈ C, if x = ∅ then (1254:ℤ) else 0) = 1254 := by simp [empty]
    rw [← single]
    simp only [count,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    by_cases z : x = ∅
    · simp [z,prices]
    have := distance x hx z
    have cases : x.card = 4 ∨ x.card = 5 ∨ x.card = 6 ∨ ∃ l, x.card = l+7 := by
      by_cases large : x.card ≥ 7
      · exact Or.inr (Or.inr (Or.inr ⟨x.card - 7, by omega⟩))
      omega
    rcases cases with h|h|h|⟨l,h⟩ <;> simp [h,z,prices]
  rw [eval] at lower
  norm_num at lower
  omega

variable {A B C : Type} [Fintype A]

noncomputable def wordSet (s : Positions) (p : ℕ → Product A B C) :=
  univ.image (active s p)

/-- The two short-word caps are the interface to the external geometric
and pricing arguments. No finite computation is taken as a Lean premise
without explicitly quantifying its mathematical consequence. -/
theorem conditionalExclusion (T : TensorF2 A B C)
    [Fintype B] (dim : Fintype.card A = 16)
    (distance : ∀ h : Labels A, 4 ≤ Module.finrank K (colSpan (Contraction T h.val)))
    (caps : ∀ s p, T = expand s p → s.card ≤ 26 →
      let X := wordSet s p
      2 * count X 4 + count X 5 ≤ 26 ∧
        2 * count X 4 + count X 5 + count X 6 ≤ 266) : Exclusion T 26 := by
  rintro ⟨s,p,hs,rfl⟩
  let X := wordSet s p
  have far (h : Vec A) (hn : h ≠ 0) : 4 ≤ (active s p h).card :=
    (distance ⟨h,hn⟩).trans (contraction s p h)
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
    have := far (h-g) (sub_ne_zero.mpr ne)
    simp [lin,eq] at this
  have size : X.card = 65536 := by
    unfold X wordSet
    rw [card_image_of_injective _ inj,card_univ]
    simp [Vec,K,ZMod.card,dim]
  have zero : active s p 0 = ∅ := by simp [active,dot]
  obtain ⟨u,sub,len⟩ := Infinite.exists_superset_card_eq s _ hs
  obtain ⟨five,six⟩ := caps s p rfl hs
  apply impossible26 u X len size _ _ _ _ five six
  · exact mem_image.mpr ⟨0,mem_univ _,zero⟩
  · intro x hx
    obtain ⟨h,_,rfl⟩ := mem_image.mp hx
    exact (filter_subset _ _).trans sub
  · intro x hx y hy
    obtain ⟨h,_,rfl⟩ := mem_image.mp hx
    obtain ⟨g,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨h-g,mem_univ _,lin h g⟩
  intro x hx ne
  obtain ⟨h,_,rfl⟩ := mem_image.mp hx
  exact far h (fun e => ne (by rw [e,zero]))

end Sudriter.WeightDual

#print axioms Sudriter.WeightDual.sign_comm
#print axioms Sudriter.WeightDual.sign_diff
#print axioms Sudriter.WeightDual.character_nonneg
#print axioms Sudriter.WeightDual.orthogonal
#print axioms Sudriter.WeightDual.radial
#print axioms Sudriter.WeightDual.dualBound
#print axioms Sudriter.WeightDual.partialSum_eq
#print axioms Sudriter.WeightDual.value26_eq
#print axioms Sudriter.WeightDual.weights26
#print axioms Sudriter.WeightDual.impossible26
#print axioms Sudriter.WeightDual.conditionalExclusion
