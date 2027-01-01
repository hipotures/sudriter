module
public import Sudriter.Coding
@[expose] public section
noncomputable section
namespace Sudriter
open Finset Module
abbrev Positions := Finset ℕ

/-- After restriction to a set of positions, two error patterns have the
same syndrome exactly when their symmetric difference is a word. -/
structure Chart {H : Type} (u : Positions) (word : H → Positions) (q : ℕ) where
  syn : Positions → Fin q
  clash : ∀ x y, x ⊆ u → y ⊆ u → x ≠ y → syn x = syn y →
    ∃ h, word h = symmDiff x y
  pair : ∀ h i j, i ≠ j → word h = {i,j} → syn {i} = syn {j}
  zero : ∀ h, syn (word h) = syn ∅
  unique : Function.Injective word

variable {A B C : Type} [Fintype A]
abbrev Labels (A : Type) := {h : Vec A // h ≠ 0}

theorem activationChart (s u : Positions) (p : ℕ → Product A B C)
    (far : ∀ h : Vec A, h ≠ 0 → 0 < (active s p h ∩ u).card) :
    Nonempty (Chart u (fun h : Labels A => active s p h.val ∩ u)
      (2 ^ (u.card - Fintype.card A))) := by
  classical
  let f : Vec A →ₗ[K] Vec ↥u := {
    toFun := fun h i => if i.val ∈ s then dot h (p i.val).x else 0
    map_add' := by
      intro h g
      funext i
      by_cases m : i.val ∈ s <;> simp [m,dot,add_mul,sum_add_distrib]
    map_smul' := by
      intro a h
      funext i
      by_cases m : i.val ∈ s <;> simp [m,dot,smul_eq_mul,mul_sum,mul_assoc] }
  have bit : ∀ h (i : ↥u), i.val ∈ active s p h ∩ u ↔ f h i ≠ 0 := by
    intro h i
    change _ ↔ (if i.val ∈ s then dot h (p i.val).x else 0) ≠ 0
    by_cases m : i.val ∈ s <;> simp [active,m]
  have inj : Function.Injective f := by
    intro h g e
    by_contra ne
    obtain ⟨i,hi⟩ := card_pos.mp (far (h-g) (sub_ne_zero.mpr ne))
    have nz := (bit _ ⟨i,(mem_inter.mp hi).2⟩).mp hi
    rw [map_sub,e,sub_self] at nz
    exact nz rfl
  let U := LinearMap.range f
  let _ : Finite (Vec ↥u ⧸ U) := Finite.of_surjective _ (Submodule.mkQ_surjective U)
  let _ : Fintype (Vec ↥u ⧸ U) := Fintype.ofFinite _
  have size : Fintype.card (Vec ↥u ⧸ U) = 2 ^ (u.card - Fintype.card A) := by
    have dim := U.finrank_quotient_add_finrank
    have code : finrank K U = Fintype.card A :=
      (LinearMap.finrank_range_of_inj inj).trans (finrank_pi K)
    have ambient : finrank K (Vec ↥u) = u.card := by
      rw [finrank_pi,Fintype.card_coe]
    rw [code,ambient] at dim
    rw [Module.card_eq_pow_finrank (K := K),ZMod.card]
    congr 1
    omega
  let err := fun (x : Positions) (i : ↥u) => if i.val ∈ x then (1 : K) else 0
  let tag := Fintype.equivFinOfCardEq size
  have rep (h : Vec A) : err (active s p h ∩ u) = f h := by
    funext i
    unfold err
    simp only [bit]
    generalize f h i = v
    revert v
    decide
  refine ⟨⟨fun x => tag (U.mkQ (err x)), ?_, ?_, ?_, ?_⟩⟩
  · intro x y xs ys ne eq
    obtain ⟨h,he⟩ := (Submodule.Quotient.eq U).mp (tag.injective eq)
    change f h = err x - err y at he
    have nz : h ≠ 0 := by
      intro zero
      rw [zero,map_zero] at he
      have same := sub_eq_zero.mp he.symm
      apply ne
      ext i
      by_cases hi : i ∈ u
      · have val := congrFun same ⟨i,hi⟩
        by_cases ix : i ∈ x <;> by_cases iy : i ∈ y <;> simp [err,ix,iy] at val ⊢
      · exact iff_of_false (fun hx => hi (xs hx)) (fun hy => hi (ys hy))
    refine ⟨⟨h,nz⟩,?_⟩
    ext i
    by_cases hi : i ∈ u
    · change (⟨i,hi⟩ : ↥u).val ∈ active s p h ∩ u ↔ _
      rw [bit,he]
      by_cases ix : i ∈ x <;> by_cases iy : i ∈ y <;> simp [err,ix,iy,mem_symmDiff]
    · have ix : i ∉ x := fun hx => hi (xs hx)
      have iy : i ∉ y := fun hy => hi (ys hy)
      simp [hi,ix,iy,mem_symmDiff]
  · intro h i j ne hw
    apply congrArg tag
    apply (Submodule.Quotient.eq U).mpr
    refine ⟨h.val,?_⟩
    rw [← rep,hw]
    funext a
    by_cases left : a.val = i <;> by_cases right : a.val = j <;>
      simp [err,left,right,ne,Ne.symm ne,show -(1 : K) = 1 by decide]
  · intro h
    apply congrArg tag
    apply (Submodule.Quotient.eq U).mpr
    refine ⟨h.val,?_⟩
    rw [rep,show err ∅ = 0 by funext i; simp [err],sub_zero]
  · intro h g eq
    apply Subtype.ext
    apply inj
    rw [← rep, ← rep]
    exact congrArg err eq

theorem diffSize (x y : Positions) :
    (symmDiff x y).card + 2 * (x ∩ y).card = x.card + y.card := by
  have e : symmDiff x y = (x ∪ y) \ (x ∩ y) := by
    ext i
    simp only [mem_symmDiff,mem_sdiff,mem_union,mem_inter]
    grind
  have inc : x ∩ y ⊆ x ∪ y := inter_subset_left.trans subset_union_left
  rw [e,card_sdiff_of_subset inc]
  have := card_le_card inc
  have := card_union_add_card_inter x y
  omega

variable {H : Type} [Fintype H] {u : Positions} {w : H → Positions} {q : ℕ}

/-- Count directed collisions by syndrome. A fixed first error and label
determine the second error, even when the two supports overlap. -/
theorem chartCharge (c : Chart u w q) (errors : Finset Positions)
    (inside : ∀ e ∈ errors, e ⊆ u)
    (bill : H → Finset Positions)
    (charge : ∀ h x y, x ∈ errors → y ∈ errors → w h = symmDiff x y → x ∈ bill h) :
    2 * (∑ i, ((errors.filter fun x => c.syn x = i).card).choose 2)
      ≤ ∑ h, (bill h).card := by
  classical
  let cost := fun x => ((errors.filter fun y => c.syn y = c.syn x).erase x).card
  have per (i : Fin q) : 2 * (errors.filter fun x => c.syn x = i).card.choose 2 =
      ∑ x ∈ errors with c.syn x = i, cost x := by
    let fiber := errors.filter fun x => c.syn x = i
    have eq : ∀ x ∈ fiber, cost x = fiber.card - 1 := by
      intro x hx
      unfold cost
      rw [(mem_filter.mp hx).2]
      exact card_erase_of_mem hx
    change 2 * fiber.card.choose 2 = ∑ x ∈ fiber, cost x
    rw [sum_congr rfl eq,sum_const,smul_eq_mul]
    cases he : fiber.card with
    | zero => decide
    | succ n => have := chooseTwoDouble (n+1); simp only [Nat.succ_sub_one]; nlinarith
  rw [mul_sum,sum_congr rfl (fun i _ => per i),sum_fiberwise]
  calc
    _ ≤ ∑ x ∈ errors, (univ.filter fun h => x ∈ bill h).card := by
      apply sum_le_sum
      intro x hx
      apply le_trans _ (card_image_le (f := fun h => symmDiff x (w h)))
      apply card_le_card
      intro y hy
      obtain ⟨ne,mem⟩ := mem_erase.mp hy
      obtain ⟨hit,eq⟩ := mem_filter.mp mem
      obtain ⟨h,hw⟩ := c.clash x y (inside _ hx) (inside _ hit) ne.symm eq.symm
      refine mem_image.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,charge h x y hx hit hw⟩,?_⟩
      rw [hw]
      ext i
      simp only [mem_symmDiff]
      grind
    _ = ∑ h, (errors.filter fun x => x ∈ bill h).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ _ := sum_le_sum fun h _ => card_le_card fun _ hx => (mem_filter.mp hx).2
end Sudriter
