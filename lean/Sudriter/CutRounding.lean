module
public import Sudriter.Rules.Capacity
@[expose] public section
noncomputable section
namespace Sudriter.Rounding
open Finset Module
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B]

/-- Every derivation starts with genuine contractions. Its internal
nodes combine earlier rows with nonnegative integral multipliers. -/
inductive Derivation (T : TensorF2 A B C) : (Vec A → ℕ) → ℕ → Prop where
  | point (h : Vec A) : Derivation T (fun x => if dot h x ≠ 0 then 1 else 0)
      (finrank K (colSpan (Contraction T h)))
  | round {I : Type} (rows : Finset I) (price value : I → ℕ) (cost : I → Vec A → ℕ)
      (divisor need : ℕ) (charge : Vec A → ℕ)
      (premises : ∀ i ∈ rows, Derivation T (cost i) (value i))
      (positive : 0 < divisor)
      (localBound : ∀ x, (∑ i ∈ rows, price i * cost i x) ≤ divisor * charge x)
      (rounded : need = 0 ∨ divisor * (need-1) < ∑ i ∈ rows, price i * value i) :
      Derivation T charge need

theorem valid {T : TensorF2 A B C} {cost : Vec A → ℕ} {need : ℕ}
    (proof : Derivation T cost need) (s : Finset ℕ) (p : ℕ → Product A B C)
    (eq : T = expand s p) : need ≤ ∑ j ∈ s, cost (p j).x := by
  induction proof with
  | point h =>
    subst T
    simpa only [active,card_filter] using contraction s p h
  | round rows price value c d v f _ _ budget gap ih =>
    rcases gap with zero | lt
    · exact zero.le.trans (Nat.zero_le _)
    by_contra! h
    apply lt.not_ge
    calc
      _ ≤ ∑ i ∈ rows, price i * (∑ j ∈ s, c i (p j).x) :=
        sum_le_sum (fun i hi => Nat.mul_le_mul_left _ (ih i hi))
      _ = ∑ j ∈ s, ∑ i ∈ rows, price i * c i (p j).x := by
        simp only [mul_sum]
        rw [sum_comm]
      _ ≤ ∑ j ∈ s, d * f (p j).x := sum_le_sum (fun j _ => budget (p j).x)
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt h)

structure Evidence (T : TensorF2 A B C) (r : ℕ) where
  cost : Vec A → ℕ
  need : ℕ
  derivation : Derivation T cost need
  peak : ℕ
  bounded : ∀ x, cost x ≤ peak
  gap : r * peak < need

theorem sound {T : TensorF2 A B C} {r : ℕ} (e : Evidence T r) : Exclusion T r := by
  rintro ⟨s,p,hs,eq⟩
  apply e.gap.not_ge
  apply (valid e.derivation s p eq).trans
  exact (sum_le_card_nsmul _ _ _ (fun i _ => e.bounded (p i).x)).trans (Nat.mul_le_mul_right _ hs)

end Sudriter.Rounding
