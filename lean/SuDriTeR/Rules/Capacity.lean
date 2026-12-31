module
public import SuDriTeR.Rules.Contraction
@[expose] public section
namespace SuDriTeR
open Finset Module
variable {A B C : Type} [Fintype A] [Fintype B]

/-- An integer dual certificate works for every length below the cap too. -/
theorem capacity (T : TensorF2 A B C) (masks : Finset (Vec A)) (w : Vec A → ℕ)
    (r cost : ℕ) (budget : ∀ x, (∑ h ∈ masks, if dot h x ≠ 0 then w h else 0) ≤ cost)
    (gap : r * cost < ∑ h ∈ masks, w h * finrank K (colSpan (Contraction T h))) :
    Exclusion T r := by
  rintro ⟨s,p,hs,rfl⟩
  apply gap.not_ge
  calc
    _ ≤ ∑ h ∈ masks, w h * (active s p h).card :=
      sum_le_sum fun h _ => Nat.mul_le_mul_left _ (contraction s p h)
    _ = ∑ n ∈ s, ∑ h ∈ masks, if dot h (p n).x ≠ 0 then w h else 0 := by
      rw [sum_comm]
      simp [active,card_filter,mul_sum]
    _ ≤ s.card • cost := sum_le_card_nsmul _ _ _ (fun n _ => budget (p n).x)
    _ ≤ _ := Nat.mul_le_mul_right _ hs
end SuDriTeR
