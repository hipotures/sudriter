module
public import Sudriter.RadialCharge
@[expose] public section
noncomputable section
namespace Sudriter.Distribution
open Finset Module WeightDual
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B]

/-- Every activation word has weight at least the rank of the corresponding
contraction. The maximum over that entire interval covers any distribution. -/
structure Evidence (T : TensorF2 A B C) (r : ℕ) where
  score : ℕ → ℤ
  upper : Labels A → ℤ
  concise : ∀ h, 0 < finrank K (supportAt T h)
  envelope : ∀ h w, finrank K (supportAt T h) ≤ w → w ≤ r → score w ≤ upper h
  positive : ∀ j ≤ r, 0 ≤ transform score r j
  gap : score 0 + ∑ h, upper h < 0

theorem sound {T : TensorF2 A B C} {r : ℕ} (e : Evidence T r) : Exclusion T r := by
  rintro ⟨s,p,hs,rfl⟩
  have far (h : Labels A) : 0 < (wordsOf s p h).card :=
    (e.concise h).trans_le (contraction s p h.val)
  have bd := activationBound s p hs far e.score e.positive
  have small : (∑ h : Labels A, e.score (wordsOf s p h).card) ≤ ∑ h, e.upper h := by
    refine sum_le_sum (fun h _ => e.envelope h _ (contraction s p h.val) ?_)
    exact (card_le_card (filter_subset _ _)).trans hs
  have neg := (add_le_add_right small (e.score 0)).trans_lt e.gap
  have pos := mul_nonneg (e.positive 0 (Nat.zero_le _)) (show (0:ℤ) ≤ 2 ^ Fintype.card A by positivity)
  exact (mul_neg_of_pos_of_neg (show (0:ℤ) < 2 ^ r by positivity) neg).not_ge (pos.trans bd)

end Sudriter.Distribution
