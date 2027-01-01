module
public import Sudriter.Puncturing
@[expose] public section
noncomputable section
namespace Sudriter
open Finset Module
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B]

def punctureMargin (n r four five limit groups : ℕ) :=
  ∀ f ≤ min four (min limit ((groups + five)/2)),
    3 * (r*f + 5 * min (four + five - f) (groups + five - 2*f)) <
      r * energyFloor ((r-1) + (r-1).choose 2) (2^(r-1-n)-1)

def exactRankCount (T : TensorF2 A B C) (k : ℕ) :=
  (univ.filter fun h : Labels A => finrank K (colSpan (Contraction T h.val)) = k).card

theorem punctureFromCaps (T : TensorF2 A B C) (r limit groups : ℕ)
    (distance : ∀ h : Labels A, 4 ≤ finrank K (colSpan (Contraction T h.val)))
    (caps : ∀ s p, s.card ≤ r → T = expand s p →
      let w := fun h : Labels A => active s p h.val
      weightCount w 4 ≤ limit ∧ 2 * weightCount w 4 + weightCount w 5 ≤ groups + exactRankCount T 5)
    (margin : punctureMargin (Fintype.card A) r (exactRankCount T 4)
      (exactRankCount T 5) limit groups) : Exclusion T r := by
  classical
  rintro ⟨s,p,hs,rfl⟩
  obtain ⟨u,sub,sz⟩ := Infinite.exists_superset_card_eq s r hs
  let w := fun h : Labels A => active s p h.val
  have far (h : Labels A) : 4 ≤ (w h).card := (distance h).trans (contraction s p h.val)
  have low := punctureEnergy s u p sub far
  rw [sz] at low
  obtain ⟨l,g⟩ := caps s p hs rfl
  have counts : weightCount w 4 ≤ exactRankCount (expand s p) 4 ∧
      weightCount w 4 + weightCount w 5 ≤
        exactRankCount (expand s p) 4 + exactRankCount (expand s p) 5 := by
    simp only [weightCount,exactRankCount,card_filter,← sum_add_distrib]
    constructor <;> apply sum_le_sum <;> intro h _ <;>
      have lo := distance h <;>
      have hi : finrank K (colSpan (Contraction (expand s p) h.val)) ≤ (w h).card :=
        contraction s p h.val <;> split_ifs <;> omega
  change weightCount w 4 ≤ limit at l
  change 2 * weightCount w 4 + weightCount w 5 ≤ _ at g
  have lt := margin (weightCount w 4) (by omega)
  apply (not_le_of_gt lt) (low.trans _)
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  change weightCount w 5 ≤ _
  omega

theorem rawPuncturedCode (T : TensorF2 A B C) (r : ℕ)
    (distance : ∀ h : Labels A, 4 ≤ finrank K (colSpan (Contraction T h.val)))
    (margin : punctureMargin (Fintype.card A) r (exactRankCount T 4)
      (exactRankCount T 5) (exactRankCount T 4) (2 * exactRankCount T 4)) : Exclusion T r := by
  apply punctureFromCaps T r _ _ distance _ margin
  rintro s p _ rfl
  simp only [weightCount,exactRankCount,card_filter,mul_sum,← sum_add_distrib]
  constructor <;> apply sum_le_sum <;> intro h _ <;>
    have lo := distance h <;> have hi := contraction s p h.val <;> split_ifs <;> omega
end Sudriter
