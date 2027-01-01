module
public import Sudriter.GroupCaps
@[expose] public section
noncomputable section
namespace Sudriter
open Module
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- Reconstructed by replay from the oriented tensor. Untracked masks
have individual tags. The two sides can select different membership caps. -/
structure PuncturedEvidence (T : TensorF2 A B C) (r : ℕ) where
  distance : ∀ h : Labels A, 4 ≤ finrank K (supportAt T h)
  groupsA : ℕ
  groupsB : ℕ
  limitA : ℕ
  limitB : ℕ
  left : SideBudget T r limitA groupsA
  right : SideBudget (flipBC T) r limitB groupsB
  margin : punctureMargin (Fintype.card A) r (exactRankCount T 4)
    (exactRankCount T 5) (min limitA limitB) (groupsA+groupsB)

theorem puncturedCode {T : TensorF2 A B C} {r : ℕ} (e : PuncturedEvidence T r) :
    Exclusion T r :=
  supportGroupPuncturedCode T r _ _ _ _ e.distance e.left e.right e.margin
end Sudriter
