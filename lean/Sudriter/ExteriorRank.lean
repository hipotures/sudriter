module
public import Sudriter.BlockRank
@[expose] public section
noncomputable section
namespace Sudriter.Exterior
open Finset
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- The checker constructs the exterior matrix over binary scalars.
The bound only needs the peak rank, verified on every local input. -/
structure Evidence (T : TensorF2 A B C) (r : ℕ) where
  D : Type
  E : Type
  [fd : Fintype D]
  [fe : Fintype E]
  phi : Block.Map A D E
  peak : ℕ
  verified : ∀ x, Block.cost phi x ≤ peak
  gap : r * peak < (Block.flat T phi).rank

attribute [local instance] Evidence.fd Evidence.fe

theorem sound {T : TensorF2 A B C} {r : ℕ} (e : Evidence T r) : Exclusion T r := by
  rintro ⟨s,p,hs,rfl⟩
  apply e.gap.not_ge
  apply (Block.lower s p e.phi).trans
  exact (sum_le_card_nsmul _ _ _ (fun i _ => e.verified (p i).x)).trans
    (Nat.mul_le_mul_right _ hs)

end Sudriter.Exterior
