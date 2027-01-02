module
public import Sudriter.MovingSkew
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem movingSkew {T : TensorF2 A B C} {r : ℕ} (e : MovingSkew.Evidence T r) :
    Exclusion T r := MovingSkew.sound e

theorem movingSkewGeneral {K : Type} [Field K] [CharP K 2] [Infinite K]
    {der : MovingSkew.Char2Der K} {T : TensorF2 A B C} {r : ℕ}
    (e : MovingSkew.GeneralEvidence K der T r) :
    Exclusion T r := MovingSkew.sound_general e
end Sudriter
