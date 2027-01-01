module
public import Sudriter.ExteriorRank
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem koszulPacking {T : TensorF2 A B C} {r : ℕ} (e : Exterior.Evidence T r) :
    Exclusion T r := Exterior.sound e
end Sudriter
