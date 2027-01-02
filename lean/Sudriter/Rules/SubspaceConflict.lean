module
public import Sudriter.SubspaceConflict
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem subspaceConflict {T : TensorF2 A B C} {r : ℕ} (e : SubspaceConflict.Evidence T r) :
    Exclusion T r := SubspaceConflict.sound e
end Sudriter
