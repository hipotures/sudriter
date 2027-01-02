module
public import Sudriter.HyperedgeConflict
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem hyperedgeConflict {T : TensorF2 A B C} {r : ℕ} (e : HyperedgeConflict.Evidence T r) :
    Exclusion T r := HyperedgeConflict.sound e
end Sudriter
