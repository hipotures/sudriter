module
public import Sudriter.DisjointWeights
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem disjointSupport {T : TensorF2 A B C} {r : ℕ} (e : DisjointWeights.Evidence T r) :
    Exclusion T r := DisjointWeights.sound e
end Sudriter
