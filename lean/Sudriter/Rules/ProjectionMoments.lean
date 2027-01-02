module
public import Sudriter.ProjectionMoments

@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem projectionMoments {T : TensorF2 A B C} {r : ℕ} (e : ProjectionMoments.Evidence T r) :
    Exclusion T r := ProjectionMoments.sound e
end Sudriter
