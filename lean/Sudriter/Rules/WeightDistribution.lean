module
public import Sudriter.RankDistribution
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B]

theorem weightDistribution {T : TensorF2 A B C} {r : ℕ} (e : Distribution.Evidence T r) :
    Exclusion T r := Distribution.sound e
end Sudriter
