module
public import Sudriter.Coverage
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem factorRankCoverage {T : TensorF2 A B C} {r : ℕ} (e : Coverage.Evidence T r) :
    Exclusion T r := Coverage.sound e
end Sudriter
