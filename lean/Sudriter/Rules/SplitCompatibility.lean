module
public import Sudriter.PlanePrices
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem splitCompatibility {T : TensorF2 A B C} {r : ℕ} (e : Plane.Evidence T r) :
    Exclusion T r := Plane.sound e
end Sudriter
