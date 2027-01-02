module
public import Sudriter.CoupledConductors
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem coupledConductors {T : TensorF2 A B C} {r : ℕ} (e : CoupledConductors.Evidence T r) :
    Exclusion T r := CoupledConductors.sound e
end Sudriter
