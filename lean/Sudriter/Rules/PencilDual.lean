module
public import Sudriter.PencilDual
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem pencilDual {T : TensorF2 A B C} {r : ℕ} (e : PencilDual.Evidence T r) :
    Exclusion T r := PencilDual.sound e
end Sudriter
