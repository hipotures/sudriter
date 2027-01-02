module
public import Sudriter.OutputTransfer
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem outputTransfer {T : TensorF2 A B C} {r : ℕ} (e : OutputTransfer.Evidence T r) :
    Exclusion T r := OutputTransfer.sound e
end Sudriter
