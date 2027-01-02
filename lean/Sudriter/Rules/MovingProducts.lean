module
public import Sudriter.MovingProducts
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem movingProducts {T : TensorF2 A B C} {r : ℕ} (e : MovingProducts.Evidence T r) :
    Exclusion T r := MovingProducts.sound e
end Sudriter
