module
public import Sudriter.TriplePrices
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem inverseTriple {T : TensorF2 A B C} {r : ℕ} (e : Inverse.Evidence T r) :
    Exclusion T r := Inverse.sound e
end Sudriter
