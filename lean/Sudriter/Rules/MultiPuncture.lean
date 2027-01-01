module
public import Sudriter.DoublePuncture
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem multiPuncture {T : TensorF2 A B C} {r : ℕ} (e : Radius.DoubleEvidence T r) :
    Exclusion T r := Radius.sound e
end Sudriter
