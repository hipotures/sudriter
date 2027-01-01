module
public import Sudriter.RadiusBounds
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem triplePacking {T : TensorF2 A B C} {r : ℕ} (e : Radius.TripleEvidence T r) :
    Exclusion T r := Radius.sound e
end Sudriter
