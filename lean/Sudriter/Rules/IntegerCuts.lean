module
public import Sudriter.CutRounding
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B]

theorem integerCuts {T : TensorF2 A B C} {r : ℕ} (e : Rounding.Evidence T r) :
    Exclusion T r := Rounding.sound e
end Sudriter
