module
public import Sudriter.SimultaneousLifts
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem simultaneousLifts {F : Type} [Field F] [CharP F 2]
    {T : TensorF2 A B C} {r : ℕ} (e : SimultaneousLifts.Evidence F T r) :
    Exclusion T r := SimultaneousLifts.sound e
end Sudriter
