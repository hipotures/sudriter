module
public import Sudriter.SkewAugmentation
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem skewAugmentation {F : Type} [Field F] [CharP F 2]
    {T : TensorF2 A B C} {r : ℕ} (e : SkewAugmentation.Evidence F T r) :
    Exclusion T r := SkewAugmentation.sound e
end Sudriter
