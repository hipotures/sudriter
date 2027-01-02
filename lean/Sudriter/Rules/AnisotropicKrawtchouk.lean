module
public import Sudriter.AnisotropicKrawtchouk
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem anisotropicKrawtchouk {T : TensorF2 A B C} {r : ℕ}
    (e : AnisotropicKrawtchouk.Evidence T r) :
    Exclusion T r := AnisotropicKrawtchouk.sound e
end Sudriter
