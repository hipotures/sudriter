module
public import Sudriter.SharedProducts
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

attribute [local instance] Shared.Evidence.fd Shared.Evidence.fe

theorem sharedProducts {T : TensorF2 A B C} {r : ℕ} (e : Shared.Evidence T r) :
    Exclusion T r := Shared.sharedProducts e.one e.cover
end Sudriter
