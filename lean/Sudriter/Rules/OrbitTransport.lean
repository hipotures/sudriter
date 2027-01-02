module
public import Sudriter.OrbitTransport
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem orbitTransport {T : TensorF2 A B C} {r : ℕ} (e : OrbitTransport.Evidence T r) :
    Exclusion T r := OrbitTransport.sound e
end Sudriter
