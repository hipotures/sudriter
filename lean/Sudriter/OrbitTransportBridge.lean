module
public import Sudriter.Rules.OrbitTransport
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive OrbitTransportLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : OrbitTransport.Evidence T r) : OrbitTransportLeaf T r 34 0
  | axisB (e : OrbitTransport.Evidence (fun b a c => T a b c) r) : OrbitTransportLeaf T r 34 1
  | axisC (e : OrbitTransport.Evidence (fun c a b => T a b c) r) : OrbitTransportLeaf T r 34 2

theorem orbitTransportTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : OrbitTransportLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (orbitTransport e fits).elim
  | axisB e => exact (orbitTransport e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (orbitTransport e (swapLast (reverseAxes fits))).elim

theorem orbitTransportRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : OrbitTransportLeaf T r op axis) : Exclusion T r := refutation (orbitTransportTree leaf)
end Sudriter
