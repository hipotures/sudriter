module
public import Sudriter.Rules.TriplePacking
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive TriplePackingLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : Radius.TripleEvidence T r) : TriplePackingLeaf T r 24 0
  | axisB (e : Radius.TripleEvidence (fun b a c => T a b c) r) : TriplePackingLeaf T r 24 1
  | axisC (e : Radius.TripleEvidence (fun c a b => T a b c) r) : TriplePackingLeaf T r 24 2

theorem triplePackingTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : TriplePackingLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (triplePacking e fits).elim
  | axisB e => exact (triplePacking e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (triplePacking e (swapLast (reverseAxes fits))).elim

theorem triplePackingRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : TriplePackingLeaf T r op axis) : Exclusion T r := refutation (triplePackingTree leaf)
end Sudriter
