module
public import Sudriter.Rules.InverseTriple
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive InverseTripleLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : Inverse.Evidence T r) : InverseTripleLeaf T r 27 0
  | axisB (e : Inverse.Evidence (fun b a c => T a b c) r) : InverseTripleLeaf T r 27 1
  | axisC (e : Inverse.Evidence (fun c a b => T a b c) r) : InverseTripleLeaf T r 27 2

theorem inverseTripleTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : InverseTripleLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (inverseTriple e fits).elim
  | axisB e => exact (inverseTriple e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (inverseTriple e (swapLast (reverseAxes fits))).elim

theorem inverseTripleRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : InverseTripleLeaf T r op axis) : Exclusion T r := refutation (inverseTripleTree leaf)
end Sudriter
