module
public import Sudriter.Rules.DisjointSupport
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive DisjointSupportLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : DisjointWeights.Evidence T r) : DisjointSupportLeaf T r 30 0
  | axisB (e : DisjointWeights.Evidence (fun b a c => T a b c) r) : DisjointSupportLeaf T r 30 1
  | axisC (e : DisjointWeights.Evidence (fun c a b => T a b c) r) : DisjointSupportLeaf T r 30 2

theorem disjointSupportTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : DisjointSupportLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (disjointSupport e fits).elim
  | axisB e => exact (disjointSupport e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (disjointSupport e (swapLast (reverseAxes fits))).elim

theorem disjointSupportRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : DisjointSupportLeaf T r op axis) : Exclusion T r := refutation (disjointSupportTree leaf)
end Sudriter
