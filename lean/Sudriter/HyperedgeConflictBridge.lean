module
public import Sudriter.Rules.HyperedgeConflict
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive HyperedgeConflictLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : HyperedgeConflict.Evidence T r) : HyperedgeConflictLeaf T r 38 0
  | axisB (e : HyperedgeConflict.Evidence (fun b a c => T a b c) r) : HyperedgeConflictLeaf T r 38 1
  | axisC (e : HyperedgeConflict.Evidence (fun c a b => T a b c) r) : HyperedgeConflictLeaf T r 38 2

theorem hyperedgeConflictTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : HyperedgeConflictLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (hyperedgeConflict e fits).elim
  | axisB e => exact (hyperedgeConflict e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (hyperedgeConflict e (swapLast (reverseAxes fits))).elim

theorem hyperedgeConflictRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : HyperedgeConflictLeaf T r op axis) : Exclusion T r := refutation (hyperedgeConflictTree leaf)
end Sudriter
