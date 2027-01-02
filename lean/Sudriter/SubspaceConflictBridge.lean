module
public import Sudriter.Rules.SubspaceConflict
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive SubspaceConflictLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : SubspaceConflict.Evidence T r) : SubspaceConflictLeaf T r 36 0
  | axisB (e : SubspaceConflict.Evidence (fun b a c => T a b c) r) : SubspaceConflictLeaf T r 36 1
  | axisC (e : SubspaceConflict.Evidence (fun c a b => T a b c) r) : SubspaceConflictLeaf T r 36 2

theorem subspaceConflictTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : SubspaceConflictLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (subspaceConflict e fits).elim
  | axisB e => exact (subspaceConflict e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (subspaceConflict e (swapLast (reverseAxes fits))).elim

theorem subspaceConflictRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : SubspaceConflictLeaf T r op axis) : Exclusion T r := refutation (subspaceConflictTree leaf)
end Sudriter
