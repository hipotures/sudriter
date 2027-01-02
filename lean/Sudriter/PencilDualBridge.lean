module
public import Sudriter.Rules.PencilDual
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive PencilDualLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : PencilDual.Evidence T r) : PencilDualLeaf T r 35 0
  | axisB (e : PencilDual.Evidence (fun b a c => T a b c) r) : PencilDualLeaf T r 35 1
  | axisC (e : PencilDual.Evidence (fun c a b => T a b c) r) : PencilDualLeaf T r 35 2

theorem pencilDualTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : PencilDualLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (pencilDual e fits).elim
  | axisB e => exact (pencilDual e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (pencilDual e (swapLast (reverseAxes fits))).elim

theorem pencilDualRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : PencilDualLeaf T r op axis) : Exclusion T r := refutation (pencilDualTree leaf)
end Sudriter
