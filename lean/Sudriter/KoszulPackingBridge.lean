module
public import Sudriter.Rules.KoszulPacking
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive KoszulPackingLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : Exterior.Evidence T r) : KoszulPackingLeaf T r 29 0
  | axisB (e : Exterior.Evidence (fun b a c => T a b c) r) : KoszulPackingLeaf T r 29 1
  | axisC (e : Exterior.Evidence (fun c a b => T a b c) r) : KoszulPackingLeaf T r 29 2

theorem koszulPackingTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : KoszulPackingLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (koszulPacking e fits).elim
  | axisB e => exact (koszulPacking e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (koszulPacking e (swapLast (reverseAxes fits))).elim

theorem koszulPackingRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : KoszulPackingLeaf T r op axis) : Exclusion T r := refutation (koszulPackingTree leaf)
end Sudriter
