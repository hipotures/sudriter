module
public import Sudriter.Rules.SplitCompatibility
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive SplitCompatibilityLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : Plane.Evidence T r) : SplitCompatibilityLeaf T r 26 0
  | axisB (e : Plane.Evidence (fun b a c => T a b c) r) : SplitCompatibilityLeaf T r 26 1
  | axisC (e : Plane.Evidence (fun c a b => T a b c) r) : SplitCompatibilityLeaf T r 26 2

theorem splitCompatibilityTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : SplitCompatibilityLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (splitCompatibility e fits).elim
  | axisB e => exact (splitCompatibility e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (splitCompatibility e (swapLast (reverseAxes fits))).elim

theorem splitCompatibilityRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : SplitCompatibilityLeaf T r op axis) : Exclusion T r := refutation (splitCompatibilityTree leaf)
end Sudriter
