module
public import Sudriter.Rules.WeightDistribution
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive WeightDistributionLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : Distribution.Evidence T r) : WeightDistributionLeaf T r 31 0
  | axisB (e : Distribution.Evidence (fun b a c => T a b c) r) : WeightDistributionLeaf T r 31 1
  | axisC (e : Distribution.Evidence (fun c a b => T a b c) r) : WeightDistributionLeaf T r 31 2

theorem weightDistributionTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : WeightDistributionLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (weightDistribution e fits).elim
  | axisB e => exact (weightDistribution e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (weightDistribution e (swapLast (reverseAxes fits))).elim

theorem weightDistributionRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : WeightDistributionLeaf T r op axis) : Exclusion T r := refutation (weightDistributionTree leaf)
end Sudriter
