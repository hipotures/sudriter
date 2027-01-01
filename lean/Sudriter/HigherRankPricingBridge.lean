module
public import Sudriter.Rules.HigherRankPricing
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive HigherRankPricingLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : Higher.Evidence T r) : HigherRankPricingLeaf T r 23 0
  | axisB (e : Higher.Evidence (fun b a c => T a b c) r) : HigherRankPricingLeaf T r 23 1
  | axisC (e : Higher.Evidence (fun c a b => T a b c) r) : HigherRankPricingLeaf T r 23 2

theorem higherRankPricingTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : HigherRankPricingLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (higherRankPricing e fits).elim
  | axisB e => exact (higherRankPricing e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (higherRankPricing e (swapLast (reverseAxes fits))).elim

theorem higherRankPricingRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : HigherRankPricingLeaf T r op axis) : Exclusion T r := refutation (higherRankPricingTree leaf)
end Sudriter
