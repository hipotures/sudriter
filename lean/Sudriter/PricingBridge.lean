module
public import Sudriter.Rules.BasisPricing
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive BasisPricingLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : PricingEvidence T r) : BasisPricingLeaf T r 21 0
  | axisB (e : PricingEvidence (fun b a c => T a b c) r) : BasisPricingLeaf T r 21 1
  | axisC (e : PricingEvidence (fun c a b => T a b c) r) : BasisPricingLeaf T r 21 2

theorem basisPricingTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : BasisPricingLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (basisPricing e fits).elim
  | axisB e => exact (basisPricing e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (basisPricing e (swapLast (reverseAxes fits))).elim

theorem basisPricingRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : BasisPricingLeaf T r op axis) : Exclusion T r := refutation (basisPricingTree leaf)
end Sudriter
