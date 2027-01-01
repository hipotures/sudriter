module
public import Sudriter.Rules.FactorRankCoverage
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive FactorRankCoverageLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : Coverage.Evidence T r) : FactorRankCoverageLeaf T r 28 0
  | axisB (e : Coverage.Evidence (fun b a c => T a b c) r) : FactorRankCoverageLeaf T r 28 1
  | axisC (e : Coverage.Evidence (fun c a b => T a b c) r) : FactorRankCoverageLeaf T r 28 2

theorem factorRankCoverageTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : FactorRankCoverageLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (factorRankCoverage e fits).elim
  | axisB e => exact (factorRankCoverage e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (factorRankCoverage e (swapLast (reverseAxes fits))).elim

theorem factorRankCoverageRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : FactorRankCoverageLeaf T r op axis) : Exclusion T r := refutation (factorRankCoverageTree leaf)
end Sudriter
