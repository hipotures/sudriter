module
public import Sudriter.Rules.PuncturedCode
public import Sudriter.Rules.MixedDistancePacking
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- The mask coordinate comes first in Contraction. The remaining factors
keep their original order, as in the wire verifier. -/
inductive CodingLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | punctureA (e : PuncturedEvidence T r) : CodingLeaf T r 19 0
  | punctureB (e : PuncturedEvidence (fun b a c => T a b c) r) : CodingLeaf T r 19 1
  | punctureC (e : PuncturedEvidence (fun c a b => T a b c) r) : CodingLeaf T r 19 2
  | mixedA (e : MixedEvidence T r) : CodingLeaf T r 20 0
  | mixedB (e : MixedEvidence (fun b a c => T a b c) r) : CodingLeaf T r 20 1
  | mixedC (e : MixedEvidence (fun c a b => T a b c) r) : CodingLeaf T r 20 2

theorem codingTree {T : TensorF2 A B C} {r op axis : ℕ} (leaf : CodingLeaf T r op axis) :
    ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  have b : Fits (fun b a c => T a b c) r := reverseAxes (swapLast (reverseAxes fits))
  have c : Fits (fun c a b => T a b c) r := swapLast (reverseAxes fits)
  cases leaf with
  | punctureA e => exact (puncturedCode e fits).elim
  | punctureB e => exact (puncturedCode e b).elim
  | punctureC e => exact (puncturedCode e c).elim
  | mixedA e => exact (mixedDistancePacking e fits).elim
  | mixedB e => exact (mixedDistancePacking e b).elim
  | mixedC e => exact (mixedDistancePacking e c).elim

theorem codingRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : CodingLeaf T r op axis) : Exclusion T r := refutation (codingTree leaf)
end Sudriter
