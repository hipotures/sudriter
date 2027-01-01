module
public import Sudriter.Rules.MultiPuncture
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive MultiPunctureLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : Radius.DoubleEvidence T r) : MultiPunctureLeaf T r 25 0
  | axisB (e : Radius.DoubleEvidence (fun b a c => T a b c) r) : MultiPunctureLeaf T r 25 1
  | axisC (e : Radius.DoubleEvidence (fun c a b => T a b c) r) : MultiPunctureLeaf T r 25 2

theorem multiPunctureTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : MultiPunctureLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (multiPuncture e fits).elim
  | axisB e => exact (multiPuncture e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (multiPuncture e (swapLast (reverseAxes fits))).elim

theorem multiPunctureRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : MultiPunctureLeaf T r op axis) : Exclusion T r := refutation (multiPunctureTree leaf)
end Sudriter
