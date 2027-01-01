module
public import Sudriter.Rules.IntegerCuts
public import Sudriter.Rules.Concision
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive IntegerCutsLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : Rounding.Evidence T r) : IntegerCutsLeaf T r 32 0
  | axisB (e : Rounding.Evidence (fun b a c => T a b c) r) : IntegerCutsLeaf T r 32 1
  | axisC (e : Rounding.Evidence (fun c a b => T a b c) r) : IntegerCutsLeaf T r 32 2

theorem integerCutsTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : IntegerCutsLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (integerCuts e fits).elim
  | axisB e => exact (integerCuts e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (integerCuts e (swapLast (reverseAxes fits))).elim

theorem integerCutsRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : IntegerCutsLeaf T r op axis) : Exclusion T r := refutation (integerCutsTree leaf)
end Sudriter
