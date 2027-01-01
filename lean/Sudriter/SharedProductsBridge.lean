module
public import Sudriter.Rules.SharedProducts
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive SharedProductsLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : Shared.Evidence T r) : SharedProductsLeaf T r 33 0
  | axisB (e : Shared.Evidence (fun b a c => T a b c) r) : SharedProductsLeaf T r 33 1
  | axisC (e : Shared.Evidence (fun c a b => T a b c) r) : SharedProductsLeaf T r 33 2

theorem sharedProductsTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : SharedProductsLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (sharedProducts e fits).elim
  | axisB e => exact (sharedProducts e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (sharedProducts e (swapLast (reverseAxes fits))).elim

theorem sharedProductsRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : SharedProductsLeaf T r op axis) : Exclusion T r := refutation (sharedProductsTree leaf)
end Sudriter
