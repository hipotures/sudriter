module
public import Sudriter.Rules.OutputTransfer
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- SDT v2 Opcode 39 (`OutputTransfer`) leaf supporting all 6 axis permutations:
    `0: (A,B,C)`, `1: (A,C,B)`, `2: (B,A,C)`, `3: (B,C,A)`, `4: (C,A,B)`, `5: (C,B,A)`. -/
inductive OutputTransferLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | perm012 (e : OutputTransfer.Evidence T r) : OutputTransferLeaf T r 39 0
  | perm021 (e : OutputTransfer.Evidence (fun a c b => T a b c) r) : OutputTransferLeaf T r 39 1
  | perm102 (e : OutputTransfer.Evidence (fun b a c => T a b c) r) : OutputTransferLeaf T r 39 2
  | perm120 (e : OutputTransfer.Evidence (fun b c a => T a b c) r) : OutputTransferLeaf T r 39 3
  | perm201 (e : OutputTransfer.Evidence (fun c a b => T a b c) r) : OutputTransferLeaf T r 39 4
  | perm210 (e : OutputTransfer.Evidence (fun c b a => T a b c) r) : OutputTransferLeaf T r 39 5

theorem outputTransferTree {T : TensorF2 A B C} {r op perm : ℕ}
    (leaf : OutputTransferLeaf T r op perm) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | perm012 e => exact (outputTransfer e fits).elim
  | perm021 e => exact (outputTransfer e (swapLast fits)).elim
  | perm102 e => exact (outputTransfer e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | perm120 e => exact (outputTransfer e (reverseAxes (swapLast fits))).elim
  | perm201 e => exact (outputTransfer e (swapLast (reverseAxes fits))).elim
  | perm210 e => exact (outputTransfer e (reverseAxes fits)).elim

theorem outputTransferRefutation {T : TensorF2 A B C} {r op perm : ℕ}
    (leaf : OutputTransferLeaf T r op perm) : Exclusion T r :=
  refutation (outputTransferTree leaf)
end Sudriter
