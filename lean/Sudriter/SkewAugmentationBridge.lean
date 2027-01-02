module
public import Sudriter.Rules.SkewAugmentation
public import Sudriter.Rules.Concision
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- SDT v2 Opcode 40 (`SkewAugmentation` — universal finite-field skew-augmentation lower bound)
    across all six axis permutations in `S₃`, indexed lexicographically:
    - `0`: `(0, 1, 2)` — `(a, b, c) ↦ T a b c`
    - `1`: `(0, 2, 1)` — `(a, c, b) ↦ T a b c`
    - `2`: `(1, 0, 2)` — `(b, a, c) ↦ T a b c`
    - `3`: `(1, 2, 0)` — `(b, c, a) ↦ T a b c`
    - `4`: `(2, 0, 1)` — `(c, a, b) ↦ T a b c`
    - `5`: `(2, 1, 0)` — `(c, b, a) ↦ T a b c` -/
inductive SkewAugmentationLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | perm012 {F : Type} [Field F] [CharP F 2]
      (e : SkewAugmentation.Evidence F T r) :
      SkewAugmentationLeaf T r 40 0
  | perm021 {F : Type} [Field F] [CharP F 2]
      (e : SkewAugmentation.Evidence F (fun a c b => T a b c) r) :
      SkewAugmentationLeaf T r 40 1
  | perm102 {F : Type} [Field F] [CharP F 2]
      (e : SkewAugmentation.Evidence F (fun b a c => T a b c) r) :
      SkewAugmentationLeaf T r 40 2
  | perm120 {F : Type} [Field F] [CharP F 2]
      (e : SkewAugmentation.Evidence F (fun b c a => T a b c) r) :
      SkewAugmentationLeaf T r 40 3
  | perm201 {F : Type} [Field F] [CharP F 2]
      (e : SkewAugmentation.Evidence F (fun c a b => T a b c) r) :
      SkewAugmentationLeaf T r 40 4
  | perm210 {F : Type} [Field F] [CharP F 2]
      (e : SkewAugmentation.Evidence F (fun c b a => T a b c) r) :
      SkewAugmentationLeaf T r 40 5

theorem skewAugmentationTree {T : TensorF2 A B C} {r op perm : ℕ}
    (leaf : SkewAugmentationLeaf T r op perm) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x := 1) (y := 0) ?_ (by decide)
  intro fits
  cases leaf with
  | perm012 e => exact (skewAugmentation e fits).elim
  | perm021 e => exact (skewAugmentation e (swapLast fits)).elim
  | perm102 e => exact (skewAugmentation e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | perm120 e =>
      exact (skewAugmentation e (swapLast (reverseAxes (swapLast (reverseAxes fits))))).elim
  | perm201 e => exact (skewAugmentation e (swapLast (reverseAxes fits))).elim
  | perm210 e => exact (skewAugmentation e (reverseAxes fits)).elim

theorem skewAugmentationRefutation {T : TensorF2 A B C} {r op perm : ℕ}
    (leaf : SkewAugmentationLeaf T r op perm) : Exclusion T r :=
  refutation (skewAugmentationTree leaf)
end Sudriter
