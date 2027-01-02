module
public import Sudriter.Rules.ProjectionMoments
public import Sudriter.Rules.Concision

@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- SDT v2 opcode 45 applies the projection moments rule after one of
    the six axis permutations, in lexicographic order.
    - `0`   `(0, 1, 2)` — `(a, b, c) ↦ T a b c`
    - `1`   `(0, 2, 1)` — `(a, c, b) ↦ T a b c`
    - `2`   `(1, 0, 2)` — `(b, a, c) ↦ T a b c`
    - `3`   `(1, 2, 0)` — `(b, c, a) ↦ T a b c`
    - `4`   `(2, 0, 1)` — `(c, a, b) ↦ T a b c`
    - `5`   `(2, 1, 0)` — `(c, b, a) ↦ T a b c` -/
inductive ProjectionMomentsLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | perm012 (e : ProjectionMoments.Evidence T r) :
      ProjectionMomentsLeaf T r 45 0
  | perm021 (e : ProjectionMoments.Evidence (fun a c b => T a b c) r) :
      ProjectionMomentsLeaf T r 45 1
  | perm102 (e : ProjectionMoments.Evidence (fun b a c => T a b c) r) :
      ProjectionMomentsLeaf T r 45 2
  | perm120 (e : ProjectionMoments.Evidence (fun b c a => T a b c) r) :
      ProjectionMomentsLeaf T r 45 3
  | perm201 (e : ProjectionMoments.Evidence (fun c a b => T a b c) r) :
      ProjectionMomentsLeaf T r 45 4
  | perm210 (e : ProjectionMoments.Evidence (fun c b a => T a b c) r) :
      ProjectionMomentsLeaf T r 45 5

theorem projectionMomentsTree {T : TensorF2 A B C} {r op perm : ℕ}
    (leaf : ProjectionMomentsLeaf T r op perm) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x := 1) (y := 0) ?_ (by decide)
  intro fits
  cases leaf with
  | perm012 e => exact (projectionMoments e fits).elim
  | perm021 e => exact (projectionMoments e (swapLast fits)).elim
  | perm102 e => exact (projectionMoments e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | perm120 e =>
      exact (projectionMoments e (swapLast (reverseAxes (swapLast (reverseAxes fits))))).elim
  | perm201 e => exact (projectionMoments e (swapLast (reverseAxes fits))).elim
  | perm210 e => exact (projectionMoments e (reverseAxes fits)).elim

theorem projectionMomentsRefutation {T : TensorF2 A B C} {r op perm : ℕ}
    (leaf : ProjectionMomentsLeaf T r op perm) : Exclusion T r :=
  refutation (projectionMomentsTree leaf)
end Sudriter
