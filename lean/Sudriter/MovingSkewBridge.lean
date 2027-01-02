module
public import Sudriter.Rules.MovingSkew
public import Sudriter.Rules.Concision
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- SDT v2 Opcode 41 (`MovingSkew` — universal moving-annihilator skew and projective-equivalence
    tangent lower bound over `RatFunc (ZMod 2)`) across all six axis permutations in `S₃`,
    indexed lexicographically:
    - `0`: `(0, 1, 2)` — `(a, b, c) ↦ T a b c`
    - `1`: `(0, 2, 1)` — `(a, c, b) ↦ T a b c`
    - `2`: `(1, 0, 2)` — `(b, a, c) ↦ T a b c`
    - `3`: `(1, 2, 0)` — `(b, c, a) ↦ T a b c`
    - `4`: `(2, 0, 1)` — `(c, a, b) ↦ T a b c`
    - `5`: `(2, 1, 0)` — `(c, b, a) ↦ T a b c` -/
inductive MovingSkewLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | perm012 (e : MovingSkew.Evidence T r) :
      MovingSkewLeaf T r 41 0
  | perm021 (e : MovingSkew.Evidence (fun a c b => T a b c) r) :
      MovingSkewLeaf T r 41 1
  | perm102 (e : MovingSkew.Evidence (fun b a c => T a b c) r) :
      MovingSkewLeaf T r 41 2
  | perm120 (e : MovingSkew.Evidence (fun b c a => T a b c) r) :
      MovingSkewLeaf T r 41 3
  | perm201 (e : MovingSkew.Evidence (fun c a b => T a b c) r) :
      MovingSkewLeaf T r 41 4
  | perm210 (e : MovingSkew.Evidence (fun c b a => T a b c) r) :
      MovingSkewLeaf T r 41 5

theorem movingSkewTree {T : TensorF2 A B C} {r op perm : ℕ}
    (leaf : MovingSkewLeaf T r op perm) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x := 1) (y := 0) ?_ (by decide)
  intro fits
  cases leaf with
  | perm012 e => exact (movingSkew e fits).elim
  | perm021 e => exact (movingSkew e (swapLast fits)).elim
  | perm102 e => exact (movingSkew e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | perm120 e =>
      exact (movingSkew e (swapLast (reverseAxes (swapLast (reverseAxes fits))))).elim
  | perm201 e => exact (movingSkew e (swapLast (reverseAxes fits))).elim
  | perm210 e => exact (movingSkew e (reverseAxes fits)).elim

theorem movingSkewRefutation {T : TensorF2 A B C} {r op perm : ℕ}
    (leaf : MovingSkewLeaf T r op perm) : Exclusion T r :=
  refutation (movingSkewTree leaf)
end Sudriter
