module
public import Sudriter.Rules.SimultaneousLifts
public import Sudriter.Rules.Concision
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- SDT v2 Opcode 37 (`SimultaneousLifts` — Astra Rule A) across all six axis permutations
    in `S₃`, indexed lexicographically:
    - `0`: `(0, 1, 2)` — `(a, b, c) ↦ T a b c`
    - `1`: `(0, 2, 1)` — `(a, c, b) ↦ T a b c`
    - `2`: `(1, 0, 2)` — `(b, a, c) ↦ T a b c`
    - `3`: `(1, 2, 0)` — `(b, c, a) ↦ T a b c`
    - `4`: `(2, 0, 1)` — `(c, a, b) ↦ T a b c`
    - `5`: `(2, 1, 0)` — `(c, b, a) ↦ T a b c` -/
inductive SimultaneousLiftsLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | perm012 {F : Type} [Field F] [CharP F 2]
      (e : SimultaneousLifts.Evidence F T r) :
      SimultaneousLiftsLeaf T r 37 0
  | perm021 {F : Type} [Field F] [CharP F 2]
      (e : SimultaneousLifts.Evidence F (fun a c b => T a b c) r) :
      SimultaneousLiftsLeaf T r 37 1
  | perm102 {F : Type} [Field F] [CharP F 2]
      (e : SimultaneousLifts.Evidence F (fun b a c => T a b c) r) :
      SimultaneousLiftsLeaf T r 37 2
  | perm120 {F : Type} [Field F] [CharP F 2]
      (e : SimultaneousLifts.Evidence F (fun b c a => T a b c) r) :
      SimultaneousLiftsLeaf T r 37 3
  | perm201 {F : Type} [Field F] [CharP F 2]
      (e : SimultaneousLifts.Evidence F (fun c a b => T a b c) r) :
      SimultaneousLiftsLeaf T r 37 4
  | perm210 {F : Type} [Field F] [CharP F 2]
      (e : SimultaneousLifts.Evidence F (fun c b a => T a b c) r) :
      SimultaneousLiftsLeaf T r 37 5

theorem simultaneousLiftsTree {T : TensorF2 A B C} {r op perm : ℕ}
    (leaf : SimultaneousLiftsLeaf T r op perm) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x := 1) (y := 0) ?_ (by decide)
  intro fits
  cases leaf with
  | perm012 e => exact (simultaneousLifts e fits).elim
  | perm021 e => exact (simultaneousLifts e (swapLast fits)).elim
  | perm102 e => exact (simultaneousLifts e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | perm120 e =>
      exact (simultaneousLifts e (swapLast (reverseAxes (swapLast (reverseAxes fits))))).elim
  | perm201 e => exact (simultaneousLifts e (swapLast (reverseAxes fits))).elim
  | perm210 e => exact (simultaneousLifts e (reverseAxes fits)).elim

theorem simultaneousLiftsRefutation {T : TensorF2 A B C} {r op perm : ℕ}
    (leaf : SimultaneousLiftsLeaf T r op perm) : Exclusion T r :=
  refutation (simultaneousLiftsTree leaf)
end Sudriter
