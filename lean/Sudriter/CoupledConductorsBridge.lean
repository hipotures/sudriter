module
public import Sudriter.Rules.CoupledConductors
public import Sudriter.Rules.Concision
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- SDT v2 opcode 44 applies the coupled conductors rule after one of
    the six axis permutations, in lexicographic order.
    - `0`: `(0, 1, 2)` — `(a, b, c) ↦ T a b c`
    - `1`: `(0, 2, 1)` — `(a, c, b) ↦ T a b c`
    - `2`: `(1, 0, 2)` — `(b, a, c) ↦ T a b c`
    - `3`: `(1, 2, 0)` — `(b, c, a) ↦ T a b c`
    - `4`: `(2, 0, 1)` — `(c, a, b) ↦ T a b c`
    - `5`: `(2, 1, 0)` — `(c, b, a) ↦ T a b c` -/
inductive CoupledConductorsLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | perm012 (e : CoupledConductors.Evidence T r) :
      CoupledConductorsLeaf T r 44 0
  | perm021 (e : CoupledConductors.Evidence (fun a c b => T a b c) r) :
      CoupledConductorsLeaf T r 44 1
  | perm102 (e : CoupledConductors.Evidence (fun b a c => T a b c) r) :
      CoupledConductorsLeaf T r 44 2
  | perm120 (e : CoupledConductors.Evidence (fun b c a => T a b c) r) :
      CoupledConductorsLeaf T r 44 3
  | perm201 (e : CoupledConductors.Evidence (fun c a b => T a b c) r) :
      CoupledConductorsLeaf T r 44 4
  | perm210 (e : CoupledConductors.Evidence (fun c b a => T a b c) r) :
      CoupledConductorsLeaf T r 44 5

theorem coupledConductorsTree {T : TensorF2 A B C} {r op perm : ℕ}
    (leaf : CoupledConductorsLeaf T r op perm) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x := 1) (y := 0) ?_ (by decide)
  intro fits
  cases leaf with
  | perm012 e => exact (coupledConductors e fits).elim
  | perm021 e => exact (coupledConductors e (swapLast fits)).elim
  | perm102 e => exact (coupledConductors e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | perm120 e =>
      exact (coupledConductors e (swapLast (reverseAxes (swapLast (reverseAxes fits))))).elim
  | perm201 e => exact (coupledConductors e (swapLast (reverseAxes fits))).elim
  | perm210 e => exact (coupledConductors e (reverseAxes fits)).elim

theorem coupledConductorsRefutation {T : TensorF2 A B C} {r op perm : ℕ}
    (leaf : CoupledConductorsLeaf T r op perm) : Exclusion T r :=
  refutation (coupledConductorsTree leaf)
end Sudriter
