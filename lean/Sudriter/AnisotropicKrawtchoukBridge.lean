module
public import Sudriter.Rules.AnisotropicKrawtchouk
public import Sudriter.Rules.Concision
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- SDT v2 Opcode 43 (`AnisotropicKrawtchouk` — finite-𝔽₂ Bochner–MacWilliams & Cut-Parity
    tensor geometry lower bound) across all six axis permutations in `S₃` (covering all 3
    contraction axes):
    - `0`: `(0, 1, 2)` — `(a, b, c) ↦ T a b c` (axis A)
    - `1`: `(0, 2, 1)` — `(a, c, b) ↦ T a b c` (axis A, swapped B/C)
    - `2`: `(1, 0, 2)` — `(b, a, c) ↦ T a b c` (axis B)
    - `3`: `(1, 2, 0)` — `(b, c, a) ↦ T a b c` (axis B, swapped A/C)
    - `4`: `(2, 0, 1)` — `(c, a, b) ↦ T a b c` (axis C)
    - `5`: `(2, 1, 0)` — `(c, b, a) ↦ T a b c` (axis C, swapped A/B) -/
inductive AnisotropicKrawtchoukLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | perm012 (e : AnisotropicKrawtchouk.Evidence T r) :
      AnisotropicKrawtchoukLeaf T r 43 0
  | perm021 (e : AnisotropicKrawtchouk.Evidence (fun a c b => T a b c) r) :
      AnisotropicKrawtchoukLeaf T r 43 1
  | perm102 (e : AnisotropicKrawtchouk.Evidence (fun b a c => T a b c) r) :
      AnisotropicKrawtchoukLeaf T r 43 2
  | perm120 (e : AnisotropicKrawtchouk.Evidence (fun b c a => T a b c) r) :
      AnisotropicKrawtchoukLeaf T r 43 3
  | perm201 (e : AnisotropicKrawtchouk.Evidence (fun c a b => T a b c) r) :
      AnisotropicKrawtchoukLeaf T r 43 4
  | perm210 (e : AnisotropicKrawtchouk.Evidence (fun c b a => T a b c) r) :
      AnisotropicKrawtchoukLeaf T r 43 5

/-- Convenience 3-axis constructors mapping axes A/B/C onto `perm012`/`perm102`/`perm201`. -/
theorem AnisotropicKrawtchoukLeaf.axisA {T : TensorF2 A B C} {r : ℕ}
    (e : AnisotropicKrawtchouk.Evidence T r) :
    AnisotropicKrawtchoukLeaf T r 43 0 := .perm012 e

theorem AnisotropicKrawtchoukLeaf.axisB {T : TensorF2 A B C} {r : ℕ}
    (e : AnisotropicKrawtchouk.Evidence (fun b a c => T a b c) r) :
    AnisotropicKrawtchoukLeaf T r 43 2 := .perm102 e

theorem AnisotropicKrawtchoukLeaf.axisC {T : TensorF2 A B C} {r : ℕ}
    (e : AnisotropicKrawtchouk.Evidence (fun c a b => T a b c) r) :
    AnisotropicKrawtchoukLeaf T r 43 4 := .perm201 e

theorem anisotropicKrawtchoukTree {T : TensorF2 A B C} {r op perm : ℕ}
    (leaf : AnisotropicKrawtchoukLeaf T r op perm) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x := 1) (y := 0) ?_ (by decide)
  intro fits
  cases leaf with
  | perm012 e => exact (anisotropicKrawtchouk e fits).elim
  | perm021 e => exact (anisotropicKrawtchouk e (swapLast fits)).elim
  | perm102 e => exact (anisotropicKrawtchouk e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | perm120 e => exact (anisotropicKrawtchouk e (reverseAxes (swapLast fits))).elim
  | perm201 e => exact (anisotropicKrawtchouk e (swapLast (reverseAxes fits))).elim
  | perm210 e => exact (anisotropicKrawtchouk e (reverseAxes fits)).elim

theorem anisotropicKrawtchoukRefutation {T : TensorF2 A B C} {r op perm : ℕ}
    (leaf : AnisotropicKrawtchoukLeaf T r op perm) : Exclusion T r :=
  refutation (anisotropicKrawtchoukTree leaf)
end Sudriter
