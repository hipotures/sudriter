module
public import Sudriter.SkewAugmentation
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
@[expose] public section

/-!
# Universal Moving-Annihilator Skew Theorem (SDT v2 Opcode 41)

This module formalizes the universal moving-annihilator skew and projective-equivalence
tangent lower bound over a characteristic-2 differential field `K` (`[Field K] [CharP K 2]
[Infinite K]` with a derivation `der : K →+ K`), concretely instantiated on
`F2t := RatFunc (ZMod 2)` with the formal rational-function derivative:

1. **Part 1 — Characteristic-2 Derivation & `RatFunc (ZMod 2)`**: formal derivation
   structure `Char2Der K` and concrete zero-assumption instantiation `ratFuncDer` on
   `RatFunc (ZMod 2)`.
2. **Part 2 — Infinite-Field Avoidance, Polynomial Continuation & Block Adjugate**:
   finite-hyperplane avoidance over infinite fields, quadratic and determinantal continuation,
   and the rank-`2m - 1` block-adjugate perturbation identity over `K[X]`.
3. **Part 3 — General `k`-Displacement Congruence & Greedy Skew Lower Bound**:
   characteristic-2 alternating congruence for arbitrary `k` and greedy increment bound
   `p ≥ (k - 1) * ρ + ⌈(k - 2) * (q - ρ) / 2⌉`.
4. **Part 4 — Evaluation Spaces & Both-Orientation Skew Inequalities (Section 2.1)**:
   no-zero-divisors from forward or reverse binary freeness, active coordinates,
   and both-side feasibility tuples `(h, q, p, ρ)`.
5. **Part 5 — Moving Equivalence & Tangent Lower Bound (Sections 2.2–2.4)**:
   reciprocal `m`-position bases, `h V = U v_h`, perturbation mismatch forcing
   `dim(h V + k₀ V) = m + 1`, exceptional pencil homogeneous minors and `2N ≥ 3m + 1 - δ`,
   projective frame gluing (`P(u) = λ u`), and logarithmic-derivative tangent bound
   `s ≥ d + (m + 1).choose 2 - δ`.
6. **Part 6 — Top-Level `Evidence T r` and `sound : Evidence T r → Exclusion T r`**.
-/
noncomputable section
namespace Sudriter.MovingSkew
open Finset Module Submodule Sudriter.SimultaneousLifts Sudriter.SkewAugmentation
open scoped Classical Polynomial

/-! ### Part 1: Characteristic-2 Derivation and `RatFunc (ZMod 2)` Instantiation -/

section Derivation

private lemma char2_two_eq_zero (K : Type*) [Field K] [CharP K 2] : ((2 : ℕ) : K) = 0 :=
  CharP.cast_eq_zero K 2

private lemma char2_add_self {K : Type*} [Field K] [CharP K 2] (x : K) : x + x = 0 := by
  have h2 : ((2 : ℕ) : K) = 0 := char2_two_eq_zero K
  calc
    x + x = ((2 : ℕ) : K) * x := by push_cast; ring
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

private lemma char2_neg_eq {K : Type*} [Field K] [CharP K 2] (x : K) : -x = x := by
  exact neg_eq_iff_add_eq_zero.mpr (char2_add_self x)

private lemma char2_sub_eq_add {K : Type*} [Field K] [CharP K 2] (x y : K) : x - y = x + y := by
  rw [sub_eq_add_neg, char2_neg_eq]

private lemma char2_mod_add_self {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] (v : V) : v + v = 0 := by
  have h2 : ((2 : ℕ) : K) = 0 := char2_two_eq_zero K
  have h := congrArg (fun c : K => c • v) h2
  simpa [two_smul] using h

private lemma char2_mod_neg_eq {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] (v : V) : -v = v :=
  neg_eq_iff_add_eq_zero.mpr (char2_mod_add_self (K := K) v)

private lemma char2_mod_sub_eq_add {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] (u v : V) : u - v = u + v := by
  rw [sub_eq_add_neg, char2_mod_neg_eq (K := K)]

private lemma char2_eq_add_of_eq_add {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] {a b c : V} (h : a = b + c) : b = a + c := by
  calc
    b = b + (c + c) := by rw [char2_mod_add_self (K := K), add_zero]
    _ = (b + c) + c := by rw [add_assoc]
    _ = a + c := by rw [← h]

private lemma char2_ring_add_self {R : Type*} [Ring R] [CharP R 2] (x : R) : x + x = 0 := by
  have h2 : ((2 : ℕ) : R) = 0 := CharP.cast_eq_zero R 2
  calc
    x + x = ((2 : ℕ) : R) * x := by rw [Nat.cast_ofNat, two_mul]
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

private lemma char2_ring_neg_one {R : Type*} [Ring R] [CharP R 2] : (-1 : R) = 1 :=
  neg_eq_iff_add_eq_zero.mpr (char2_ring_add_self (1 : R))

/-- A derivation on a characteristic-2 field `K`: an additive map satisfying the Leibniz rule.
    In characteristic 2, vanishing on `ZMod 2` follows automatically from `der 0 = 0` and
    `der 1 = der (1 * 1) = der 1 + der 1 = 0`. -/
structure Char2Der (K : Type*) [Field K] [CharP K 2] where
  toAddMonoidHom : K →+ K
  leibniz : ∀ x y : K,
    toAddMonoidHom (x * y) = toAddMonoidHom x * y + x * toAddMonoidHom y

namespace Char2Der
variable {K : Type*} [Field K] [CharP K 2] (der : Char2Der K)

instance : CoeFun (Char2Der K) (fun _ => K → K) := ⟨fun d => d.toAddMonoidHom⟩

@[simp] lemma map_zero : der 0 = 0 := der.toAddMonoidHom.map_zero
@[simp] lemma map_add (x y : K) : der (x + y) = der x + der y := der.toAddMonoidHom.map_add x y
lemma map_sum {ι : Type*} (s : Finset ι) (f : ι → K) :
    der (∑ i ∈ s, f i) = ∑ i ∈ s, der (f i) :=
  _root_.map_sum der.toAddMonoidHom f s

@[simp] lemma map_one : der 1 = 0 := by
  have h := der.leibniz 1 1
  simp only [mul_one, one_mul] at h
  rw [char2_add_self] at h
  exact h

@[simp] lemma map_f2Cast (c : ZMod 2) : der (f2Cast K c) = 0 := by
  fin_cases c
  · change der (f2Cast K 0) = 0
    rw [_root_.map_zero, der.map_zero]
  · change der (f2Cast K 1) = 0
    rw [_root_.map_one, der.map_one]

lemma map_f2Cast_mul (c : ZMod 2) (x : K) :
    der (f2Cast K c * x) = f2Cast K c * der x := by
  rw [der.leibniz, der.map_f2Cast, zero_mul, zero_add]

lemma map_mul_f2Cast (x : K) (c : ZMod 2) :
    der (x * f2Cast K c) = der x * f2Cast K c := by
  rw [der.leibniz, der.map_f2Cast, mul_zero, add_zero]

/-- Coordinatewise derivative of a vector `v : ι → K`. -/
def vec {ι : Type*} (v : ι → K) : ι → K := fun i => der (v i)

@[simp] lemma vec_apply {ι : Type*} (v : ι → K) (i : ι) : der.vec v i = der (v i) := rfl

lemma vec_zero {ι : Type*} : der.vec (0 : ι → K) = 0 := by
  ext i; simp

lemma vec_add {ι : Type*} (u v : ι → K) :
    der.vec (u + v) = der.vec u + der.vec v := by
  ext i; simp

lemma vec_sum {ι α : Type*} (s : Finset α) (f : α → (ι → K)) :
    der.vec (∑ a ∈ s, f a) = ∑ a ∈ s, der.vec (f a) := by
  ext i
  simp [vec, Finset.sum_apply, der.map_sum]

lemma vec_smul {ι : Type*} (c : K) (v : ι → K) :
    der.vec (c • v) = der c • v + c • der.vec v := by
  ext i
  simp [vec, der.leibniz]

lemma vec_mul {ι : Type*} (u v : ι → K) :
    der.vec (u * v) = der.vec u * v + u * der.vec v := by
  ext i
  simp [vec, der.leibniz]

end Char2Der

/-- Concrete rational function field `K = 𝔽₂(t)`. -/
abbrev F2t : Type := RatFunc (ZMod 2)

instance : Infinite F2t :=
  Infinite.of_injective (algebraMap (Polynomial (ZMod 2)) F2t) (RatFunc.algebraMap_injective (ZMod 2))

private lemma poly_f2_char2 : CharP (Polynomial (ZMod 2)) 2 := inferInstance

def ratFuncDerFun (x : F2t) : F2t :=
  algebraMap (Polynomial (ZMod 2)) F2t
      (x.num.derivative * x.denom + x.num * x.denom.derivative) /
    (algebraMap (Polynomial (ZMod 2)) F2t x.denom) ^ 2

private lemma ratFuncDerFun_div (p q : Polynomial (ZMod 2)) (hq : q ≠ 0) :
    ratFuncDerFun (algebraMap (Polynomial (ZMod 2)) F2t p /
        algebraMap (Polynomial (ZMod 2)) F2t q) =
      algebraMap (Polynomial (ZMod 2)) F2t (p.derivative * q + p * q.derivative) /
        (algebraMap (Polynomial (ZMod 2)) F2t q) ^ 2 := by
  set x : F2t := algebraMap (Polynomial (ZMod 2)) F2t p / algebraMap (Polynomial (ZMod 2)) F2t q
  have hrel : x.num * q = p * x.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
  have hder : x.num.derivative * q + x.num * q.derivative =
      p.derivative * x.denom + p * x.denom.derivative := by
    have h := congrArg Polynomial.derivative hrel
    simpa [Polynomial.derivative_mul] using h
  have hpoly :
      (x.num.derivative * x.denom + x.num * x.denom.derivative) * q ^ 2 =
      (p.derivative * q + p * q.derivative) * x.denom ^ 2 := by
    have h1 : (x.num.derivative * q) * (x.denom * q) =
        (p.derivative * x.denom + p * x.denom.derivative + x.num * q.derivative) *
          (x.denom * q) := by
      have h' : x.num.derivative * q =
          p.derivative * x.denom + p * x.denom.derivative + x.num * q.derivative := by
        have hsum := congrArg (· + x.num * q.derivative) hder
        rw [add_assoc, char2_ring_add_self, add_zero] at hsum
        exact hsum
      rw [h']
    have h2 : (x.num * q) * (x.denom.derivative * q) =
        (p * x.denom) * (x.denom.derivative * q) := by rw [hrel]
    have h3 : (x.num * q.derivative) * (x.denom * q) =
        (p * q.derivative) * x.denom ^ 2 := by
      calc
        (x.num * q.derivative) * (x.denom * q)
            = (x.num * q) * q.derivative * x.denom := by ring
        _ = (p * x.denom) * q.derivative * x.denom := by rw [hrel]
        _ = (p * q.derivative) * x.denom ^ 2 := by ring
    calc
      (x.num.derivative * x.denom + x.num * x.denom.derivative) * q ^ 2
          = (x.num.derivative * q) * (x.denom * q) +
              (x.num * q) * (x.denom.derivative * q) := by ring
      _ = (p.derivative * x.denom + p * x.denom.derivative + x.num * q.derivative) *
              (x.denom * q) + (p * x.denom) * (x.denom.derivative * q) := by rw [h1, h2]
      _ = p.derivative * q * x.denom ^ 2 + (x.num * q.derivative) * (x.denom * q) +
            (p * x.denom * x.denom.derivative * q + p * x.denom * x.denom.derivative * q) := by
              ring
      _ = p.derivative * q * x.denom ^ 2 + (p * q.derivative) * x.denom ^ 2 + 0 := by
            rw [h3, char2_ring_add_self]
      _ = (p.derivative * q + p * q.derivative) * x.denom ^ 2 := by ring
  have hq0 : algebraMap (Polynomial (ZMod 2)) F2t q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hd0 : algebraMap (Polynomial (ZMod 2)) F2t x.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x)
  unfold ratFuncDerFun
  rw [div_eq_div_iff (pow_ne_zero 2 hd0) (pow_ne_zero 2 hq0)]
  have hmap := congrArg (algebraMap (Polynomial (ZMod 2)) F2t) hpoly
  simpa [map_mul, map_pow] using hmap

/-- The concrete formal derivation on `F2t = RatFunc (ZMod 2)`. -/
def ratFuncDer : Char2Der F2t where
  toAddMonoidHom :=
    { toFun := ratFuncDerFun
      map_zero' := by
        have h := ratFuncDerFun_div 0 1 one_ne_zero
        simp only [map_zero, map_one, div_one, zero_mul, Polynomial.derivative_one, mul_zero,
          add_zero, one_pow] at h
        exact h
      map_add' := fun x y => by
        have hx : x = algebraMap _ F2t x.num / algebraMap _ F2t x.denom :=
          (RatFunc.num_div_denom x).symm
        have hy : y = algebraMap _ F2t y.num / algebraMap _ F2t y.denom :=
          (RatFunc.num_div_denom y).symm
        have hdx : x.denom ≠ 0 := RatFunc.denom_ne_zero x
        have hdy : y.denom ≠ 0 := RatFunc.denom_ne_zero y
        have hdx' : algebraMap (Polynomial (ZMod 2)) F2t x.denom ≠ 0 :=
          RatFunc.algebraMap_ne_zero hdx
        have hdy' : algebraMap (Polynomial (ZMod 2)) F2t y.denom ≠ 0 :=
          RatFunc.algebraMap_ne_zero hdy
        have hsum : x + y =
            algebraMap (Polynomial (ZMod 2)) F2t (x.num * y.denom + y.num * x.denom) /
              algebraMap (Polynomial (ZMod 2)) F2t (x.denom * y.denom) := by
          conv_lhs => rw [hx, hy]
          rw [div_add_div _ _ hdx' hdy', map_mul, map_add, map_mul, map_mul]
          ring
        rw [hsum, ratFuncDerFun_div _ _ (mul_ne_zero hdx hdy)]
        conv_rhs =>
          rw [hx, hy, ratFuncDerFun_div _ _ hdx, ratFuncDerFun_div _ _ hdy]
        rw [div_add_div _ _ (pow_ne_zero 2 hdx') (pow_ne_zero 2 hdy')]
        have hpoly :
            (x.num * y.denom + y.num * x.denom).derivative * (x.denom * y.denom) +
              (x.num * y.denom + y.num * x.denom) * (x.denom * y.denom).derivative =
            (x.num.derivative * x.denom + x.num * x.denom.derivative) * y.denom ^ 2 +
              x.denom ^ 2 * (y.num.derivative * y.denom + y.num * y.denom.derivative) := by
          simp only [Polynomial.derivative_add, Polynomial.derivative_mul]
          have hc1 : x.num * y.denom.derivative * x.denom * y.denom +
              x.num * y.denom.derivative * x.denom * y.denom = 0 := char2_ring_add_self _
          have hc2 : y.num * x.denom.derivative * x.denom * y.denom +
              y.num * x.denom.derivative * x.denom * y.denom = 0 := char2_ring_add_self _
          calc
            (x.num.derivative * y.denom + x.num * y.denom.derivative +
                (y.num.derivative * x.denom + y.num * x.denom.derivative)) *
                (x.denom * y.denom) +
              (x.num * y.denom + y.num * x.denom) *
                (x.denom.derivative * y.denom + x.denom * y.denom.derivative)
                = (x.num.derivative * x.denom + x.num * x.denom.derivative) * y.denom ^ 2 +
                    x.denom ^ 2 * (y.num.derivative * y.denom + y.num * y.denom.derivative) +
                    (x.num * y.denom.derivative * x.denom * y.denom +
                      x.num * y.denom.derivative * x.denom * y.denom) +
                    (y.num * x.denom.derivative * x.denom * y.denom +
                      y.num * x.denom.derivative * x.denom * y.denom) := by ring
            _ = _ := by rw [hc1, hc2, add_zero, add_zero]
        rw [hpoly]
        simp only [map_add, map_mul, map_pow]
        field_simp }
  leibniz := fun x y => by
    have hx : x = algebraMap _ F2t x.num / algebraMap _ F2t x.denom :=
      (RatFunc.num_div_denom x).symm
    have hy : y = algebraMap _ F2t y.num / algebraMap _ F2t y.denom :=
      (RatFunc.num_div_denom y).symm
    have hdx : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hdy : y.denom ≠ 0 := RatFunc.denom_ne_zero y
    have hdx' : algebraMap (Polynomial (ZMod 2)) F2t x.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero hdx
    have hdy' : algebraMap (Polynomial (ZMod 2)) F2t y.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero hdy
    have hmul : x * y =
        algebraMap (Polynomial (ZMod 2)) F2t (x.num * y.num) /
          algebraMap (Polynomial (ZMod 2)) F2t (x.denom * y.denom) := by
      conv_lhs => rw [hx, hy]
      rw [div_mul_div_comm, ← map_mul, ← map_mul]
    change ratFuncDerFun (x * y) = ratFuncDerFun x * y + x * ratFuncDerFun y
    rw [hmul, ratFuncDerFun_div _ _ (mul_ne_zero hdx hdy)]
    conv_rhs =>
      rw [hx, hy, ratFuncDerFun_div _ _ hdx, ratFuncDerFun_div _ _ hdy]
    have hpoly :
        (x.num * y.num).derivative * (x.denom * y.denom) +
          (x.num * y.num) * (x.denom * y.denom).derivative =
        (x.num.derivative * x.denom + x.num * x.denom.derivative) * (y.num * y.denom) +
          (x.num * x.denom) * (y.num.derivative * y.denom + y.num * y.denom.derivative) := by
      simp only [Polynomial.derivative_mul]
      ring
    rw [hpoly]
    simp only [map_add, map_mul]
    field_simp

end Derivation

/-! ### Part 2: Infinite-Field Avoidance, Polynomial Continuation, and Block Adjugate -/

section InfiniteFieldAndPoly

private lemma finrank_sup_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (M N : Submodule K V) :
    finrank K (M ⊔ N : Submodule K V) ≤ finrank K M + finrank K N := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq M N
  omega

private lemma finrank_map_mkQ_add {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {P Q : Submodule K V} (hPQ : P ≤ Q) :
    finrank K (Q.map P.mkQ) + finrank K P = finrank K Q := by
  let f : Q →ₗ[K] (V ⧸ P) := P.mkQ.domRestrict Q
  have hrange : LinearMap.range f = Q.map P.mkQ := by
    ext x; simp [f, Submodule.mem_map]
  have hker : (LinearMap.ker f).map Q.subtype = P := by
    ext x
    constructor
    · rintro ⟨⟨y, hyQ⟩, hyker, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero P).mp hyker
    · intro hxP
      exact ⟨⟨x, hPQ hxP⟩, (Submodule.Quotient.mk_eq_zero P).mpr hxP, rfl⟩
  have hker_dim : finrank K (LinearMap.ker f) = finrank K P := by
    have heq :=
      (Submodule.equivMapOfInjective Q.subtype Subtype.val_injective (LinearMap.ker f)).finrank_eq
    rw [hker] at heq
    exact heq
  have hrn := f.finrank_range_add_finrank_ker
  rw [hrange, hker_dim] at hrn
  exact hrn

/-- Construct a `Fin n`-indexed basis of a finite-dimensional vector space over a field `K`
    given `finrank K V = n`. -/
def finBasisOfDim {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n : ℕ} (h : finrank K V = n) : Module.Basis (Fin n) K V :=
  let b := Module.Basis.ofVectorSpace K V
  letI : Finite (Module.Basis.ofVectorSpaceIndex K V) := Module.Finite.finite_basis b
  letI : Fintype (Module.Basis.ofVectorSpaceIndex K V) := Fintype.ofFinite _
  b.reindex (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis b, h]))

/-- Complete any nonzero vector `v₀` in a `(k + 1)`-dimensional vector space `V` to a basis
    `{v₀, u_0, ..., u_{k-1}}`. -/
lemma exists_basis_completion {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {k : ℕ} (hdim : finrank K V = k + 1) (v₀ : V) (hv₀ : v₀ ≠ 0) :
    ∃ u : Fin k → V,
      (∀ (c₀ : K) (c : Fin k → K), c₀ • v₀ + ∑ j : Fin k, c j • u j = 0 →
        c₀ = 0 ∧ ∀ j : Fin k, c j = 0) ∧
      (∀ v : V, ∃ (c₀ : K) (c : Fin k → K), v = c₀ • v₀ + ∑ j : Fin k, c j • u j) := by
  let S₀ : Submodule K V := Submodule.span K {v₀}
  have hS₀_dim : finrank K S₀ = 1 := finrank_span_singleton hv₀
  obtain ⟨Kcomp, hinf, hsup⟩ := Submodule.exists_isCompl S₀
  have hK_dim : finrank K Kcomp = k := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq S₀ Kcomp
    rw [hsup.eq_top, hinf.eq_bot, finrank_top, finrank_bot, add_zero, hS₀_dim, hdim] at hgr
    omega
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin k) K Kcomp) := ⟨finBasisOfDim (K := K) (V := Kcomp) hK_dim⟩
  refine ⟨fun j => (b j).1, ?_, ?_⟩
  · intro c₀ c hsum
    have h1 : c₀ • v₀ ∈ S₀ := Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have h2 : (∑ j : Fin k, c j • (b j).1) ∈ Kcomp :=
      Kcomp.sum_mem fun j _ => Kcomp.smul_mem (c j) (b j).2
    have hmem_inf : c₀ • v₀ ∈ S₀ ⊓ Kcomp := by
      refine ⟨h1, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact Kcomp.neg_mem h2
    rw [hinf.eq_bot] at hmem_inf
    have hc0 : c₀ = 0 := (smul_eq_zero.mp hmem_inf).resolve_right hv₀
    rw [hc0, zero_smul, zero_add] at hsum
    have hsumK : ∑ j : Fin k, c j • b j = 0 := by
      apply Subtype.ext
      simpa using hsum
    have hc : ∀ j : Fin k, c j = 0 := by
      intro j
      have hrepr := congrArg (fun x => b.repr x j) hsumK
      simp [Finsupp.single_apply] at hrepr
      exact hrepr
    exact ⟨hc0, hc⟩
  · intro v
    have hmem : v ∈ S₀ ⊔ Kcomp := by rw [hsup.eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨v1, hv1, v2, hv2, rfl⟩
    rw [Submodule.mem_span_singleton] at hv1
    obtain ⟨c₀, rfl⟩ := hv1
    let c : Fin k → K := fun j => b.repr ⟨v2, hv2⟩ j
    have hv2_eq : v2 = ∑ j : Fin k, c j • (b j).1 := by
      have h : (⟨v2, hv2⟩ : Kcomp) = ∑ j : Fin k, c j • b j := (b.sum_repr ⟨v2, hv2⟩).symm
      have hv := congrArg Subtype.val h
      rw [Submodule.coe_sum] at hv
      simpa using hv
    exact ⟨c₀, c, by rw [hv2_eq]⟩

private lemma finrank_fun_fin {K D : Type*} [Field K]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D] (k : ℕ) :
    finrank K (Fin k → D) = k * finrank K D := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Over an infinite field `K`, a vector space `V` is not covered by finitely many proper
    subspaces. -/
theorem exists_notMem_biUnion_proper_subspaces {K V ι : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (s : Finset ι) (S : ι → Submodule K V)
    (hprop : ∀ i ∈ s, S i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ s, v ∉ S i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi => (notMem_empty _ hi).elim⟩
  | @insert a s has ih =>
    have hprop_a : S a ≠ ⊤ := hprop a (mem_insert_self a s)
    have hprop_s : ∀ i ∈ s, S i ≠ ⊤ := fun i hi => hprop i (mem_insert_of_mem hi)
    obtain ⟨x, hx⟩ := ih hprop_s
    by_cases hxa : x ∉ S a
    · refine ⟨x, fun i hi => ?_⟩
      rcases mem_insert.mp hi with rfl | his
      · exact hxa
      · exact hx i his
    · push Not at hxa
      have hex_y : ∃ y : V, y ∉ S a := by
        by_contra hall
        push Not at hall
        apply hprop_a
        rw [eq_top_iff]
        intro v _
        exact hall v
      obtain ⟨y, hya⟩ := hex_y
      -- For each `i ∈ s`, at most one `c : K` satisfies `x + c • y ∈ S i`.
      have hbad_uniq : ∀ i ∈ s, ∀ c₁ c₂ : K,
          x + c₁ • y ∈ S i → x + c₂ • y ∈ S i → c₁ = c₂ := by
        intro i hi c₁ c₂ h1 h2
        by_contra hne
        have hdiff : (c₁ - c₂) • y ∈ S i := by
          have hsub := (S i).sub_mem h1 h2
          simpa [sub_smul] using hsub
        have hyi : y ∈ S i := by
          have hsmul := (S i).smul_mem (c₁ - c₂)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hsmul
        have hxi : x ∈ S i := by
          have hsub := (S i).sub_mem h1 ((S i).smul_mem c₁ hyi)
          simpa using hsub
        exact hx i hi hxi
      -- Collect the finite set of bad scalars (plus `0` for `S a`).
      let bad : Finset K := insert 0 (s.biUnion fun i =>
        if h : ∃ c : K, x + c • y ∈ S i then {Classical.choose h} else ∅)
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
      have hc0 : c ≠ 0 := fun h0 => hc (h0 ▸ mem_insert_self 0 _)
      refine ⟨x + c • y, fun i hi => ?_⟩
      rcases mem_insert.mp hi with rfl | his
      · intro hmem
        have hcy : c • y ∈ S i := by
          have hsub := (S i).sub_mem hmem hxa
          simpa using hsub
        have hy' : y ∈ S i := by
          have hsmul := (S i).smul_mem c⁻¹ hcy
          rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hsmul
        exact hya hy'
      · intro hmem
        have hex : ∃ c' : K, x + c' • y ∈ S i := ⟨c, hmem⟩
        have hceq : c = Classical.choose hex :=
          hbad_uniq i his c (Classical.choose hex) hmem (Classical.choose_spec hex)
        apply hc
        apply mem_insert_of_mem
        rw [mem_biUnion]
        refine ⟨i, his, ?_⟩
        simp [hex, hceq]

/-- Over an infinite field `K`, a subspace containing the complement of finitely many proper
    subspaces is the whole space. -/
lemma subspace_eq_top_of_avoiding_subspaces {K V ι : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (s : Finset ι) (S : ι → Submodule K V)
    (hprop : ∀ i ∈ s, S i ≠ ⊤) (M : Submodule K V)
    (hM : ∀ v : V, (∀ i ∈ s, v ∉ S i) → v ∈ M) :
    M = ⊤ := by
  obtain ⟨v₀, hv₀⟩ := exists_notMem_biUnion_proper_subspaces s S hprop
  rw [eq_top_iff]
  intro v _
  -- For each `i ∈ s`, at most one `c : K` puts `v + c • v₀ ∈ S i`.
  have huniq : ∀ i ∈ s, ∀ c₁ c₂ : K,
      v + c₁ • v₀ ∈ S i → v + c₂ • v₀ ∈ S i → c₁ = c₂ := by
    intro i hi c₁ c₂ h1 h2
    by_contra hne
    have hdiff : (c₁ - c₂) • v₀ ∈ S i := by
      have hsub := (S i).sub_mem h1 h2
      simpa [sub_smul] using hsub
    have hv₀i : v₀ ∈ S i := by
      have hsmul := (S i).smul_mem (c₁ - c₂)⁻¹ hdiff
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hsmul
    exact hv₀ i hi hv₀i
  let bad : Finset K := s.biUnion fun i =>
    if h : ∃ c : K, v + c • v₀ ∈ S i then {Classical.choose h} else ∅
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
  have hvc_avoid : ∀ i ∈ s, v + c • v₀ ∉ S i := by
    intro i hi hmem
    have hex : ∃ c' : K, v + c' • v₀ ∈ S i := ⟨c, hmem⟩
    have hceq : c = Classical.choose hex :=
      huniq i hi c (Classical.choose hex) hmem (Classical.choose_spec hex)
    apply hc
    rw [mem_biUnion]
    exact ⟨i, hi, by simp [hex, hceq]⟩
  have hmem1 : v + c • v₀ ∈ M := hM (v + c • v₀) hvc_avoid
  have hmem2 : v₀ ∈ M := hM v₀ hv₀
  have hsub := M.sub_mem hmem1 (M.smul_mem c hmem2)
  simpa using hsub

/-- Three-point Vandermonde cancellation for a quadratic vector-valued polynomial over any field. -/
lemma quadratic_vanish_of_three_points {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] (v₀ v₁ v₂ : W)
    (t₁ t₂ t₃ : K) (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    (h1 : v₀ + t₁ • v₁ + (t₁ * t₁) • v₂ = 0)
    (h2 : v₀ + t₂ • v₁ + (t₂ * t₂) • v₂ = 0)
    (h3 : v₀ + t₃ • v₁ + (t₃ * t₃) • v₂ = 0) :
    v₀ = 0 := by
  have hd12 : v₁ + (t₁ + t₂) • v₂ = 0 := by
    have hsub : (t₁ - t₂) • (v₁ + (t₁ + t₂) • v₂) = 0 := by
      have hs := congrArg₂ (· - ·) h1 h2
      simp only [sub_zero] at hs
      have hre : (v₀ + t₁ • v₁ + (t₁ * t₁) • v₂) - (v₀ + t₂ • v₁ + (t₂ * t₂) • v₂) =
          (t₁ - t₂) • (v₁ + (t₁ + t₂) • v₂) := by
        rw [smul_add, smul_smul, sub_smul]
        have hsq : (t₁ - t₂) * (t₁ + t₂) = t₁ * t₁ - t₂ * t₂ := by ring
        rw [hsq, sub_smul]
        abel
      rwa [← hre]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h12)
  have hd13 : v₁ + (t₁ + t₃) • v₂ = 0 := by
    have hsub : (t₁ - t₃) • (v₁ + (t₁ + t₃) • v₂) = 0 := by
      have hs := congrArg₂ (· - ·) h1 h3
      simp only [sub_zero] at hs
      have hre : (v₀ + t₁ • v₁ + (t₁ * t₁) • v₂) - (v₀ + t₃ • v₁ + (t₃ * t₃) • v₂) =
          (t₁ - t₃) • (v₁ + (t₁ + t₃) • v₂) := by
        rw [smul_add, smul_smul, sub_smul]
        have hsq : (t₁ - t₃) * (t₁ + t₃) = t₁ * t₁ - t₃ * t₃ := by ring
        rw [hsq, sub_smul]
        abel
      rwa [← hre]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h13)
  have hv2 : v₂ = 0 := by
    have hsub : (t₂ - t₃) • v₂ = 0 := by
      have hs := congrArg₂ (· - ·) hd12 hd13
      simp only [sub_zero] at hs
      have hre : (v₁ + (t₁ + t₂) • v₂) - (v₁ + (t₁ + t₃) • v₂) = (t₂ - t₃) • v₂ := by
        have hdiff : t₁ + t₂ - (t₁ + t₃) = t₂ - t₃ := by ring
        rw [← hdiff, sub_smul]
        abel
      rwa [← hre]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h23)
  have hv1 : v₁ = 0 := by
    rw [hv2, smul_zero, add_zero] at hd12
    exact hd12
  rw [hv1, hv2, smul_zero, smul_zero, add_zero, add_zero] at h1
  exact h1

/-- Over an infinite field `K`, a quadratic identity `l₁ g • f₁ g = l₂ g • f₂ g` holding outside
    finitely many proper subspaces holds on the entire space `U`. -/
theorem quadratic_eq_of_avoiding_subspaces {K U W ι : Type*} [Field K] [Infinite K]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (s : Finset ι) (S : ι → Submodule K U) (hprop : ∀ i ∈ s, S i ≠ ⊤)
    (l₁ l₂ : U →ₗ[K] K) (f₁ f₂ : U →ₗ[K] W)
    (heq : ∀ g : U, (∀ i ∈ s, g ∉ S i) → l₁ g • f₁ g = l₂ g • f₂ g) :
    ∀ g : U, l₁ g • f₁ g = l₂ g • f₂ g := by
  obtain ⟨g₀, hg₀⟩ := exists_notMem_biUnion_proper_subspaces s S hprop
  intro g
  have huniq : ∀ i ∈ s, ∀ c₁ c₂ : K,
      g + c₁ • g₀ ∈ S i → g + c₂ • g₀ ∈ S i → c₁ = c₂ := by
    intro i hi c₁ c₂ h1 h2
    by_contra hne
    have hdiff : (c₁ - c₂) • g₀ ∈ S i := by
      have hsub := (S i).sub_mem h1 h2
      simpa [sub_smul] using hsub
    have hg₀i : g₀ ∈ S i := by
      have hsmul := (S i).smul_mem (c₁ - c₂)⁻¹ hdiff
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hsmul
    exact hg₀ i hi hg₀i
  let bad : Finset K := s.biUnion fun i =>
    if h : ∃ c : K, g + c • g₀ ∈ S i then {Classical.choose h} else ∅
  obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset bad
  obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (insert t₁ bad)
  obtain ⟨t₃, ht₃⟩ := Infinite.exists_notMem_finset (insert t₂ (insert t₁ bad))
  have h12 : t₁ ≠ t₂ := fun h => ht₂ (h ▸ mem_insert_self t₁ bad)
  have h13 : t₁ ≠ t₃ := fun h => ht₃ (h ▸ mem_insert_of_mem (mem_insert_self t₁ bad))
  have h23 : t₂ ≠ t₃ := fun h => ht₃ (h ▸ mem_insert_self t₂ _)
  have hgood : ∀ t : K, t ∉ bad → ∀ i ∈ s, g + t • g₀ ∉ S i := by
    intro t ht i hi hmem
    have hex : ∃ c : K, g + c • g₀ ∈ S i := ⟨t, hmem⟩
    have hteq : t = Classical.choose hex :=
      huniq i hi t (Classical.choose hex) hmem (Classical.choose_spec hex)
    apply ht
    rw [mem_biUnion]
    exact ⟨i, hi, by simp [hex, hteq]⟩
  let v₀ : W := l₁ g • f₁ g - l₂ g • f₂ g
  let v₁ : W := l₁ g • f₁ g₀ + l₁ g₀ • f₁ g - (l₂ g • f₂ g₀ + l₂ g₀ • f₂ g)
  let v₂ : W := l₁ g₀ • f₁ g₀ - l₂ g₀ • f₂ g₀
  have hquad : ∀ t : K, t ∉ bad → v₀ + t • v₁ + (t * t) • v₂ = 0 := by
    intro t ht
    have h0 : l₁ (g + t • g₀) • f₁ (g + t • g₀) - l₂ (g + t • g₀) • f₂ (g + t • g₀) = 0 :=
      sub_eq_zero.mpr (heq (g + t • g₀) (hgood t ht))
    have hexp :
        l₁ (g + t • g₀) • f₁ (g + t • g₀) - l₂ (g + t • g₀) • f₂ (g + t • g₀) =
        v₀ + t • v₁ + (t * t) • v₂ := by
      simp only [map_add, map_smul, smul_eq_mul, add_smul, smul_add, mul_smul, v₀, v₁, v₂,
        smul_sub]
      have hcomm1 : t • (l₁ g • f₁ g₀) = l₁ g • (t • f₁ g₀) := smul_comm t (l₁ g) (f₁ g₀)
      have hcomm2 : t • (l₂ g • f₂ g₀) = l₂ g • (t • f₂ g₀) := smul_comm t (l₂ g) (f₂ g₀)
      have hcomm3 : t • (t • (l₁ g₀ • f₁ g₀)) = t • (l₁ g₀ • (t • f₁ g₀)) := by
        rw [smul_comm t (l₁ g₀) (f₁ g₀)]
      have hcomm4 : t • (t • (l₂ g₀ • f₂ g₀)) = t • (l₂ g₀ • (t • f₂ g₀)) := by
        rw [smul_comm t (l₂ g₀) (f₂ g₀)]
      rw [hcomm1, hcomm2, hcomm3, hcomm4]
      abel
    rwa [← hexp]
  have hv0 := quadratic_vanish_of_three_points v₀ v₁ v₂ t₁ t₂ t₃ h12 h13 h23
    (hquad t₁ ht₁)
    (hquad t₂ (fun h => ht₂ (mem_insert_of_mem h)))
    (hquad t₃ (fun h => ht₃ (mem_insert_of_mem (mem_insert_of_mem h))))
  exact sub_eq_zero.mp hv0

/-- A polynomial over an infinite field vanishing outside a finite set is identically zero. -/
lemma poly_eq_zero_of_cofinite_roots {K : Type*} [Field K] [Infinite K]
    (p : K[X]) (bad : Finset K) (h : ∀ t : K, t ∉ bad → p.eval t = 0) :
    p = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  intro hfin
  have hsub : (Set.univ : Set K) ⊆ (bad : Set K) ∪ {x | p.IsRoot x} := by
    intro t _
    by_cases ht : t ∈ bad
    · exact Or.inl ht
    · exact Or.inr (h t ht)
  have huniv_fin : (Set.univ : Set K).Finite :=
    ((Finset.finite_toSet bad).union hfin).subset hsub
  exact Set.infinite_univ huniv_fin

/-- A family of `r` vectors in `Ω → K` is linearly dependent iff all `r × r` coordinate minors
    vanish. -/
lemma not_linearIndependent_iff_all_minors_zero {K Ω : Type*} [Field K] [Fintype Ω]
    {r : ℕ} (v : Fin r → (Ω → K)) :
    ¬ LinearIndependent K v ↔
      ∀ idx : Fin r → Ω, (Matrix.of fun i j : Fin r => v j (idx i)).det = 0 := by
  constructor
  · intro hdep idx
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨c, hsum, i₀, hi₀⟩ := hdep
    have hmul : (Matrix.of fun i j : Fin r => v j (idx i)).mulVec c = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      have hi := congrFun hsum (idx i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simpa [mul_comm] using hi
    by_contra hdet
    have hc0 : c = 0 := by
      have hinv := congrArg ((Matrix.of fun i j : Fin r => v j (idx i)).adjugate.mulVec) hmul
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact (smul_eq_zero.mp hinv).resolve_left hdet
    exact hi₀ (congrFun hc0 i₀)
  · intro hall hind
    let J : Submodule K (Ω → K) := Submodule.span K (Set.range v)
    have hdimJ : finrank K J = r := by
      rw [finrank_span_eq_card hind, Fintype.card_fin]
    obtain ⟨idx, hsurj⟩ := exists_surj_coords J r (le_of_eq hdimJ.symm)
    -- The `r × r` matrix `M_{i, j} = v j (idx i)` is surjective as `mulVec`, hence invertible.
    let M : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => v j (idx i)
    have hsurjM : Function.Surjective M.mulVecLin := by
      intro y
      obtain ⟨⟨w, hwJ⟩, hwy⟩ := hsurj y
      have hw_mem : w ∈ Submodule.span K (Set.range v) := hwJ
      rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
      obtain ⟨c, rfl⟩ := hw_mem
      refine ⟨c, ?_⟩
      ext i
      have hi := congrFun hwy i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hi
      simpa [mul_comm] using hi
    have hbijM : Function.Bijective M.mulVecLin :=
      ⟨LinearMap.injective_iff_surjective.mpr hsurjM, hsurjM⟩
    let e : (Fin r → K) ≃ₗ[K] (Fin r → K) := LinearEquiv.ofBijective M.mulVecLin hbijM
    let N : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => e.symm (Pi.single j 1) i
    have hMN : M * N = 1 := by
      ext i j
      have he : M.mulVecLin (e.symm (Pi.single j 1)) = Pi.single j 1 := e.apply_symm_apply _
      have hi := congrFun he i
      simp only [Matrix.mul_apply, Matrix.one_apply, N, Matrix.of_apply]
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using hi
    have hdet1 : M.det * N.det = 1 := by
      rw [← Matrix.det_mul, hMN, Matrix.det_one]
    rw [hall idx, zero_mul] at hdet1
    exact zero_ne_one hdet1

/-- **Block-Adjugate Null-Row Identity**: Over any integral domain `R`, if the `(n+1) × (n+1)`
    block matrix `fromBlocks A b r s` has determinant `0` and `det A ≠ 0`, then
    `s * det A = r ⬝ᵥ (A.adjugate *ᵥ b)`. -/
theorem block_adjugate_null_row {R : Type*} [CommRing R] [IsDomain R] {n : Type*}
    [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (b : n → R) (r : n → R) (s : R)
    (hA : A.det ≠ 0)
    (hB : (Matrix.fromBlocks A (Matrix.of fun i (_ : Fin 1) => b i)
      (Matrix.of fun (_ : Fin 1) j => r j)
      (Matrix.of fun _ _ : Fin 1 => s)).det = 0) :
    s * A.det = dotProduct r (A.adjugate.mulVec b) := by
  let B : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) R :=
    Matrix.fromBlocks A (Matrix.of fun i (_ : Fin 1) => b i)
      (Matrix.of fun (_ : Fin 1) j => r j)
      (Matrix.of fun _ _ : Fin 1 => s)
  let C : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) R :=
    Matrix.fromBlocks (1 : Matrix n n R) (Matrix.of fun i (_ : Fin 1) => -(A.adjugate.mulVec b i))
      (0 : Matrix (Fin 1) n R) (Matrix.of fun _ _ : Fin 1 => A.det)
  have hdetC : C.det = A.det := by
    change (Matrix.fromBlocks (1 : Matrix n n R) _ (0 : Matrix (Fin 1) n R) _).det = A.det
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_fin_one]
    rfl
  have hBC : B * C =
      Matrix.fromBlocks A (0 : Matrix n (Fin 1) R) (Matrix.of fun (_ : Fin 1) j => r j)
        (Matrix.of fun _ _ : Fin 1 => s * A.det - dotProduct r (A.adjugate.mulVec b)) := by
    dsimp only [B, C]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.zero_apply, mul_neg, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, one_smul]
      have hmul : (A * A.adjugate).mulVec b i = (A.det • b) i := by
        rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec] at hmul
      change -(A.mulVec (A.adjugate.mulVec b) i) + b i * A.det = 0
      rw [hmul, Pi.smul_apply, smul_eq_mul, mul_comm (b i) A.det, neg_add_cancel]
    · simp
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        mul_neg, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, one_smul, dotProduct]
      ring
  have hdetBC : (B * C).det = A.det * (s * A.det - dotProduct r (A.adjugate.mulVec b)) := by
    rw [hBC, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]
    rfl
  rw [Matrix.det_mul, hB, zero_mul] at hdetBC
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdetBC.symm).resolve_left hA)

end InfiniteFieldAndPoly

/-! ### Part 3: General `k`-Displacement Congruence and Greedy Skew Lower Bound -/

section GeneralSkewBound

/-- Explicit completion of any nonzero row `c : Fin k → K` to an invertible `k × k` matrix
    over any field `K` of characteristic `2`. -/
private lemma exists_invertible_row0_general {K : Type*} [Field K] [CharP K 2]
    {k : ℕ} (hk : 1 ≤ k) (c : Fin k → K) (hc : c ≠ 0) :
    ∃ (A Ainv : Fin k → Fin k → K),
      (∀ j : Fin k, A ⟨0, hk⟩ j = c j) ∧
      (∀ i l : Fin k, ∑ j : Fin k, A i j * Ainv j l = if i = l then 1 else 0) ∧
      (∀ i l : Fin k, ∑ j : Fin k, Ainv i j * A j l = if i = l then 1 else 0) := by
  have hex : ∃ j₀ : Fin k, c j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  let z : Fin k := ⟨0, hk⟩
  let swap : Equiv.Perm (Fin k) := Equiv.swap z j₀
  -- Row `0` is `c`; for `i ≠ 0`, row `i` is standard basis vector `e_{swap i}`.
  -- Then `(A * P)` has row `0` = `c ∘ swap` (with `(0, 0)` entry `c j₀ ≠ 0`) and rows `i ≠ 0` = `e_i`.
  let A : Matrix (Fin k) (Fin k) K := Matrix.of fun i j =>
    if i = z then c j else if j = swap i then 1 else 0
  let Ainv : Matrix (Fin k) (Fin k) K := Matrix.of fun i l =>
    if i = j₀ then
      if l = z then (c j₀)⁻¹ else (c j₀)⁻¹ * c (swap l)
    else
      if swap i = l then 1 else 0
  have hAAinv : A * Ainv = 1 := by
    ext i l
    simp only [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i = z
    · subst hi
      by_cases hl : l = z
      · subst hl
        rw [Finset.sum_eq_single j₀]
        · simp [A, Ainv, mul_inv_cancel₀ hj₀]
        · intro j _ hjne
          have hsw : swap j ≠ z := by
            intro h
            have h' := congrArg swap h
            simp only [Equiv.swap_apply_self, swap, Equiv.swap_apply_left] at h'
            exact hjne h'
          simp [A, Ainv, hjne, hsw]
        · intro h; exact (h (mem_univ j₀)).elim
      · have hne_j0 : swap l ≠ j₀ := by
          intro h
          have h' := congrArg swap h
          simp only [Equiv.swap_apply_self, swap, Equiv.swap_apply_right] at h'
          exact hl h'
        have hsum : ∑ j : Fin k, A z j * Ainv j l =
            A z j₀ * Ainv j₀ l + A z (swap l) * Ainv (swap l) l := by
          have hsub : ∀ j ∈ (Finset.univ : Finset (Fin k)),
              j ∉ ({j₀, swap l} : Finset (Fin k)) → A z j * Ainv j l = 0 := by
            intro j _ hjnot
            have hj1 : j ≠ j₀ := fun h => hjnot (by simp [h])
            have hj2 : swap j ≠ l := by
              intro h
              apply hjnot
              have h' : j = swap l := by
                have := congrArg swap h
                simpa [swap] using this
              simp [h']
            simp [A, Ainv, hj1, hj2]
          rw [← Finset.sum_subset (Finset.subset_univ {j₀, swap l}) hsub,
            Finset.sum_pair (Ne.symm hne_j0)]
        rw [hsum]
        have hsw_inv : swap (swap l) = l := Equiv.swap_apply_self z j₀ l
        simp only [A, Ainv, Matrix.of_apply, ↓reduceIte, hl, hne_j0, hsw_inv, mul_one,
          show z ≠ l from Ne.symm hl]
        rw [← mul_assoc, mul_inv_cancel₀ hj₀, one_mul, char2_add_self]
    · have hsw_ne : swap i ≠ j₀ := by
        intro h
        have h' := congrArg swap h
        simp only [Equiv.swap_apply_self, swap, Equiv.swap_apply_right] at h'
        exact hi h'
      have hsw_inv : swap (swap i) = i := Equiv.swap_apply_self z j₀ i
      rw [Finset.sum_eq_single (swap i)]
      · simp [A, Ainv, hi, hsw_ne, hsw_inv]
      · intro j _ hjne
        simp [A, hi, hjne]
      · intro h; exact (h (mem_univ _)).elim
  have hAinvA : Ainv * A = 1 := mul_eq_one_comm.mp hAAinv
  refine ⟨fun i j => A i j, fun i j => Ainv i j, fun j => by simp [A, z], ?_, ?_⟩
  · intro i l
    have h := congrFun (congrFun hAAinv i) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  · intro i l
    have h := congrFun (congrFun hAinvA i) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- General `k`-displacement alternating congruence invariance in characteristic 2:
    an invertible row transformation `G' i = ∑_j A i j • G j` preserves both the combined
    horizontal image `⨆ i, range (G i)` and the skew rank `finrank (range (skewMap G))`. -/
theorem skew_congruence_general {K J D : Type*} [Field K] [CharP K 2]
    [AddCommGroup J] [Module K J] [FiniteDimensional K J]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    {k : ℕ} (G : Fin k → (J →ₗ[K] D))
    (A Ainv : Fin k → Fin k → K)
    (hAAinv : ∀ i l : Fin k, ∑ j : Fin k, A i j * Ainv j l = if i = l then 1 else 0)
    (hAinvA : ∀ i l : Fin k, ∑ j : Fin k, Ainv i j * A j l = if i = l then 1 else 0) :
    let G' : Fin k → (J →ₗ[K] D) := fun i => ∑ j : Fin k, A i j • G j
    (⨆ i : Fin k, LinearMap.range (G' i)) = (⨆ i : Fin k, LinearMap.range (G i)) ∧
    finrank K (LinearMap.range (skewMap G')) ≤ finrank K (LinearMap.range (skewMap G)) := by
  intro G'
  have hsup_eq : (⨆ i : Fin k, LinearMap.range (G' i)) = ⨆ i : Fin k, LinearMap.range (G i) := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      rintro _ ⟨u, rfl⟩
      simp only [G', LinearMap.sum_apply, LinearMap.smul_apply]
      apply Submodule.sum_mem
      intro j _
      exact Submodule.mem_iSup_of_mem j ⟨A i j • u, map_smul (G j) (A i j) u⟩
    · refine iSup_le fun j => ?_
      rintro _ ⟨u, rfl⟩
      have hrec : G j u = ∑ i : Fin k, Ainv j i • G' i u := by
        calc
          G j u = ∑ l : Fin k, (if j = l then (1 : K) else 0) • G l u := by simp
          _ = ∑ l : Fin k, (∑ i : Fin k, Ainv j i * A i l) • G l u := by simp_rw [hAinvA]
          _ = ∑ l : Fin k, ∑ i : Fin k, (Ainv j i * A i l) • G l u := by simp_rw [Finset.sum_smul]
          _ = ∑ i : Fin k, ∑ l : Fin k, Ainv j i • (A i l • G l u) := by
                rw [Finset.sum_comm]; simp_rw [mul_smul]
          _ = ∑ i : Fin k, Ainv j i • (∑ l : Fin k, A i l • G l u) := by simp_rw [Finset.smul_sum]
          _ = ∑ i : Fin k, Ainv j i • G' i u := by simp [G']
      rw [hrec]
      apply Submodule.sum_mem
      intro i _
      exact Submodule.mem_iSup_of_mem i ⟨Ainv j i • u, map_smul (G' i) (Ainv j i) u⟩
  let AT : (Fin k → D) →ₗ[K] (Fin k → D) :=
    { toFun := fun d r => ∑ a : Fin k, A a r • d a
      map_add' := fun d₁ d₂ => by ext r; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun s d => by
        ext r; simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply, smul_comm s] }
  let AinvT : (Fin k → D) →ₗ[K] (Fin k → D) :=
    { toFun := fun d r => ∑ a : Fin k, Ainv a r • d a
      map_add' := fun d₁ d₂ => by ext r; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun s d => by
        ext r; simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply, smul_comm s] }
  have hAT_inj : Function.Injective AT := by
    intro d₁ d₂ hEq
    have hleft : ∀ d : Fin k → D, AinvT (AT d) = d := by
      intro d
      ext r
      calc
        AinvT (AT d) r = ∑ a : Fin k, Ainv a r • ∑ b : Fin k, A b a • d b := rfl
        _ = ∑ a : Fin k, ∑ b : Fin k, (A b a * Ainv a r) • d b := by
              simp_rw [Finset.smul_sum, smul_smul, mul_comm (Ainv _ _)]
        _ = ∑ b : Fin k, (∑ a : Fin k, A b a * Ainv a r) • d b := by
              rw [Finset.sum_comm]; simp_rw [Finset.sum_smul]
        _ = ∑ b : Fin k, (if b = r then (1 : K) else 0) • d b := by simp_rw [hAAinv]
        _ = d r := by simp
    rw [← hleft d₁, ← hleft d₂, hEq]
  let congPair : Pairs k → (J →ₗ[K] (Pairs k → J)) := fun f =>
    { toFun := fun u e =>
        (A f.1.1 e.1.1 * A f.1.2 e.1.2 + A f.1.2 e.1.1 * A f.1.1 e.1.2) • u
      map_add' := fun u₁ u₂ => by ext e; simp [smul_add]
      map_smul' := fun s u => by ext e; simp [smul_comm s] }
  let cong : (Pairs k → J) →ₗ[K] (Pairs k → J) :=
    { toFun := fun v => ∑ f : Pairs k, congPair f (v f)
      map_add' := fun v₁ v₂ => by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun s v => by simp [map_smul, Finset.smul_sum] }
  have hcong_pair : ∀ (f : Pairs k) (u : J),
      AT (pairSkew G' f u) = skewMap G (congPair f u) := by
    intro f u
    ext r
    -- LHS: `∑ l, (A a r * A b l + A b r * A a l) • G l u`.
    have hlhs : AT (pairSkew G' f u) r =
        ∑ l : Fin k, (A f.1.1 r * A f.1.2 l + A f.1.2 r * A f.1.1 l) • G l u := by
      change ∑ a : Fin k, A a r •
        ((if a = f.1.1 then G' f.1.2 u else 0) + (if a = f.1.2 then G' f.1.1 u else 0)) = _
      simp only [smul_add, Finset.sum_add_distrib, smul_ite, smul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      simp only [G', LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul,
        ← Finset.sum_add_distrib, ← add_smul]
    rw [hlhs]
    -- RHS: split `∑ e : Pairs k` into pairs with `e.1.1 = r` (so `r < e.1.2`) and `e.1.2 = r` (so `e.1.1 < r`).
    change ∑ l : Fin k, (A f.1.1 r * A f.1.2 l + A f.1.2 r * A f.1.1 l) • G l u =
      (∑ e : Pairs k, pairSkew G e (congPair f u e)) r
    rw [Finset.sum_apply]
    simp only [pairSkew, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib]
    let term : Fin k → D := fun l =>
      (A f.1.1 r * A f.1.2 l + A f.1.2 r * A f.1.1 l) • G l u
    have hdiag : term r = 0 := by
      dsimp only [term]
      rw [mul_comm (A f.1.2 r) (A f.1.1 r), char2_add_self, zero_smul]
    have hsum1 :
        (∑ e : Pairs k, if r = e.1.1 then G e.1.2 (congPair f u e) else 0) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin k => r < l), term l := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun e _ => e.1.2) ?_ ?_ ?_ ?_
      · intro e he
        have hr : r = e.1.1 := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr ▸ e.2⟩
      · intro e₁ he₁ e₂ he₂ hEq
        have h1 : r = e₁.1.1 := (Finset.mem_filter.mp he₁).2
        have h2 : r = e₂.1.1 := (Finset.mem_filter.mp he₂).2
        exact Subtype.ext (Prod.ext (h1.symm.trans h2) hEq)
      · intro l hl
        have hrl : r < l := (Finset.mem_filter.mp hl).2
        exact ⟨⟨(r, l), hrl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro e he
        have hr : r = e.1.1 := (Finset.mem_filter.mp he).2
        simp [congPair, term, ← hr, map_smul]
    have hsum2 :
        (∑ e : Pairs k, if r = e.1.2 then G e.1.1 (congPair f u e) else 0) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin k => l < r), term l := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun e _ => e.1.1) ?_ ?_ ?_ ?_
      · intro e he
        have hr : r = e.1.2 := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr ▸ e.2⟩
      · intro e₁ he₁ e₂ he₂ hEq
        have h1 : r = e₁.1.2 := (Finset.mem_filter.mp he₁).2
        have h2 : r = e₂.1.2 := (Finset.mem_filter.mp he₂).2
        exact Subtype.ext (Prod.ext hEq (h1.symm.trans h2))
      · intro l hl
        have hlr : l < r := (Finset.mem_filter.mp hl).2
        exact ⟨⟨(l, r), hlr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro e he
        have hr : r = e.1.2 := (Finset.mem_filter.mp he).2
        simp only [congPair, LinearMap.coe_mk, AddHom.coe_mk, term, ← hr, map_smul]
        congr 1
        ring
    rw [hsum1, hsum2]
    have hdisj : Disjoint (Finset.univ.filter (fun l : Fin k => r < l))
        (Finset.univ.filter (fun l : Fin k => l < r)) := by
      rw [Finset.disjoint_filter]
      intro l _ h1 h2
      exact lt_asymm h1 h2
    rw [← Finset.sum_union hdisj]
    have hunion : (Finset.univ.filter (fun l : Fin k => r < l)) ∪
        (Finset.univ.filter (fun l : Fin k => l < r)) = Finset.univ.erase r := by
      ext l
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro (h | h)
        · exact ⟨ne_of_gt h, trivial⟩
        · exact ⟨ne_of_lt h, trivial⟩
      · rintro ⟨hne, _⟩
        exact (lt_or_gt_of_ne hne).symm
    rw [hunion]
    change ∑ l : Fin k, term l = ∑ l ∈ Finset.univ.erase r, term l
    rw [← Finset.add_sum_erase _ term (Finset.mem_univ r), hdiag, zero_add]
  have hcong_eq : AT ∘ₗ skewMap G' = skewMap G ∘ₗ cong := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, skewMap, cong, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    apply Finset.sum_congr rfl
    intro f _
    exact hcong_pair f (v f)
  have hp'_le_p :
      finrank K (LinearMap.range (skewMap G')) ≤ finrank K (LinearMap.range (skewMap G)) := by
    have h1 : finrank K (LinearMap.range (AT ∘ₗ skewMap G')) =
        finrank K (LinearMap.range (skewMap G')) := by
      rw [LinearMap.range_comp]
      exact (Submodule.equivMapOfInjective AT hAT_inj _).finrank_eq.symm
    have h2 : LinearMap.range (AT ∘ₗ skewMap G') ≤ LinearMap.range (skewMap G) := by
      rw [hcong_eq]
      exact LinearMap.range_comp_le_range _ _
    rw [← h1]
    exact Submodule.finrank_mono h2
  exact ⟨hsup_eq, hp'_le_p⟩

/-- Chebyshev pairing inequality for antitone nonnegative sequences against linearly decreasing
    weights: `(m' - 1) * ∑_{t < m'} a_t ≤ 2 * ∑_{t < m'} (m' - 1 - t) * a_t`. -/
lemma chebyshev_decreasing_weights {m' : ℕ} (hm' : 1 ≤ m') (a : Fin m' → ℕ)
    (hanti : ∀ i j : Fin m', i ≤ j → a j ≤ a i) :
    (m' - 1) * (∑ t : Fin m', a t) ≤ 2 * (∑ t : Fin m', (m' - 1 - t.1) * a t) := by
  let rev : Fin m' ≃ Fin m' := Fin.revPerm
  have hrev_val : ∀ t : Fin m', (rev t).1 = m' - 1 - t.1 := fun t => by
    simp [rev, Fin.val_rev]
    omega
  have hsum_rev : ∑ t : Fin m', t.1 * a t = ∑ t : Fin m', (m' - 1 - t.1) * a (rev t) := by
    refine Fintype.sum_equiv rev _ _ fun t => ?_
    rw [hrev_val]
    have hle : t.1 ≤ m' - 1 := by omega
    have hsub : m' - 1 - (m' - 1 - t.1) = t.1 := by omega
    rw [hsub]
    simp [rev]
  have hsum_a : ∑ t : Fin m', a (rev t) = ∑ t : Fin m', a t :=
    Fintype.sum_equiv rev _ _ fun _ => rfl
  have hsum_w : ∑ t : Fin m', (m' - 1 - t.1) * a t = ∑ t : Fin m', t.1 * a (rev t) := by
    refine Fintype.sum_equiv rev _ _ fun t => ?_
    rw [hrev_val]
    simp [rev]
  -- Pointwise: `(m'-1-t)*a(rev t) + t*a(t) ≤ (m'-1-t)*a(t) + t*a(rev t)`.
  have hpair : ∀ t : Fin m',
      (m' - 1 - t.1) * a (rev t) + t.1 * a t ≤
      (m' - 1 - t.1) * a t + t.1 * a (rev t) := by
    intro t
    have hrv : (rev t).1 = m' - 1 - t.1 := hrev_val t
    by_cases hle : t ≤ rev t
    · have ha : a (rev t) ≤ a t := hanti t (rev t) hle
      have ht : t.1 ≤ m' - 1 - t.1 := by
        have h' : t.1 ≤ (rev t).1 := hle
        omega
      nlinarith
    · have hgt : rev t ≤ t := le_of_not_ge hle
      have ha : a t ≤ a (rev t) := hanti (rev t) t hgt
      have ht : m' - 1 - t.1 ≤ t.1 := by
        have h' : (rev t).1 ≤ t.1 := hgt
        omega
      nlinarith
  have hsum_pair :
      ∑ t : Fin m', ((m' - 1 - t.1) * a (rev t) + t.1 * a t) ≤
      ∑ t : Fin m', ((m' - 1 - t.1) * a t + t.1 * a (rev t)) :=
    Finset.sum_le_sum fun t _ => hpair t
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hsum_rev, ← hsum_w] at hsum_pair
  -- Now `2 * ∑ t * a t ≤ 2 * ∑ (m'-1-t) * a t`, so `∑ t * a t ≤ ∑ (m'-1-t) * a t`.
  have htot : (m' - 1) * (∑ t : Fin m', a t) =
      (∑ t : Fin m', (m' - 1 - t.1) * a t) + (∑ t : Fin m', t.1 * a t) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have ht : t.1 ≤ m' - 1 := by omega
    rw [← Nat.add_mul, Nat.sub_add_cancel ht]
  omega

/-- Filtration step for the skew map: for any ordering of `G : Fin k → (J →ₗ[K] D)`, letting
    `W_i = ⨆ (a < i), range (G a)` and `z_i = finrank (W_{i+1}) - finrank (W_i)`, we have
    `∑_{i < k} (k - 1 - i) * z_i ≤ finrank (range (skewMap G))`. -/
theorem skew_filtration_lower_bound {K J D : Type*} [Field K]
    [AddCommGroup J] [Module K J] [FiniteDimensional K J]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    {k : ℕ} (G : Fin k → (J →ₗ[K] D)) :
    let W : ℕ → Submodule K D := fun r => ⨆ (a : Fin k) (_ : a.1 < r), LinearMap.range (G a)
    ∑ i : Fin k, (k - 1 - i.1) * (finrank K (W (i.1 + 1)) - finrank K (W i.1)) ≤
      finrank K (LinearMap.range (skewMap G)) := by
  intro W
  -- Subspace `U r` of arrays `v : Pairs k → J` supported only on pairs `e` with `e.1.1.1 < r`.
  let U : ℕ → Submodule K (Pairs k → J) := fun r =>
    { carrier := { v | ∀ e : Pairs k, r ≤ e.1.1.1 → v e = 0 }
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hv₁ hv₂ e he => by simp [hv₁ e he, hv₂ e he]
      smul_mem' := fun c _ hv e he => by simp [hv e he] }
  let R : ℕ → Submodule K (Fin k → D) := fun r => (U r).map (skewMap G)
  have hR_mono : ∀ r : ℕ, R r ≤ R (r + 1) := by
    intro r
    apply Submodule.map_mono
    intro v hv e he
    exact hv e (Nat.le_of_succ_le he)
  have hR0 : finrank K (R 0) = 0 := by
    have hU0 : U 0 = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      ext e
      exact hv e (Nat.zero_le _)
    simp [R, hU0]
  have hRk : R k = LinearMap.range (skewMap G) := by
    have hUk : U k = ⊤ := by
      rw [eq_top_iff]
      intro v _ e he
      omega
    rw [show R k = (U k).map (skewMap G) from rfl, hUk, Submodule.map_top]
  -- Key step for each `i : Fin k`: `finrank (R (i+1)) - finrank (R i) ≥ (k - 1 - i) * z_i`.
  have hstep : ∀ i : Fin k,
      (k - 1 - i.1) * (finrank K (W (i.1 + 1)) - finrank K (W i.1)) + finrank K (R i.1) ≤
      finrank K (R (i.1 + 1)) := by
    intro i
    let Gt := { j : Fin k // i < j }
    let π : (Fin k → D) →ₗ[K] (Gt → (D ⧸ W i.1)) :=
      { toFun := fun y j => (W i.1).mkQ (y j.1)
        map_add' := fun _ _ => by ext j; simp
        map_smul' := fun _ _ => by ext j; simp }
    -- `R i ≤ ker π`.
    have hRi_le_ker : R i.1 ≤ LinearMap.ker π := by
      rintro _ ⟨v, hv, rfl⟩
      rw [LinearMap.mem_ker]
      ext ⟨j, hij⟩
      change (W i.1).mkQ ((∑ e : Pairs k, pairSkew G e (v e)) j) = 0
      rw [Finset.sum_apply, map_sum]
      apply Finset.sum_eq_zero
      intro e _
      change (W i.1).mkQ ((if j = e.1.1 then G e.1.2 (v e) else 0) +
        (if j = e.1.2 then G e.1.1 (v e) else 0)) = 0
      by_cases he : i.1 ≤ e.1.1.1
      · rw [hv e he, map_zero, map_zero]
        simp
      · have he_lt : e.1.1.1 < i.1 := Nat.lt_of_not_ge he
        have hj_ne1 : j ≠ e.1.1 := by
          intro hEq
          have hlt : i.1 < j.1 := hij
          rw [hEq] at hlt
          omega
        simp only [hj_ne1, ↓reduceIte, zero_add]
        split_ifs with hj2
        · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Submodule.mem_iSup_of_mem e.1.1 (Submodule.mem_iSup_of_mem he_lt ⟨v e, rfl⟩)
        · simp
    -- `(R (i+1)).map π` contains the product `∏_{j > i} (range (G i)).map (W i).mkQ`.
    let Qstep : Submodule K (D ⧸ W i.1) := (LinearMap.range (G i)).map (W i.1).mkQ
    let Ptarget : Submodule K (Gt → (D ⧸ W i.1)) := Submodule.pi Set.univ (fun _ => Qstep)
    have hP_le : Ptarget ≤ (R (i.1 + 1)).map π := by
      intro y hy
      have hchoose : ∀ j : Gt, ∃ u : J, (W i.1).mkQ (G i u) = y j := by
        intro j
        obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hy j (Set.mem_univ j)
        exact ⟨u, hu⟩
      choose u hu using hchoose
      let v : Pairs k → J := fun e =>
        if h : e.1.1 = i then u ⟨e.1.2, h ▸ e.2⟩ else 0
      have hv_mem : v ∈ U (i.1 + 1) := by
        intro e he
        have hne : e.1.1 ≠ i := by intro hEq; rw [hEq] at he; omega
        simp [v, hne]
      refine ⟨skewMap G v, ⟨v, hv_mem, rfl⟩, ?_⟩
      ext ⟨j, hij⟩
      change (W i.1).mkQ ((∑ e : Pairs k, pairSkew G e (v e)) j) = y ⟨j, hij⟩
      rw [Finset.sum_apply, Finset.sum_eq_single ⟨(i, j), hij⟩]
      · have hne : j ≠ i := ne_of_gt hij
        simp [pairSkew, v, hne, hu ⟨j, hij⟩]
      · intro e _ he_ne
        by_cases h1 : e.1.1 = i
        · have h2 : e.1.2 ≠ j := by
            intro h2
            apply he_ne
            exact Subtype.ext (Prod.ext h1 h2)
          have hne1 : j ≠ e.1.1 := by rw [h1]; exact ne_of_gt hij
          have hne2 : j ≠ e.1.2 := Ne.symm h2
          simp [pairSkew, hne1, hne2]
        · simp [v, h1, pairSkew]
      · intro h; exact (h (mem_univ _)).elim
    -- Dimension of `Qstep` is `finrank (W (i+1)) - finrank (W i)`.
    have hWi_le : W i.1 ≤ W (i.1 + 1) := by
      refine iSup_le fun a => iSup_le fun ha => ?_
      exact le_iSup_of_le a (le_iSup_of_le (Nat.lt_succ_of_lt ha) le_rfl)
    have hWsucc : W (i.1 + 1) = W i.1 ⊔ LinearMap.range (G i) := by
      apply le_antisymm
      · refine iSup_le fun a => iSup_le fun ha => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
        · exact le_sup_of_le_left (le_iSup_of_le a (le_iSup_of_le hlt le_rfl))
        · have hai : a = i := Fin.ext heq
          subst hai
          exact le_sup_right
      · refine sup_le hWi_le ?_
        exact le_iSup_of_le i (le_iSup_of_le (Nat.lt_succ_self i.1) le_rfl)
    have hQstep_eq : Qstep = (W (i.1 + 1)).map (W i.1).mkQ := by
      rw [hWsucc, Submodule.map_sup]
      have hbot : (W i.1).map (W i.1).mkQ = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨x, hx, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr hx
      rw [hbot, bot_sup_eq]
    have hdim_Qstep : finrank K Qstep = finrank K (W (i.1 + 1)) - finrank K (W i.1) := by
      rw [hQstep_eq]
      have hadd := finrank_map_mkQ_add hWi_le
      omega
    -- Card of `Gt` is `k - 1 - i.1`.
    have hcard_Gt : Fintype.card Gt = k - 1 - i.1 := by
      rw [Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun j : Fin k => i < j) =
          (Finset.Ioi i) := by
        ext j; simp
      rw [hfilt]
      -- Count elements `j : Fin k` with `i < j`: bijection with `Fin (k - 1 - i.1)`.
      let f : Fin (k - 1 - i.1) ↪ Fin k :=
        ⟨fun t => ⟨i.1 + 1 + t.1, by omega⟩, fun a b h => Fin.ext (by
          have h' : i.1 + 1 + a.1 = i.1 + 1 + b.1 := congrArg Fin.val h
          omega)⟩
      have himg : (Finset.Ioi i) = Finset.univ.map f := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, true_and, f]
        constructor
        · intro hij
          refine ⟨⟨j.1 - (i.1 + 1), by omega⟩, Fin.ext ?_⟩
          change i.1 + 1 + (j.1 - (i.1 + 1)) = j.1
          omega
        · rintro ⟨t, rfl⟩
          exact show i.1 < i.1 + 1 + t.1 by omega
      rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hdim_P : finrank K Ptarget =
        (k - 1 - i.1) * (finrank K (W (i.1 + 1)) - finrank K (W i.1)) := by
      let e : Ptarget ≃ₗ[K] (Gt → Qstep) :=
        { toFun := fun x j => ⟨x.1 j, x.2 j (Set.mem_univ j)⟩
          invFun := fun g => ⟨fun j => (g j).1, fun j _ => (g j).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, hcard_Gt, hdim_Qstep]
    -- Rank-nullity on `π.domRestrict (R (i.1 + 1))`.
    let f_r : R (i.1 + 1) →ₗ[K] (Gt → (D ⧸ W i.1)) := π.domRestrict (R (i.1 + 1))
    have hrange_fr : LinearMap.range f_r = (R (i.1 + 1)).map π := by
      ext y; simp [f_r, Submodule.mem_map]
    have hRi_le_ker_fr : R i.1 ≤ (LinearMap.ker f_r).map (R (i.1 + 1)).subtype := by
      intro x hx
      refine ⟨⟨x, hR_mono i.1 hx⟩, ?_, rfl⟩
      exact hRi_le_ker hx
    have hker_ge : finrank K (R i.1) ≤ finrank K (LinearMap.ker f_r) := by
      have heq := (Submodule.equivMapOfInjective (R (i.1 + 1)).subtype Subtype.val_injective
        (LinearMap.ker f_r)).finrank_eq
      rw [heq]
      exact Submodule.finrank_mono hRi_le_ker_fr
    have hrn := f_r.finrank_range_add_finrank_ker
    have hP_dim_le : finrank K Ptarget ≤ finrank K (LinearMap.range f_r) := by
      rw [hrange_fr]
      exact Submodule.finrank_mono hP_le
    omega
  -- Telescope `∑_{i < k} (finrank (R (i+1)) - finrank (R i)) = finrank (R k) - finrank (R 0)`.
  have htel : ∀ r ≤ k,
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r),
        (k - 1 - i.1) * (finrank K (W (i.1 + 1)) - finrank K (W i.1))) ≤ finrank K (R r) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      have hrk : r < k := Nat.lt_of_succ_le hr
      let ir : Fin k := ⟨r, hrk⟩
      have hsplit : Finset.univ.filter (fun i : Fin k => i.1 < r + 1) =
          insert ir (Finset.univ.filter (fun i : Fin k => i.1 < r)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, ir]
        omega
      have hnotmem : ir ∉ Finset.univ.filter (fun i : Fin k => i.1 < r) := by
        simp [ir]
      rw [hsplit, Finset.sum_insert hnotmem]
      have hih := ih (Nat.le_of_succ_le hr)
      have hst := hstep ir
      dsimp only [ir] at hst ⊢
      omega
  have hfinal := htel k le_rfl
  have hall : Finset.univ.filter (fun i : Fin k => i.1 < k) = Finset.univ := by
    ext i; simp
  rw [hall, hRk] at hfinal
  exact hfinal

/-- Greedy permutation of `{1, ..., k - 1}` ensuring nonincreasing incremental image dimensions
    modulo preceding images. -/
private lemma exists_greedy_perm {K J D : Type*} [Field K]
    [AddCommGroup J] [Module K J] [FiniteDimensional K J]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    {k : ℕ} (hk : 1 ≤ k) (G : Fin k → (J →ₗ[K] D))
    (hmax0 : ∀ j : Fin k, finrank K (LinearMap.range (G j)) ≤ finrank K (LinearMap.range (G ⟨0, hk⟩))) :
    ∃ σ : Equiv.Perm (Fin k),
      σ ⟨0, hk⟩ = ⟨0, hk⟩ ∧
      let G' := fun i => G (σ i)
      let W : ℕ → Submodule K D := fun r => ⨆ (a : Fin k) (_ : a.1 < r), LinearMap.range (G' a)
      ∀ i j : Fin k, i ≤ j →
        finrank K (W (j.1 + 1)) - finrank K (W j.1) ≤
        finrank K (W (i.1 + 1)) - finrank K (W i.1) := by
  -- Helper: increment of `M` over `W` equals `finrank M - finrank (W ⊓ M)`, antitone in `W`.
  have hinc_mono : ∀ (W₁ W₂ M : Submodule K D), W₁ ≤ W₂ →
      finrank K (W₂ ⊔ M : Submodule K D) - finrank K W₂ ≤
      finrank K (W₁ ⊔ M : Submodule K D) - finrank K W₁ := by
    intro W₁ W₂ M hle
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₁ M
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq W₂ M
    have hinf : finrank K (W₁ ⊓ M : Submodule K D) ≤ finrank K (W₂ ⊓ M : Submodule K D) :=
      Submodule.finrank_mono (inf_le_inf_right M hle)
    omega
  -- Construct greedily by induction on the prefix length `r` (`1 ≤ r ≤ k`):
  -- a permutation `σ` fixing `0` such that at each step `1 ≤ t < r`, `σ t` maximizes
  -- `finrank (W_t ⊔ range (G (σ s))) - finrank (W_t)` over all `s ≥ t`.
  have hbuild : ∀ r : ℕ, 1 ≤ r → r ≤ k →
      ∃ σ : Equiv.Perm (Fin k),
        σ ⟨0, hk⟩ = ⟨0, hk⟩ ∧
        ∀ t : Fin k, t.1 < r → ∀ s : Fin k, t.1 ≤ s.1 →
          let Wt : Submodule K D := ⨆ (a : Fin k) (_ : a.1 < t.1), LinearMap.range (G (σ a))
          finrank K (Wt ⊔ LinearMap.range (G (σ s)) : Submodule K D) - finrank K Wt ≤
          finrank K (Wt ⊔ LinearMap.range (G (σ t)) : Submodule K D) - finrank K Wt := by
    intro r hr1 hrk
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨Equiv.refl _, rfl, fun t ht s _ => ?_⟩
        have ht0 : t = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
        subst ht0
        have hW0 : ∀ M : Submodule K D,
            finrank K (((⨆ (a : Fin k) (_ : a.1 < (⟨0, hk⟩ : Fin k).1),
              LinearMap.range (G ((Equiv.refl (Fin k)) a))) ⊔ M : Submodule K D)) -
            finrank K (⨆ (a : Fin k) (_ : a.1 < (⟨0, hk⟩ : Fin k).1),
              LinearMap.range (G ((Equiv.refl (Fin k)) a)) : Submodule K D) =
            finrank K M := by
          intro M
          have hbot : (⨆ (a : Fin k) (_ : a.1 < (⟨0, hk⟩ : Fin k).1),
              LinearMap.range (G ((Equiv.refl (Fin k)) a))) = ⊥ := by
            simp
          have h1 := congrArg (fun X : Submodule K D => finrank K (X ⊔ M : Submodule K D)) hbot
          have h2 := congrArg (fun X : Submodule K D => finrank K X) hbot
          dsimp only at h1 h2
          rw [h1, h2, bot_sup_eq, finrank_bot, Nat.sub_zero]
        dsimp only
        rw [hW0, hW0]
        exact hmax0 s
      · obtain ⟨σ, hσ0, hσ_opt⟩ := ih (by omega) (Nat.le_of_succ_le hrk)
        let ir : Fin k := ⟨r, hrk⟩
        let Wr : Submodule K D := ⨆ (a : Fin k) (_ : a.1 < r), LinearMap.range (G (σ a))
        let rem : Finset (Fin k) := Finset.univ.filter (fun s : Fin k => r ≤ s.1)
        have hrem_ne : rem.Nonempty := ⟨ir, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
        let score : Fin k → ℕ := fun s =>
          finrank K (Wr ⊔ LinearMap.range (G (σ s)) : Submodule K D) - finrank K Wr
        obtain ⟨sMax, hsMax_mem, hsMax_max⟩ := Finset.exists_max_image rem score hrem_ne
        have hsMax_ge : r ≤ sMax.1 := (Finset.mem_filter.mp hsMax_mem).2
        let σ' : Equiv.Perm (Fin k) := (Equiv.swap ir sMax).trans σ
        have hσ'_lt : ∀ a : Fin k, a.1 < r → σ' a = σ a := by
          intro a ha
          have h1 : a ≠ ir := by intro h; rw [h] at ha; dsimp [ir] at ha; omega
          have h2 : a ≠ sMax := by intro h; rw [h] at ha; omega
          simp [σ', Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hσ'0 : σ' ⟨0, hk⟩ = ⟨0, hk⟩ := by
          rw [hσ'_lt ⟨0, hk⟩ (by dsimp; omega), hσ0]
        refine ⟨σ', hσ'0, fun t ht s hts => ?_⟩
        dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with htr | hteq
        · -- `t.1 < r`: `Wt` is unchanged, and `σ' s = σ (swap ir sMax s)` still has index `≥ t.1`.
          have hWt_eq : (⨆ (a : Fin k) (_ : a.1 < t.1), LinearMap.range (G (σ' a))) =
              (⨆ (a : Fin k) (_ : a.1 < t.1), LinearMap.range (G (σ a))) := by
            refine iSup_congr fun a => iSup_congr fun ha => ?_
            rw [hσ'_lt a (lt_trans ha htr)]
          rw [hWt_eq, hσ'_lt t htr]
          let s0 : Fin k := Equiv.swap ir sMax s
          have hs0_ge : t.1 ≤ s0.1 := by
            by_cases h1 : s = ir
            · subst h1; simp [s0]; omega
            · by_cases h2 : s = sMax
              · subst h2; simp [s0, ir]; omega
              · simp [s0, Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hts
          have hopt := hσ_opt t htr s0 hs0_ge
          change finrank K ((⨆ a : Fin k, ⨆ (_ : a.1 < t.1), LinearMap.range (G (σ a))) ⊔
              LinearMap.range (G (σ s0)) : Submodule K D) -
            finrank K (⨆ a : Fin k, ⨆ (_ : a.1 < t.1), LinearMap.range (G (σ a)) : Submodule K D) ≤
            finrank K ((⨆ a : Fin k, ⨆ (_ : a.1 < t.1), LinearMap.range (G (σ a))) ⊔
              LinearMap.range (G (σ t)) : Submodule K D) -
            finrank K (⨆ a : Fin k, ⨆ (_ : a.1 < t.1), LinearMap.range (G (σ a)) : Submodule K D)
          exact hopt
        · -- `t.1 = r`: `t = ir`, `σ' ir = σ sMax`, and `Wt = Wr`.
          have ht_ir : t = ir := Fin.ext hteq
          subst ht_ir
          have hWt_eq : (⨆ (a : Fin k) (_ : a.1 < r), LinearMap.range (G (σ' a))) = Wr := by
            refine iSup_congr fun a => iSup_congr fun ha => ?_
            rw [hσ'_lt a ha]
          change finrank K ((⨆ a : Fin k, ⨆ (_ : a.1 < r), LinearMap.range (G (σ' a))) ⊔
              LinearMap.range (G (σ' s)) : Submodule K D) -
            finrank K (⨆ a : Fin k, ⨆ (_ : a.1 < r), LinearMap.range (G (σ' a)) : Submodule K D) ≤
            finrank K ((⨆ a : Fin k, ⨆ (_ : a.1 < r), LinearMap.range (G (σ' a))) ⊔
              LinearMap.range (G (σ' ir)) : Submodule K D) -
            finrank K (⨆ a : Fin k, ⨆ (_ : a.1 < r), LinearMap.range (G (σ' a)) : Submodule K D)
          rw [hWt_eq]
          have hσ'_ir : σ' ir = σ sMax := by simp [σ']
          rw [hσ'_ir]
          let s0 : Fin k := Equiv.swap ir sMax s
          have hs0_mem : s0 ∈ rem := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            by_cases h1 : s = ir
            · subst h1; simp [s0]; exact hsMax_ge
            · by_cases h2 : s = sMax
              · subst h2; simp [s0, ir]
              · simp [s0, Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hts
          exact hsMax_max s0 hs0_mem
  obtain ⟨σ, hσ0, hσ_opt⟩ := hbuild k hk le_rfl
  refine ⟨σ, hσ0, ?_⟩
  intro G' W i j hij
  have hWsucc : ∀ t : Fin k, W (t.1 + 1) = W t.1 ⊔ LinearMap.range (G' t) := by
    intro t
    apply le_antisymm
    · refine iSup_le fun a => iSup_le fun ha => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
      · exact le_sup_of_le_left (le_iSup_of_le a (le_iSup_of_le hlt le_rfl))
      · have hat : a = t := Fin.ext heq
        subst hat
        exact le_sup_right
    · refine sup_le ?_ (le_iSup_of_le t (le_iSup_of_le (Nat.lt_succ_self t.1) le_rfl))
      exact iSup_le fun a => iSup_le fun ha =>
        le_iSup_of_le a (le_iSup_of_le (Nat.lt_succ_of_lt ha) le_rfl)
  have hWmono : W i.1 ≤ W j.1 := by
    refine iSup_le fun a => iSup_le fun ha => ?_
    exact le_iSup_of_le a (le_iSup_of_le (lt_of_lt_of_le ha hij) le_rfl)
  rw [hWsucc j, hWsucc i]
  calc
    finrank K (W j.1 ⊔ LinearMap.range (G' j) : Submodule K D) - finrank K (W j.1)
        ≤ finrank K (W i.1 ⊔ LinearMap.range (G' j) : Submodule K D) - finrank K (W i.1) :=
          hinc_mono (W i.1) (W j.1) (LinearMap.range (G' j)) hWmono
    _ ≤ finrank K (W i.1 ⊔ LinearMap.range (G' i) : Submodule K D) - finrank K (W i.1) :=
          hσ_opt i i.2 j hij

/-- **General `k ≥ 2` Greedy Skew Lower Bound**:
    If `ρ` is the maximum rank of any nonzero linear combination `∑ c_j • G_j`, then
    `(k - 1) * ρ + ((k - 2) * (q - ρ) + 1) / 2 ≤ p`. -/
theorem skew_greedy_bound_general {K J D : Type*} [Field K] [CharP K 2]
    [AddCommGroup J] [Module K J] [FiniteDimensional K J]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    {k : ℕ} (hk : 2 ≤ k) (G : Fin k → (J →ₗ[K] D))
    (ρ : ℕ)
    (hρ_max : ∀ c : Fin k → K, c ≠ 0 → finrank K (LinearMap.range (∑ j : Fin k, c j • G j)) ≤ ρ)
    (hρ_att : ∃ c : Fin k → K, c ≠ 0 ∧ finrank K (LinearMap.range (∑ j : Fin k, c j • G j)) = ρ) :
    let q := finrank K (⨆ i : Fin k, LinearMap.range (G i) : Submodule K D)
    let p := finrank K (LinearMap.range (skewMap G))
    (k - 1) * ρ + ((k - 2) * (q - ρ) + 1) / 2 ≤ p := by
  intro q p
  obtain ⟨c, hc_ne, hc_rk⟩ := hρ_att
  have hk1 : 1 ≤ k := by omega
  obtain ⟨A, Ainv, hA0, hAAinv, hAinvA⟩ := exists_invertible_row0_general hk1 c hc_ne
  let G₁ : Fin k → (J →ₗ[K] D) := fun i => ∑ j : Fin k, A i j • G j
  have hcong1 := skew_congruence_general G A Ainv hAAinv hAinvA
  have hG1_0 : G₁ ⟨0, hk1⟩ = ∑ j : Fin k, c j • G j := by
    simp only [G₁, hA0]
  have hG1_max : ∀ j : Fin k,
      finrank K (LinearMap.range (G₁ j)) ≤ finrank K (LinearMap.range (G₁ ⟨0, hk1⟩)) := by
    intro j
    rw [hG1_0, hc_rk]
    by_cases hrow0 : A j = 0
    · have hGj0 : G₁ j = 0 := by simp [G₁, hrow0]
      rw [hGj0, LinearMap.range_zero, finrank_bot]
      exact Nat.zero_le _
    · exact hρ_max (A j) hrow0
  obtain ⟨σ, hσ0, hanti⟩ := exists_greedy_perm hk1 G₁ hG1_max
  let G₂ : Fin k → (J →ₗ[K] D) := fun i => G₁ (σ i)
  -- Permutation matrix for `σ`: congruence preserves `q` and `p`.
  let P : Fin k → Fin k → K := fun i j => if j = σ i then 1 else 0
  let Pinv : Fin k → Fin k → K := fun i j => if i = σ j then 1 else 0
  have hPPinv : ∀ i l : Fin k, ∑ j : Fin k, P i j * Pinv j l = if i = l then 1 else 0 := by
    intro i l
    rw [Finset.sum_eq_single (σ i)]
    · simp [P, Pinv, σ.injective.eq_iff]
    · intro j _ hjne; simp [P, hjne]
    · intro h; exact (h (mem_univ _)).elim
  have hPinvP : ∀ i l : Fin k, ∑ j : Fin k, Pinv i j * P j l = if i = l then 1 else 0 := by
    intro i l
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp [P, Pinv, eq_comm]
    · intro j _ hjne
      have hne : i ≠ σ j := fun h => hjne (by rw [h, Equiv.symm_apply_apply])
      simp [Pinv, hne]
    · intro h; exact (h (mem_univ _)).elim
  have hG2_eq : ∀ i : Fin k, G₂ i = ∑ j : Fin k, P i j • G₁ j := by
    intro i
    rw [Finset.sum_eq_single (σ i)]
    · simp [G₂, P]
    · intro j _ hjne; simp [P, hjne]
    · intro h; exact (h (mem_univ _)).elim
  have hcong2 := skew_congruence_general G₁ P Pinv hPPinv hPinvP
  have hG2_fun : (fun i => ∑ j : Fin k, P i j • G₁ j) = G₂ := funext fun i => (hG2_eq i).symm
  rw [hG2_fun] at hcong2
  have hq_eq : finrank K (⨆ i : Fin k, LinearMap.range (G₂ i) : Submodule K D) = q := by
    rw [hcong2.1, hcong1.1]
  have hp_ge : finrank K (LinearMap.range (skewMap G₂)) ≤ p := hcong2.2.trans hcong1.2
  -- Apply the filtration lower bound to `G₂`.
  let W : ℕ → Submodule K D := fun r => ⨆ (a : Fin k) (_ : a.1 < r), LinearMap.range (G₂ a)
  let z : Fin k → ℕ := fun i => finrank K (W (i.1 + 1)) - finrank K (W i.1)
  have hfilt : ∑ i : Fin k, (k - 1 - i.1) * z i ≤ finrank K (LinearMap.range (skewMap G₂)) :=
    skew_filtration_lower_bound G₂
  -- `z 0 = ρ` and `∑ i, z i = q`.
  have hW_mono : ∀ r : ℕ, finrank K (W r) ≤ finrank K (W (r + 1)) := fun r =>
    Submodule.finrank_mono (iSup_le fun a => iSup_le fun ha =>
      le_iSup_of_le a (le_iSup_of_le (Nat.lt_succ_of_lt ha) le_rfl))
  have hW0 : W 0 = ⊥ := by simp [W]
  have hW1 : W 1 = LinearMap.range (G₂ ⟨0, hk1⟩) := by
    apply le_antisymm
    · refine iSup_le fun a => iSup_le fun ha => ?_
      have ha0 : a = ⟨0, hk1⟩ := Fin.ext (by dsimp; omega)
      subst ha0; exact le_rfl
    · exact le_iSup_of_le ⟨0, hk1⟩ (le_iSup_of_le (by dsimp; omega) le_rfl)
  have hG2_0 : G₂ ⟨0, hk1⟩ = ∑ j : Fin k, c j • G j := by
    dsimp only [G₂]
    rw [hσ0, hG1_0]
  have hz0 : z ⟨0, hk1⟩ = ρ := by
    dsimp only [z]
    rw [hW0, hW1, hG2_0, finrank_bot, Nat.sub_zero, hc_rk]
  have hWk : W k = ⨆ i : Fin k, LinearMap.range (G₂ i) := by
    apply le_antisymm
    · exact iSup_le fun a => iSup_le fun _ => le_iSup (fun i : Fin k => LinearMap.range (G₂ i)) a
    · exact iSup_le fun a => le_iSup_of_le a (le_iSup_of_le a.2 le_rfl)
  have hsum_z : ∑ i : Fin k, z i = q := by
    have htel : ∀ r ≤ k,
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r), z i = finrank K (W r) := by
      intro r
      induction r with
      | zero => intro _; simp; rw [hW0, finrank_bot]
      | succ r ih =>
        intro hr
        let ir : Fin k := ⟨r, hr⟩
        have hsplit : Finset.univ.filter (fun i : Fin k => i.1 < r + 1) =
            insert ir (Finset.univ.filter (fun i : Fin k => i.1 < r)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, ir]; omega
        have hnotmem : ir ∉ Finset.univ.filter (fun i : Fin k => i.1 < r) := by simp [ir]
        rw [hsplit, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hr)]
        have hle := hW_mono r
        change (finrank K (W (r + 1)) - finrank K (W r)) + finrank K (W r) = finrank K (W (r + 1))
        omega
    have hall : Finset.univ.filter (fun i : Fin k => i.1 < k) = Finset.univ := by
      ext i; simp
    have h := htel k le_rfl
    rw [hall, hWk, hq_eq] at h
    exact h
  -- Split off `i = 0` and apply `chebyshev_decreasing_weights` to `t ↦ z ⟨t + 1, ...⟩` on `Fin (k - 1)`.
  let m' : ℕ := k - 1
  have hm' : 1 ≤ m' := by omega
  let a : Fin m' → ℕ := fun t => z ⟨t.1 + 1, by omega⟩
  have ha_anti : ∀ t₁ t₂ : Fin m', t₁ ≤ t₂ → a t₂ ≤ a t₁ := by
    intro t₁ t₂ hle
    exact hanti ⟨t₁.1 + 1, by omega⟩ ⟨t₂.1 + 1, by omega⟩ (Nat.succ_le_succ hle)
  have hcheb := chebyshev_decreasing_weights hm' a ha_anti
  -- Relate sums over `Fin k` to `z 0` + sums over `Fin m'`.
  let emb : Fin m' ↪ Fin k :=
    ⟨fun t => ⟨t.1 + 1, by omega⟩, fun x y h => Fin.ext (by
      have h' : x.1 + 1 = y.1 + 1 := congrArg Fin.val h
      omega)⟩
  have herase : Finset.univ.erase (⟨0, hk1⟩ : Fin k) = Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and, emb,
      Fin.ext_iff]
    constructor
    · intro hne
      have hi0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
      refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
      change (i.1 - 1) + 1 = i.1
      omega
    · rintro ⟨t, hEq⟩ h0
      have hEq' : t.1 + 1 = i.1 := hEq
      have h0' : i.1 = 0 := congrArg Fin.val h0
      omega
  have hsum_a : ∑ t : Fin m', a t = q - ρ := by
    have hsplit : ∑ i : Fin k, z i = z ⟨0, hk1⟩ + ∑ i ∈ Finset.univ.erase ⟨0, hk1⟩, z i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    rw [herase, Finset.sum_map] at hsplit
    have hsum_eq : ∑ t : Fin m', z (emb t) = ∑ t : Fin m', a t := rfl
    rw [hsum_eq, hz0, hsum_z] at hsplit
    omega
  have hsum_w :
      ∑ i : Fin k, (k - 1 - i.1) * z i =
      (k - 1) * ρ + ∑ t : Fin m', (m' - 1 - t.1) * a t := by
    have hsplit := (Finset.add_sum_erase _ (fun i : Fin k => (k - 1 - i.1) * z i)
      (Finset.mem_univ ⟨0, hk1⟩)).symm
    rw [hsplit, herase, Finset.sum_map]
    simp only [Nat.sub_zero, hz0]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    change (k - 1 - (t.1 + 1)) * a t = (m' - 1 - t.1) * a t
    have hsub : k - 1 - (t.1 + 1) = m' - 1 - t.1 := by omega
    rw [hsub]
  rw [hsum_a] at hcheb
  rw [hsum_w] at hfilt
  have hcheb' : (k - 2) * (q - ρ) ≤ 2 * ∑ t : Fin m', (m' - 1 - t.1) * a t := by
    have hm'_sub : m' - 1 = k - 2 := by omega
    rwa [← hm'_sub]
  omega

/-- Upper bounds on the skew rank `p`: `p ≤ k * q` and `p ≤ k.choose 2 * finrank J`. -/
lemma skew_upper_bounds_general {K J D : Type*} [Field K]
    [AddCommGroup J] [Module K J] [FiniteDimensional K J]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    {k : ℕ} (G : Fin k → (J →ₗ[K] D)) :
    let q := finrank K (⨆ i : Fin k, LinearMap.range (G i) : Submodule K D)
    let p := finrank K (LinearMap.range (skewMap G))
    p ≤ min (k * q) (k.choose 2 * finrank K J) := by
  intro q p
  apply le_min
  · let W : Submodule K D := ⨆ i : Fin k, LinearMap.range (G i)
    let Ptarget : Submodule K (Fin k → D) := Submodule.pi Set.univ (fun _ => W)
    have hle : LinearMap.range (skewMap G) ≤ Ptarget := by
      rintro _ ⟨v, rfl⟩ i _
      change (∑ e : Pairs k, pairSkew G e (v e)) i ∈ W
      rw [Finset.sum_apply]
      apply Submodule.sum_mem
      intro e _
      change (if i = e.1.1 then G e.1.2 (v e) else 0) +
        (if i = e.1.2 then G e.1.1 (v e) else 0) ∈ W
      apply Submodule.add_mem
      · split_ifs
        · exact Submodule.mem_iSup_of_mem e.1.2 ⟨v e, rfl⟩
        · exact Submodule.zero_mem _
      · split_ifs
        · exact Submodule.mem_iSup_of_mem e.1.1 ⟨v e, rfl⟩
        · exact Submodule.zero_mem _
    have hdimP : finrank K Ptarget = k * q := by
      let e : Ptarget ≃ₗ[K] (Fin k → W) :=
        { toFun := fun x i => ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
          invFun := fun g => ⟨fun i => (g i).1, fun i _ => (g i).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    calc
      p ≤ finrank K Ptarget := Submodule.finrank_mono hle
      _ = k * q := hdimP
  · have hrn := (skewMap G).finrank_range_add_finrank_ker
    have hcard_pairs : Fintype.card (Pairs k) = k.choose 2 := by
      -- Bijection between `Pairs k` and `Finset.powersetCard 2 (Finset.univ : Finset (Fin k))`.
      have hcard_pc : (Finset.powersetCard 2 (Finset.univ : Finset (Fin k))).card = k.choose 2 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [← hcard_pc, ← Finset.card_univ]
      refine Finset.card_bij (fun (e : Pairs k) _ => ({e.1.1, e.1.2} : Finset (Fin k))) ?_ ?_ ?_
      · intro e _
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt e.2)⟩
      · intro e₁ _ e₂ _ hEq
        have h1 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin k)) := by rw [← hEq]; simp
        have h2 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin k)) := by rw [← hEq]; simp
        have h3 : e₂.1.1 ∈ ({e₁.1.1, e₁.1.2} : Finset (Fin k)) := by rw [hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
        rcases h1 with h11 | h12
        · rcases h2 with h21 | h22
          · exact absurd (h11.trans h21.symm) (ne_of_lt e₁.2)
          · exact Subtype.ext (Prod.ext h11 h22)
        · rcases h2 with h21 | h22
          · exact absurd (lt_trans e₁.2 (h21 ▸ h12 ▸ e₂.2)) (lt_irrefl _)
          · exact absurd (h12.trans h22.symm) (ne_of_lt e₁.2)
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨⟨(a, b), hlt⟩, Finset.mem_univ _, rfl⟩
        · exact ⟨⟨(b, a), hgt⟩, Finset.mem_univ _, Finset.pair_comm b a⟩
    have hdom : finrank K (Pairs k → J) = k.choose 2 * finrank K J := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, hcard_pairs, smul_eq_mul]
    omega

end GeneralSkewBound

/-! ### Part 4: Evaluation Spaces and Both-Orientation Skew Inequalities (Section 2.1) -/

section SkewSection21

variable (K : Type) [Field K] [CharP K 2]
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- Forward binary freeness: for every nonzero binary `y : Vec B`, the `n` slices
    `T(a_i, y)` are `K`-linearly independent in `C → K`. -/
def ForwardFree (T : TensorF2 A B C) {n : ℕ} (a : Fin n → (A → K)) : Prop :=
  ∀ y : Vec B, y ≠ 0 →
    LinearIndependent K (fun i : Fin n => sliceMap K T (a i) (f2Vec K y))

/-- Reverse binary freeness: for every nonzero binary `x : Vec A`, the `m` slices
    `T(x, b_j)` are `K`-linearly independent in `C → K`. -/
def ReverseFree (T : TensorF2 A B C) {m : ℕ} (b : Fin m → (B → K)) : Prop :=
  ∀ x : Vec A, x ≠ 0 →
    LinearIndependent K (fun j : Fin m => sliceMap K T (f2Vec K x) (b j))

/-- Transposed binary tensor `(b, a, c) ↦ T a b c`. -/
def transposeTensor (T : TensorF2 A B C) : TensorF2 B A C := fun b a c => T a b c

/-- Tangent array entry `D_{ij} = T(dot a_i, b_j)`. -/
def tangentEntry (der : Char2Der K) (T : TensorF2 A B C) {n m : ℕ}
    (a : Fin n → (A → K)) (b : Fin m → (B → K)) (i : Fin n) (j : Fin m) : C → K :=
  sliceMap K T (der.vec (a i)) (b j)

/-- Tangent span `⟨D_{ij}⟩ ≤ (C → K)`. -/
def tangentSpan (der : Char2Der K) (T : TensorF2 A B C) {n m : ℕ}
    (a : Fin n → (A → K)) (b : Fin m → (B → K)) : Submodule K (C → K) :=
  Submodule.span K (Set.range fun p : Fin n × Fin m => tangentEntry K der T a b p.1 p.2)

/-- Tangent rank `dim ⟨D_{ij}⟩`. -/
def tangentRank (der : Char2Der K) (T : TensorF2 A B C) {n m : ℕ}
    (a : Fin n → (A → K)) (b : Fin m → (B → K)) : ℕ :=
  finrank K (tangentSpan K der T a b)

/-- Row-combination rank bound `l`: for every `c : Fin n → K`, the combined row
    `j ↦ ∑_i c_i D_{ij}` spans at most `l` dimensions. -/
def RowRankBound (der : Char2Der K) (T : TensorF2 A B C) {n m : ℕ}
    (a : Fin n → (A → K)) (b : Fin m → (B → K)) (l : ℕ) : Prop :=
  ∀ c : Fin n → K,
    finrank K (Submodule.span K (Set.range fun j : Fin m =>
      ∑ i : Fin n, c i • tangentEntry K der T a b i j)) ≤ l

/-- Column-combination rank bound `l'`: for every `c : Fin m → K`, the combined column
    `i ↦ ∑_j c_j D_{ij}` spans at most `l'` dimensions. -/
def ColRankBound (der : Char2Der K) (T : TensorF2 A B C) {n m : ℕ}
    (a : Fin n → (A → K)) (b : Fin m → (B → K)) (l' : ℕ) : Prop :=
  ∀ c : Fin m → K,
    finrank K (Submodule.span K (Set.range fun i : Fin n =>
      ∑ j : Fin m, c j • tangentEntry K der T a b i j)) ≤ l'

/-- Arithmetic feasibility predicate for Section 2's finite skew rule (for one orientation with
    `n` left vectors, `m` right vectors, quotient budget `h`, tangent gap `g`, and tuple `(q, p, ρ)`). -/
def Feasible (n m h g q p ρ : ℕ) : Prop :=
  let k := n - 1
  k ≤ q ∧
  q ≤ min (k * m) h ∧
  min k m ≤ ρ ∧
  ρ ≤ min m q ∧
  p ≤ min (k * q) (k.choose 2 * m) ∧
  g + p ≤ q + k * h ∧
  (2 ≤ k → (k - 1) * ρ + ((k - 2) * (q - ρ) + 1) / 2 ≤ p) ∧
  (k = 2 → p ≤ min m (2 * q) ∧ q + min 2 (m - p) ≤ 2 * p)

lemma Feasible.mono_h {n m h₁ h₂ g q p ρ : ℕ} (hh : h₁ ≤ h₂)
    (hf : Feasible n m h₁ g q p ρ) : Feasible n m h₂ g q p ρ := by
  rcases hf with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨h1, h2.trans (min_le_min_left _ hh), h3, h4, h5, ?_, h7, h8⟩
  have hmul : (n - 1) * h₁ ≤ (n - 1) * h₂ := Nat.mul_le_mul_left _ hh
  omega

lemma Feasible.anti_g {n m h g₁ g₂ q p ρ : ℕ} (hg : g₁ ≤ g₂)
    (hf : Feasible n m h g₂ q p ρ) : Feasible n m h g₁ q p ρ := by
  rcases hf with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨h1, h2, h3, h4, h5, by omega, h7, h8⟩

/-- General moving-annihilator skew witness over any characteristic-2 differential field `K`. -/
structure GeneralWitness (der : Char2Der K) (T : TensorF2 A B C) where
  n : ℕ
  m : ℕ
  hn : 2 ≤ n
  hm : 2 ≤ m
  a : Fin n → (A → K)
  b : Fin m → (B → K)
  a_indep : LinearIndependent K a
  b_indep : LinearIndependent K b
  vanish : ∀ (i : Fin n) (j : Fin m), sliceMap K T (a i) (b j) = 0
  free : ForwardFree K T a ∨ ReverseFree K T b
  D : ℕ
  lLeft : ℕ
  lRight : ℕ
  hD : D ≤ tangentRank K der T a b
  hlLeft : RowRankBound K der T a b lLeft
  hlRight : ColRankBound K der T a b lRight

variable {K}

omit [Fintype C] in
lemma sliceMap_add_left (T : TensorF2 A B C) (x₁ x₂ : A → K) (y : B → K) :
    sliceMap K T (x₁ + x₂) y = sliceMap K T x₁ y + sliceMap K T x₂ y := by
  ext c
  simp only [sliceMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

omit [Fintype C] in
lemma sliceMap_smul_left (T : TensorF2 A B C) (s : K) (x : A → K) (y : B → K) :
    sliceMap K T (s • x) y = s • sliceMap K T x y := by
  ext c
  simp only [sliceMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [Fintype C] in
lemma sliceMap_sum_left {ι : Type*} (T : TensorF2 A B C) (s : Finset ι)
    (f : ι → (A → K)) (y : B → K) :
    sliceMap K T (∑ i ∈ s, f i) y = ∑ i ∈ s, sliceMap K T (f i) y := by
  induction s using Finset.induction_on with
  | empty =>
    ext c; simp [sliceMap]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, sliceMap_add_left, ih, Finset.sum_insert has]

omit [Fintype C] in
lemma sliceMap_transpose (T : TensorF2 A B C) (y : B → K) (x : A → K) :
    sliceMap K (transposeTensor T) y x = sliceMap K T x y := by
  ext c
  simp only [sliceMap, LinearMap.coe_mk, AddHom.coe_mk, transposeTensor]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [Fintype C] in
lemma der_sliceMap (der : Char2Der K) (T : TensorF2 A B C) (x : A → K) (y : B → K) :
    der.vec (sliceMap K T x y) =
      sliceMap K T (der.vec x) y + sliceMap K T x (der.vec y) := by
  ext c
  simp only [Char2Der.vec_apply, Pi.add_apply, sliceMap, LinearMap.coe_mk, AddHom.coe_mk,
    der.map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [der.leibniz, der.leibniz, der.map_f2Cast, mul_zero, add_zero]

omit [Fintype C] in
lemma sliceMap_der_symm (der : Char2Der K) (T : TensorF2 A B C) {x : A → K} {y : B → K}
    (h0 : sliceMap K T x y = 0) :
    sliceMap K T (der.vec x) y = sliceMap K T x (der.vec y) := by
  have hd := der_sliceMap der T x y
  rw [h0, der.vec_zero] at hd
  have h := char2_eq_add_of_eq_add (K := K) hd
  simpa using h

omit [Fintype A] [Fintype B] [Fintype C] in
lemma cRank_transpose (T : TensorF2 A B C) :
    cRank K (transposeTensor T) = cRank K T := by
  have hspan : cSpan K (transposeTensor T) = cSpan K T := by
    unfold cSpan transposeTensor
    apply le_antisymm <;>
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact Submodule.subset_span ⟨(j, i), rfl⟩
  unfold cRank
  rw [hspan]

omit [Fintype A] [Fintype B] [Fintype C] in
lemma fits_transpose {T : TensorF2 A B C} {s : ℕ} (hfits : Fits T s) :
    Fits (transposeTensor T) s := by
  rcases hfits with ⟨sSet, pTerm, hcard, hT⟩
  refine ⟨sSet, fun n => ⟨(pTerm n).y, (pTerm n).x, (pTerm n).z⟩, hcard, ?_⟩
  funext b a c
  simp only [transposeTensor, expand, hT]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- Transposing a `GeneralWitness` exchanges `(n, m)`, `(a, b)`, `(lLeft, lRight)` while
    preserving `D` and `tangentRank`. -/
def transposeWitness {der : Char2Der K} {T : TensorF2 A B C}
    (w : GeneralWitness K der T) : GeneralWitness K der (transposeTensor T) where
  n := w.m
  m := w.n
  hn := w.hm
  hm := w.hn
  a := w.b
  b := w.a
  a_indep := w.b_indep
  b_indep := w.a_indep
  vanish := fun j i => by rw [sliceMap_transpose]; exact w.vanish i j
  free := by
    rcases w.free with hf | hr
    · right
      intro y hy
      have h := hf y hy
      have hfun : (fun i : Fin w.n => sliceMap K (transposeTensor T) (f2Vec K y) (w.a i)) =
          (fun i : Fin w.n => sliceMap K T (w.a i) (f2Vec K y)) := by
        funext i; exact sliceMap_transpose T (f2Vec K y) (w.a i)
      rwa [hfun]
    · left
      intro x hx
      have h := hr x hx
      have hfun : (fun j : Fin w.m => sliceMap K (transposeTensor T) (w.b j) (f2Vec K x)) =
          (fun j : Fin w.m => sliceMap K T (f2Vec K x) (w.b j)) := by
        funext j; exact sliceMap_transpose T (w.b j) (f2Vec K x)
      rwa [hfun]
  D := w.D
  lLeft := w.lRight
  lRight := w.lLeft
  hD := by
    have htan : tangentSpan K der (transposeTensor T) w.b w.a = tangentSpan K der T w.a w.b := by
      unfold tangentSpan tangentEntry
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨⟨p1, p2⟩, rfl⟩
        dsimp only
        rw [sliceMap_transpose, ← sliceMap_der_symm der T (w.vanish p2 p1)]
        exact Submodule.subset_span ⟨(p2, p1), rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨⟨p1, p2⟩, rfl⟩
        dsimp only
        rw [sliceMap_der_symm der T (w.vanish p1 p2), ← sliceMap_transpose]
        exact Submodule.subset_span ⟨(p2, p1), rfl⟩
    unfold tangentRank at *
    rw [htan]
    exact w.hD
  hlLeft := by
    intro c
    have hfun : (fun i : Fin w.n => ∑ j : Fin w.m, c j •
        tangentEntry K der (transposeTensor T) w.b w.a j i) =
      (fun i : Fin w.n => ∑ j : Fin w.m, c j • tangentEntry K der T w.a w.b i j) := by
      funext i
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold tangentEntry
      rw [sliceMap_transpose, sliceMap_der_symm der T (w.vanish i j)]
    rw [hfun]
    exact w.hlRight c
  hlRight := by
    intro c
    have hfun : (fun j : Fin w.m => ∑ i : Fin w.n, c i •
        tangentEntry K der (transposeTensor T) w.b w.a j i) =
      (fun j : Fin w.m => ∑ i : Fin w.n, c i • tangentEntry K der T w.a w.b i j) := by
      funext j
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold tangentEntry
      rw [sliceMap_transpose, sliceMap_der_symm der T (w.vanish i j)]
    rw [hfun]
    exact w.hlLeft c

/-- Given any nonzero `z₀ : K` in a characteristic-2 field `K`, there exists a `ZMod 2`-linear
    functional `φ : K →ₗ[ZMod 2] ZMod 2` with `φ z₀ ≠ 0`. -/
private lemma exists_f2_functional_ne_zero {z₀ : K} (hz₀ : z₀ ≠ 0) :
    let : Module (ZMod 2) K := Module.compHom K (f2Cast K)
    ∃ φ : K →ₗ[ZMod 2] ZMod 2, φ z₀ ≠ 0 := by
  let : Module (ZMod 2) K := Module.compHom K (f2Cast K)
  let b := Module.Basis.ofVectorSpace (ZMod 2) K
  have hrepr : b.repr z₀ ≠ 0 := by
    intro h0
    exact hz₀ (b.repr.injective (by rw [h0, map_zero]))
  have hex : ∃ idx, b.repr z₀ idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr (Finsupp.ext hall)
  obtain ⟨idx, hidx⟩ := hex
  exact ⟨b.coord idx, hidx⟩

/-- Evaluation setup for a binary decomposition `T = expand sSet pTerm` of length `≤ s`. -/
structure EvalSetup {der : Char2Der K} {T : TensorF2 A B C}
    (w : GeneralWitness K der T) (s : ℕ) where
  sSet : Finset ℕ
  pTerm : ℕ → Product A B C
  hs_card : sSet.card ≤ s
  hT_eq : T = expand sSet pTerm

namespace EvalSetup
variable {der : Char2Der K} {T : TensorF2 A B C} {w : GeneralWitness K der T} {s : ℕ}

abbrev Idx (E : EvalSetup w s) := { i : ℕ // i ∈ E.sSet }

def α (E : EvalSetup w s) : (A → K) →ₗ[K] (E.Idx → K) where
  toFun x i := evalMask K (E.pTerm i.1).x x
  map_add' x₁ x₂ := by ext i; simp [evalMask, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, evalMask, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

def β (E : EvalSetup w s) : (B → K) →ₗ[K] (E.Idx → K) where
  toFun y i := evalMask K (E.pTerm i.1).y y
  map_add' y₁ y₂ := by ext i; simp [evalMask, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, evalMask, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

def W (E : EvalSetup w s) : (E.Idx → K) →ₗ[K] (C → K) where
  toFun v c := ∑ i : E.Idx, f2Cast K ((E.pTerm i.1).z c) * v i
  map_add' v₁ v₂ := by ext c; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype C] in
lemma slice_fac (E : EvalSetup w s) (x : A → K) (y : B → K) :
    sliceMap K T x y = E.W (E.α x * E.β y) := by
  ext c
  simp only [sliceMap, LinearMap.coe_mk, AddHom.coe_mk, W, α, β, Pi.mul_apply, E.hT_eq,
    expand, map_sum, map_mul]
  rw [Finset.sum_coe_sort E.sSet (fun i => f2Cast K ((E.pTerm i).z c) *
    (evalMask K (E.pTerm i).x x * evalMask K (E.pTerm i).y y))]
  simp only [evalMask, Finset.sum_mul, Finset.mul_sum]
  have hinner : ∀ a : A,
      (∑ b : B, ∑ i ∈ E.sSet,
        x a * (f2Cast K ((E.pTerm i).x a) * f2Cast K ((E.pTerm i).y b) * f2Cast K ((E.pTerm i).z c)) * y b) =
      ∑ i ∈ E.sSet, ∑ b : B,
        x a * (f2Cast K ((E.pTerm i).x a) * f2Cast K ((E.pTerm i).y b) * f2Cast K ((E.pTerm i).z c)) * y b :=
    fun _ => Finset.sum_comm
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

omit [Fintype C] in
lemma der_α (E : EvalSetup w s) (x : A → K) : der.vec (E.α x) = E.α (der.vec x) := by
  ext i
  simp only [Char2Der.vec_apply, α, LinearMap.coe_mk, AddHom.coe_mk, evalMask, der.map_sum]
  refine Finset.sum_congr rfl fun a _ => der.map_f2Cast_mul _ _

omit [Fintype C] in
lemma der_β (E : EvalSetup w s) (y : B → K) : der.vec (E.β y) = E.β (der.vec y) := by
  ext i
  simp only [Char2Der.vec_apply, β, LinearMap.coe_mk, AddHom.coe_mk, evalMask, der.map_sum]
  refine Finset.sum_congr rfl fun b _ => der.map_f2Cast_mul _ _

omit [Fintype C] in
lemma der_W (E : EvalSetup w s) (v : E.Idx → K) : der.vec (E.W v) = E.W (der.vec v) := by
  ext c
  simp only [Char2Der.vec_apply, W, LinearMap.coe_mk, AddHom.coe_mk, der.map_sum]
  refine Finset.sum_congr rfl fun i _ => der.map_f2Cast_mul _ _

def Asub (_E : EvalSetup w s) : Submodule K (A → K) := Submodule.span K (Set.range w.a)
def Bsub (_E : EvalSetup w s) : Submodule K (B → K) := Submodule.span K (Set.range w.b)
def U (E : EvalSetup w s) : Submodule K (E.Idx → K) := E.Asub.map E.α
def V (E : EvalSetup w s) : Submodule K (E.Idx → K) := E.Bsub.map E.β
def H (E : EvalSetup w s) : Submodule K (E.Idx → K) := LinearMap.ker E.W

omit [Fintype C] in
lemma cSpan_le_range_W (E : EvalSetup w s) : cSpan K T ≤ LinearMap.range E.W := by
  rw [cSpan, Submodule.span_le]
  rintro _ ⟨⟨a₀, b₀⟩, rfl⟩
  refine ⟨E.α (Pi.single a₀ 1) * E.β (Pi.single b₀ 1), ?_⟩
  rw [← E.slice_fac]
  ext c
  simp only [sliceMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.sum_eq_single b₀]
    · simp
    · intro b' _ hb'; simp [Pi.single_eq_of_ne hb']
    · intro hb; exact (hb (Finset.mem_univ b₀)).elim
  · intro a' _ ha'
    apply Finset.sum_eq_zero
    intro b' _
    simp [Pi.single_eq_of_ne ha']
  · intro ha; exact (ha (Finset.mem_univ a₀)).elim

omit [Fintype C] in
lemma cRank_add_kerW_le (E : EvalSetup w s) : cRank K T + finrank K E.H ≤ s := by
  have hd : cRank K T ≤ finrank K (LinearMap.range E.W) :=
    Submodule.finrank_mono E.cSpan_le_range_W
  have hrn := E.W.finrank_range_add_finrank_ker
  have hdom : finrank K (E.Idx → K) = E.sSet.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  change finrank K (LinearMap.range E.W) + finrank K E.H = finrank K (E.Idx → K) at hrn
  have hcard := E.hs_card
  omega

omit [Fintype C] in
/-- No-zero-divisors on `Asub × Bsub` from forward OR reverse binary freeness. -/
lemma no_zero_div_inputs (E : EvalSetup w s) {x : A → K} {y : B → K}
    (hx : x ∈ E.Asub) (hy : y ∈ E.Bsub) (h0 : E.α x * E.β y = 0) :
    x = 0 ∨ y = 0 := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨hxne, hyne⟩
  rcases w.free with hfwd | hrev
  · -- Forward freeness: extract a binary `ybin ≠ 0` whose `β`-support lies inside `supp(β y)`.
    have hex_b : ∃ b₀ : B, y b₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hyne (funext hall)
    obtain ⟨b₀, hb₀⟩ := hex_b
    let : Module (ZMod 2) K := Module.compHom K (f2Cast K)
    obtain ⟨φ, hφb₀⟩ := exists_f2_functional_ne_zero (K := K) hb₀
    let ybin : Vec B := fun b => φ (y b)
    have hybin_ne : ybin ≠ 0 := fun h => hφb₀ (congrFun h b₀)
    have hβ_bin : ∀ i : E.Idx, E.β (f2Vec K ybin) i = f2Cast K (φ (E.β y i)) := by
      intro i
      have hφ_eval : φ (E.β y i) = ∑ b : B, (E.pTerm i.1).y b * ybin b := by
        change φ (∑ b : B, ((E.pTerm i.1).y b) • y b) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun b _ => φ.map_smul _ _
      rw [hφ_eval, map_sum]
      simp only [β, LinearMap.coe_mk, AddHom.coe_mk, evalMask, f2Vec, map_mul]
    have hkill : E.α x * E.β (f2Vec K ybin) = 0 := by
      ext i
      have hi0 : E.α x i * E.β y i = 0 := congrFun h0 i
      rcases mul_eq_zero.mp hi0 with hα0 | hβ0
      · simp [hα0]
      · simp [hβ_bin i, hβ0]
    have hslice0 : sliceMap K T x (f2Vec K ybin) = 0 := by
      rw [E.slice_fac, hkill, map_zero]
    rw [Asub, Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    have hsum0 : ∑ i : Fin w.n, c i • sliceMap K T (w.a i) (f2Vec K ybin) = 0 := by
      rw [← hslice0]
      ext k
      simp only [sliceMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    have hind := hfwd ybin hybin_ne
    have hc0 : ∀ i : Fin w.n, c i = 0 := Fintype.linearIndependent_iff.mp hind c hsum0
    exact hxne (by simp [hc0])
  · -- Reverse freeness: symmetric extraction of `xbin ≠ 0` whose `α`-support lies inside `supp(α x)`.
    have hex_a : ∃ a₀ : A, x a₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hxne (funext hall)
    obtain ⟨a₀, ha₀⟩ := hex_a
    let : Module (ZMod 2) K := Module.compHom K (f2Cast K)
    obtain ⟨φ, hφa₀⟩ := exists_f2_functional_ne_zero (K := K) ha₀
    let xbin : Vec A := fun a => φ (x a)
    have hxbin_ne : xbin ≠ 0 := fun h => hφa₀ (congrFun h a₀)
    have hα_bin : ∀ i : E.Idx, E.α (f2Vec K xbin) i = f2Cast K (φ (E.α x i)) := by
      intro i
      have hφ_eval : φ (E.α x i) = ∑ a : A, (E.pTerm i.1).x a * xbin a := by
        change φ (∑ a : A, ((E.pTerm i.1).x a) • x a) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => φ.map_smul _ _
      rw [hφ_eval, map_sum]
      simp only [α, LinearMap.coe_mk, AddHom.coe_mk, evalMask, f2Vec, map_mul]
    have hkill : E.α (f2Vec K xbin) * E.β y = 0 := by
      ext i
      have hi0 : E.α x i * E.β y i = 0 := congrFun h0 i
      rcases mul_eq_zero.mp hi0 with hα0 | hβ0
      · simp [hα_bin i, hα0]
      · simp [hβ0]
    have hslice0 : sliceMap K T (f2Vec K xbin) y = 0 := by
      rw [E.slice_fac, hkill, map_zero]
    rw [Bsub, Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨c, rfl⟩ := hy
    have hsum0 : ∑ j : Fin w.m, c j • sliceMap K T (f2Vec K xbin) (w.b j) = 0 := by
      rw [← hslice0, map_sum]
      refine Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
    have hind := hrev xbin hxbin_ne
    have hc0 : ∀ j : Fin w.m, c j = 0 := Fintype.linearIndependent_iff.mp hind c hsum0
    exact hyne (by simp [hc0])

omit [Fintype C] in
lemma no_zero_div (E : EvalSetup w s) {u v : E.Idx → K} (hu : u ∈ E.U) (hv : v ∈ E.V) (h0 : u * v = 0) :
    u = 0 ∨ v = 0 := by
  rcases hu with ⟨x, hx, rfl⟩
  rcases hv with ⟨y, hy, rfl⟩
  rcases E.no_zero_div_inputs hx hy h0 with rfl | rfl
  · exact Or.inl (map_zero _)
  · exact Or.inr (map_zero _)

omit [Fintype C] in
lemma α_inj_on_Asub (E : EvalSetup w s) : ∀ x ∈ E.Asub, E.α x = 0 → x = 0 := by
  intro x hx hαx
  have hb0_mem : w.b ⟨0, by have := w.hm; omega⟩ ∈ E.Bsub :=
    Submodule.subset_span ⟨_, rfl⟩
  have hb0_ne : w.b ⟨0, by have := w.hm; omega⟩ ≠ 0 :=
    w.b_indep.ne_zero ⟨0, by have := w.hm; omega⟩
  have hprod : E.α x * E.β (w.b ⟨0, by have := w.hm; omega⟩) = 0 := by
    rw [hαx, zero_mul]
  exact (E.no_zero_div_inputs hx hb0_mem hprod).resolve_right hb0_ne

omit [Fintype C] in
lemma β_inj_on_Bsub (E : EvalSetup w s) : ∀ y ∈ E.Bsub, E.β y = 0 → y = 0 := by
  intro y hy hβy
  have ha0_mem : w.a ⟨0, by have := w.hn; omega⟩ ∈ E.Asub :=
    Submodule.subset_span ⟨_, rfl⟩
  have ha0_ne : w.a ⟨0, by have := w.hn; omega⟩ ≠ 0 :=
    w.a_indep.ne_zero ⟨0, by have := w.hn; omega⟩
  have hprod : E.α (w.a ⟨0, by have := w.hn; omega⟩) * E.β y = 0 := by
    rw [hβy, mul_zero]
  exact (E.no_zero_div_inputs ha0_mem hy hprod).resolve_left ha0_ne

omit [Fintype C] in
lemma finrank_U (E : EvalSetup w s) : finrank K E.U = w.n := by
  have hdimA : finrank K E.Asub = w.n := by
    rw [Asub, finrank_span_eq_card w.a_indep, Fintype.card_fin]
  let f : E.Asub →ₗ[K] (E.Idx → K) := E.α.domRestrict E.Asub
  have hinj : Function.Injective f := by
    intro x₁ x₂ h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply E.α_inj_on_Asub (x₁.1 - x₂.1) (E.Asub.sub_mem x₁.2 x₂.2)
    rw [map_sub]
    exact sub_eq_zero.mpr h
  have hrange : LinearMap.range f = E.U := by ext z; simp [f, U, Submodule.mem_map]
  have hrn := f.finrank_range_add_finrank_ker
  rw [hrange, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, hdimA] at hrn
  exact hrn

omit [Fintype C] in
lemma finrank_V (E : EvalSetup w s) : finrank K E.V = w.m := by
  have hdimB : finrank K E.Bsub = w.m := by
    rw [Bsub, finrank_span_eq_card w.b_indep, Fintype.card_fin]
  let f : E.Bsub →ₗ[K] (E.Idx → K) := E.β.domRestrict E.Bsub
  have hinj : Function.Injective f := by
    intro y₁ y₂ h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply E.β_inj_on_Bsub (y₁.1 - y₂.1) (E.Bsub.sub_mem y₁.2 y₂.2)
    rw [map_sub]
    exact sub_eq_zero.mpr h
  have hrange : LinearMap.range f = E.V := by ext z; simp [f, V, Submodule.mem_map]
  have hrn := f.finrank_range_add_finrank_ker
  rw [hrange, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, hdimB] at hrn
  exact hrn

omit [Fintype C] in
lemma prod_mem_H (E : EvalSetup w s) {u v : E.Idx → K} (hu : u ∈ E.U) (hv : v ∈ E.V) : u * v ∈ E.H := by
  rcases hu with ⟨x, hx, rfl⟩
  rcases hv with ⟨y, hy, rfl⟩
  rw [H, LinearMap.mem_ker, ← E.slice_fac]
  change x ∈ Submodule.span K (Set.range w.a) at hx
  change y ∈ Submodule.span K (Set.range w.b) at hy
  rw [Submodule.mem_span_range_iff_exists_fun] at hx hy
  obtain ⟨cx, rfl⟩ := hx
  obtain ⟨cy, rfl⟩ := hy
  have hvan : ∀ i j, sliceMap K T (w.a i) (w.b j) = 0 := w.vanish
  have hlin : sliceMap K T (∑ i : Fin w.n, cx i • w.a i) (∑ j : Fin w.m, cy j • w.b j) =
      ∑ i : Fin w.n, cx i • ∑ j : Fin w.m, cy j • sliceMap K T (w.a i) (w.b j) := by
    rw [map_sum]
    have hleft : ∀ y' : B → K,
        sliceMap K T (∑ i : Fin w.n, cx i • w.a i) y' =
        ∑ i : Fin w.n, cx i • sliceMap K T (w.a i) y' := by
      intro y'
      ext c
      simp only [sliceMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      calc
        ∑ a₀ : A, ∑ b₀ : B, (∑ i : Fin w.n, cx i * w.a i a₀) * f2Cast K (T a₀ b₀ c) * y' b₀
            = ∑ a₀ : A, ∑ b₀ : B, ∑ i : Fin w.n,
                cx i * (w.a i a₀ * f2Cast K (T a₀ b₀ c) * y' b₀) := by
              refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun b₀ _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin w.n, cx i * ∑ a₀ : A, ∑ b₀ : B, w.a i a₀ * f2Cast K (T a₀ b₀ c) * y' b₀ := by
              simp_rw [Finset.mul_sum]
              trans (∑ a₀ : A, ∑ i : Fin w.n, ∑ b₀ : B,
                  cx i * (w.a i a₀ * f2Cast K (T a₀ b₀ c) * y' b₀))
              · refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_comm
              · exact Finset.sum_comm
    calc
      ∑ j : Fin w.m, sliceMap K T (∑ i : Fin w.n, cx i • w.a i) (cy j • w.b j)
          = ∑ j : Fin w.m, cy j • ∑ i : Fin w.n, cx i • sliceMap K T (w.a i) (w.b j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, hleft]
      _ = ∑ i : Fin w.n, cx i • ∑ j : Fin w.m, cy j • sliceMap K T (w.a i) (w.b j) := by
            simp_rw [Finset.smul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              smul_comm (cy j) (cx i) _
  rw [hlin]
  simp [hvan]

/-- Active coordinates: indices where BOTH `U` and `V` have nonzero evaluation. -/
def Active (E : EvalSetup w s) (i : E.Idx) : Prop := (∃ u ∈ E.U, u i ≠ 0) ∧ (∃ v ∈ E.V, v i ≠ 0)

omit [Fintype C] in
lemma inactive_kill_prod (E : EvalSetup w s) {i : E.Idx} (hi : ¬ E.Active i) {u v : E.Idx → K}
    (hu : u ∈ E.U) (hv : v ∈ E.V) : u i * v i = 0 := by
  unfold Active at hi
  push Not at hi
  by_cases hU : ∃ u' ∈ E.U, u' i ≠ 0
  · rw [hi hU v hv, mul_zero]
  · push Not at hU
    rw [hU u hu, zero_mul]

omit [Fintype C] in
lemma inactive_kill_der_left (E : EvalSetup w s) {i : E.Idx} (hi : ¬ E.Active i) {u v : E.Idx → K}
    (hu : u ∈ E.U) (hv : v ∈ E.V) : der (u i) * v i = 0 := by
  unfold Active at hi
  push Not at hi
  by_cases hU : ∃ u' ∈ E.U, u' i ≠ 0
  · rw [hi hU v hv, mul_zero]
  · push Not at hU
    rw [hU u hu, der.map_zero, zero_mul]

omit [Fintype C] in
lemma inactive_kill_der_right (E : EvalSetup w s) {i : E.Idx} (hi : ¬ E.Active i) {u v : E.Idx → K}
    (hu : u ∈ E.U) (hv : v ∈ E.V) : u i * der (v i) = 0 := by
  unfold Active at hi
  push Not at hi
  by_cases hU : ∃ u' ∈ E.U, u' i ≠ 0
  · rw [hi hU v hv, der.map_zero, mul_zero]
  · push Not at hU
    rw [hU u hu, zero_mul]

omit [Fintype C] in
/-- Over an infinite field `K`, there exists `L ∈ U` nonvanishing on all active coordinates. -/
lemma exists_nonvanishing_U (E : EvalSetup w s) [Infinite K] :
    ∃ L ∈ E.U, ∀ i : E.Idx, E.Active i → L i ≠ 0 := by
  let actSet : Finset E.Idx := Finset.univ.filter (fun i => E.Active i)
  let hyp : E.Idx → Submodule K E.U := fun i =>
    LinearMap.ker ((LinearMap.proj i).comp E.U.subtype)
  have hprop : ∀ i ∈ actSet, hyp i ≠ ⊤ := by
    intro i hi htop
    obtain ⟨u, huU, hui⟩ := (Finset.mem_filter.mp hi).2.1
    have hmem : (⟨u, huU⟩ : E.U) ∈ hyp i := by rw [htop]; trivial
    exact hui hmem
  obtain ⟨⟨L, hLU⟩, hL⟩ := exists_notMem_biUnion_proper_subspaces actSet hyp hprop
  refine ⟨L, hLU, fun i hi h0 => ?_⟩
  exact hL i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) h0

/-- Standalone `k = 2` skew bound: `p ≤ min m (2 * q) ∧ q + min 2 (m - p) ≤ 2 * p`. -/
private lemma skew_k2_bound {ι : Type*} [Fintype ι] [LinearOrder ι]
    {J H : Submodule K (ι → K)} (_hJH : J ≤ H) {m : ℕ} (hdimJ : finrank K J = m)
    (S : Fin 2 → (ι → K))
    (hS_mem : ∀ (j : Fin 2) (v : J), diagMul (S j) v.1 ∈ H)
    (hmult_J : ∀ v ∈ J, v ≠ 0 →
      ∀ (c₀ : K) (c : Fin 2 → K),
        diagMul (c₀ • (fun _ => (1 : K)) + ∑ j : Fin 2, c j • S j) v = 0 →
        c₀ = 0 ∧ ∀ j : Fin 2, c j = 0) :
    let JinH : Submodule K H := J.comap H.subtype
    let mulSJ : Fin 2 → (J →ₗ[K] H) := fun j =>
      { toFun := fun v => ⟨diagMul (S j) v.1, hS_mem j v⟩
        map_add' := fun v₁ v₂ => Subtype.ext (map_add (diagMul (S j)) v₁.1 v₂.1)
        map_smul' := fun c v => Subtype.ext (map_smul (diagMul (S j)) c v.1) }
    let Fmaps : Fin 2 → (J →ₗ[K] (H ⧸ JinH)) := fun j => JinH.mkQ ∘ₗ mulSJ j
    let q := finrank K (⨆ j : Fin 2, LinearMap.range (Fmaps j) : Submodule K (H ⧸ JinH))
    let p := finrank K (LinearMap.range (skewMap Fmaps))
    p ≤ min m (2 * q) ∧ q + min 2 (m - p) ≤ 2 * p := by
  intro JinH mulSJ Fmaps q p
  let Dq := H ⧸ JinH
  let F0 : J →ₗ[K] Dq := Fmaps 0
  let F1 : J →ₗ[K] Dq := Fmaps 1
  let vert : J →ₗ[K] (Dq × Dq) := F1.prod F0
  let horiz2 : (J × J) →ₗ[K] Dq := F0.coprod F1
  have hpair2 : (Finset.univ : Finset (Pairs 2)) = {⟨(0, 1), by decide⟩} := by
    ext ⟨⟨a, b⟩, hab⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq, true_iff]
    fin_cases a <;> fin_cases b <;> simp_all
  have hp_eq : p = finrank K (LinearMap.range vert) := by
    let eD : (Fin 2 → Dq) ≃ₗ[K] (Dq × Dq) :=
      { toFun := fun d => (d 0, d 1)
        invFun := fun pr => ![pr.1, pr.2]
        left_inv := fun d => by ext i; fin_cases i <;> rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcomp : LinearMap.range (eD.toLinearMap ∘ₗ skewMap Fmaps) = LinearMap.range vert := by
      ext ⟨d0, d1⟩
      constructor
      · rintro ⟨v, hv⟩
        refine ⟨v ⟨(0, 1), by decide⟩, ?_⟩
        have hv' : (skewMap Fmaps v 0, skewMap Fmaps v 1) = (d0, d1) := hv
        have h0 : skewMap Fmaps v 0 = F1 (v ⟨(0, 1), by decide⟩) := by
          change (∑ e : Pairs 2, pairSkew Fmaps e (v e)) 0 = _
          rw [Finset.sum_apply, hpair2, Finset.sum_singleton]; simp [pairSkew, F1]
        have h1 : skewMap Fmaps v 1 = F0 (v ⟨(0, 1), by decide⟩) := by
          change (∑ e : Pairs 2, pairSkew Fmaps e (v e)) 1 = _
          rw [Finset.sum_apply, hpair2, Finset.sum_singleton]; simp [pairSkew, F0]
        rw [h0, h1] at hv'; exact hv'
      · rintro ⟨u, hu⟩
        refine ⟨fun _ => u, ?_⟩
        change (skewMap Fmaps (fun _ => u) 0, skewMap Fmaps (fun _ => u) 1) = (d0, d1)
        have h0 : skewMap Fmaps (fun _ => u) 0 = F1 u := by
          change (∑ e : Pairs 2, pairSkew Fmaps e u) 0 = _
          rw [Finset.sum_apply, hpair2, Finset.sum_singleton]; simp [pairSkew, F1]
        have h1 : skewMap Fmaps (fun _ => u) 1 = F0 u := by
          change (∑ e : Pairs 2, pairSkew Fmaps e u) 1 = _
          rw [Finset.sum_apply, hpair2, Finset.sum_singleton]; simp [pairSkew, F0]
        rw [h0, h1]; exact hu
    have heq := (Submodule.equivMapOfInjective eD.toLinearMap eD.injective
      (LinearMap.range (skewMap Fmaps))).finrank_eq
    rw [← LinearMap.range_comp, hcomp] at heq
    exact heq
  have hq_eq : q = finrank K (LinearMap.range horiz2) := by
    have hr : LinearMap.range horiz2 = ⨆ j : Fin 2, LinearMap.range (Fmaps j) := by
      rw [LinearMap.range_coprod]
      apply le_antisymm
      · exact sup_le (le_iSup (fun j : Fin 2 => LinearMap.range (Fmaps j)) 0)
          (le_iSup (fun j : Fin 2 => LinearMap.range (Fmaps j)) 1)
      · refine iSup_le fun j => ?_
        fin_cases j
        · exact le_sup_left
        · exact le_sup_right
    rw [hr]
  have hp_le_m : p ≤ m := by
    rw [hp_eq]
    have hrn := vert.finrank_range_add_finrank_ker
    rw [hdimJ] at hrn; omega
  have hp_le_2q : p ≤ 2 * q := by
    rw [hp_eq, hq_eq]
    have hle : LinearMap.range vert ≤
        (LinearMap.range horiz2).prod (LinearMap.range horiz2) := by
      rintro _ ⟨v, rfl⟩
      exact ⟨⟨(0, v), by simp [horiz2, vert, F1]⟩, ⟨(v, 0), by simp [horiz2, vert, F0]⟩⟩
    let eProd : ((LinearMap.range horiz2).prod (LinearMap.range horiz2)) ≃ₗ[K]
        (LinearMap.range horiz2 × LinearMap.range horiz2) :=
      { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun pr => ⟨(pr.1.1, pr.2.1), ⟨pr.1.2, pr.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hdim_pr : finrank K ((LinearMap.range horiz2).prod (LinearMap.range horiz2)) =
        2 * finrank K (LinearMap.range horiz2) := by
      rw [eProd.finrank_eq, Module.finrank_prod]; omega
    exact (Submodule.finrank_mono hle).trans (le_of_eq hdim_pr)
  let N : Submodule K J := LinearMap.ker vert
  have hdimN : finrank K N + p = m := by
    rw [hp_eq]
    have hrn := vert.finrank_range_add_finrank_ker
    change finrank K (LinearMap.range vert) + finrank K N = finrank K J at hrn
    rw [hdimJ] at hrn; omega
  have hN_S0 : ∀ v : N, diagMul (S 0) v.1.1 ∈ J := fun v =>
    (Submodule.Quotient.mk_eq_zero JinH).mp (congrArg Prod.snd (LinearMap.mem_ker.mp v.2))
  have hN_S1 : ∀ v : N, diagMul (S 1) v.1.1 ∈ J := fun v =>
    (Submodule.Quotient.mk_eq_zero JinH).mp (congrArg Prod.fst (LinearMap.mem_ker.mp v.2))
  let S0N : N →ₗ[K] J :=
    { toFun := fun v => ⟨diagMul (S 0) v.1.1, hN_S0 v⟩
      map_add' := fun v₁ v₂ => Subtype.ext (map_add (diagMul (S 0)) v₁.1.1 v₂.1.1)
      map_smul' := fun c v => Subtype.ext (map_smul (diagMul (S 0)) c v.1.1) }
  let S1N : N →ₗ[K] J :=
    { toFun := fun v => ⟨diagMul (S 1) v.1.1, hN_S1 v⟩
      map_add' := fun v₁ v₂ => Subtype.ext (map_add (diagMul (S 1)) v₁.1.1 v₂.1.1)
      map_smul' := fun c v => Subtype.ext (map_smul (diagMul (S 1)) c v.1.1) }
  let KH : Submodule K (J × J) := LinearMap.ker horiz2
  have hdimKH : q + finrank K KH = 2 * m := by
    rw [hq_eq]
    have hrn := horiz2.finrank_range_add_finrank_ker
    change finrank K (LinearMap.range horiz2) + finrank K KH = finrank K (J × J) at hrn
    rw [Module.finrank_prod, hdimJ] at hrn; omega
  have hψ_mem : ∀ v : N, (S1N v, S0N v) ∈ KH := by
    intro v
    rw [LinearMap.mem_ker]
    change JinH.mkQ (mulSJ 0 (S1N v)) + JinH.mkQ (mulSJ 1 (S0N v)) = 0
    rw [← map_add]
    have h0 : mulSJ 0 (S1N v) + mulSJ 1 (S0N v) = 0 := by
      apply Subtype.ext
      change diagMul (S 0) (diagMul (S 1) v.1.1) + diagMul (S 1) (diagMul (S 0) v.1.1) = 0
      rw [diagMul_comm (S 1) (S 0), char2_mod_add_self (K := K)]
    rw [h0, map_zero]
  let Namb : Submodule K (ι → K) := N.map J.subtype
  have hNamb_dim : finrank K Namb = finrank K N :=
    (Submodule.equivMapOfInjective J.subtype Subtype.val_injective N).finrank_eq.symm
  let KHamb : Submodule K ((ι → K) × (ι → K)) := KH.map (J.subtype.prodMap J.subtype)
  have hKHamb_dim : finrank K KHamb = finrank K KH := by
    have hinj : Function.Injective (J.subtype.prodMap J.subtype) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    exact (Submodule.equivMapOfInjective _ hinj KH).finrank_eq.symm
  let N2amb : Submodule K ((ι → K) × (ι → K)) := Namb.prod Namb
  have hN2amb_dim : finrank K N2amb = 2 * finrank K N := by
    let eP : N2amb ≃ₗ[K] (Namb × Namb) :=
      { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun pr => ⟨(pr.1.1, pr.2.1), ⟨pr.1.2, pr.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [eP.finrank_eq, Module.finrank_prod, hNamb_dim]; omega
  have hN2amb_le_KHamb : N2amb ≤ KHamb := by
    rintro ⟨x₁, x₂⟩ ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, rfl⟩⟩
    refine ⟨(v₁, v₂), ?_, rfl⟩
    change (v₁, v₂) ∈ LinearMap.ker horiz2
    rw [LinearMap.mem_ker]
    have h0 : F0 v₁ = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hv₁)
    have h1 : F1 v₂ = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hv₂)
    change F0 v₁ + F1 v₂ = 0
    rw [h0, h1, add_zero]
  have hquot_dim : finrank K (KHamb.map N2amb.mkQ) + q = 2 * p := by
    have hadd := finrank_map_mkQ_add hN2amb_le_KHamb
    rw [hN2amb_dim, hKHamb_dim] at hadd; omega
  let φ : Namb →ₗ[K] (((ι → K) × (ι → K)) ⧸ N2amb) :=
    N2amb.mkQ ∘ₗ ((diagMul (S 1)).prod (diagMul (S 0))) ∘ₗ Namb.subtype
  have hφ_range_le : LinearMap.range φ ≤ KHamb.map N2amb.mkQ := by
    rintro _ ⟨⟨x, v, hvN, rfl⟩, rfl⟩
    refine ⟨((S1N ⟨v, hvN⟩).1, (S0N ⟨v, hvN⟩).1),
      ⟨(S1N ⟨v, hvN⟩, S0N ⟨v, hvN⟩), hψ_mem ⟨v, hvN⟩, rfl⟩, rfl⟩
  let U_N : Submodule K Namb := LinearMap.ker φ
  have hφ_rn : finrank K (LinearMap.range φ) + finrank K U_N = finrank K Namb :=
    φ.finrank_range_add_finrank_ker
  have hφ_le : finrank K (LinearMap.range φ) ≤ finrank K (KHamb.map N2amb.mkQ) :=
    Submodule.finrank_mono hφ_range_le
  have hbound2 : q + min 2 (m - p) ≤ 2 * p := by
    by_cases hU0 : U_N = ⊥
    · rw [hU0, finrank_bot, add_zero] at hφ_rn; omega
    · let Uamb : Submodule K (ι → K) := U_N.map Namb.subtype
      have hUamb_dim : finrank K Uamb = finrank K U_N :=
        (Submodule.equivMapOfInjective Namb.subtype Subtype.val_injective _).finrank_eq.symm
      have hUamb_ne : Uamb ≠ ⊥ := by
        obtain ⟨u, huU, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
        intro hbot
        have hmem : u.1 ∈ (⊥ : Submodule K (ι → K)) := by
          rw [← hbot]; exact ⟨u, huU, rfl⟩
        exact hune (Subtype.ext hmem)
      have hUamb_le_J : Uamb ≤ J := by
        rintro _ ⟨u, _, rfl⟩
        obtain ⟨v, _, hv⟩ := u.2
        change u.1 ∈ J; rw [← hv]; exact v.2
      have hMU_le_Namb : (Uamb ⊔ ⨆ i : Fin 2, Uamb.map (diagMul (S i))) ≤ Namb := by
        refine sup_le ?_ (iSup_le fun i => ?_)
        · rintro _ ⟨u, _, rfl⟩; exact u.2
        · rintro _ ⟨_, ⟨u, huU, rfl⟩, rfl⟩
          have hker : (diagMul (S 1) u.1, diagMul (S 0) u.1) ∈ N2amb :=
            (Submodule.Quotient.mk_eq_zero N2amb).mp (LinearMap.mem_ker.mp huU)
          fin_cases i
          · exact hker.2
          · exact hker.1
      have hgrowthU := growth_lemma S hUamb_ne (fun v hv => hmult_J v (hUamb_le_J hv))
      have hmonoU := Submodule.finrank_mono hMU_le_Namb
      rw [hUamb_dim] at hgrowthU
      rw [hNamb_dim] at hmonoU
      omega
  exact ⟨by omega, hbound2⟩

/-- **Parametrized Part 2.1 Theorem**: for ANY `L ∈ U` nonvanishing on all active coordinates,
    there exist `h_true, q, p, ρ` satisfying `cRank K T + w.m + h_true ≤ s`,
    `Feasible w.n w.m h_true (w.D - w.lLeft) q p ρ`, AND for every `u ∈ U`,
    `finrank (L V ⊔ u V) ≤ w.m + ρ`. -/
theorem skew_for_L (E : EvalSetup w s) (L : E.Idx → K) (hLU : L ∈ E.U)
    (hL_act : ∀ i : E.Idx, E.Active i → L i ≠ 0) :
    ∃ h_true q p ρ : ℕ,
      cRank K T + w.m + h_true ≤ s ∧
      Feasible w.n w.m h_true (w.D - w.lLeft) q p ρ ∧
      (∀ u ∈ E.U, finrank K ((E.V.map (diagMul L)) ⊔ (E.V.map (diagMul u)) :
        Submodule K (E.Idx → K)) ≤ w.m + ρ) := by
  have hk_def : 1 ≤ w.n - 1 := by have := w.hn; omega
  let k : ℕ := w.n - 1
  -- `L ≠ 0` because `U` has dimension `n ≥ 2` and `V ≠ ⊥`, so some active coordinate exists.
  have hL_ne : L ≠ 0 := by
    intro hL0
    have hU_ne : E.U ≠ ⊥ := by
      intro hbot; have h := E.finrank_U; rw [hbot, finrank_bot] at h; have := w.hn; omega
    have hV_ne : E.V ≠ ⊥ := by
      intro hbot; have h := E.finrank_V; rw [hbot, finrank_bot] at h; have := w.hm; omega
    obtain ⟨u₀, hu₀U, hu₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
    obtain ⟨v₀, hv₀V, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne
    have hprod_ne : u₀ * v₀ ≠ 0 := fun h0 => (E.no_zero_div hu₀U hv₀V h0).elim hu₀ne hv₀ne
    have hex : ∃ i : E.Idx, (u₀ * v₀) i ≠ 0 := by
      by_contra hall; push Not at hall; exact hprod_ne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hact : E.Active i := ⟨⟨u₀, hu₀U, left_ne_zero_of_mul hi⟩, ⟨v₀, hv₀V, right_ne_zero_of_mul hi⟩⟩
    exact hL_act i hact (congrFun hL0 i)
  -- Complete `L` to a basis `{L, u_0, ..., u_{k-1}}` of `U`.
  have hdimU_succ : finrank K E.U = k + 1 := by
    rw [E.finrank_U]; have := w.hn; omega
  obtain ⟨uSub, huSub_indep, huSub_span⟩ :=
    exists_basis_completion hdimU_succ (⟨L, hLU⟩ : E.U) (fun h => hL_ne (congrArg Subtype.val h))
  let uVec : Fin k → (E.Idx → K) := fun j => (uSub j).1
  have huVec_U : ∀ j : Fin k, uVec j ∈ E.U := fun j => (uSub j).2
  have hbasis_indep : ∀ (c₀ : K) (c : Fin k → K),
      c₀ • L + ∑ j : Fin k, c j • uVec j = 0 → c₀ = 0 ∧ ∀ j : Fin k, c j = 0 := by
    intro c₀ c hsum
    exact huSub_indep c₀ c (Subtype.ext (by simpa [uVec] using hsum))
  have hbasis_span : ∀ u ∈ E.U, ∃ (c₀ : K) (c : Fin k → K),
      u = c₀ • L + ∑ j : Fin k, c j • uVec j := by
    intro u huU
    obtain ⟨c₀, c, hEq⟩ := huSub_span ⟨u, huU⟩
    exact ⟨c₀, c, by simpa [uVec] using congrArg Subtype.val hEq⟩
  -- Lift `L` and `uVec j` back to `x₀, xVec j ∈ Asub`.
  have hLU' : L ∈ E.U := hLU
  obtain ⟨x₀, hx₀A, hαx₀⟩ := hLU'
  have hxVec_ex : ∀ j : Fin k, ∃ x ∈ E.Asub, E.α x = uVec j := fun j => huVec_U j
  choose xVec hxVecA hαxVec using hxVec_ex
  -- Define `J = L * V ≤ H`, multipliers `S j`, `Z = der.vec L`, `DZ`.
  let J : Submodule K (E.Idx → K) := E.V.map (diagMul L)
  have hJH : J ≤ E.H := by
    rintro _ ⟨v, hvV, rfl⟩
    exact E.prod_mem_H hLU hvV
  have hdimJ : finrank K J = w.m := by
    let f : E.V →ₗ[K] (E.Idx → K) := (diagMul L).domRestrict E.V
    have hinj : Function.Injective f := by
      intro v₁ v₂ h
      apply Subtype.ext
      apply sub_eq_zero.mp
      have h0 : L * (v₁.1 - v₂.1) = 0 := by
        change diagMul L (v₁.1 - v₂.1) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr h
      exact (E.no_zero_div hLU (E.V.sub_mem v₁.2 v₂.2) h0).resolve_left hL_ne
    have hrange : LinearMap.range f = J := by ext z; simp [f, J, Submodule.mem_map]
    have hrn := f.finrank_range_add_finrank_ker
    rw [hrange, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, E.finrank_V] at hrn
    exact hrn
  let JinH : Submodule K E.H := J.comap E.H.subtype
  have hdimJinH : finrank K JinH = w.m := by
    have hmap : JinH.map E.H.subtype = J := Submodule.map_comap_eq_of_le (by simpa using hJH)
    have heq := (Submodule.equivMapOfInjective E.H.subtype Subtype.val_injective JinH).finrank_eq
    rw [hmap, hdimJ] at heq
    exact heq
  let Dq := E.H ⧸ JinH
  let h_true : ℕ := finrank K Dq
  have hdimH : h_true + w.m = finrank K E.H := by
    have hq := Submodule.finrank_quotient_add_finrank JinH
    rw [hdimJinH] at hq
    exact hq
  have hdmh_le_s : cRank K T + w.m + h_true ≤ s := by
    have := E.cRank_add_kerW_le
    omega
  -- Multipliers `S j = u_j / L` on active coordinates, `0` outside; `DZ = der L / L` on active, `0` outside.
  let S : Fin k → (E.Idx → K) := fun j i => if E.Active i then uVec j i / L i else 0
  let DZ : E.Idx → K := fun i => if E.Active i then der (L i) / L i else 0
  have hS_mul : ∀ (j : Fin k) {v : E.Idx → K}, v ∈ E.V → diagMul (S j) (L * v) = uVec j * v := by
    intro j v hvV
    ext i
    simp only [diagMul_apply, Pi.mul_apply, S]
    by_cases hi : E.Active i
    · simp only [hi, ↓reduceIte]
      have hLi : L i ≠ 0 := hL_act i hi
      field_simp [hLi]
    · simp only [hi, ↓reduceIte, zero_mul]
      exact (E.inactive_kill_prod hi (huVec_U j) hvV).symm
  have hDZ_mul : ∀ {v : E.Idx → K}, v ∈ E.V → diagMul DZ (L * v) = der.vec L * v := by
    intro v hvV
    ext i
    simp only [diagMul_apply, Pi.mul_apply, Char2Der.vec_apply, DZ]
    by_cases hi : E.Active i
    · simp only [hi, ↓reduceIte]
      have hLi : L i ≠ 0 := hL_act i hi
      field_simp [hLi]
    · simp only [hi, ↓reduceIte, zero_mul]
      exact (E.inactive_kill_der_left hi hLU hvV).symm
  have hS_der : ∀ (j : Fin k) {v : E.Idx → K}, v ∈ E.V →
      diagMul (S j) (der.vec (L * v)) =
        uVec j * der.vec v + diagMul DZ (uVec j * v) := by
    intro j v hvV
    ext i
    simp only [diagMul_apply, Pi.add_apply, Pi.mul_apply, Char2Der.vec_apply, der.leibniz, S, DZ]
    by_cases hi : E.Active i
    · simp only [hi, ↓reduceIte]
      have hLi : L i ≠ 0 := hL_act i hi
      field_simp [hLi]
      ring
    · simp only [hi, ↓reduceIte, zero_mul, add_zero]
      exact (E.inactive_kill_der_right hi (huVec_U j) hvV).symm
  -- Multiplier injectivity on `J`.
  have hmult_J : ∀ wv ∈ J, wv ≠ 0 →
      ∀ (c₀ : K) (c : Fin k → K),
        diagMul (c₀ • (fun _ => (1 : K)) + ∑ j : Fin k, c j • S j) wv = 0 →
        c₀ = 0 ∧ ∀ j : Fin k, c j = 0 := by
    rintro _ ⟨v, hvV, rfl⟩ hvne c₀ c hkill
    have hv_ne : v ≠ 0 := fun h0 => hvne (by simp [h0])
    have hprod_eq : diagMul (c₀ • (fun _ => (1 : K)) + ∑ j : Fin k, c j • S j) (diagMul L v) =
        (c₀ • L + ∑ j : Fin k, c j • uVec j) * v := by
      have h1 : diagMul (c₀ • (fun _ => (1 : K)) + ∑ j : Fin k, c j • S j) (L * v) =
          c₀ • (L * v) + ∑ j : Fin k, c j • diagMul (S j) (L * v) := by
        ext i
        simp [diagMul_apply, Finset.sum_apply, add_mul, Finset.sum_mul, mul_assoc]
      change diagMul (c₀ • (fun _ => (1 : K)) + ∑ j : Fin k, c j • S j) (L * v) = _
      rw [h1]
      simp_rw [hS_mul _ hvV]
      ext i
      simp [Finset.sum_apply, add_mul, Finset.sum_mul, mul_assoc]
    rw [hprod_eq] at hkill
    have hcombU : c₀ • L + ∑ j : Fin k, c j • uVec j ∈ E.U :=
      E.U.add_mem (E.U.smul_mem c₀ hLU) (E.U.sum_mem fun j _ => E.U.smul_mem (c j) (huVec_U j))
    have hcomb0 : c₀ • L + ∑ j : Fin k, c j • uVec j = 0 :=
      (E.no_zero_div hcombU hvV hkill).resolve_right hv_ne
    exact hbasis_indep c₀ c hcomb0
  -- Displacement maps `Fmaps : Fin k → (J →ₗ[K] Dq)`.
  have hS_J_mem_H : ∀ (j : Fin k) (wv : J), diagMul (S j) wv.1 ∈ E.H := by
    intro j ⟨_, v, hvV, rfl⟩
    change diagMul (S j) (L * v) ∈ E.H
    rw [hS_mul j hvV]
    exact E.prod_mem_H (huVec_U j) hvV
  let mulSJ : Fin k → (J →ₗ[K] E.H) := fun j =>
    { toFun := fun wv => ⟨diagMul (S j) wv.1, hS_J_mem_H j wv⟩
      map_add' := fun v₁ v₂ => Subtype.ext (map_add (diagMul (S j)) v₁.1 v₂.1)
      map_smul' := fun c v => Subtype.ext (map_smul (diagMul (S j)) c v.1) }
  let Fmaps : Fin k → (J →ₗ[K] Dq) := fun j => JinH.mkQ ∘ₗ mulSJ j
  let horizMap : (Fin k → J) →ₗ[K] Dq :=
    { toFun := fun vs => ∑ j : Fin k, Fmaps j (vs j)
      map_add' := fun v₁ v₂ => by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun c vs => by simp [map_smul, Finset.smul_sum] }
  let q : ℕ := finrank K (LinearMap.range horizMap)
  let p : ℕ := finrank K (LinearMap.range (skewMap Fmaps))
  have hhoriz_range : LinearMap.range horizMap = ⨆ j : Fin k, LinearMap.range (Fmaps j) := by
    apply le_antisymm
    · rintro _ ⟨vs, rfl⟩
      change ∑ j : Fin k, Fmaps j (vs j) ∈ ⨆ j : Fin k, LinearMap.range (Fmaps j)
      apply Submodule.sum_mem
      intro j _
      exact Submodule.mem_iSup_of_mem j ⟨vs j, rfl⟩
    · refine iSup_le fun j => ?_
      rintro _ ⟨v, rfl⟩
      refine ⟨fun i => if i = j then v else 0, ?_⟩
      change ∑ i : Fin k, Fmaps i (if i = j then v else 0) = Fmaps j v
      have hsingle : ∀ i : Fin k, Fmaps i (if i = j then v else 0) =
          if i = j then Fmaps j v else 0 := by
        intro i; by_cases hij : i = j <;> simp [hij]
      simp [hsingle]
  -- Define `ρ` as the maximum rank over all nonzero `c : Fin k → K` of `∑ c_j • Fmaps j`.
  let rankSet : Finset ℕ :=
    (Finset.range (w.m + 1)).filter fun r =>
      ∃ c : Fin k → K, c ≠ 0 ∧ finrank K (LinearMap.range (∑ j : Fin k, c j • Fmaps j)) = r
  have hrankSet_ne : rankSet.Nonempty := by
    let e0 : Fin k → K := Pi.single ⟨0, hk_def⟩ 1
    have he0 : e0 ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, hk_def⟩
      simp [e0] at this
    refine ⟨finrank K (LinearMap.range (∑ j : Fin k, e0 j • Fmaps j)), ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    have hle : finrank K (LinearMap.range (∑ j : Fin k, e0 j • Fmaps j)) ≤ w.m := by
      have hrn := (∑ j : Fin k, e0 j • Fmaps j).finrank_range_add_finrank_ker
      rw [hdimJ] at hrn; omega
    exact ⟨by omega, e0, he0, rfl⟩
  let ρ : ℕ := rankSet.max' hrankSet_ne
  have hρ_att : ∃ c : Fin k → K, c ≠ 0 ∧
      finrank K (LinearMap.range (∑ j : Fin k, c j • Fmaps j)) = ρ :=
    (Finset.mem_filter.mp (Finset.max'_mem rankSet hrankSet_ne)).2
  have hρ_max : ∀ c : Fin k → K, c ≠ 0 →
      finrank K (LinearMap.range (∑ j : Fin k, c j • Fmaps j)) ≤ ρ := by
    intro c hc
    have hle : finrank K (LinearMap.range (∑ j : Fin k, c j • Fmaps j)) ≤ w.m := by
      have hrn := (∑ j : Fin k, c j • Fmaps j).finrank_range_add_finrank_ker
      rw [hdimJ] at hrn; omega
    exact Finset.le_max' rankSet _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), c, hc, rfl⟩)
  -- Bounds on `q`: `k ≤ q ≤ min (k * m) h_true`.
  have hq_le_h : q ≤ h_true := Submodule.finrank_le _
  have hq_le_km : q ≤ k * w.m := by
    have hrn := horizMap.finrank_range_add_finrank_ker
    have hdom : finrank K (Fin k → J) = k * w.m := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, hdimJ]
    omega
  have hk_le_q : k ≤ q := by
    have hJ_ne : J ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hdimJ; have := w.hm; omega
    let MJ : Submodule K (E.Idx → K) := J ⊔ ⨆ j : Fin k, J.map (diagMul (S j))
    have hgrowth : w.m + k ≤ finrank K MJ := by
      rw [← hdimJ]
      exact growth_lemma S hJ_ne hmult_J
    have hMJ_le_H : MJ ≤ E.H := by
      refine sup_le hJH (iSup_le fun j => ?_)
      rintro _ ⟨v, hvJ, rfl⟩
      exact hS_J_mem_H j ⟨v, hvJ⟩
    let MJinH : Submodule K E.H := MJ.comap E.H.subtype
    have hdimMJinH : finrank K MJinH = finrank K MJ := by
      have hmap : MJinH.map E.H.subtype = MJ := Submodule.map_comap_eq_of_le (by simpa using hMJ_le_H)
      have heq := (Submodule.equivMapOfInjective E.H.subtype Subtype.val_injective MJinH).finrank_eq
      rwa [hmap] at heq
    have hJinH_le_MJinH : JinH ≤ MJinH := Submodule.comap_mono le_sup_left
    have hMJ_map : MJinH.map JinH.mkQ = LinearMap.range horizMap := by
      rw [hhoriz_range]
      apply le_antisymm
      · rintro _ ⟨⟨v, hvH⟩, hvMJ, rfl⟩
        rcases Submodule.mem_sup.mp hvMJ with ⟨v0, hv0J, v1, hv1, rfl⟩
        have hv0H : v0 ∈ E.H := hJH hv0J
        have hsubH : (⨆ j : Fin k, J.map (diagMul (S j))) ≤ E.H :=
          iSup_le fun j => by rintro _ ⟨u, huJ, rfl⟩; exact hS_J_mem_H j ⟨u, huJ⟩
        have hv1H : v1 ∈ E.H := hsubH hv1
        have hsplit : (⟨v0 + v1, hvH⟩ : E.H) = ⟨v0, hv0H⟩ + ⟨v1, hv1H⟩ := rfl
        rw [hsplit, map_add]
        have h0 : JinH.mkQ ⟨v0, hv0H⟩ = 0 := (Submodule.Quotient.mk_eq_zero JinH).mpr hv0J
        rw [h0, zero_add]
        have hind : ∀ z ∈ (⨆ j : Fin k, J.map (diagMul (S j))),
            ∀ hzH : z ∈ E.H, JinH.mkQ ⟨z, hzH⟩ ∈ ⨆ j : Fin k, LinearMap.range (Fmaps j) := by
          intro z hz
          induction hz using Submodule.iSup_induction' with
          | mem j y hy =>
            intro hyH
            obtain ⟨u, huJ, rfl⟩ := hy
            exact Submodule.mem_iSup_of_mem j ⟨⟨u, huJ⟩, rfl⟩
          | zero =>
            intro h0H
            have hz0 : (⟨0, h0H⟩ : E.H) = 0 := rfl
            rw [hz0, map_zero]; exact Submodule.zero_mem _
          | add x y hx hy ihx ihy =>
            intro hxyH
            have hxH : x ∈ E.H := hsubH hx
            have hyH : y ∈ E.H := hsubH hy
            have hsp : (⟨x + y, hxyH⟩ : E.H) = ⟨x, hxH⟩ + ⟨y, hyH⟩ := rfl
            rw [hsp, map_add]
            exact Submodule.add_mem _ (ihx hxH) (ihy hyH)
        exact hind v1 hv1 hv1H
      · refine iSup_le fun j => ?_
        rintro _ ⟨v, rfl⟩
        refine ⟨mulSJ j v, ?_, rfl⟩
        exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j ⟨v.1, v.2, rfl⟩)
    have hq_add := finrank_map_mkQ_add hJinH_le_MJinH
    rw [hMJ_map, hdimJinH, hdimMJinH] at hq_add
    change q + w.m = finrank K MJ at hq_add
    omega
  -- Bounds on `ρ`: `min k m ≤ ρ ≤ min m q`.
  have hρ_le_mq : ρ ≤ min w.m q := by
    obtain ⟨c, _, hc_rk⟩ := hρ_att
    rw [← hc_rk]
    apply le_min
    · have hrn := (∑ j : Fin k, c j • Fmaps j).finrank_range_add_finrank_ker
      rw [hdimJ] at hrn; omega
    · have hsub : LinearMap.range (∑ j : Fin k, c j • Fmaps j) ≤ LinearMap.range horizMap := by
        rw [hhoriz_range]
        rintro _ ⟨v, rfl⟩
        simp only [LinearMap.sum_apply, LinearMap.smul_apply]
        apply Submodule.sum_mem
        intro j _
        exact Submodule.mem_iSup_of_mem j ⟨c j • v, map_smul (Fmaps j) (c j) v⟩
      exact Submodule.finrank_mono hsub
  have hmin_le_ρ : min k w.m ≤ ρ := by
    let r₀ : ℕ := min k w.m
    have hr₀_pos : 1 ≤ r₀ := by have := w.hm; omega
    obtain ⟨idx, hsurj⟩ := exists_surj_coords J r₀ (by rw [hdimJ]; exact min_le_right k w.m)
    let ev : J →ₗ[K] (Fin r₀ → K) :=
      { toFun := fun v t => v.1 (idx t)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker_ev_dim : finrank K (LinearMap.ker ev) + r₀ = w.m := by
      have hrn := ev.finrank_range_add_finrank_ker
      have hr : finrank K (LinearMap.range ev) = r₀ := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      rw [hr, hdimJ] at hrn
      omega
    let evalMult : (K × (Fin k → K)) →ₗ[K] (Fin r₀ → K) :=
      { toFun := fun cc t => cc.1 + ∑ j : Fin k, cc.2 j * S j (idx t)
        map_add' := fun cc₁ cc₂ => by
          ext t
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          ring
        map_smul' := fun r cc => by
          ext t
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            mul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring }
    have hker_evalMult_ne : LinearMap.ker evalMult ≠ ⊥ := by
      intro hbot
      have hrn := evalMult.finrank_range_add_finrank_ker
      rw [hbot, finrank_bot, add_zero, Module.finrank_prod, Module.finrank_self,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
      have hle : finrank K (LinearMap.range evalMult) ≤ r₀ := by
        have h := Submodule.finrank_le (LinearMap.range evalMult)
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
        exact h
      have : r₀ ≤ k := min_le_left k w.m
      omega
    obtain ⟨⟨c₀, c⟩, hcc_ker, hcc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_evalMult_ne
    let μ : E.Idx → K := c₀ • (fun _ => (1 : K)) + ∑ j : Fin k, c j • S j
    have hμ_zero : ∀ t : Fin r₀, μ (idx t) = 0 := by
      intro t
      have ht : evalMult (c₀, c) t = 0 := congrFun (LinearMap.mem_ker.mp hcc_ker) t
      simpa [μ, evalMult, Finset.sum_apply] using ht
    let Fc : J →ₗ[K] Dq := ∑ j : Fin k, c j • Fmaps j
    have hFc_ker_memJ : ∀ v ∈ LinearMap.ker Fc, diagMul μ v.1 ∈ J := by
      intro v hv
      have hFc0 : Fc v = 0 := LinearMap.mem_ker.mp hv
      have hsum_mem : (∑ j : Fin k, c j • mulSJ j v) ∈ JinH := by
        have hmk0 : JinH.mkQ (∑ j : Fin k, c j • mulSJ j v) = 0 := by
          rw [map_sum]
          simp_rw [map_smul]
          change ∑ j : Fin k, c j • Fmaps j v = 0
          simpa [Fc] using hFc0
        exact (Submodule.Quotient.mk_eq_zero JinH).mp hmk0
      have hsum_eq : (∑ j : Fin k, c j • mulSJ j v).1 =
          diagMul (∑ j : Fin k, c j • S j) v.1 := by
        ext i
        simp [mulSJ, diagMul_apply, Finset.sum_apply, Finset.sum_mul, mul_assoc]
      have hSsum_mem : diagMul (∑ j : Fin k, c j • S j) v.1 ∈ J := by
        rw [← hsum_eq]; exact hsum_mem
      have hμ_split : diagMul μ v.1 = c₀ • v.1 + diagMul (∑ j : Fin k, c j • S j) v.1 := by
        ext i; simp [μ, diagMul_apply, add_mul]
      rw [hμ_split]
      exact J.add_mem (J.smul_mem c₀ v.2) hSsum_mem
    let KFcAmb : Submodule K (E.Idx → K) := (LinearMap.ker Fc).map J.subtype
    let KevAmb : Submodule K (E.Idx → K) := (LinearMap.ker ev).map J.subtype
    have hKFc_dim : finrank K KFcAmb = finrank K (LinearMap.ker Fc) :=
      (Submodule.equivMapOfInjective J.subtype Subtype.val_injective _).finrank_eq.symm
    have hKev_dim : finrank K KevAmb = finrank K (LinearMap.ker ev) :=
      (Submodule.equivMapOfInjective J.subtype Subtype.val_injective _).finrank_eq.symm
    have hmap_le : KFcAmb.map (diagMul μ) ≤ KevAmb := by
      rintro _ ⟨_, ⟨v, hvFc, rfl⟩, rfl⟩
      refine ⟨⟨diagMul μ v.1, hFc_ker_memJ v hvFc⟩, ?_, rfl⟩
      change (⟨diagMul μ v.1, hFc_ker_memJ v hvFc⟩ : J) ∈ LinearMap.ker ev
      rw [LinearMap.mem_ker]
      ext t
      simp [ev, diagMul_apply, hμ_zero t]
    let μRestr : KFcAmb →ₗ[K] (E.Idx → K) := (diagMul μ).domRestrict KFcAmb
    have hμRestr_inj : Function.Injective μRestr := by
      intro x₁ x₂ heq
      have hdiff : diagMul μ (x₁.1 - x₂.1) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
      have hmemJ : x₁.1 - x₂.1 ∈ J := by
        have hsub : KFcAmb ≤ J := by rintro _ ⟨v, _, rfl⟩; exact v.2
        exact hsub (KFcAmb.sub_mem x₁.2 x₂.2)
      have hsub0 : x₁.1 - x₂.1 = 0 := by
        by_contra hne
        obtain ⟨hc₀0, hc0⟩ := hmult_J (x₁.1 - x₂.1) hmemJ hne c₀ c hdiff
        exact hcc_ne (Prod.ext hc₀0 (funext hc0))
      exact Subtype.ext (sub_eq_zero.mp hsub0)
    have hmap_dim : finrank K (KFcAmb.map (diagMul μ)) = finrank K KFcAmb := by
      have hrange : LinearMap.range μRestr = KFcAmb.map (diagMul μ) := by
        ext y; simp [μRestr, Submodule.mem_map]
      have hrn := μRestr.finrank_range_add_finrank_ker
      rw [hrange, LinearMap.ker_eq_bot.mpr hμRestr_inj, finrank_bot, add_zero] at hrn
      exact hrn
    have hkerFc_le : finrank K (LinearMap.ker Fc) ≤ finrank K (LinearMap.ker ev) := by
      rw [← hKFc_dim, ← hKev_dim, ← hmap_dim]
      exact Submodule.finrank_mono hmap_le
    have hrkFc_ge : r₀ ≤ finrank K (LinearMap.range Fc) := by
      have hrn := Fc.finrank_range_add_finrank_ker
      rw [hdimJ] at hrn
      omega
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hFc0 : Fc = 0 := by simp [Fc, hc0]
      rw [hFc0, LinearMap.range_zero, finrank_bot] at hrkFc_ge
      omega
    exact hrkFc_ge.trans (hρ_max c hc_ne)
  -- Upper bounds on `p`: `p ≤ min (k * q) (k.choose 2 * m)`.
  have hp_upper : p ≤ min (k * q) (k.choose 2 * w.m) := by
    have h := skew_upper_bounds_general Fmaps
    rw [← hhoriz_range, hdimJ] at h
    exact h
  -- General `k ≥ 2` lower bound on `p`.
  have hp_greedy : 2 ≤ k → (k - 1) * ρ + ((k - 2) * (q - ρ) + 1) / 2 ≤ p := by
    intro hk2
    have h := skew_greedy_bound_general hk2 Fmaps ρ hρ_max hρ_att
    rw [← hhoriz_range] at h
    exact h
  -- Tangent inequality: `(w.D - w.lLeft) + p ≤ q + k * h_true`.
  have hgp_le : (w.D - w.lLeft) + p ≤ q + k * h_true := by
    let WSH : Fin k → (E.H →ₗ[K] (C → K)) := fun j => E.W ∘ₗ diagMul (S j) ∘ₗ E.H.subtype
    have hker_WSH : ∀ j : Fin k, JinH ≤ LinearMap.ker (WSH j) := by
      intro j
      rintro ⟨z, hzH⟩ ⟨v, hvV, hzv⟩
      rw [LinearMap.mem_ker]
      change E.W (diagMul (S j) z) = 0
      have hzv' : L * v = z := hzv
      rw [← hzv', hS_mul j hvV]
      exact E.prod_mem_H (huVec_U j) hvV
    let Rmaps : Fin k → (Dq →ₗ[K] (C → K)) := fun j => JinH.liftQ (WSH j) (hker_WSH j)
    have hRmaps_mkQ : ∀ (j : Fin k) (v : E.H), Rmaps j (JinH.mkQ v) = E.W (diagMul (S j) v.1) :=
      fun _ _ => rfl
    let Rall : (Fin k → Dq) →ₗ[K] (C → K) :=
      { toFun := fun ds => ∑ j : Fin k, Rmaps j (ds j)
        map_add' := fun d₁ d₂ => by simp [map_add, Finset.sum_add_distrib]
        map_smul' := fun c ds => by simp [map_smul, Finset.smul_sum] }
    have hskew_le_ker : LinearMap.range (skewMap Fmaps) ≤ LinearMap.ker Rall := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      change Rall (∑ e : Pairs k, pairSkew Fmaps e (v e)) = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro e _
      change ∑ i : Fin k, Rmaps i
        ((if i = e.1.1 then Fmaps e.1.2 (v e) else 0) +
         (if i = e.1.2 then Fmaps e.1.1 (v e) else 0)) = 0
      simp only [map_add, apply_ite (Rmaps _), map_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change Rmaps e.1.1 (JinH.mkQ (mulSJ e.1.2 (v e))) +
        Rmaps e.1.2 (JinH.mkQ (mulSJ e.1.1 (v e))) = 0
      rw [hRmaps_mkQ, hRmaps_mkQ, ← map_add]
      change E.W (diagMul (S e.1.1) (diagMul (S e.1.2) (v e).1) +
        diagMul (S e.1.2) (diagMul (S e.1.1) (v e).1)) = 0
      rw [diagMul_comm (S e.1.2) (S e.1.1), char2_mod_add_self (K := K), map_zero]
    have hRall_rk : finrank K (LinearMap.range Rall) + p ≤ k * h_true := by
      have hrn := Rall.finrank_range_add_finrank_ker
      have hdimD : finrank K (Fin k → Dq) = k * h_true := finrank_fun_fin (D := Dq) k
      have hker_ge : p ≤ finrank K (LinearMap.ker Rall) := Submodule.finrank_mono hskew_le_ker
      omega
    -- `V_L = span { T(der x₀, b_r) | r : Fin m }`, of dimension `≤ lLeft`.
    let VL : Submodule K (C → K) :=
      Submodule.span K (Set.range fun r : Fin w.m => sliceMap K T (der.vec x₀) (w.b r))
    have hVL_dim : finrank K VL ≤ w.lLeft := by
      have hx0_mem : x₀ ∈ Submodule.span K (Set.range w.a) := hx₀A
      rw [Submodule.mem_span_range_iff_exists_fun] at hx0_mem
      obtain ⟨c, hc_eq⟩ := hx0_mem
      have hrow_eq : (fun r : Fin w.m => sliceMap K T (der.vec x₀) (w.b r)) =
          (fun r : Fin w.m => ∑ i : Fin w.n, c i • tangentEntry K der T w.a w.b i r) := by
        funext r
        rw [← hc_eq, der.vec_sum, sliceMap_sum_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [der.vec_smul, sliceMap_add_left, sliceMap_smul_left, sliceMap_smul_left,
          w.vanish i r, smul_zero, zero_add]
        rfl
      unfold VL
      rw [hrow_eq]
      exact w.hlLeft c
    -- `FZ : Dq →ₗ[K] ((C → K) ⧸ VL)` induced by `v ↦ VL.mkQ (W (diagMul DZ v))`.
    let FZH : E.H →ₗ[K] ((C → K) ⧸ VL) := VL.mkQ ∘ₗ E.W ∘ₗ diagMul DZ ∘ₗ E.H.subtype
    have hker_FZH : JinH ≤ LinearMap.ker FZH := by
      rintro ⟨z, hzH⟩ ⟨v, ⟨y, hyB, rfl⟩, hzv⟩
      rw [LinearMap.mem_ker]
      change VL.mkQ (E.W (diagMul DZ z)) = 0
      have hzv' : L * E.β y = z := hzv
      rw [← hzv', hDZ_mul ⟨y, hyB, rfl⟩, ← hαx₀, E.der_α, ← E.slice_fac,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change y ∈ Submodule.span K (Set.range w.b) at hyB
      rw [Submodule.mem_span_range_iff_exists_fun] at hyB
      obtain ⟨d, rfl⟩ := hyB
      rw [map_sum]
      apply Submodule.sum_mem
      intro r _
      rw [map_smul]
      exact VL.smul_mem (d r) (Submodule.subset_span ⟨r, rfl⟩)
    let FZ : Dq →ₗ[K] ((C → K) ⧸ VL) := JinH.liftQ FZH hker_FZH
    have hFZ_mkQ : ∀ v : E.H, FZ (JinH.mkQ v) = VL.mkQ (E.W (diagMul DZ v.1)) := fun _ => rfl
    -- `ξ r = der.vec (L * β (b r)) ∈ H`!
    have hξ_mem : ∀ r : Fin w.m, der.vec (L * E.β (w.b r)) ∈ E.H := by
      intro r
      rw [H, LinearMap.mem_ker, ← E.der_W]
      have h0 : E.W (L * E.β (w.b r)) = 0 :=
        E.prod_mem_H hLU ⟨w.b r, Submodule.subset_span ⟨r, rfl⟩, rfl⟩
      rw [h0, der.vec_zero]
    let ξ : (Fin w.m → K) →ₗ[K] Dq :=
      { toFun := fun d => ∑ r : Fin w.m, d r • JinH.mkQ ⟨der.vec (L * E.β (w.b r)), hξ_mem r⟩
        map_add' := fun d₁ d₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c d => by simp [mul_smul, Finset.smul_sum] }
    let βb : (Fin w.m → K) →ₗ[K] J :=
      { toFun := fun d => ∑ r : Fin w.m, d r •
          ⟨L * E.β (w.b r), ⟨E.β (w.b r), ⟨w.b r, Submodule.subset_span ⟨r, rfl⟩, rfl⟩, rfl⟩⟩
        map_add' := fun d₁ d₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c d => by simp [mul_smul, Finset.smul_sum] }
    -- Fundamental tangent identity mod `VL`:
    have htan_mod : ∀ (j : Fin k) (r : Fin w.m),
        VL.mkQ (sliceMap K T (der.vec (xVec j)) (w.b r)) =
          VL.mkQ (Rmaps j (JinH.mkQ ⟨der.vec (L * E.β (w.b r)), hξ_mem r⟩)) +
          FZ (Fmaps j ⟨L * E.β (w.b r),
            ⟨E.β (w.b r), ⟨w.b r, Submodule.subset_span ⟨r, rfl⟩, rfl⟩, rfl⟩⟩) := by
      intro j r
      have hv_mem : E.β (w.b r) ∈ E.V := ⟨w.b r, Submodule.subset_span ⟨r, rfl⟩, rfl⟩
      have hvan_jr : sliceMap K T (xVec j) (w.b r) = 0 := by
        rw [E.slice_fac, hαxVec j]
        exact E.prod_mem_H (huVec_U j) hv_mem
      have hsym : sliceMap K T (der.vec (xVec j)) (w.b r) =
          sliceMap K T (xVec j) (der.vec (w.b r)) :=
        sliceMap_der_symm der T hvan_jr
      have h1 : Rmaps j (JinH.mkQ ⟨der.vec (L * E.β (w.b r)), hξ_mem r⟩) =
          sliceMap K T (xVec j) (der.vec (w.b r)) +
            E.W (diagMul DZ (uVec j * E.β (w.b r))) := by
        rw [hRmaps_mkQ, hS_der j hv_mem, map_add, E.der_β, ← hαxVec j, ← E.slice_fac]
      have h2 := congrArg VL.mkQ h1
      rw [map_add, ← hsym] at h2
      have h3 : VL.mkQ (E.W (diagMul DZ (uVec j * E.β (w.b r)))) =
          FZ (Fmaps j ⟨L * E.β (w.b r), ⟨E.β (w.b r), hv_mem, rfl⟩⟩) := by
        change _ = FZ (JinH.mkQ (mulSJ j ⟨L * E.β (w.b r), ⟨E.β (w.b r), hv_mem, rfl⟩⟩))
        rw [hFZ_mkQ]
        congr 3
        exact (hS_mul j hv_mem).symm
      rw [h3] at h2
      exact char2_eq_add_of_eq_add (K := K) h2
    -- Split `concatTan = map_R + map_F`.
    let concatTan : (Fin k → (Fin w.m → K)) →ₗ[K] ((C → K) ⧸ VL) :=
      { toFun := fun us =>
          VL.mkQ (∑ j : Fin k, ∑ r : Fin w.m, us j r • sliceMap K T (der.vec (xVec j)) (w.b r))
        map_add' := fun u₁ u₂ => by simp [add_smul, Finset.sum_add_distrib, map_add]
        map_smul' := fun c us => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum,
            map_smul] }
    let map_R : (Fin k → (Fin w.m → K)) →ₗ[K] ((C → K) ⧸ VL) :=
      { toFun := fun us => VL.mkQ (Rall (fun j => ξ (us j)))
        map_add' := fun u₁ u₂ => by
          simp only [Pi.add_apply, map_add]
          change VL.mkQ (Rall ((fun j => ξ (u₁ j)) + (fun j => ξ (u₂ j)))) = _
          rw [map_add, map_add]
        map_smul' := fun c us => by
          simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
          change VL.mkQ (Rall (c • fun j => ξ (us j))) = _
          rw [map_smul, map_smul] }
    let map_F : (Fin k → (Fin w.m → K)) →ₗ[K] ((C → K) ⧸ VL) :=
      { toFun := fun us => FZ (horizMap (fun j => βb (us j)))
        map_add' := fun u₁ u₂ => by
          simp only [Pi.add_apply, map_add]
          change FZ (horizMap ((fun j => βb (u₁ j)) + (fun j => βb (u₂ j)))) = _
          rw [map_add, map_add]
        map_smul' := fun c us => by
          simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
          change FZ (horizMap (c • fun j => βb (us j))) = _
          rw [map_smul, map_smul] }
    have hconcat_eq : concatTan = map_R + map_F := by
      apply LinearMap.ext
      intro us
      change VL.mkQ (∑ j : Fin k, ∑ r : Fin w.m, us j r • sliceMap K T (der.vec (xVec j)) (w.b r)) =
        VL.mkQ (Rall (fun j => ξ (us j))) + FZ (horizMap (fun j => βb (us j)))
      have hL : VL.mkQ (∑ j : Fin k, ∑ r : Fin w.m, us j r • sliceMap K T (der.vec (xVec j)) (w.b r)) =
          ∑ j : Fin k, ∑ r : Fin w.m, us j r • VL.mkQ (sliceMap K T (der.vec (xVec j)) (w.b r)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => map_smul _ _ _
      have hR : VL.mkQ (Rall (fun j => ξ (us j))) =
          ∑ j : Fin k, ∑ r : Fin w.m,
            us j r • VL.mkQ (Rmaps j (JinH.mkQ ⟨der.vec (L * E.β (w.b r)), hξ_mem r⟩)) := by
        change VL.mkQ (∑ j : Fin k, Rmaps j (∑ r : Fin w.m,
          us j r • JinH.mkQ ⟨der.vec (L * E.β (w.b r)), hξ_mem r⟩)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [map_smul, map_smul]
      have hF : FZ (horizMap (fun j => βb (us j))) =
          ∑ j : Fin k, ∑ r : Fin w.m,
            us j r • FZ (Fmaps j ⟨L * E.β (w.b r),
              ⟨E.β (w.b r), ⟨w.b r, Submodule.subset_span ⟨r, rfl⟩, rfl⟩, rfl⟩⟩) := by
        change FZ (∑ j : Fin k, Fmaps j (∑ r : Fin w.m, us j r •
          ⟨L * E.β (w.b r), ⟨E.β (w.b r), ⟨w.b r, Submodule.subset_span ⟨r, rfl⟩, rfl⟩, rfl⟩⟩)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [map_smul, map_smul]
      rw [hL, hR, hF, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← smul_add, htan_mod j r]
    -- Show `(tangentSpan K der T w.a w.b).map VL.mkQ ≤ range concatTan` and `VL ≤ tangentSpan`.
    have hVL_le_tan : VL ≤ tangentSpan K der T w.a w.b := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      dsimp only
      have hx0_mem : x₀ ∈ Submodule.span K (Set.range w.a) := hx₀A
      rw [Submodule.mem_span_range_iff_exists_fun] at hx0_mem
      obtain ⟨c, hc_eq⟩ := hx0_mem
      have heq : sliceMap K T (der.vec x₀) (w.b r) =
          ∑ i : Fin w.n, c i • tangentEntry K der T w.a w.b i r := by
        rw [← hc_eq, der.vec_sum, sliceMap_sum_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [der.vec_smul, sliceMap_add_left, sliceMap_smul_left, sliceMap_smul_left,
          w.vanish i r, smul_zero, zero_add]
        rfl
      rw [heq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨(i, r), rfl⟩)
    have htan_le_range : (tangentSpan K der T w.a w.b).map VL.mkQ ≤ LinearMap.range concatTan := by
      rw [tangentSpan, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨⟨i, r⟩, rfl⟩, rfl⟩
      -- Decompose `α (a i) ∈ U` in the basis `{L, uVec j}` and pull back via `α_inj_on_Asub`.
      have hai_U : E.α (w.a i) ∈ E.U := ⟨w.a i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
      obtain ⟨c₀, c, hα_eq⟩ := hbasis_span (E.α (w.a i)) hai_U
      have hai_eq : w.a i = c₀ • x₀ + ∑ j : Fin k, c j • xVec j := by
        apply sub_eq_zero.mp
        have hmemA : w.a i - (c₀ • x₀ + ∑ j : Fin k, c j • xVec j) ∈ E.Asub :=
          E.Asub.sub_mem (Submodule.subset_span ⟨i, rfl⟩)
            (E.Asub.add_mem (E.Asub.smul_mem c₀ hx₀A)
              (E.Asub.sum_mem fun j _ => E.Asub.smul_mem (c j) (hxVecA j)))
        apply E.α_inj_on_Asub _ hmemA
        rw [map_sub, map_add, map_smul, map_sum, hαx₀]
        simp_rw [map_smul, hαxVec]
        exact sub_eq_zero.mpr hα_eq
      -- Differentiate `a i = c₀ • x₀ + ∑ c_j • xVec j`; derivative-of-scalar terms kill `w.b r`!
      have hvan_x0 : sliceMap K T x₀ (w.b r) = 0 := by
        rw [E.slice_fac, hαx₀]
        exact E.prod_mem_H hLU ⟨w.b r, Submodule.subset_span ⟨r, rfl⟩, rfl⟩
      have hvan_xj : ∀ j : Fin k, sliceMap K T (xVec j) (w.b r) = 0 := fun j => by
        rw [E.slice_fac, hαxVec j]
        exact E.prod_mem_H (huVec_U j) ⟨w.b r, Submodule.subset_span ⟨r, rfl⟩, rfl⟩
      have htan_eq : tangentEntry K der T w.a w.b i r =
          c₀ • sliceMap K T (der.vec x₀) (w.b r) +
            ∑ j : Fin k, c j • sliceMap K T (der.vec (xVec j)) (w.b r) := by
        unfold tangentEntry
        rw [hai_eq, der.vec_add, der.vec_smul, der.vec_sum,
          sliceMap_add_left, sliceMap_add_left, sliceMap_smul_left, sliceMap_smul_left,
          hvan_x0, smul_zero, zero_add, sliceMap_sum_left]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [der.vec_smul, sliceMap_add_left, sliceMap_smul_left, sliceMap_smul_left,
          hvan_xj j, smul_zero, zero_add]
      refine ⟨fun j r' => if r' = r then c j else 0, ?_⟩
      change VL.mkQ (∑ j : Fin k, ∑ r' : Fin w.m,
        (if r' = r then c j else 0) • sliceMap K T (der.vec (xVec j)) (w.b r')) =
        VL.mkQ (tangentEntry K der T w.a w.b i r)
      rw [htan_eq, map_add]
      have h0VL : VL.mkQ (c₀ • sliceMap K T (der.vec x₀) (w.b r)) = 0 :=
        (Submodule.Quotient.mk_eq_zero VL).mpr (VL.smul_mem c₀ (Submodule.subset_span ⟨r, rfl⟩))
      rw [h0VL, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hr'; simp [hr']
      · intro h; exact (h (Finset.mem_univ r)).elim
    have htan_dim_ge : w.D - w.lLeft ≤ finrank K (LinearMap.range concatTan) := by
      have hadd := finrank_map_mkQ_add hVL_le_tan
      have hmono := Submodule.finrank_mono htan_le_range
      have hD := w.hD
      unfold tangentRank at hD
      omega
    have hmap_R_rk : finrank K (LinearMap.range map_R) ≤ finrank K (LinearMap.range Rall) := by
      have hsub : LinearMap.range map_R ≤ (LinearMap.range Rall).map VL.mkQ := by
        rintro _ ⟨us, rfl⟩
        exact ⟨Rall (fun j => ξ (us j)), ⟨fun j => ξ (us j), rfl⟩, rfl⟩
      exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
    have hmap_F_rk : finrank K (LinearMap.range map_F) ≤ q := by
      have hsub : LinearMap.range map_F ≤ (LinearMap.range horizMap).map FZ := by
        rintro _ ⟨us, rfl⟩
        exact ⟨horizMap (fun j => βb (us j)), ⟨fun j => βb (us j), rfl⟩, rfl⟩
      exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
    have hconcat_rk : finrank K (LinearMap.range concatTan) ≤
        finrank K (LinearMap.range Rall) + q := by
      rw [hconcat_eq]
      have hsub : LinearMap.range (map_R + map_F) ≤
          LinearMap.range map_R ⊔ LinearMap.range map_F := by
        rintro _ ⟨u, rfl⟩
        exact Submodule.add_mem_sup ⟨u, rfl⟩ ⟨u, rfl⟩
      exact (Submodule.finrank_mono hsub).trans
        ((finrank_sup_le _ _).trans (Nat.add_le_add hmap_R_rk hmap_F_rk))
    omega
  -- Special `k = 2` filter via standalone `skew_k2_bound`.
  have hk2_bound : k = 2 → p ≤ min w.m (2 * q) ∧ q + min 2 (w.m - p) ≤ 2 * p := by
    intro hk2
    let e2 : Fin 2 ≃ Fin k := finCongr hk2.symm
    let S2 : Fin 2 → (E.Idx → K) := fun i => S (e2 i)
    have hS2_mem : ∀ (j : Fin 2) (v : J), diagMul (S2 j) v.1 ∈ E.H := fun j v =>
      hS_J_mem_H (e2 j) v
    have hmult_S2 : ∀ v ∈ J, v ≠ 0 →
        ∀ (c₀ : K) (c : Fin 2 → K),
          diagMul (c₀ • (fun _ => (1 : K)) + ∑ j : Fin 2, c j • S2 j) v = 0 →
          c₀ = 0 ∧ ∀ j : Fin 2, c j = 0 := by
      intro v hv hvne c₀ c hkill
      let c' : Fin k → K := fun j => c (e2.symm j)
      have hsum_eq : ∑ i : Fin 2, c i • S2 i = ∑ j : Fin k, c' j • S j :=
        Fintype.sum_equiv e2 _ _ fun i => by simp [c', S2]
      rw [hsum_eq] at hkill
      obtain ⟨hc₀, hc'⟩ := hmult_J v hv hvne c₀ c' hkill
      exact ⟨hc₀, fun i => by simpa [c'] using hc' (e2 i)⟩
    have hk2_res := skew_k2_bound hJH hdimJ S2 hS2_mem hmult_S2
    -- Identify the `Fin 2` `q` and `p` with our `Fin k` `q` and `p` via `e2 : Fin 2 ≃ Fin k`.
    let F2 : Fin 2 → (J →ₗ[K] Dq) := fun i => Fmaps (e2 i)
    have hq_same : finrank K (⨆ j : Fin 2, LinearMap.range (F2 j) : Submodule K Dq) = q := by
      have hsup : (⨆ j : Fin 2, LinearMap.range (F2 j)) = LinearMap.range horizMap := by
        rw [hhoriz_range]
        apply le_antisymm
        · exact iSup_le fun j => le_iSup (fun i : Fin k => LinearMap.range (Fmaps i)) (e2 j)
        · exact iSup_le fun i => by
            have := le_iSup (fun j : Fin 2 => LinearMap.range (F2 j)) (e2.symm i)
            simpa [F2] using this
      rw [hsup]
    have hp_same : finrank K (LinearMap.range (skewMap F2)) = p := by
      -- `e2 = finCongr hk2.symm` is order-preserving, so reindexing `Fin 2 ≃ Fin k` preserves `skewMap`!
      let eD : (Fin 2 → Dq) ≃ₗ[K] (Fin k → Dq) :=
        { toFun := fun d i => d (e2.symm i)
          invFun := fun d i => d (e2 i)
          left_inv := fun d => by ext i; simp
          right_inv := fun d => by ext i; simp
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have he2_lt : ∀ {a b : Fin 2}, a < b → e2 a < e2 b := fun h => h
      let eP : Pairs 2 ≃ Pairs k :=
        { toFun := fun e => ⟨(e2 e.1.1, e2 e.1.2), he2_lt e.2⟩
          invFun := fun e => ⟨(e2.symm e.1.1, e2.symm e.1.2), e.2⟩
          left_inv := fun e => Subtype.ext (Prod.ext (e2.symm_apply_apply _) (e2.symm_apply_apply _))
          right_inv := fun e => Subtype.ext (Prod.ext (e2.apply_symm_apply _) (e2.apply_symm_apply _)) }
      have hrange : LinearMap.range (eD.toLinearMap ∘ₗ skewMap F2) = LinearMap.range (skewMap Fmaps) := by
        ext y
        constructor
        · rintro ⟨v, rfl⟩
          refine ⟨fun e => v (eP.symm e), ?_⟩
          ext i
          change (∑ e : Pairs k, pairSkew Fmaps e (v (eP.symm e))) i =
            (∑ e : Pairs 2, pairSkew F2 e (v e)) (e2.symm i)
          rw [Finset.sum_apply, Finset.sum_apply]
          symm
          refine Fintype.sum_equiv eP _ _ fun e => ?_
          have h1 : e2.symm i = e.1.1 ↔ i = e2 e.1.1 := e2.symm_apply_eq
          have h2 : e2.symm i = e.1.2 ↔ i = e2 e.1.2 := e2.symm_apply_eq
          simp [pairSkew, F2, eP, h1, h2]
        · rintro ⟨v, rfl⟩
          refine ⟨fun e => v (eP e), ?_⟩
          ext i
          change (∑ e : Pairs 2, pairSkew F2 e (v (eP e))) (e2.symm i) =
            (∑ e : Pairs k, pairSkew Fmaps e (v e)) i
          rw [Finset.sum_apply, Finset.sum_apply]
          refine Fintype.sum_equiv eP _ _ fun e => ?_
          have h1 : e2.symm i = e.1.1 ↔ i = e2 e.1.1 := e2.symm_apply_eq
          have h2 : e2.symm i = e.1.2 ↔ i = e2 e.1.2 := e2.symm_apply_eq
          simp [pairSkew, F2, eP, h1, h2]
      have heq := (Submodule.equivMapOfInjective eD.toLinearMap eD.injective
        (LinearMap.range (skewMap F2))).finrank_eq
      rw [← LinearMap.range_comp, hrange] at heq
      exact heq
    have hres : finrank K (LinearMap.range (skewMap F2)) ≤
          min w.m (2 * finrank K (⨆ j : Fin 2, LinearMap.range (F2 j) : Submodule K Dq)) ∧
        finrank K (⨆ j : Fin 2, LinearMap.range (F2 j) : Submodule K Dq) +
          min 2 (w.m - finrank K (LinearMap.range (skewMap F2))) ≤
          2 * finrank K (LinearMap.range (skewMap F2)) := hk2_res
    rwa [hq_same, hp_same] at hres
  -- For every `u ∈ U`, `finrank (L V ⊔ u V) ≤ m + ρ`.
  have hsum_bound : ∀ u ∈ E.U,
      finrank K ((E.V.map (diagMul L)) ⊔ (E.V.map (diagMul u)) : Submodule K (E.Idx → K)) ≤
        w.m + ρ := by
    intro u huU
    obtain ⟨c₀, c, rfl⟩ := hbasis_span u huU
    by_cases hc : c = 0
    · have hle : (E.V.map (diagMul L)) ⊔ (E.V.map (diagMul (c₀ • L + ∑ j : Fin k, c j • uVec j))) ≤ J := by
        refine sup_le le_rfl ?_
        rintro _ ⟨v, hvV, rfl⟩
        simp only [hc, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
        refine ⟨c₀ • v, E.V.smul_mem c₀ hvV, ?_⟩
        ext i; simp [diagMul_apply]; ring
      calc
        finrank K _ ≤ finrank K J := Submodule.finrank_mono hle
        _ = w.m := hdimJ
        _ ≤ w.m + ρ := Nat.le_add_right _ _
    · let u' : E.Idx → K := c₀ • L + ∑ j : Fin k, c j • uVec j
      let M : Submodule K (E.Idx → K) := J ⊔ (E.V.map (diagMul u'))
      have hM_le_H : M ≤ E.H := by
        refine sup_le hJH ?_
        rintro _ ⟨v, hvV, rfl⟩
        exact E.prod_mem_H huU hvV
      let MinH : Submodule K E.H := M.comap E.H.subtype
      have hdimMinH : finrank K MinH = finrank K M := by
        have hmap : MinH.map E.H.subtype = M := Submodule.map_comap_eq_of_le (by simpa using hM_le_H)
        have heq := (Submodule.equivMapOfInjective E.H.subtype Subtype.val_injective MinH).finrank_eq
        rwa [hmap] at heq
      have hJinH_le_MinH : JinH ≤ MinH := Submodule.comap_mono le_sup_left
      let Fc : J →ₗ[K] Dq := ∑ j : Fin k, c j • Fmaps j
      have hM_map : MinH.map JinH.mkQ ≤ LinearMap.range Fc := by
        rintro _ ⟨⟨z, hzH⟩, hzM, rfl⟩
        rcases Submodule.mem_sup.mp hzM with ⟨z0, hz0J, z1, ⟨v, hvV, rfl⟩, rfl⟩
        have hz0H : z0 ∈ E.H := hJH hz0J
        have hz1H : diagMul u' v ∈ E.H := E.prod_mem_H huU hvV
        have hsplit : (⟨z0 + diagMul u' v, hzH⟩ : E.H) = ⟨z0, hz0H⟩ + ⟨diagMul u' v, hz1H⟩ := rfl
        have h0 : JinH.mkQ ⟨z0, hz0H⟩ = 0 := (Submodule.Quotient.mk_eq_zero JinH).mpr hz0J
        rw [hsplit, map_add, h0, zero_add]
        refine ⟨⟨L * v, ⟨v, hvV, rfl⟩⟩, ?_⟩
        simp only [Fc, LinearMap.sum_apply, LinearMap.smul_apply]
        change ∑ j : Fin k, c j • JinH.mkQ (mulSJ j ⟨L * v, ⟨v, hvV, rfl⟩⟩) =
          JinH.mkQ ⟨diagMul u' v, hz1H⟩
        have hdiff_mem : (⟨diagMul u' v, hz1H⟩ - ∑ j : Fin k, c j • mulSJ j ⟨L * v, ⟨v, hvV, rfl⟩⟩ : E.H) ∈ JinH := by
          change diagMul u' v - (∑ j : Fin k, c j • mulSJ j ⟨L * v, ⟨v, hvV, rfl⟩⟩).1 ∈ J
          have hval : (∑ j : Fin k, c j • mulSJ j ⟨L * v, ⟨v, hvV, rfl⟩⟩).1 =
              (∑ j : Fin k, c j • uVec j) * v := by
            have hs1 : (∑ j : Fin k, c j • mulSJ j ⟨L * v, ⟨v, hvV, rfl⟩⟩).1 =
                ∑ j : Fin k, c j • diagMul (S j) (L * v) := by
              simp [mulSJ]
            rw [hs1]
            simp_rw [hS_mul _ hvV]
            ext i; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
          rw [hval]
          have hdiff_eq : diagMul u' v - (∑ j : Fin k, c j • uVec j) * v = L * (c₀ • v) := by
            ext i
            simp only [Pi.sub_apply, diagMul_apply, Pi.mul_apply, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, u', add_mul, add_sub_cancel_right]
            ring
          rw [hdiff_eq]
          exact ⟨c₀ • v, E.V.smul_mem c₀ hvV, rfl⟩
        have hmk_eq : JinH.mkQ ⟨diagMul u' v, hz1H⟩ =
            JinH.mkQ (∑ j : Fin k, c j • mulSJ j ⟨L * v, ⟨v, hvV, rfl⟩⟩) :=
          sub_eq_zero.mp (by rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero JinH).mpr hdiff_mem)
        rw [hmk_eq, map_sum]
        refine Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
      have hadd := finrank_map_mkQ_add hJinH_le_MinH
      rw [hdimJinH, hdimMinH] at hadd
      have hle_ρ : finrank K (MinH.map JinH.mkQ) ≤ ρ :=
        (Submodule.finrank_mono hM_map).trans (hρ_max c hc)
      change finrank K M ≤ w.m + ρ
      omega
  exact ⟨h_true, q, p, ρ, hdmh_le_s,
    ⟨hk_le_q, le_min hq_le_km hq_le_h, hmin_le_ρ, hρ_le_mq, hp_upper, hgp_le,
      hp_greedy, hk2_bound⟩,
    hsum_bound⟩

end EvalSetup

/-- **Part 2.1 Main Theorem (Left Orientation)**: any binary decomposition of `T` of length `≤ s`
    yields a feasible skew tuple `(h_true, q, p, ρ)` with `cRank K T + w.m + h_true ≤ s`. -/
theorem exists_feasible_left [Infinite K] {der : Char2Der K} {T : TensorF2 A B C} {s : ℕ}
    (w : GeneralWitness K der T) (hfits : Fits T s) :
    ∃ h_true q p ρ : ℕ,
      cRank K T + w.m + h_true ≤ s ∧
      Feasible w.n w.m h_true (w.D - w.lLeft) q p ρ := by
  rcases hfits with ⟨sSet, pTerm, hs_card, hT_eq⟩
  let E : EvalSetup w s := ⟨sSet, pTerm, hs_card, hT_eq⟩
  obtain ⟨L, hLU, hL_act⟩ := E.exists_nonvanishing_U
  obtain ⟨h_true, q, p, ρ, hle, hfeas, _⟩ := E.skew_for_L L hLU hL_act
  exact ⟨h_true, q, p, ρ, hle, hfeas⟩

/-- **Part 2.1 Main Theorem (Right / Transposed Orientation)**: any binary decomposition of `T`
    of length `≤ s` yields a feasible transposed skew tuple `(h_true, q, p, ρ)` with
    `cRank K T + w.n + h_true ≤ s`. -/
theorem exists_feasible_right [Infinite K] {der : Char2Der K} {T : TensorF2 A B C} {s : ℕ}
    (w : GeneralWitness K der T) (hfits : Fits T s) :
    ∃ h_true q p ρ : ℕ,
      cRank K T + w.n + h_true ≤ s ∧
      Feasible w.m w.n h_true (w.D - w.lRight) q p ρ := by
  have h := exists_feasible_left (transposeWitness w) (fits_transpose hfits)
  simpa [transposeWitness, cRank_transpose] using h

end SkewSection21

/-! ### Part 5: Moving Equivalence and Tangent Lower Bound (Sections 2.2–2.4) -/

section MovingEquivalence

/-! #### 5.1: Projective Gluing Lemmas (adapted from `Gluing.lean`) -/

section GluingHelpers
variable {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B]

/-- After clearing the varying pivot, a mismatch forces the whole coordinate hyperplane
    into the product space of the fixed mask. -/
theorem hyperplane_loss (l u : A →ₗ[K] K) (f g : A →ₗ[K] B)
    (cleared : ∀ a, l a • f a = u a • g a)
    (bad : ∃ a, l a = 0 ∧ u a ≠ 0) :
    ∀ x, l x = 0 → g x = 0 := by
  have aux (a : A) (ha : l a = 0) (hn : u a ≠ 0) : g a = 0 := by
    have q := (cleared a).symm
    rw [ha, zero_smul] at q
    exact (smul_eq_zero.mp q).resolve_left hn
  obtain ⟨a, ha, hn⟩ := bad
  intro x hx
  by_cases hu : u x = 0
  · have r := aux (x + a) (by simp [hx, ha]) (by simpa [hu] using hn)
    simpa [aux a ha hn] using r
  · exact aux x hx hu

/-- In coordinates given by `m` independent evaluations on an overlap, a diagonal map
    preserving one generic extra point (all frame coefficients nonzero) must be scalar. -/
theorem frame_scalar {ι : Type*} [Fintype ι] (g : (ι → K) →ₗ[K] (ι → K))
    (d w : ι → K) (c : K) (diag : ∀ x i, g x i = d i * x i)
    (nonzero : ∀ i, w i ≠ 0)
    (last : ∀ x, ∑ i, w i * g x i = c * ∑ i, w i * x i) :
    ∀ x, g x = c • x := by
  intro x
  funext i
  have hi := last (fun j => if i = j then 1 else 0)
  simp [diag, Finset.sum_ite_eq, mul_ite, mul_comm c] at hi
  rw [diag]
  change d i * x i = c * x i
  congr 1
  apply mul_left_cancel₀ (nonzero i)
  simpa [mul_comm] using hi

/-- If all active coordinates agree projectively, the isomorphism acts by diagonal scaling. -/
theorem coordinate_scaling {I : Type*} (P : A →ₗ[K] B)
    (u : A →ₗ[K] (I → K)) (v : B →ₗ[K] (I → K))
    (agree : ∀ i, ∃ d : K, d ≠ 0 ∧ ∀ x, v (P x) i = d * u x i) :
    ∃ z : I → K, (∀ i, z i ≠ 0) ∧ ∀ x, v (P x) = z * u x := by
  choose z hz he using agree
  exact ⟨z, hz, fun x => funext (fun i => he i x)⟩

end GluingHelpers

/-- Helper: `r` vectors whose span has dimension `r` are linearly independent; conversely
    linearly dependent `r` vectors span dimension `< r`. -/
private lemma finrank_span_lt_of_not_linearIndependent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {r : ℕ} (v : Fin r → V)
    (hdep : ¬ LinearIndependent K v) :
    finrank K (Submodule.span K (Set.range v)) < r := by
  let f : (Fin r → K) →ₗ[K] V :=
    { toFun := fun c => ∑ j : Fin r, c j • v j
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun s c => by simp [mul_smul, Finset.smul_sum] }
  have hrange : LinearMap.range f = Submodule.span K (Set.range v) := by
    ext x
    rw [Submodule.mem_span_range_iff_exists_fun]
    rfl
  have hrn := f.finrank_range_add_finrank_ker
  rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hker_ne : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    apply hdep
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : c ∈ LinearMap.ker f := hc
    rw [hbot] at hmem
    exact fun j => congrFun hmem j
  have hker_pos : 0 < finrank K (LinearMap.ker f) := by
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have h1 : 1 = finrank K (Submodule.span K ({c} : Set (Fin r → K))) :=
      (finrank_span_singleton hc_ne).symm
    have hle : Submodule.span K ({c} : Set (Fin r → K)) ≤ LinearMap.ker f :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc_mem)
    have hmono := Submodule.finrank_mono hle
    omega
  omega

/-! #### 5.2: Active-Coordinate Context and Section 2.2 (Reciprocal Bases & Perturbation) -/

/-- Active-coordinate subspaces `U, V ≤ (Ω → K)` of equal dimension `m ≥ 4` satisfying
    no-zero-divisors and `< 2m` generic sum-dimension on both sides. -/
structure ActiveCtx (K : Type) [Field K] [CharP K 2] [Infinite K]
    (Ω : Type) [Fintype Ω] (m : ℕ) where
  hm : 4 ≤ m
  U : Submodule K (Ω → K)
  V : Submodule K (Ω → K)
  hdimU : finrank K U = m
  hdimV : finrank K V = m
  hno_zd : ∀ u ∈ U, ∀ v ∈ V, u * v = 0 → u = 0 ∨ v = 0
  hactU : ∀ i : Ω, ∃ u ∈ U, u i ≠ 0
  hactV : ∀ i : Ω, ∃ v ∈ V, v i ≠ 0
  hleft_gen : ∀ L ∈ U, (∀ i : Ω, L i ≠ 0) → ∀ u ∈ U,
    finrank K ((V.map (diagMul L)) ⊔ (V.map (diagMul u)) : Submodule K (Ω → K)) < 2 * m
  hright_gen : ∀ L ∈ V, (∀ i : Ω, L i ≠ 0) → ∀ v ∈ V,
    finrank K ((U.map (diagMul L)) ⊔ (U.map (diagMul v)) : Submodule K (Ω → K)) < 2 * m

namespace ActiveCtx
variable {K : Type} [Field K] [CharP K 2] [Infinite K]
variable {Ω : Type} [Fintype Ω] {m : ℕ}

/-- Swap `U` and `V` in an `ActiveCtx`. -/
def swap (C : ActiveCtx K Ω m) : ActiveCtx K Ω m where
  hm := C.hm
  U := C.V
  V := C.U
  hdimU := C.hdimV
  hdimV := C.hdimU
  hno_zd := fun v hv u hu h0 => (C.hno_zd u hu v hv (by rwa [mul_comm])).symm
  hactU := C.hactV
  hactV := C.hactU
  hleft_gen := C.hright_gen
  hright_gen := C.hleft_gen

lemma exists_nonvanishing_U (C : ActiveCtx K Ω m) :
    ∃ L ∈ C.U, ∀ i : Ω, L i ≠ 0 := by
  let hyp : Ω → Submodule K C.U := fun i =>
    LinearMap.ker ((LinearMap.proj i).comp C.U.subtype)
  have hprop : ∀ i ∈ (Finset.univ : Finset Ω), hyp i ≠ ⊤ := by
    intro i _ htop
    obtain ⟨u, huU, hui⟩ := C.hactU i
    have hmem : (⟨u, huU⟩ : C.U) ∈ hyp i := by rw [htop]; trivial
    exact hui hmem
  obtain ⟨⟨L, hLU⟩, hL⟩ := exists_notMem_biUnion_proper_subspaces Finset.univ hyp hprop
  exact ⟨L, hLU, fun i h0 => hL i (Finset.mem_univ i) h0⟩

/-- `finrank (V.map (diagMul u)) = m` for any nonzero `u ∈ U`. -/
lemma finrank_mul_V (C : ActiveCtx K Ω m) {u : Ω → K} (huU : u ∈ C.U) (hune : u ≠ 0) :
    finrank K (C.V.map (diagMul u) : Submodule K (Ω → K)) = m := by
  let f : C.V →ₗ[K] (Ω → K) := (diagMul u).domRestrict C.V
  have hinj : Function.Injective f := by
    intro v₁ v₂ h
    apply Subtype.ext
    apply sub_eq_zero.mp
    have h0 : u * (v₁.1 - v₂.1) = 0 := by
      change diagMul u (v₁.1 - v₂.1) = 0
      rw [map_sub]; exact sub_eq_zero.mpr h
    exact (C.hno_zd u huU (v₁.1 - v₂.1) (C.V.sub_mem v₁.2 v₂.2) h0).resolve_left hune
  have hrange : LinearMap.range f = C.V.map (diagMul u) := by
    ext z; simp [f, Submodule.mem_map]
  have hrn := f.finrank_range_add_finrank_ker
  rw [hrange, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, C.hdimV] at hrn
  exact hrn

/-- **Polynomial Continuation (Section 2.2)**: for ALL `u, g ∈ U` (not just nonvanishing ones),
    `finrank (u V ⊔ g V) < 2 * m`. -/
theorem sum_dim_lt_two_m (C : ActiveCtx K Ω m) {u g : Ω → K} (huU : u ∈ C.U) (hgU : g ∈ C.U) :
    finrank K ((C.V.map (diagMul u)) ⊔ (C.V.map (diagMul g)) : Submodule K (Ω → K)) < 2 * m := by
  obtain ⟨L, hLU, hL_nz⟩ := C.exists_nonvanishing_U
  obtain ⟨bV⟩ : Nonempty (Module.Basis (Fin m) K C.V) :=
    ⟨finBasisOfDim (K := K) (V := C.V) C.hdimV⟩
  let cols : (Ω → K) → Fin (m + m) → (Ω → K) := fun x c =>
    if h : c.1 < m then x * (bV ⟨c.1, h⟩).1 else g * (bV ⟨c.1 - m, by omega⟩).1
  have hspan_cols : ∀ x : Ω → K,
      Submodule.span K (Set.range (cols x)) = (C.V.map (diagMul x)) ⊔ (C.V.map (diagMul g)) := by
    intro x
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      dsimp only [cols]
      split_ifs with h
      · exact Submodule.mem_sup_left ⟨(bV ⟨c.1, h⟩).1, (bV ⟨c.1, h⟩).2, rfl⟩
      · exact Submodule.mem_sup_right ⟨(bV ⟨c.1 - m, by omega⟩).1, (bV ⟨c.1 - m, by omega⟩).2, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨v, hvV, rfl⟩
        have hrepr : (⟨v, hvV⟩ : C.V) = ∑ j : Fin m, bV.repr ⟨v, hvV⟩ j • bV j :=
          (bV.sum_repr ⟨v, hvV⟩).symm
        have hv_eq : v = ∑ j : Fin m, bV.repr ⟨v, hvV⟩ j • (bV j).1 := by
          have := congrArg Subtype.val hrepr
          rw [Submodule.coe_sum] at this
          simpa using this
        rw [hv_eq, map_sum]
        apply Submodule.sum_mem
        intro j _
        rw [map_smul]
        apply Submodule.smul_mem
        have hmem : diagMul x (bV j).1 = cols x ⟨j.1, by omega⟩ := by
          ext i; simp [cols, j.2, diagMul_apply]
        rw [hmem]
        exact Submodule.subset_span ⟨⟨j.1, by omega⟩, rfl⟩
      · rintro _ ⟨v, hvV, rfl⟩
        have hrepr : (⟨v, hvV⟩ : C.V) = ∑ j : Fin m, bV.repr ⟨v, hvV⟩ j • bV j :=
          (bV.sum_repr ⟨v, hvV⟩).symm
        have hv_eq : v = ∑ j : Fin m, bV.repr ⟨v, hvV⟩ j • (bV j).1 := by
          have := congrArg Subtype.val hrepr
          rw [Submodule.coe_sum] at this
          simpa using this
        rw [hv_eq, map_sum]
        apply Submodule.sum_mem
        intro j _
        rw [map_smul]
        apply Submodule.smul_mem
        have hmem : diagMul g (bV j).1 = cols x ⟨m + j.1, by omega⟩ := by
          have hnot : ¬ (m + j.1 < m) := by omega
          have hsub : m + j.1 - m = j.1 := by omega
          ext i; simp [cols, hnot, hsub, diagMul_apply]
        rw [hmem]
        exact Submodule.subset_span ⟨⟨m + j.1, by omega⟩, rfl⟩
  have hdep_u : ¬ LinearIndependent K (cols u) := by
    rw [not_linearIndependent_iff_all_minors_zero]
    intro idx
    let Mpoly : Matrix (Fin (m + m)) (Fin (m + m)) K[X] :=
      Matrix.of fun r c =>
        if h : c.1 < m then
          (Polynomial.C (u (idx r)) + Polynomial.X * Polynomial.C (L (idx r))) *
            Polynomial.C ((bV ⟨c.1, h⟩).1 (idx r))
        else
          Polynomial.C (g (idx r)) * Polynomial.C ((bV ⟨c.1 - m, by omega⟩).1 (idx r))
    have hmap_eval : ∀ t : K,
        Mpoly.map (Polynomial.evalRingHom t) =
          Matrix.of fun r c => cols (u + t • L) c (idx r) := by
      intro t
      ext r c
      simp only [Matrix.map_apply, Mpoly, Matrix.of_apply, cols]
      split_ifs with h
      · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, Pi.mul_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
      · simp [Polynomial.evalRingHom]
    let bad : Finset K := Finset.univ.image (fun i : Ω => u i / L i)
    have hdet_zero : Mpoly.det = 0 := by
      apply poly_eq_zero_of_cofinite_roots Mpoly.det bad
      intro t ht
      have hnz : ∀ i : Ω, (u + t • L) i ≠ 0 := by
        intro i h0
        apply ht
        rw [Finset.mem_image]
        refine ⟨i, Finset.mem_univ i, ?_⟩
        have h1 : u i + t * L i = 0 := h0
        have h2 : u i = t * L i := by
          have := char2_eq_add_of_eq_add (K := K) h1.symm
          simpa using this
        rw [h2, mul_div_cancel_right₀ _ (hL_nz i)]
      have hlt := C.hleft_gen (u + t • L) (C.U.add_mem huU (C.U.smul_mem t hLU)) hnz g hgU
      have hdep_t : ¬ LinearIndependent K (cols (u + t • L)) := by
        intro hind
        have hdim : finrank K (Submodule.span K (Set.range (cols (u + t • L)))) = m + m := by
          rw [finrank_span_eq_card hind, Fintype.card_fin]
        rw [hspan_cols] at hdim
        omega
      have hminor0 := (not_linearIndependent_iff_all_minors_zero (cols (u + t • L))).mp hdep_t idx
      have heval : Mpoly.det.eval t = (Mpoly.map (Polynomial.evalRingHom t)).det :=
        RingHom.map_det (Polynomial.evalRingHom t) Mpoly
      rw [heval, hmap_eval t]
      exact hminor0
    have heval0 : Mpoly.det.eval 0 = (Mpoly.map (Polynomial.evalRingHom 0)).det :=
      RingHom.map_det (Polynomial.evalRingHom 0) Mpoly
    rw [hdet_zero, Polynomial.eval_zero, hmap_eval 0, zero_smul, add_zero] at heval0
    exact heval0.symm
  rw [← hspan_cols u]
  have hlt := finrank_span_lt_of_not_linearIndependent (cols u) hdep_u
  omega

/-- Non-trivial intersection `u V ⊓ g V ≠ ⊥` for all nonzero `u, g ∈ U`. -/
lemma inter_ne_bot (C : ActiveCtx K Ω m) {u g : Ω → K}
    (huU : u ∈ C.U) (hgU : g ∈ C.U) (hune : u ≠ 0) (hgne : g ≠ 0) :
    (C.V.map (diagMul u)) ⊓ (C.V.map (diagMul g)) ≠ ⊥ := by
  intro hbot
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq (C.V.map (diagMul u)) (C.V.map (diagMul g))
  have hlt := C.sum_dim_lt_two_m huU hgU
  rw [hbot, finrank_bot, add_zero, C.finrank_mul_V huU hune, C.finrank_mul_V hgU hgne] at hgr
  omega

/-- Coordinate evaluation map `S →ₗ[K] (Fin m → K)` at an `m`-tuple of active coordinates. -/
def evalAt (S : Submodule K (Ω → K)) (idx : Fin m → Ω) : S →ₗ[K] (Fin m → K) where
  toFun v t := v.1 (idx t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `idx : Fin m → Ω` is an evaluation basis for `S` if `evalAt S idx` is bijective. -/
def IsEvalBasis (S : Submodule K (Ω → K)) (idx : Fin m → Ω) : Prop :=
  Function.Bijective (evalAt S idx)

/-- **Reciprocal `m`-Position Bases (Section 2.2)**:
    `idx` is an evaluation basis for `V` iff it is an evaluation basis for `U`. -/
theorem reciprocal_basis (C : ActiveCtx K Ω m) (idx : Fin m → Ω) :
    IsEvalBasis C.V idx ↔ IsEvalBasis C.U idx := by
  have hdir : ∀ (C' : ActiveCtx K Ω m), IsEvalBasis C'.V idx → IsEvalBasis C'.U idx := by
    intro C' hV
    have hinj : Function.Injective (evalAt C'.U idx) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu_ker
      by_contra hune
      have hu_val_ne : u.1 ≠ 0 := fun h => hune (Subtype.ext h)
      obtain ⟨L, hLU, hL_nz⟩ := C'.exists_nonvanishing_U
      have hL_ne : L ≠ 0 := by
        intro h0
        have hact : Nonempty Ω := by
          by_contra hne; rw [not_nonempty_iff] at hne
          have hV0 : C'.V = ⊥ := by rw [eq_bot_iff]; intro v _; ext i; exact hne.elim i
          have hd := C'.hdimV; rw [hV0, finrank_bot] at hd; have := C'.hm; omega
        exact hL_nz hact.some (congrFun h0 hact.some)
      have hinter := C'.inter_ne_bot hLU u.2 hL_ne hu_val_ne
      obtain ⟨w, ⟨⟨v, hvV, hLv⟩, ⟨v', hv'V, huv'⟩⟩, hw_ne⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot hinter
      have hv_zero_idx : evalAt C'.V idx ⟨v, hvV⟩ = 0 := by
        ext t
        have hu_t : u.1 (idx t) = 0 := congrFun (LinearMap.mem_ker.mp hu_ker) t
        have heq_t : L (idx t) * v (idx t) = u.1 (idx t) * v' (idx t) := by
          have h1 : diagMul L v (idx t) = w (idx t) := congrFun hLv (idx t)
          have h2 : diagMul u.1 v' (idx t) = w (idx t) := congrFun huv' (idx t)
          exact h1.trans h2.symm
        rw [hu_t, zero_mul] at heq_t
        exact (mul_eq_zero.mp heq_t).resolve_left (hL_nz (idx t))
      have hv0 : (⟨v, hvV⟩ : C'.V) = 0 := hV.1 (hv_zero_idx.trans (map_zero _).symm)
      have hv_val0 : v = 0 := congrArg Subtype.val hv0
      rw [hv_val0, map_zero] at hLv
      exact hw_ne hLv.symm
    have hdim_eq : finrank K C'.U = finrank K (Fin m → K) := by
      rw [C'.hdimU, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq |>.mp hinj⟩
  exact ⟨hdir C, hdir C.swap⟩

/-- Existence of a common `m`-position evaluation basis for `U` and `V`. -/
lemma exists_common_basis (C : ActiveCtx K Ω m) :
    ∃ idx : Fin m → Ω, IsEvalBasis C.U idx ∧ IsEvalBasis C.V idx := by
  obtain ⟨idx, hsurj⟩ := exists_surj_coords C.U m (le_of_eq C.hdimU.symm)
  have hdim_eq : finrank K C.U = finrank K (Fin m → K) := by
    rw [C.hdimU, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hU : IsEvalBasis C.U idx :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr hsurj, hsurj⟩
  exact ⟨idx, hU, (C.reciprocal_basis idx).mpr hU⟩

/-- Dual basis vector in `S` for coordinate `t` of an evaluation basis `idx`. -/
def dualVec {S : Submodule K (Ω → K)} {idx : Fin m → Ω} (hB : IsEvalBasis S idx) (t : Fin m) :
    S :=
  (LinearEquiv.ofBijective (evalAt S idx) hB).symm (Pi.single t 1)

omit [CharP K 2] [Infinite K] [Fintype Ω] in
lemma dualVec_apply {S : Submodule K (Ω → K)} {idx : Fin m → Ω} (hB : IsEvalBasis S idx)
    (t s : Fin m) :
    (dualVec hB t).1 (idx s) = if s = t then 1 else 0 := by
  have h := (LinearEquiv.ofBijective (evalAt S idx) hB).apply_symm_apply (Pi.single t 1)
  have hs := congrFun h s
  change (dualVec hB t).1 (idx s) = Pi.single (M := fun _ => K) t (1 : K) s at hs
  rw [hs, Pi.single_apply, eq_comm]

omit [CharP K 2] [Infinite K] [Fintype Ω] in
lemma dualVec_repr {S : Submodule K (Ω → K)} {idx : Fin m → Ω} (hB : IsEvalBasis S idx)
    (v : S) :
    v.1 = ∑ t : Fin m, v.1 (idx t) • (dualVec hB t).1 := by
  have hS : v = ∑ t : Fin m, v.1 (idx t) • dualVec hB t := by
    apply hB.1
    ext s
    change v.1 (idx s) = (∑ t : Fin m, v.1 (idx t) • dualVec hB t).1 (idx s)
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, dualVec_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hv := congrArg Subtype.val hS
  rw [Submodule.coe_sum] at hv
  simpa using hv

omit [CharP K 2] [Infinite K] [Fintype Ω] in
lemma dualVec_ne_zero {S : Submodule K (Ω → K)} {idx : Fin m → Ω} (hB : IsEvalBasis S idx)
    (t : Fin m) : (dualVec hB t).1 ≠ 0 := by
  intro h0
  have ht := dualVec_apply hB t t
  rw [h0, Pi.zero_apply] at ht
  simp at ht

/-- Extend any active zero `b` of `h = dualVec hU 0` inside the zero set of `h` to a common
    basis `idx'` with `idx' 0 = idx 0`, `idx' 1 = b`, and `h (idx' t) = 0` for all `t ≠ 0`. -/
theorem exists_common_basis_with_zero (C : ActiveCtx K Ω m)
    (idx : Fin m → Ω) (hU : IsEvalBasis C.U idx) (b : Ω)
    (hb0 : (dualVec hU ⟨0, by have := C.hm; omega⟩).1 b = 0) :
    ∃ idx' : Fin m → Ω,
      IsEvalBasis C.U idx' ∧ IsEvalBasis C.V idx' ∧
      idx' ⟨0, by have := C.hm; omega⟩ = idx ⟨0, by have := C.hm; omega⟩ ∧
      idx' ⟨1, by have := C.hm; omega⟩ = b ∧
      ∀ t : Fin m, t.1 ≠ 0 → (dualVec hU ⟨0, by have := C.hm; omega⟩).1 (idx' t) = 0 := by
  have hm4 : 4 ≤ m := C.hm
  let z0 : Fin m := ⟨0, by omega⟩
  let h : C.U := dualVec hU z0
  -- Build `r` coordinates in `{ i | h.1 i = 0 }` (starting at `b`) with surjective evaluation on `U`.
  have hbuild : ∀ (r : ℕ) (_ : 1 ≤ r), r ≤ m - 1 →
      ∃ pts : Fin r → Ω,
        pts ⟨0, by omega⟩ = b ∧
        (∀ t : Fin r, h.1 (pts t) = 0) ∧
        Function.Surjective ({ toFun := fun (u : C.U) (t : Fin r) => u.1 (pts t)
                               map_add' := fun _ _ => rfl
                               map_smul' := fun _ _ => rfl } : C.U →ₗ[K] (Fin r → K)) := by
    intro r hr1 hrm
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨fun _ => b, rfl, fun _ => hb0, ?_⟩
        intro y
        obtain ⟨u, huU, hub⟩ := C.hactU b
        refine ⟨(y ⟨0, by omega⟩ * (u b)⁻¹) • ⟨u, huU⟩, ?_⟩
        ext t
        have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by have := t.2; omega)
        subst ht0
        change (y ⟨0, by omega⟩ * (u b)⁻¹) * u b = y ⟨0, by omega⟩
        rw [mul_assoc, inv_mul_cancel₀ hub, mul_one]
      · obtain ⟨pts, hpts0, hpts_h, hsurj⟩ := ih (by omega) (by omega)
        let ev : C.U →ₗ[K] (Fin r → K) :=
          { toFun := fun u t => u.1 (pts t)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hker_dim : finrank K (LinearMap.ker ev) + r = m := by
          have hrn := ev.finrank_range_add_finrank_ker
          have hr : finrank K (LinearMap.range ev) = r := by
            rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
              Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
          rw [hr, C.hdimU] at hrn
          omega
        -- `dim (ker ev) = m - r ≥ 2 > 1 = dim (K • h)`, so there is `w ∈ ker ev` not in `K • h`.
        have hh_ker : h ∈ LinearMap.ker ev := by
          rw [LinearMap.mem_ker]; ext t; exact hpts_h t
        have hne_span : LinearMap.ker ev ≠ Submodule.span K ({h} : Set C.U) := by
          intro hEq
          have hh_ne : h ≠ 0 := fun h0 => dualVec_ne_zero hU z0 (congrArg Subtype.val h0)
          have h1 : finrank K (Submodule.span K ({h} : Set C.U)) = 1 :=
            finrank_span_singleton hh_ne
          rw [hEq, h1] at hker_dim
          omega
        have hex_w : ∃ w ∈ LinearMap.ker ev, w ∉ Submodule.span K ({h} : Set C.U) := by
          by_contra hall; push Not at hall
          apply hne_span
          apply le_antisymm hall
          exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hh_ker)
        obtain ⟨w, hw_ker, hw_not⟩ := hex_w
        let w' : C.U := w - w.1 (idx z0) • h
        have hw'_ker : w' ∈ LinearMap.ker ev :=
          (LinearMap.ker ev).sub_mem hw_ker ((LinearMap.ker ev).smul_mem _ hh_ker)
        have hw'_ne : w' ≠ 0 := by
          intro h0
          apply hw_not
          have hw_eq : w = w.1 (idx z0) • h := sub_eq_zero.mp h0
          rw [hw_eq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        have hw'_z0 : w'.1 (idx z0) = 0 := by
          change w.1 (idx z0) - w.1 (idx z0) * h.1 (idx z0) = 0
          have hhz0 : h.1 (idx z0) = 1 := by simpa [h] using dualVec_apply hU z0 z0
          rw [hhz0, mul_one, sub_self]
        -- Since `evalAt C.U idx` is injective and `w' ≠ 0`, `w'` is nonzero at some `idx t₀` (`t₀ ≠ 0`).
        have hex_t : ∃ t₀ : Fin m, w'.1 (idx t₀) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hw'_ne (hU.1 (funext hall))
        obtain ⟨t₀, ht₀⟩ := hex_t
        have ht₀_ne : t₀ ≠ z0 := fun hEq => ht₀ (hEq ▸ hw'_z0)
        have hh_t0 : h.1 (idx t₀) = 0 := by
          have := dualVec_apply hU z0 t₀
          simpa [h, ht₀_ne] using this
        refine ⟨Fin.snoc (α := fun _ => Ω) pts (idx t₀), ?_, ?_, ?_⟩
        · have hcast : (⟨0, by omega⟩ : Fin (r + 1)) = (⟨0, by omega⟩ : Fin r).castSucc := rfl
          rw [hcast, Fin.snoc_castSucc, hpts0]
        · intro t
          refine Fin.lastCases ?_ ?_ t
          · rw [Fin.snoc_last]; exact hh_t0
          · intro j; rw [Fin.snoc_castSucc]; exact hpts_h j
        · intro y
          obtain ⟨u, hu⟩ := hsurj (fun j : Fin r => y j.castSucc)
          let α : K := (y (Fin.last r) - u.1 (idx t₀)) * (w'.1 (idx t₀))⁻¹
          refine ⟨u + α • w', ?_⟩
          ext t
          refine Fin.lastCases ?_ ?_ t
          · change u.1 (Fin.snoc (α := fun _ => Ω) pts (idx t₀) (Fin.last r)) +
              α * w'.1 (Fin.snoc (α := fun _ => Ω) pts (idx t₀) (Fin.last r)) = y (Fin.last r)
            rw [Fin.snoc_last]
            dsimp only [α]
            rw [mul_assoc, inv_mul_cancel₀ ht₀, mul_one, add_sub_cancel]
          · intro j
            have huj : u.1 (pts j) = y j.castSucc := congrFun hu j
            have hwj : w'.1 (pts j) = 0 := congrFun (LinearMap.mem_ker.mp hw'_ker) j
            change u.1 (Fin.snoc (α := fun _ => Ω) pts (idx t₀) j.castSucc) +
              α * w'.1 (Fin.snoc (α := fun _ => Ω) pts (idx t₀) j.castSucc) = y j.castSucc
            rw [Fin.snoc_castSucc, huj, hwj, mul_zero, add_zero]
  obtain ⟨pts, hpts0, hpts_h, hsurj_pts⟩ := hbuild (m - 1) (by omega) le_rfl
  let idx' : Fin m → Ω := fun t =>
    if ht : t.1 = 0 then idx z0 else pts ⟨t.1 - 1, by omega⟩
  have hU' : IsEvalBasis C.U idx' := by
    have hinj : Function.Injective (evalAt C.U idx') := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu_ker
      let ev : C.U →ₗ[K] (Fin (m - 1) → K) :=
        { toFun := fun v s => v.1 (pts s)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hker_dim : finrank K (LinearMap.ker ev) = 1 := by
        have hrn := ev.finrank_range_add_finrank_ker
        have hr : finrank K (LinearMap.range ev) = m - 1 := by
          rw [LinearMap.range_eq_top.mpr hsurj_pts, finrank_top,
            Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        rw [hr, C.hdimU] at hrn
        omega
      have hh_ker : h ∈ LinearMap.ker ev := by rw [LinearMap.mem_ker]; ext s; exact hpts_h s
      have hh_ne : h ≠ 0 := fun h0 => dualVec_ne_zero hU z0 (congrArg Subtype.val h0)
      have hker_eq : LinearMap.ker ev = Submodule.span K ({h} : Set C.U) :=
        (Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hh_ker))
          (by rw [finrank_span_singleton hh_ne, hker_dim])).symm
      have hu_ev : u ∈ LinearMap.ker ev := by
        rw [LinearMap.mem_ker]
        ext s
        change u.1 (pts s) = 0
        have h1 := congrFun (LinearMap.mem_ker.mp hu_ker) ⟨s.1 + 1, by omega⟩
        simpa [evalAt, idx'] using h1
      rw [hker_eq, Submodule.mem_span_singleton] at hu_ev
      obtain ⟨c, rfl⟩ := hu_ev
      have hu0 := congrFun (LinearMap.mem_ker.mp hu_ker) z0
      have hhz0 : h.1 (idx z0) = 1 := by simpa [h] using dualVec_apply hU z0 z0
      simp only [evalAt, idx', z0, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte, SetLike.val_smul,
        Pi.smul_apply, smul_eq_mul, hhz0, mul_one, Pi.zero_apply] at hu0
      rw [hu0, zero_smul]
    have hdim_eq : finrank K C.U = finrank K (Fin m → K) := by
      rw [C.hdimU, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩
  refine ⟨idx', hU', (C.reciprocal_basis idx').mpr hU', ?_, ?_, ?_⟩
  · simp [idx', z0]
  · simp [idx', hpts0]
  · intro t ht
    simp only [idx', ht, ↓reduceDIte]
    exact hpts_h ⟨t.1 - 1, by omega⟩

/-- **Dual-Basis Isomorphism `P_h` (Section 2.2)**:
    For any common basis `idx` with `h = dualVec hU 0`, `v_h = dualVec hV 0`, there exists a unique
    linear isomorphism `P_h : U ≃ₗ[K] V` with `h * P_h g = g * v_h`, matching zero sets
    `h i = 0 ↔ v_h i = 0`, and projective agreement on `{ i | h i ≠ 0 }`. -/
theorem dual_iso (C : ActiveCtx K Ω m) (idx : Fin m → Ω)
    (hU : IsEvalBasis C.U idx) (hV : IsEvalBasis C.V idx) (t₀ : Fin m) :
    let h := (dualVec hU t₀).1
    let vh := (dualVec hV t₀).1
    ∃ P : C.U ≃ₗ[K] C.V,
      (∀ g : C.U, h * (P g).1 = g.1 * vh) ∧
      (∀ i : Ω, h i = 0 ↔ vh i = 0) ∧
      (∀ i : Ω, h i ≠ 0 → ∀ g : C.U, (P g).1 i = (vh i / h i) * g.1 i) := by
  intro h vh
  have hhU : h ∈ C.U := (dualVec hU t₀).2
  have hvhV : vh ∈ C.V := (dualVec hV t₀).2
  have hh_ne : h ≠ 0 := dualVec_ne_zero hU t₀
  have hvh_ne : vh ≠ 0 := dualVec_ne_zero hV t₀
  -- Step 1: Subspace `M = { g ∈ U | g * vh ∈ h * V }` contains every `g` nonvanishing at `idx t` (`t ≠ t₀`).
  let M : Submodule K C.U :=
    { carrier := { g | g.1 * vh ∈ C.V.map (diagMul h) }
      zero_mem' := ⟨0, C.V.zero_mem, by simp⟩
      add_mem' := fun {a b} h1 h2 => by
        change (a.1 + b.1) * vh ∈ C.V.map (diagMul h)
        rw [add_mul]
        exact (C.V.map (diagMul h)).add_mem h1 h2
      smul_mem' := fun c {a} hg => by
        change (c • a.1) * vh ∈ C.V.map (diagMul h)
        rw [smul_mul_assoc]
        exact (C.V.map (diagMul h)).smul_mem c hg }
  let others : Finset (Fin m) := Finset.univ.erase t₀
  let hyp : Fin m → Submodule K C.U := fun t =>
    LinearMap.ker ((LinearMap.proj (idx t)).comp C.U.subtype)
  have hprop : ∀ t ∈ others, hyp t ≠ ⊤ := by
    intro t _ htop
    have hmem : dualVec hU t ∈ hyp t := by rw [htop]; trivial
    have h1 : (dualVec hU t).1 (idx t) = 1 := by simpa using dualVec_apply hU t t
    have h0 : (dualVec hU t).1 (idx t) = 0 := hmem
    exact one_ne_zero (h1.symm.trans h0)
  have hM_top : M = ⊤ := by
    apply subspace_eq_top_of_avoiding_subspaces others hyp hprop M
    intro g hg
    have hg_ne : g.1 ≠ 0 := by
      have hm4 := C.hm
      have hex : ∃ t : Fin m, t ≠ t₀ := by
        by_cases ht0 : t₀.1 = 0
        · exact ⟨⟨1, by omega⟩, fun hEq => by have h' : (1 : ℕ) = t₀.1 := congrArg Fin.val hEq; omega⟩
        · exact ⟨⟨0, by omega⟩, fun hEq => by have h' : (0 : ℕ) = t₀.1 := congrArg Fin.val hEq; omega⟩
      obtain ⟨t, ht⟩ := hex
      have hgt : g.1 (idx t) ≠ 0 := hg t (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩)
      exact fun h0 => hgt (congrFun h0 (idx t))
    obtain ⟨w, ⟨⟨v, hvV, hhv⟩, ⟨v', hv'V, hgv'⟩⟩, hw_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (C.inter_ne_bot hhU g.2 hh_ne hg_ne)
    -- Evaluate `h * v = g * v'` at `idx t` for all `t ≠ t₀`: forces `v' (idx t) = 0`.
    have hv'_zero : ∀ t : Fin m, t ≠ t₀ → v' (idx t) = 0 := by
      intro t ht
      have hgt : g.1 (idx t) ≠ 0 := hg t (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩)
      have hht : h (idx t) = 0 := by simpa [h, ht] using dualVec_apply hU t₀ t
      have heq_t : h (idx t) * v (idx t) = g.1 (idx t) * v' (idx t) :=
        (congrFun hhv (idx t)).trans (congrFun hgv' (idx t)).symm
      rw [hht, zero_mul] at heq_t
      exact (mul_eq_zero.mp heq_t.symm).resolve_left hgt
    have hv'_eq : v' = v' (idx t₀) • vh := by
      have hr : v' = ∑ t : Fin m, v' (idx t) • (dualVec hV t).1 := dualVec_repr hV ⟨v', hv'V⟩
      conv_lhs => rw [hr]
      rw [Finset.sum_eq_single t₀]
      · intro t _ ht; simp [hv'_zero t ht]
      · intro hnot; exact (hnot (Finset.mem_univ t₀)).elim
    have hc_ne : v' (idx t₀) ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hv'_eq
      rw [hv'_eq, map_zero] at hgv'
      exact hw_ne hgv'.symm
    refine ⟨(v' (idx t₀))⁻¹ • v, C.V.smul_mem _ hvV, ?_⟩
    have hmul : h * v = g.1 * (v' (idx t₀) • vh) := by
      rw [← hv'_eq]
      exact hhv.trans hgv'.symm
    change h * ((v' (idx t₀))⁻¹ • v) = g.1 * vh
    rw [mul_smul_comm, hmul, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  -- Extract unique `P : C.U →ₗ[K] C.V` with `h * (P g) = g * vh`.
  have hex_P : ∀ g : C.U, ∃ v : C.V, h * v.1 = g.1 * vh := by
    intro g
    have hmem : g ∈ M := by rw [hM_top]; trivial
    obtain ⟨v, hvV, hv_eq⟩ := hmem
    exact ⟨⟨v, hvV⟩, hv_eq⟩
  choose Pfun hPfun using hex_P
  have hP_uniq : ∀ (g : C.U) (v : C.V), h * v.1 = g.1 * vh → v = Pfun g := by
    intro g v hv
    apply Subtype.ext
    apply sub_eq_zero.mp
    have h0 : h * (v.1 - (Pfun g).1) = 0 := by
      rw [mul_sub, hv, hPfun g, sub_self]
    exact (C.hno_zd h hhU _ (C.V.sub_mem v.2 (Pfun g).2) h0).resolve_left hh_ne
  let Plin : C.U →ₗ[K] C.V :=
    { toFun := Pfun
      map_add' := fun g₁ g₂ => (hP_uniq (g₁ + g₂) (Pfun g₁ + Pfun g₂) (by
        change h * ((Pfun g₁).1 + (Pfun g₂).1) = (g₁.1 + g₂.1) * vh
        rw [mul_add, add_mul, hPfun g₁, hPfun g₂])).symm
      map_smul' := fun c g => (hP_uniq (c • g) (c • Pfun g) (by
        change h * (c • (Pfun g).1) = (c • g.1) * vh
        rw [mul_smul_comm, smul_mul_assoc, hPfun g])).symm }
  have hPlin_inj : Function.Injective Plin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg
    have h0 : g.1 * vh = 0 := by
      rw [← hPfun g]
      change h * (Plin g).1 = 0
      rw [LinearMap.mem_ker.mp hg]
      simp
    exact Subtype.ext ((C.hno_zd g.1 g.2 vh hvhV h0).resolve_right hvh_ne)
  have hdim_eq : finrank K C.U = finrank K C.V := by rw [C.hdimU, C.hdimV]
  let P : C.U ≃ₗ[K] C.V := LinearEquiv.ofBijective Plin
    ⟨hPlin_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hPlin_inj⟩
  refine ⟨P, fun g => hPfun g, ?_, ?_⟩
  · intro i
    constructor
    · intro hhi
      obtain ⟨g, hgU, hgi⟩ := C.hactU i
      have hprod := congrFun (hPfun ⟨g, hgU⟩) i
      simp only [Pi.mul_apply, hhi, zero_mul] at hprod
      exact (mul_eq_zero.mp hprod.symm).resolve_left hgi
    · intro hvhi
      obtain ⟨v, hvV, hvi⟩ := C.hactV i
      have hprod := congrFun (hPfun (P.symm ⟨v, hvV⟩)) i
      have hPv : (P (P.symm ⟨v, hvV⟩)).1 = v := congrArg Subtype.val (P.apply_symm_apply ⟨v, hvV⟩)
      change h i * (P (P.symm ⟨v, hvV⟩)).1 i = (P.symm ⟨v, hvV⟩).1 i * vh i at hprod
      rw [hPv, hvhi, mul_zero] at hprod
      exact (mul_eq_zero.mp hprod).resolve_right hvi
  · intro i hhi g
    have hprod := congrFun (hPfun g) i
    change h i * (P g).1 i = g.1 i * vh i at hprod
    field_simp [hhi]
    rw [mul_comm (vh i), ← hprod]
    ring

/-- **Rank `2m - 1` Perturbation over `K[X]` (Section 2.2)**:
    For a common basis `idx` with `h = dualVec hU 0`, `k₀ = dualVec hU 1`, `v_h = dualVec hV 0`,
    and any `g ∈ U` nonvanishing at `idx t` (`t ≠ 0`), we have `k₀ * P_h g ∈ h V ⊔ g V`. -/
theorem perturbation_inclusion (C : ActiveCtx K Ω m) (idx : Fin m → Ω)
    (hU : IsEvalBasis C.U idx) (hV : IsEvalBasis C.V idx)
    (P : C.U ≃ₗ[K] C.V)
    (hP : ∀ g : C.U, (dualVec hU ⟨0, by have := C.hm; omega⟩).1 * (P g).1 =
      g.1 * (dualVec hV ⟨0, by have := C.hm; omega⟩).1)
    (g : C.U) (hg_nz : ∀ t : Fin m, t.1 ≠ 0 → g.1 (idx t) ≠ 0) :
    (dualVec hU ⟨1, by have := C.hm; omega⟩).1 * (P g).1 ∈
      (C.V.map (diagMul (dualVec hU ⟨0, by have := C.hm; omega⟩).1)) ⊔
      (C.V.map (diagMul g.1)) := by
  have hm4 : 4 ≤ m := C.hm
  let z0 : Fin m := ⟨0, by omega⟩
  let z1 : Fin m := ⟨1, by omega⟩
  let h : Ω → K := (dualVec hU z0).1
  let k₀ : Ω → K := (dualVec hU z1).1
  let vBase : Fin m → (Ω → K) := fun j => (dualVec hV j).1
  let vh : Ω → K := vBase z0
  have hhU : h ∈ C.U := (dualVec hU z0).2
  have hk0U : k₀ ∈ C.U := (dualVec hU z1).2
  have hg_ne : g.1 ≠ 0 := by
    intro h0; exact hg_nz z1 (by dsimp [z1]; omega) (congrFun h0 (idx z1))
  -- Build the `2m - 1` columns `colsSub : Fin (2m - 1) → (Ω → K)` (all columns of `[h V, g V]` except `g * vBase z0`)
  -- and the special column `colStar := g * vh`.
  let d : ℕ := m + (m - 1)
  have hd_eq : d + 1 = m + m := by omega
  let cols0 : Fin d → (Ω → K) := fun c =>
    if hc : c.1 < m then h * vBase ⟨c.1, hc⟩ else g.1 * vBase ⟨c.1 - m + 1, by omega⟩
  -- Step 1: `cols0` is linearly independent (because `h V ∩ g V = K • (g * vh)`!).
  have hcols0_indep : LinearIndependent K cols0 := by
    rw [Fintype.linearIndependent_iff]
    intro coef hsum
    let vL : Ω → K := ∑ j : Fin m, coef ⟨j.1, by omega⟩ • vBase j
    let vR : Ω → K := ∑ j : Fin (m - 1), coef ⟨m + j.1, by omega⟩ • vBase ⟨j.1 + 1, by omega⟩
    have hvL_V : vL ∈ C.V := C.V.sum_mem fun j _ => C.V.smul_mem _ (dualVec hV j).2
    have hvR_V : vR ∈ C.V := C.V.sum_mem fun j _ => C.V.smul_mem _ (dualVec hV _).2
    have hsum_split : h * vL + g.1 * vR = 0 := by
      have hsplit : ∑ c : Fin d, coef c • cols0 c = h * vL + g.1 * vR := by
        let eSum : Fin m ⊕ Fin (m - 1) ≃ Fin d :=
          { toFun := Sum.elim (fun j => ⟨j.1, by omega⟩) (fun j => ⟨m + j.1, by omega⟩)
            invFun := fun c => if hc : c.1 < m then Sum.inl ⟨c.1, hc⟩ else Sum.inr ⟨c.1 - m, by omega⟩
            left_inv := fun s => by
              cases s with
              | inl j => simp [j.2]
              | inr j =>
                have hnot : ¬ (m + j.1 < m) := by omega
                simp [hnot]
            right_inv := fun c => by
              by_cases hc : c.1 < m
              · simp [hc]
              · simp only [hc, ↓reduceDIte, Sum.elim_inr]
                exact Fin.ext (by dsimp; omega) }
        rw [← Fintype.sum_equiv eSum _ _ (fun _ => rfl), Fintype.sum_sum_type]
        congr 1
        · ext i
          simp only [eSum, Equiv.coe_fn_mk, Sum.elim_inl, cols0, Fin.is_lt, ↓reduceDIte,
            Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, vL, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        · ext i
          simp only [eSum, Equiv.coe_fn_mk, Sum.elim_inr, cols0, Finset.sum_apply, Pi.smul_apply,
            Pi.mul_apply, smul_eq_mul, vR, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hnot : ¬ (m + j.1 < m) := by omega
          have hsub : m + j.1 - m + 1 = j.1 + 1 := by omega
          simp only [hnot, ↓reduceDIte, hsub, Pi.mul_apply]
          ring
      rwa [← hsplit]
    -- Evaluate at `idx t` for `t ≠ 0`: since `h (idx t) = 0` and `g (idx t) ≠ 0`, `vR (idx t) = 0`.
    have hvR_zero : ∀ t : Fin m, vR (idx t) = 0 := by
      intro t
      by_cases ht : t.1 = 0
      · have htz : t = z0 := Fin.ext ht
        subst htz
        simp only [vR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_eq_zero
        intro j _
        have hne : z0 ≠ (⟨j.1 + 1, by omega⟩ : Fin m) := fun hEq => by
          have := congrArg Fin.val hEq; dsimp [z0] at this; omega
        have h0 : vBase ⟨j.1 + 1, by omega⟩ (idx z0) = 0 := by
          simpa [vBase, hne] using dualVec_apply hV ⟨j.1 + 1, by omega⟩ z0
        rw [h0, mul_zero]
      · have hht : h (idx t) = 0 := by
          have hne : t ≠ z0 := fun hEq => ht (congrArg Fin.val hEq)
          simpa [h, hne] using dualVec_apply hU z0 t
        have heq_t := congrFun hsum_split (idx t)
        simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply, hht, zero_mul, zero_add] at heq_t
        exact (mul_eq_zero.mp heq_t).resolve_left (hg_nz t ht)
    have hvR0 : vR = 0 :=
      congrArg Subtype.val (hV.1 ((funext hvR_zero : evalAt C.V idx ⟨vR, hvR_V⟩ = 0).trans (map_zero _).symm))
    rw [hvR0, mul_zero, add_zero] at hsum_split
    have hvL0 : vL = 0 := (C.hno_zd h hhU vL hvL_V hsum_split).resolve_left (dualVec_ne_zero hU z0)
    intro c
    by_cases hc : c.1 < m
    · have hci := congrFun hvL0 (idx ⟨c.1, hc⟩)
      simp only [vL, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vBase, dualVec_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Pi.zero_apply] at hci
      exact hci
    · have hci := congrFun hvR0 (idx ⟨c.1 - m + 1, by omega⟩)
      simp only [vR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vBase, dualVec_apply,
        Pi.zero_apply] at hci
      rw [Finset.sum_eq_single ⟨c.1 - m, by omega⟩] at hci
      · have hidx_eq : (⟨c.1 - m + 1, by omega⟩ : Fin m) = ⟨(⟨c.1 - m, by omega⟩ : Fin (m - 1)).1 + 1, by omega⟩ :=
          Fin.ext rfl
        simp only [hidx_eq, ↓reduceIte, mul_one] at hci
        have hc_eq : (⟨m + (⟨c.1 - m, by omega⟩ : Fin (m - 1)).1, by omega⟩ : Fin d) = c :=
          Fin.ext (by dsimp; omega)
        rwa [hc_eq] at hci
      · intro j _ hjne
        have hne : (⟨c.1 - m + 1, by omega⟩ : Fin m) ≠ ⟨j.1 + 1, by omega⟩ := by
          intro hEq; apply hjne
          have hv : c.1 - m + 1 = j.1 + 1 := congrArg Fin.val hEq
          exact Fin.ext (by dsimp; omega)
        simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  -- Step 2: Pick `d` rows `rows : Fin d → Ω` where `cols0` has nonzero determinant!
  have hex_rows : ∃ rows : Fin d → Ω, (Matrix.of fun r c : Fin d => cols0 c (rows r)).det ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ((not_linearIndependent_iff_all_minors_zero cols0).mpr hall) hcols0_indep
  obtain ⟨rows, hdet0_ne⟩ := hex_rows
  -- Step 3: Build polynomial matrices `A(X)` (size `d × d`), `b(X)` (size `d`), and for each `i : Ω`,
  -- row `r_i(X)` (size `d`) and scalar `s_i(X)` over `K[X]`.
  let colPoly : Fin d → Ω → K[X] := fun c i =>
    if hc : c.1 < m then
      (Polynomial.C (h i) + Polynomial.X * Polynomial.C (k₀ i)) * Polynomial.C (vBase ⟨c.1, hc⟩ i)
    else
      Polynomial.C (g.1 i) * Polynomial.C (vBase ⟨c.1 - m + 1, by omega⟩ i)
  let starPoly : Ω → K[X] := fun i => Polynomial.C (g.1 i) * Polynomial.C (vh i)
  let A : Matrix (Fin d) (Fin d) K[X] := Matrix.of fun r c => colPoly c (rows r)
  let bCol : Fin d → K[X] := fun r => starPoly (rows r)
  have hA_eval0 : A.map (Polynomial.evalRingHom 0) = Matrix.of fun r c : Fin d => cols0 c (rows r) := by
    ext r c
    simp only [Matrix.map_apply, A, Matrix.of_apply, colPoly, cols0]
    split_ifs with hc <;> simp [Polynomial.evalRingHom]
  have hdetA_eval0 : A.det.eval 0 = (Matrix.of fun r c : Fin d => cols0 c (rows r)).det := by
    have hmap : A.det.eval 0 = (A.map (Polynomial.evalRingHom 0)).det :=
      RingHom.map_det (Polynomial.evalRingHom 0) A
    rw [hmap, hA_eval0]
  have hdetA_ne : A.det ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hdetA_eval0
    exact hdet0_ne hdetA_eval0.symm
  -- Step 4: For EVERY `i : Ω`, the `(d + 1) × (d + 1)` block matrix `B_i(X)` has `det = 0` in `K[X]`!
  have hnull : ∀ i : Ω,
      starPoly i * A.det = dotProduct (fun c => colPoly c i) (A.adjugate.mulVec bCol) := by
    intro i
    apply block_adjugate_null_row A bCol (fun c => colPoly c i) (starPoly i) hdetA_ne
    let B : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) K[X] :=
      Matrix.fromBlocks A (Matrix.of fun r (_ : Fin 1) => bCol r)
        (Matrix.of fun (_ : Fin 1) c => colPoly c i)
        (Matrix.of fun _ _ : Fin 1 => starPoly i)
    -- Show `B.det.eval t = 0` for ALL `t : K`!
    apply poly_eq_zero_of_cofinite_roots B.det ∅
    intro t _
    have heval : B.det.eval t = (B.map (Polynomial.evalRingHom t)).det :=
      RingHom.map_det (Polynomial.evalRingHom t) B
    rw [heval]
    -- The `2m` columns of `B(t)` are a subset of `(h + t • k₀) V ⊔ g V`, which has dim `< 2m`!
    let allCols : Fin d ⊕ Fin 1 → (Ω → K) :=
      Sum.elim
        (fun c j => if hc : c.1 < m then (h j + t * k₀ j) * vBase ⟨c.1, hc⟩ j
                    else g.1 j * vBase ⟨c.1 - m + 1, by omega⟩ j)
        (fun _ j => g.1 j * vh j)
    let allRows : Fin d ⊕ Fin 1 → Ω := Sum.elim rows (fun _ => i)
    have hBt_eq : B.map (Polynomial.evalRingHom t) =
        Matrix.of fun r c => allCols c (allRows r) := by
      ext r c
      cases r with
      | inl r =>
        cases c with
        | inl c =>
          simp only [Matrix.map_apply, B, Matrix.fromBlocks_apply₁₁, A, Matrix.of_apply, colPoly,
            allCols, allRows, Sum.elim_inl]
          split_ifs with hc
          · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_add,
              Polynomial.eval_C, Polynomial.eval_X]
          · simp [Polynomial.evalRingHom]
        | inr c =>
          simp [Matrix.map_apply, B, Matrix.fromBlocks_apply₁₂, bCol, starPoly, allCols, allRows,
            Polynomial.evalRingHom]
      | inr r =>
        cases c with
        | inl c =>
          simp only [Matrix.map_apply, B, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, colPoly,
            allCols, allRows, Sum.elim_inl, Sum.elim_inr]
          split_ifs with hc
          · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_add,
              Polynomial.eval_C, Polynomial.eval_X]
          · simp [Polynomial.evalRingHom]
        | inr c =>
          simp [Matrix.map_apply, B, Matrix.fromBlocks_apply₂₂, starPoly, allCols, allRows,
            Polynomial.evalRingHom]
    rw [hBt_eq]
    have hspan_le : Submodule.span K (Set.range allCols) ≤
        (C.V.map (diagMul (h + t • k₀))) ⊔ (C.V.map (diagMul g.1)) := by
      rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      cases c with
      | inl c =>
        dsimp only [allCols, Sum.elim_inl]
        split_ifs with hc
        · exact Submodule.mem_sup_left ⟨vBase ⟨c.1, hc⟩, (dualVec hV ⟨c.1, hc⟩).2, rfl⟩
        · exact Submodule.mem_sup_right ⟨vBase ⟨c.1 - m + 1, by omega⟩, (dualVec hV _).2, rfl⟩
      | inr _ =>
        exact Submodule.mem_sup_right ⟨vh, (dualVec hV z0).2, rfl⟩
    have hdim_lt : finrank K (Submodule.span K (Set.range allCols)) < Fintype.card (Fin d ⊕ Fin 1) := by
      have hlt := C.sum_dim_lt_two_m (C.U.add_mem hhU (C.U.smul_mem t hk0U)) g.2
      have hmono := Submodule.finrank_mono hspan_le
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    have hdep : ¬ LinearIndependent K allCols := by
      intro hind
      have heq := finrank_span_eq_card hind
      omega
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨coef, hcoef_sum, c₀, hc₀⟩ := hdep
    have hmul : (Matrix.of fun r c => allCols c (allRows r)).mulVec coef = 0 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      have hr := congrFun hcoef_sum (allRows r)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
      simpa [mul_comm] using hr
    by_contra hdet_ne
    have hinv := congrArg ((Matrix.of fun r c => allCols c (allRows r)).adjugate.mulVec) hmul
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact hc₀ (congrFun ((smul_eq_zero.mp hinv).resolve_left hdet_ne) c₀)
  -- Step 5: Extract the `X^0` and `X^1` coefficients of `hnull i`!
  let wPoly : Fin d → K[X] := A.adjugate.mulVec bCol
  let a0 : Ω → K := ∑ j : Fin m, (wPoly ⟨j.1, by omega⟩).coeff 0 • vBase j
  let a1 : Ω → K := ∑ j : Fin m, (wPoly ⟨j.1, by omega⟩).coeff 1 • vBase j
  let b0 : Ω → K := A.det.coeff 0 • vh +
    ∑ j : Fin (m - 1), (wPoly ⟨m + j.1, by omega⟩).coeff 0 • vBase ⟨j.1 + 1, by omega⟩
  let b1 : Ω → K := A.det.coeff 1 • vh +
    ∑ j : Fin (m - 1), (wPoly ⟨m + j.1, by omega⟩).coeff 1 • vBase ⟨j.1 + 1, by omega⟩
  have ha0_V : a0 ∈ C.V := C.V.sum_mem fun j _ => C.V.smul_mem _ (dualVec hV j).2
  have ha1_V : a1 ∈ C.V := C.V.sum_mem fun j _ => C.V.smul_mem _ (dualVec hV j).2
  have hb0_V : b0 ∈ C.V := C.V.add_mem (C.V.smul_mem _ (dualVec hV z0).2)
    (C.V.sum_mem fun j _ => C.V.smul_mem _ (dualVec hV _).2)
  have hb1_V : b1 ∈ C.V := C.V.add_mem (C.V.smul_mem _ (dualVec hV z0).2)
    (C.V.sum_mem fun j _ => C.V.smul_mem _ (dualVec hV _).2)
  -- Split `dotProduct (fun c => colPoly c i) wPoly` into `Fin m` + `Fin (m - 1)`.
  let eSum : Fin m ⊕ Fin (m - 1) ≃ Fin d :=
    { toFun := Sum.elim (fun j => ⟨j.1, by omega⟩) (fun j => ⟨m + j.1, by omega⟩)
      invFun := fun c => if hc : c.1 < m then Sum.inl ⟨c.1, hc⟩ else Sum.inr ⟨c.1 - m, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl j => simp [j.2]
        | inr j =>
          have hnot : ¬ (m + j.1 < m) := by omega
          simp only [Sum.elim_inr, hnot, ↓reduceDIte]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      right_inv := fun c => by
        by_cases hc : c.1 < m
        · simp [hc]
        · simp only [hc, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
  have hpoly_eq : ∀ i : Ω,
      Polynomial.C (g.1 i * vh i) * A.det =
        (∑ j : Fin m, (Polynomial.C (h i * vBase j i) + Polynomial.X * Polynomial.C (k₀ i * vBase j i)) *
          wPoly ⟨j.1, by omega⟩) +
        (∑ j : Fin (m - 1), Polynomial.C (g.1 i * vBase ⟨j.1 + 1, by omega⟩ i) *
          wPoly ⟨m + j.1, by omega⟩) := by
    intro i
    have h0 := hnull i
    change (Polynomial.C (g.1 i) * Polynomial.C (vh i)) * A.det =
      ∑ c : Fin d, colPoly c i * wPoly c at h0
    rw [← map_mul] at h0
    rw [h0, ← Fintype.sum_equiv eSum _ _ (fun _ => rfl), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [eSum, Equiv.coe_fn_mk, Sum.elim_inl, colPoly, Fin.is_lt, ↓reduceDIte]
      congr 1; simp only [map_mul]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : ¬ (m + j.1 < m) := by omega
      have hsub : m + j.1 - m + 1 = j.1 + 1 := by omega
      simp only [eSum, Equiv.coe_fn_mk, Sum.elim_inr, colPoly, hnot, ↓reduceDIte, hsub, map_mul]
  -- Coefficient `0`: `h * a0 = g * b0`.
  have hcoeff0 : h * a0 = g.1 * b0 := by
    ext i
    have hc0 := congrArg (Polynomial.lcoeff K 0) (hpoly_eq i)
    simp only [map_add, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul] at hc0
    have hsimp : ∀ j : Fin m,
        ((Polynomial.C (h i * vBase j i) + Polynomial.X * Polynomial.C (k₀ i * vBase j i)) *
          wPoly ⟨j.1, by omega⟩).coeff 0 =
        h i * vBase j i * (wPoly ⟨j.1, by omega⟩).coeff 0 := by
      intro j
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_mul_zero, add_zero]
    simp_rw [hsimp] at hc0
    have hLHS : (h * a0) i = ∑ j : Fin m, h i * vBase j i * (wPoly ⟨j.1, by omega⟩).coeff 0 := by
      simp only [Pi.mul_apply, a0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hRHS : (g.1 * b0) i = g.1 i * vh i * A.det.coeff 0 +
        ∑ j : Fin (m - 1), g.1 i * vBase ⟨j.1 + 1, by omega⟩ i *
          (wPoly ⟨m + j.1, by omega⟩).coeff 0 := by
      simp only [Pi.mul_apply, b0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    rw [hLHS, hRHS]
    exact char2_eq_add_of_eq_add (K := K) hc0
  -- Identify `a0 = c0 • P g` where `c0 = A.det.coeff 0 = A.det.eval 0 ≠ 0`!
  let c0 : K := A.det.coeff 0
  have hc0_ne : c0 ≠ 0 := by
    change A.det.coeff 0 ≠ 0
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hdetA_eval0
    rw [hdetA_eval0]
    exact hdet0_ne
  have hb0_eq : b0 = c0 • vh := by
    have hb0_zero : ∀ t : Fin m, t.1 ≠ 0 → b0 (idx t) = 0 := by
      intro t ht
      have hht : h (idx t) = 0 := by
        have hne : t ≠ z0 := fun hEq => ht (congrArg Fin.val hEq)
        simpa [h, hne] using dualVec_apply hU z0 t
      have heq_t := congrFun hcoeff0 (idx t)
      simp only [Pi.mul_apply, hht, zero_mul] at heq_t
      exact (mul_eq_zero.mp heq_t.symm).resolve_left (hg_nz t ht)
    have hb0_z0 : b0 (idx z0) = c0 := by
      simp only [b0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, vh, vBase,
        dualVec_apply, ↓reduceIte, mul_one, c0]
      have hsum0 : ∑ j : Fin (m - 1), (wPoly ⟨m + j.1, by omega⟩).coeff 0 *
          (if z0 = ⟨j.1 + 1, by omega⟩ then (1 : K) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hne : z0 ≠ (⟨j.1 + 1, by omega⟩ : Fin m) := fun hEq => by
          have := congrArg Fin.val hEq; dsimp [z0] at this; omega
        simp [hne]
      rw [hsum0, add_zero]
    have hr : b0 = ∑ t : Fin m, b0 (idx t) • (dualVec hV t).1 := dualVec_repr hV ⟨b0, hb0_V⟩
    conv_lhs => rw [hr]
    rw [Finset.sum_eq_single z0]
    · rw [hb0_z0]
    · intro t _ ht
      have ht' : t.1 ≠ 0 := fun h0 => ht (Fin.ext h0)
      rw [hb0_zero t ht', zero_smul]
    · intro hnot; exact (hnot (Finset.mem_univ z0)).elim
  have ha0_eq : a0 = c0 • (P g).1 := by
    have hprod : h * (a0 - c0 • (P g).1) = 0 := by
      rw [mul_sub, hcoeff0, hb0_eq, mul_smul_comm, mul_smul_comm, hP g, sub_self]
    exact sub_eq_zero.mp ((C.hno_zd h hhU _ (C.V.sub_mem ha0_V (C.V.smul_mem c0 (P g).2)) hprod).resolve_left
      (dualVec_ne_zero hU z0))
  -- Coefficient `1`: `k₀ * a0 = h * a1 + g * b1`!
  have hcoeff1 : k₀ * a0 = h * a1 + g.1 * b1 := by
    ext i
    have hc1 := congrArg (Polynomial.lcoeff K 1) (hpoly_eq i)
    simp only [map_add, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul] at hc1
    have hterm1 : ∀ j : Fin m,
        ((Polynomial.C (h i * vBase j i) + Polynomial.X * Polynomial.C (k₀ i * vBase j i)) *
          wPoly ⟨j.1, by omega⟩).coeff 1 =
        h i * vBase j i * (wPoly ⟨j.1, by omega⟩).coeff 1 +
          k₀ i * vBase j i * (wPoly ⟨j.1, by omega⟩).coeff 0 := by
      intro j
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        mul_assoc Polynomial.X, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    simp_rw [hterm1] at hc1
    rw [Finset.sum_add_distrib] at hc1
    have hk0a0 : (k₀ * a0) i = ∑ j : Fin m, k₀ i * vBase j i * (wPoly ⟨j.1, by omega⟩).coeff 0 := by
      simp only [Pi.mul_apply, a0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hha1 : (h * a1) i = ∑ j : Fin m, h i * vBase j i * (wPoly ⟨j.1, by omega⟩).coeff 1 := by
      simp only [Pi.mul_apply, a1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hgb1 : (g.1 * b1) i = g.1 i * vh i * A.det.coeff 1 +
        ∑ j : Fin (m - 1), g.1 i * vBase ⟨j.1 + 1, by omega⟩ i *
          (wPoly ⟨m + j.1, by omega⟩).coeff 1 := by
      simp only [Pi.mul_apply, b1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    rw [Pi.add_apply, hk0a0, hha1, hgb1]
    set S_h : K := ∑ j : Fin m, h i * vBase j i * (wPoly ⟨j.1, by omega⟩).coeff 1
    set S_k : K := ∑ j : Fin m, k₀ i * vBase j i * (wPoly ⟨j.1, by omega⟩).coeff 0
    set S_g : K := ∑ j : Fin (m - 1), g.1 i * vBase ⟨j.1 + 1, by omega⟩ i *
      (wPoly ⟨m + j.1, by omega⟩).coeff 1
    set S_d : K := g.1 i * vh i * A.det.coeff 1
    change S_k = S_h + (S_d + S_g)
    have hc1' : S_d = S_h + S_k + S_g := hc1
    calc
      S_k = S_k + ((S_h + S_h) + (S_g + S_g)) := by
            rw [char2_add_self, char2_add_self, add_zero, add_zero]
      _ = S_h + ((S_h + S_k + S_g) + S_g) := by ring
      _ = S_h + (S_d + S_g) := by rw [← hc1']
  -- Divide by `c0 ≠ 0`: `k₀ * P g = h * (c0⁻¹ • a1) + g * (c0⁻¹ • b1) ∈ h V ⊔ g V`.
  have hfinal : k₀ * (P g).1 = h * (c0⁻¹ • a1) + g.1 * (c0⁻¹ • b1) := by
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← hcoeff1, ha0_eq, mul_smul_comm, smul_smul,
      inv_mul_cancel₀ hc0_ne, one_smul]
  rw [hfinal]
  exact Submodule.add_mem_sup ⟨c0⁻¹ • a1, C.V.smul_mem _ ha1_V, rfl⟩
    ⟨c0⁻¹ • b1, C.V.smul_mem _ hb1_V, rfl⟩

/-- **Cleared Polynomial Identity (Section 2.2)**:
    For EVERY `g : U`, modulo `h V`, `g_b • [k₀ P_h g] = (P_h g)_b • [g v_k]`. -/
theorem cleared_identity (C : ActiveCtx K Ω m) (idx : Fin m → Ω)
    (hU : IsEvalBasis C.U idx) (hV : IsEvalBasis C.V idx)
    (P : C.U ≃ₗ[K] C.V)
    (hP : ∀ g : C.U, (dualVec hU ⟨0, by have := C.hm; omega⟩).1 * (P g).1 =
      g.1 * (dualVec hV ⟨0, by have := C.hm; omega⟩).1) :
    let z0 : Fin m := ⟨0, by have := C.hm; omega⟩
    let z1 : Fin m := ⟨1, by have := C.hm; omega⟩
    let hVsub : Submodule K (Ω → K) := C.V.map (diagMul (dualVec hU z0).1)
    ∀ g : C.U,
      g.1 (idx z1) • hVsub.mkQ ((dualVec hU z1).1 * (P g).1) =
        (P g).1 (idx z1) • hVsub.mkQ (g.1 * (dualVec hV z1).1) := by
  intro z0 z1 hVsub
  let h : Ω → K := (dualVec hU z0).1
  let k₀ : Ω → K := (dualVec hU z1).1
  let vh : Ω → K := (dualVec hV z0).1
  let vk : Ω → K := (dualVec hV z1).1
  let l₁ : C.U →ₗ[K] K := (LinearMap.proj (idx z1)).comp C.U.subtype
  let l₂ : C.U →ₗ[K] K := (LinearMap.proj (idx z1)).comp (C.V.subtype.comp P.toLinearMap)
  let f₁ : C.U →ₗ[K] ((Ω → K) ⧸ hVsub) :=
    hVsub.mkQ.comp ((diagMul k₀).comp (C.V.subtype.comp P.toLinearMap))
  let f₂ : C.U →ₗ[K] ((Ω → K) ⧸ hVsub) :=
    hVsub.mkQ.comp ((diagMul vk).comp C.U.subtype)
  have hf₂_eq : ∀ g : C.U, f₂ g = hVsub.mkQ (g.1 * vk) := fun g => by
    change hVsub.mkQ (vk * g.1) = hVsub.mkQ (g.1 * vk)
    rw [mul_comm]
  let others : Finset (Fin m) := Finset.univ.erase z0
  let hyp : Fin m → Submodule K C.U := fun t =>
    LinearMap.ker ((LinearMap.proj (idx t)).comp C.U.subtype)
  have hprop : ∀ t ∈ others, hyp t ≠ ⊤ := by
    intro t _ htop
    have hmem : dualVec hU t ∈ hyp t := by rw [htop]; trivial
    have h1 : (dualVec hU t).1 (idx t) = 1 := by simpa using dualVec_apply hU t t
    have h0 : (dualVec hU t).1 (idx t) = 0 := hmem
    exact one_ne_zero (h1.symm.trans h0)
  have hall := quadratic_eq_of_avoiding_subspaces others hyp hprop l₁ l₂ f₁ f₂ (fun g hg => by
    have hg_nz : ∀ t : Fin m, t.1 ≠ 0 → g.1 (idx t) ≠ 0 := by
      intro t ht
      have hne : t ≠ z0 := fun hEq => ht (congrArg Fin.val hEq)
      exact hg t (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ t⟩)
    have hinc := C.perturbation_inclusion idx hU hV P hP g hg_nz
    rcases Submodule.mem_sup.mp hinc with ⟨w1, hw1, w2, ⟨v', hv'V, rfl⟩, heq⟩
    -- Evaluate `w1 + g * v' = k₀ * P g` at `idx t` (`t ≠ 0, 1`) and `idx 1`.
    have hw1_zero : ∀ t : Fin m, t.1 ≠ 0 → w1 (idx t) = 0 := by
      rintro t ht
      rcases hw1 with ⟨v0, _, rfl⟩
      have hne : t ≠ z0 := fun hEq => ht (congrArg Fin.val hEq)
      have hht : h (idx t) = 0 := by simpa [h, hne] using dualVec_apply hU z0 t
      change h (idx t) * v0 (idx t) = 0
      rw [hht, zero_mul]
    have hv'_zero : ∀ t : Fin m, t ≠ z0 → t ≠ z1 → v' (idx t) = 0 := by
      intro t ht0 ht1
      have ht0' : t.1 ≠ 0 := fun h0 => ht0 (Fin.ext h0)
      have hk0t : k₀ (idx t) = 0 := by simpa [k₀, ht1] using dualVec_apply hU z1 t
      have heqt : w1 (idx t) + g.1 (idx t) * v' (idx t) = k₀ (idx t) * (P g).1 (idx t) :=
        congrFun heq (idx t)
      rw [hw1_zero t ht0', zero_add, hk0t, zero_mul] at heqt
      exact (mul_eq_zero.mp heqt).resolve_left (hg_nz t ht0')
    have hv'_z1 : g.1 (idx z1) * v' (idx z1) = (P g).1 (idx z1) := by
      have hk01 : k₀ (idx z1) = 1 := by simpa [k₀] using dualVec_apply hU z1 z1
      have heq1 : w1 (idx z1) + g.1 (idx z1) * v' (idx z1) = k₀ (idx z1) * (P g).1 (idx z1) :=
        congrFun heq (idx z1)
      rw [hw1_zero z1 (by dsimp [z1]; omega), zero_add, hk01, one_mul] at heq1
      exact heq1
    have hv'_decomp : v' = v' (idx z0) • vh + v' (idx z1) • vk := by
      have hr : v' = ∑ t : Fin m, v' (idx t) • (dualVec hV t).1 := dualVec_repr hV ⟨v', hv'V⟩
      conv_lhs => rw [hr]
      have hne01 : z0 ≠ z1 := fun hEq => by
        have := congrArg Fin.val hEq; dsimp [z0, z1] at this; omega
      have hsub : ∀ t ∈ (Finset.univ : Finset (Fin m)),
          t ∉ ({z0, z1} : Finset (Fin m)) → v' (idx t) • (dualVec hV t).1 = 0 := by
        intro t _ htnot
        have ht0 : t ≠ z0 := fun h => htnot (by simp [h])
        have ht1 : t ≠ z1 := fun h => htnot (by simp [h])
        rw [hv'_zero t ht0 ht1, zero_smul]
      rw [← Finset.sum_subset (Finset.subset_univ {z0, z1}) hsub, Finset.sum_pair hne01]
    have hmk_gvh : hVsub.mkQ (g.1 * vh) = 0 :=
      (Submodule.Quotient.mk_eq_zero hVsub).mpr ⟨(P g).1, (P g).2, hP g⟩
    have hmk_w1 : hVsub.mkQ w1 = 0 := (Submodule.Quotient.mk_eq_zero hVsub).mpr hw1
    have hmk_eq : hVsub.mkQ (k₀ * (P g).1) = v' (idx z1) • hVsub.mkQ (g.1 * vk) := by
      rw [show k₀ * (P g).1 = w1 + diagMul g.1 v' from heq.symm, map_add, hmk_w1, zero_add]
      change hVsub.mkQ (g.1 * v') = _
      conv_lhs => rw [hv'_decomp]
      rw [mul_add, mul_smul_comm, mul_smul_comm, map_add, map_smul, map_smul,
        hmk_gvh, smul_zero, zero_add]
    change g.1 (idx z1) • hVsub.mkQ (k₀ * (P g).1) = (P g).1 (idx z1) • f₂ g
    rw [hf₂_eq, hmk_eq, smul_smul, hv'_z1])
  intro g
  have h := hall g
  change g.1 (idx z1) • hVsub.mkQ (k₀ * (P g).1) = (P g).1 (idx z1) • f₂ g at h
  rwa [hf₂_eq] at h

/-- **Mismatch Forces `dim(h V + k₀ V) = m + 1` (Section 2.2)**:
    If `g ↦ (P_h g)_b` is not proportional to `g ↦ g_b` at `b = idx 1`, then
    `finrank (h V ⊔ k₀ V) = m + 1`. -/
theorem mismatch_gives_sum_dim (C : ActiveCtx K Ω m) (idx : Fin m → Ω)
    (hU : IsEvalBasis C.U idx) (hV : IsEvalBasis C.V idx)
    (P : C.U ≃ₗ[K] C.V)
    (hP : ∀ g : C.U, (dualVec hU ⟨0, by have := C.hm; omega⟩).1 * (P g).1 =
      g.1 * (dualVec hV ⟨0, by have := C.hm; omega⟩).1)
    (hmis : ¬ ∃ c : K, ∀ g : C.U,
      (P g).1 (idx ⟨1, by have := C.hm; omega⟩) = c * g.1 (idx ⟨1, by have := C.hm; omega⟩)) :
    finrank K ((C.V.map (diagMul (dualVec hU ⟨0, by have := C.hm; omega⟩).1)) ⊔
      (C.V.map (diagMul (dualVec hU ⟨1, by have := C.hm; omega⟩).1)) : Submodule K (Ω → K)) =
      m + 1 := by
  have hm4 : 4 ≤ m := C.hm
  let z0 : Fin m := ⟨0, by omega⟩
  let z1 : Fin m := ⟨1, by omega⟩
  let h : Ω → K := (dualVec hU z0).1
  let k₀ : Ω → K := (dualVec hU z1).1
  let vk : Ω → K := (dualVec hV z1).1
  let hVsub : Submodule K (Ω → K) := C.V.map (diagMul h)
  let k0Vsub : Submodule K (Ω → K) := C.V.map (diagMul k₀)
  let l : C.U →ₗ[K] K := (LinearMap.proj (idx z1)).comp C.U.subtype
  let u : C.U →ₗ[K] K := (LinearMap.proj (idx z1)).comp (C.V.subtype.comp P.toLinearMap)
  let f : C.U →ₗ[K] ((Ω → K) ⧸ hVsub) :=
    hVsub.mkQ.comp ((diagMul k₀).comp (C.V.subtype.comp P.toLinearMap))
  let gmap : C.U →ₗ[K] ((Ω → K) ⧸ hVsub) :=
    hVsub.mkQ.comp ((diagMul vk).comp C.U.subtype)
  have hcleared : ∀ a : C.U, l a • f a = u a • gmap a := by
    intro a
    have h := C.cleared_identity idx hU hV P hP a
    change a.1 (idx z1) • hVsub.mkQ (k₀ * (P a).1) = (P a).1 (idx z1) • hVsub.mkQ (vk * a.1)
    rw [mul_comm vk a.1]
    exact h
  have hk0_l : l (dualVec hU z1) = 1 := by simpa [l] using dualVec_apply hU z1 z1
  have hbad : ∃ a : C.U, l a = 0 ∧ u a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hmis
    refine ⟨u (dualVec hU z1), fun g => ?_⟩
    let a : C.U := g - l g • dualVec hU z1
    have hla : l a = 0 := by simp [a, map_sub, map_smul, hk0_l]
    have hua : u a = 0 := hall a hla
    simp only [a, map_sub, map_smul, smul_eq_mul] at hua
    have := sub_eq_zero.mp hua
    simpa [u, l, mul_comm] using this
  have hhyp : ∀ x : C.U, l x = 0 → x.1 * vk ∈ hVsub := by
    intro x hx
    have h0 := hyperplane_loss l u f gmap hcleared hbad x hx
    have h0' : hVsub.mkQ (x.1 * vk) = 0 := by
      change hVsub.mkQ (vk * x.1) = 0 at h0
      rwa [mul_comm] at h0
    exact (Submodule.Quotient.mk_eq_zero hVsub).mp h0'
  -- Also `k₀ V = U vk` (from `dual_iso` at `z1`)!
  obtain ⟨Pk, hPk, _, _⟩ := C.dual_iso idx hU hV z1
  have hk0V_eq : k0Vsub = C.U.map (diagMul vk) := by
    apply le_antisymm
    · rintro _ ⟨v, hvV, rfl⟩
      refine ⟨(Pk.symm ⟨v, hvV⟩).1, (Pk.symm ⟨v, hvV⟩).2, ?_⟩
      have h1 := hPk (Pk.symm ⟨v, hvV⟩)
      have hPv : (Pk (Pk.symm ⟨v, hvV⟩)).1 = v := congrArg Subtype.val (Pk.apply_symm_apply ⟨v, hvV⟩)
      rw [hPv] at h1
      change vk * (Pk.symm ⟨v, hvV⟩).1 = k₀ * v
      rw [mul_comm, ← h1]
    · rintro _ ⟨x, hxU, rfl⟩
      refine ⟨(Pk ⟨x, hxU⟩).1, (Pk ⟨x, hxU⟩).2, ?_⟩
      change k₀ * (Pk ⟨x, hxU⟩).1 = vk * x
      rw [hPk ⟨x, hxU⟩, mul_comm]
  -- Hence `hVsub ⊔ k0Vsub = hVsub ⊔ span {k₀ * vk}`!
  have hsup_eq : hVsub ⊔ k0Vsub = hVsub ⊔ Submodule.span K ({k₀ * vk} : Set (Ω → K)) := by
    rw [hk0V_eq]
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      rintro _ ⟨x, hxU, rfl⟩
      let x0 : C.U := ⟨x, hxU⟩ - x (idx z1) • dualVec hU z1
      have hlx0 : l x0 = 0 := by simp [x0, l, map_sub, map_smul, hk0_l]
      have hx0_mem : x0.1 * vk ∈ hVsub := hhyp x0 hlx0
      have hsplit : diagMul vk x = x0.1 * vk + x (idx z1) • (k₀ * vk) := by
        ext i
        simp only [diagMul_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, x0,
          Submodule.coe_sub, SetLike.val_smul, Pi.sub_apply, k₀]
        ring
      rw [hsplit]
      exact Submodule.add_mem_sup hx0_mem (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    · refine sup_le le_sup_left ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_sup_right ⟨k₀, (dualVec hU z1).2, mul_comm vk k₀⟩
  -- And `k₀ * vk ∉ hVsub` because `(k₀ * vk) (idx z1) = 1 ≠ 0` while `h (idx z1) = 0`!
  have hk0vk_not : k₀ * vk ∉ hVsub := by
    rintro ⟨v, _, hv_eq⟩
    have h1 := congrFun hv_eq (idx z1)
    have hne : z1 ≠ z0 := fun hEq => by have := congrArg Fin.val hEq; dsimp [z0, z1] at this; omega
    have hh1 : h (idx z1) = 0 := by simpa [h, hne] using dualVec_apply hU z0 z1
    have hk1 : k₀ (idx z1) = 1 := by simpa [k₀] using dualVec_apply hU z1 z1
    have hvk1 : vk (idx z1) = 1 := by simpa [vk] using dualVec_apply hV z1 z1
    simp only [diagMul_apply, Pi.mul_apply, hh1, zero_mul, hk1, hvk1, mul_one] at h1
    exact zero_ne_one h1
  have hinf_bot : hVsub ⊓ Submodule.span K ({k₀ * vk} : Set (Ω → K)) = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨hw1, hw2⟩
    change w ∈ Submodule.span K ({k₀ * vk} : Set (Ω → K)) at hw2
    rw [Submodule.mem_span_singleton] at hw2
    obtain ⟨c, rfl⟩ := hw2
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hk0vk_not
      have hsm := hVsub.smul_mem c⁻¹ hw1
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsm
  have hk0vk_ne : k₀ * vk ≠ 0 := fun h0 => hk0vk_not (h0 ▸ hVsub.zero_mem)
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq hVsub (Submodule.span K ({k₀ * vk} : Set (Ω → K)))
  rw [← hsup_eq, hinf_bot, finrank_bot, add_zero, finrank_span_singleton hk0vk_ne,
    C.finrank_mul_V (dualVec hU z0).2 (dualVec_ne_zero hU z0)] at hgr
  exact hgr

end ActiveCtx

/-! #### 5.3: Exceptional Pencil, Minor Independence, and Global Scaling (Section 2.3) -/

/-- Canonical representative in `K × K` of a projective point `[x : y] ∈ ℙ¹(K)`:
    `(x / y, 1)` when `y ≠ 0`, and `(1, 0)` when `y = 0`. -/
def canonRatio {K : Type*} [Field K] (x y : K) : K × K :=
  if y ≠ 0 then (x / y, 1) else (1, 0)

lemma canonRatio_eq_iff {K : Type*} [Field K] {x₁ y₁ x₂ y₂ : K}
    (h1 : x₁ ≠ 0 ∨ y₁ ≠ 0) (h2 : x₂ ≠ 0 ∨ y₂ ≠ 0) :
    canonRatio x₁ y₁ = canonRatio x₂ y₂ ↔ ∃ c : K, c ≠ 0 ∧ x₂ = c * x₁ ∧ y₂ = c * y₁ := by
  unfold canonRatio
  constructor
  · intro heq
    by_cases hy1 : y₁ = 0 <;> by_cases hy2 : y₂ = 0
    · have hx1 : x₁ ≠ 0 := h1.resolve_right (not_not.mpr hy1)
      have hx2 : x₂ ≠ 0 := h2.resolve_right (not_not.mpr hy2)
      refine ⟨x₂ / x₁, div_ne_zero hx2 hx1, (div_mul_cancel₀ x₂ hx1).symm, ?_⟩
      simp [hy1, hy2]
    · simp only [hy1, hy2, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        Prod.mk.injEq] at heq
      exact absurd heq.2 zero_ne_one
    · simp only [hy1, hy2, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        Prod.mk.injEq] at heq
      exact absurd heq.2 one_ne_zero
    · simp only [hy1, hy2, ne_eq, not_false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true] at heq
      refine ⟨y₂ / y₁, div_ne_zero hy2 hy1, ?_, ?_⟩
      · field_simp [hy1, hy2] at heq ⊢
        linear_combination -heq
      · exact (div_mul_cancel₀ y₂ hy1).symm
  · rintro ⟨c, hc, rfl, rfl⟩
    by_cases hy1 : y₁ = 0
    · simp [hy1]
    · have hcy : c * y₁ ≠ 0 := mul_ne_zero hc hy1
      simp only [hy1, hcy, ne_eq, not_false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
      field_simp [hc, hy1]

/-- Tangent-enriched active-coordinate context for Sections 2.3–2.4. -/
structure TangentCtx (K : Type) [Field K] [CharP K 2] [Infinite K]
    (Ω : Type) [Fintype Ω] (m : ℕ) extends ActiveCtx K Ω m where
  der : Char2Der K
  C_sp : Type
  [fintype_C : Fintype C_sp]
  W_Ω : (Ω → K) →ₗ[K] (C_sp → K)
  hW_der : ∀ v : Ω → K, der.vec (W_Ω v) = W_Ω (der.vec v)
  hW_kill : ∀ u ∈ U, ∀ v ∈ V, W_Ω (u * v) = 0
  uBase : Fin m → (Ω → K)
  vBase : Fin m → (Ω → K)
  huBase_mem : ∀ i : Fin m, uBase i ∈ U
  hvBase_mem : ∀ j : Fin m, vBase j ∈ V
  huBase_span : Submodule.span K (Set.range uBase) = U
  hvBase_span : Submodule.span K (Set.range vBase) = V
  D : ℕ
  hD : D ≤ finrank K (Submodule.span K (Set.range fun p : Fin m × Fin m =>
    W_Ω (uBase p.1 * der.vec (vBase p.2))) : Submodule K (C_sp → K))
  hgap : m * m - D + 3 < m

attribute [instance] TangentCtx.fintype_C

namespace TangentCtx
variable {K : Type} [Field K] [CharP K 2] [Infinite K]
variable {Ω : Type} [Fintype Ω] {m : ℕ}

omit [Infinite K] in
/-- Helper: degree bound and leading coefficient of the determinant of a matrix `X • A + B`
    over `K[X]` of size `n × n`. -/
private lemma det_linear_pencil_coeff {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    let M : Matrix (Fin n) (Fin n) K[X] :=
      Matrix.of fun r c => Polynomial.X * Polynomial.C (A r c) + Polynomial.C (B r c)
    (∀ d > n, M.det.coeff d = 0) ∧ M.det.coeff n = A.det := by
  intro M
  -- Generalize to a product over any finite set `s : Finset (Fin n)` of linear polynomials.
  have hprod : ∀ (s : Finset (Fin n)) (a b : Fin n → K),
      (∀ d > s.card, (∏ i ∈ s, (Polynomial.X * Polynomial.C (a i) + Polynomial.C (b i))).coeff d = 0) ∧
      (∏ i ∈ s, (Polynomial.X * Polynomial.C (a i) + Polynomial.C (b i))).coeff s.card =
        ∏ i ∈ s, a i := by
    intro s a b
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty, Finset.prod_empty]
      exact ⟨fun d hd => Polynomial.coeff_one.trans (by simp [show d ≠ 0 by omega]),
        by simp⟩
    | insert x s hx ih =>
      rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, Finset.prod_insert hx]
      set P : K[X] := ∏ i ∈ s, (Polynomial.X * Polynomial.C (a i) + Polynomial.C (b i))
      have hmul_coeff : ∀ d : ℕ,
          ((Polynomial.X * Polynomial.C (a x) + Polynomial.C (b x)) * P).coeff d =
            (if d = 0 then 0 else a x * P.coeff (d - 1)) + b x * P.coeff d := by
        intro d
        rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]
        congr 1
        cases d with
        | zero => simp
        | succ d' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      constructor
      · intro d hd
        rw [hmul_coeff d]
        have hd0 : d ≠ 0 := by omega
        have hd1 : d - 1 > s.card := by omega
        have hd2 : d > s.card := by omega
        simp [hd0, ih.1 (d - 1) hd1, ih.1 d hd2]
      · rw [hmul_coeff (s.card + 1)]
        have hgt : s.card + 1 > s.card := Nat.lt_succ_self _
        simp [ih.1 (s.card + 1) hgt, ih.2]
  have hdet_eq : M.det = ∑ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, (Polynomial.X * Polynomial.C (A (σ i) i) + Polynomial.C (B (σ i) i)) := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsign : (Equiv.Perm.sign σ : K[X]) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · rw [h1]; simp
      · rw [hm1]
        change ((-1 : ℤ) : K[X]) = 1
        push_cast
        exact char2_ring_neg_one
    have hsign_smul : Equiv.Perm.sign σ •
        ∏ i : Fin n, M (σ i) i = (Equiv.Perm.sign σ : K[X]) * ∏ i : Fin n, M (σ i) i := by
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hsign_smul, hsign, one_mul]
    rfl
  have hAdet_eq : A.det = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A (σ i) i := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsign : (Equiv.Perm.sign σ : K) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · rw [h1]; simp
      · rw [hm1]
        change ((-1 : ℤ) : K) = 1
        push_cast
        exact char2_ring_neg_one
    have hsign_smul : Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i =
        (Equiv.Perm.sign σ : K) * ∏ i : Fin n, A (σ i) i := by
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hsign_smul, hsign, one_mul]
  constructor
  · intro d hd
    have hc : M.det.coeff d = ∑ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, (Polynomial.X * Polynomial.C (A (σ i) i) + Polynomial.C (B (σ i) i))).coeff d := by
      have h := congrArg (Polynomial.lcoeff K d) hdet_eq
      simpa [Polynomial.lcoeff_apply] using h
    rw [hc]
    apply Finset.sum_eq_zero
    intro σ _
    exact (hprod Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i)).1 d
      (by simpa using hd)
  · have hc : M.det.coeff n = ∑ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, (Polynomial.X * Polynomial.C (A (σ i) i) + Polynomial.C (B (σ i) i))).coeff n := by
      have h := congrArg (Polynomial.lcoeff K n) hdet_eq
      simpa [Polynomial.lcoeff_apply] using h
    rw [hc, hAdet_eq]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h := (hprod Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i)).2
    simpa using h

/-- **Exceptional Pencil Theorem (Section 2.3)**:
    Given linearly independent `h, k₀ ∈ U` with `finrank (h V ⊔ k₀ V) = m + 1`, let
    `Ω_hk = { i : Ω | h i ≠ 0 ∨ k₀ i ≠ 0 }` and let `ratios` be the set of distinct projective
    ratios `[h i : k₀ i]` for `i ∈ Ω_hk`. Then:
    1. Every two coordinates in `Ω_hk` with the same ratio have proportional evaluations on `V`.
    2. Any `m` coordinates in `Ω_hk` with pairwise distinct ratios form an evaluation basis for `V`.
    3. `3 * m + 1 ≤ 2 * ratios.card + (m * m - D)`. -/
theorem exceptional_pencil (T : TangentCtx K Ω m) {h k₀ : Ω → K}
    (hhU : h ∈ T.U) (hk0U : k₀ ∈ T.U)
    (hhk_indep : ∀ c₁ c₂ : K, c₁ • h + c₂ • k₀ = 0 → c₁ = 0 ∧ c₂ = 0)
    (hsum_dim : finrank K ((T.V.map (diagMul h)) ⊔ (T.V.map (diagMul k₀)) : Submodule K (Ω → K)) =
      m + 1) :
    let Ωhk : Finset Ω := Finset.univ.filter (fun i => h i ≠ 0 ∨ k₀ i ≠ 0)
    let ratios : Finset (K × K) := Ωhk.image (fun i => canonRatio (h i) (k₀ i))
    (∀ i₁ ∈ Ωhk, ∀ i₂ ∈ Ωhk, canonRatio (h i₁) (k₀ i₁) = canonRatio (h i₂) (k₀ i₂) →
      ∃ d : K, d ≠ 0 ∧ ∀ v ∈ T.V, v i₂ = d * v i₁) ∧
    (∀ pts : Fin m → Ω, (∀ t : Fin m, pts t ∈ Ωhk) →
      Function.Injective (fun t => canonRatio (h (pts t)) (k₀ (pts t))) →
      ActiveCtx.IsEvalBasis T.V pts) ∧
    3 * m + 1 ≤ 2 * ratios.card + (m * m - T.D) := by
  intro Ωhk ratios
  have hm4 : 4 ≤ m := T.hm
  have hh_ne : h ≠ 0 := fun h0 => by
    have := (hhk_indep 1 0 (by simp [h0])).1
    exact one_ne_zero this
  have hk0_ne : k₀ ≠ 0 := fun h0 => by
    have := (hhk_indep 0 1 (by simp [h0])).2
    exact one_ne_zero this
  -- Step 1: Relation space `ℛ = ker ((a, b') ↦ h * a + k₀ * b') ≤ V × V`, of dimension `m - 1`.
  -- Keep `ℛ` as an opaque `V × V` subspace (`φ_rel : T.V × T.V →ₗ[K] Ω → K`).
  let φ_rel : (T.V × T.V) →ₗ[K] (Ω → K) :=
    { toFun := fun p => h * p.1.1 + k₀ * p.2.1
      map_add' := fun p₁ p₂ => by
        change h * (p₁.1.1 + p₂.1.1) + k₀ * (p₁.2.1 + p₂.2.1) =
          (h * p₁.1.1 + k₀ * p₁.2.1) + (h * p₂.1.1 + k₀ * p₂.2.1)
        ring
      map_smul' := fun c p => by
        change h * (c • p.1.1) + k₀ * (c • p.2.1) = c • (h * p.1.1 + k₀ * p.2.1)
        rw [smul_add, mul_smul_comm, mul_smul_comm] }
  let ℛ : Submodule K (T.V × T.V) := LinearMap.ker φ_rel
  have hrange_rel : LinearMap.range φ_rel =
      (T.V.map (diagMul h)) ⊔ (T.V.map (diagMul k₀)) := by
    apply le_antisymm
    · rintro _ ⟨⟨a, b'⟩, rfl⟩
      exact Submodule.add_mem_sup ⟨a.1, a.2, rfl⟩ ⟨b'.1, b'.2, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨a, haV, rfl⟩
        exact ⟨(⟨a, haV⟩, 0), by ext i; simp [φ_rel]⟩
      · rintro _ ⟨b', hbV, rfl⟩
        exact ⟨(0, ⟨b', hbV⟩), by ext i; simp [φ_rel]⟩
  have hdimℛ : finrank K ℛ = m - 1 := by
    have hrn := φ_rel.finrank_range_add_finrank_ker
    rw [hrange_rel, hsum_dim, Module.finrank_prod, T.hdimV] at hrn
    change m + 1 + finrank K ℛ = m + m at hrn
    omega
  -- Step 2: Pencil map `ψ (x, y) : ℛ →ₗ[K] V`, `(a, b') ↦ x • a + y • b'`, injective for `(x, y) ≠ 0`.
  let ψ : K → K → (ℛ →ₗ[K] T.V) := fun x y =>
    { toFun := fun r => x • r.1.1 + y • r.1.2
      map_add' := fun r₁ r₂ => by
        change x • (r₁.1.1 + r₂.1.1) + y • (r₁.1.2 + r₂.1.2) =
          (x • r₁.1.1 + y • r₁.1.2) + (x • r₂.1.1 + y • r₂.1.2)
        rw [smul_add, smul_add]; abel
      map_smul' := fun c r => by
        change x • (c • r.1.1) + y • (c • r.1.2) = c • (x • r.1.1 + y • r.1.2)
        rw [smul_add, smul_comm x c, smul_comm y c] }
  have hψ_inj : ∀ x y : K, (x ≠ 0 ∨ y ≠ 0) → Function.Injective (ψ x y) := by
    intro x y hxy r₁ r₂ hEq
    suffices h0 : r₁ - r₂ = 0 from sub_eq_zero.mp h0
    set r : ℛ := r₁ - r₂
    have hr_ker : ψ x y r = 0 := by
      have hsub : ψ x y (r₁ - r₂) = ψ x y r₁ - ψ x y r₂ := by
        apply Subtype.ext
        change x • (r₁.1.1.1 - r₂.1.1.1) + y • (r₁.1.2.1 - r₂.1.2.1) =
          (x • r₁.1.1.1 + y • r₁.1.2.1) - (x • r₂.1.1.1 + y • r₂.1.2.1)
        ext i; simp; ring
      change ψ x y (r₁ - r₂) = 0
      rw [hsub, hEq, sub_self]
    have hr0 : x • r.1.1.1 + y • r.1.2.1 = 0 := congrArg Subtype.val hr_ker
    have hrel : h * r.1.1.1 + k₀ * r.1.2.1 = 0 := LinearMap.mem_ker.mp r.2
    -- Eliminate `b'` (or `a`): `(y • h + x • k₀) * a = 0` (in char 2)!
    have hkill_a : (y • h + x • k₀) * r.1.1.1 = 0 := by
      ext i
      have h1 : x * r.1.1.1 i + y * r.1.2.1 i = 0 := congrFun hr0 i
      have h2 : h i * r.1.1.1 i + k₀ i * r.1.2.1 i = 0 := congrFun hrel i
      have hcalc : (y * h i + x * k₀ i) * r.1.1.1 i =
          y * (h i * r.1.1.1 i + k₀ i * r.1.2.1 i) + k₀ i * (x * r.1.1.1 i + y * r.1.2.1 i) := by
        have h2t : k₀ i * (y * r.1.2.1 i) + k₀ i * (y * r.1.2.1 i) = 0 := char2_add_self _
        calc
          (y * h i + x * k₀ i) * r.1.1.1 i
              = (y * h i + x * k₀ i) * r.1.1.1 i +
                  (k₀ i * (y * r.1.2.1 i) + k₀ i * (y * r.1.2.1 i)) := by rw [h2t, add_zero]
          _ = y * (h i * r.1.1.1 i + k₀ i * r.1.2.1 i) +
                k₀ i * (x * r.1.1.1 i + y * r.1.2.1 i) := by ring
      change (y * h i + x * k₀ i) * r.1.1.1 i = 0
      rw [hcalc, h1, h2, mul_zero, mul_zero, add_zero]
    have hyx_ne : y • h + x • k₀ ≠ 0 := by
      intro h0
      obtain ⟨hy0, hx0⟩ := hhk_indep y x h0
      rcases hxy with hx | hy
      · exact hx hx0
      · exact hy hy0
    have ha0 : r.1.1.1 = 0 :=
      (T.hno_zd (y • h + x • k₀) (T.U.add_mem (T.U.smul_mem y hhU) (T.U.smul_mem x hk0U))
        r.1.1.1 r.1.1.2 hkill_a).resolve_left hyx_ne
    rw [ha0, mul_zero, zero_add] at hrel
    have hb0 : r.1.2.1 = 0 := (T.hno_zd k₀ hk0U r.1.2.1 r.1.2.2 hrel).resolve_left hk0_ne
    exact Subtype.ext (Prod.ext (Subtype.ext ha0) (Subtype.ext hb0))
  -- For `i ∈ Ωhk`, `range (ψ (h i) (k₀ i)) = ker (ev_i : V → K)`.
  let evV : Ω → (T.V →ₗ[K] K) := fun i => (LinearMap.proj i).comp T.V.subtype
  have hrange_ψ_eq_ker : ∀ i ∈ Ωhk,
      LinearMap.range (ψ (h i) (k₀ i)) = LinearMap.ker (evV i) := by
    intro i hi
    have hhi : h i ≠ 0 ∨ k₀ i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hle : LinearMap.range (ψ (h i) (k₀ i)) ≤ LinearMap.ker (evV i) := by
      rintro _ ⟨r, rfl⟩
      rw [LinearMap.mem_ker]
      exact congrFun (LinearMap.mem_ker.mp r.2) i
    have hdimL : finrank K (LinearMap.range (ψ (h i) (k₀ i))) = m - 1 := by
      have heq := (LinearEquiv.ofInjective (ψ (h i) (k₀ i)) (hψ_inj (h i) (k₀ i) hhi)).finrank_eq
      rw [← heq, hdimℛ]
    have hdimR : finrank K (LinearMap.ker (evV i)) = m - 1 := by
      obtain ⟨v, hvV, hvi⟩ := T.hactV i
      have hsurj : Function.Surjective (evV i) := fun c =>
        ⟨(c * (v i)⁻¹) • ⟨v, hvV⟩, by
          change (c * (v i)⁻¹) * v i = c; rw [mul_assoc, inv_mul_cancel₀ hvi, mul_one]⟩
      have hrn := (evV i).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, T.hdimV] at hrn
      omega
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdimL, hdimR])
  -- Conclusion 1: Same ratio in `Ωhk` ⇒ proportional evaluations on `V`!
  have hpart1 : ∀ i₁ ∈ Ωhk, ∀ i₂ ∈ Ωhk,
      canonRatio (h i₁) (k₀ i₁) = canonRatio (h i₂) (k₀ i₂) →
      ∃ d : K, d ≠ 0 ∧ ∀ v ∈ T.V, v i₂ = d * v i₁ := by
    intro i₁ hi₁ i₂ hi₂ hrat
    have h1 : h i₁ ≠ 0 ∨ k₀ i₁ ≠ 0 := (Finset.mem_filter.mp hi₁).2
    have h2 : h i₂ ≠ 0 ∨ k₀ i₂ ≠ 0 := (Finset.mem_filter.mp hi₂).2
    obtain ⟨c, hc, hh2, hk2⟩ := (canonRatio_eq_iff h1 h2).mp hrat
    have hsame_ker : LinearMap.ker (evV i₁) = LinearMap.ker (evV i₂) := by
      rw [← hrange_ψ_eq_ker i₁ hi₁, ← hrange_ψ_eq_ker i₂ hi₂]
      have hψ_scale : ψ (h i₂) (k₀ i₂) = c • ψ (h i₁) (k₀ i₁) := by
        apply LinearMap.ext; intro r
        change h i₂ • r.1.1 + k₀ i₂ • r.1.2 = c • (h i₁ • r.1.1 + k₀ i₁ • r.1.2)
        rw [hh2, hk2, smul_add, mul_smul, mul_smul]
      rw [hψ_scale]
      ext v
      constructor
      · rintro ⟨r, rfl⟩
        refine ⟨c⁻¹ • r, ?_⟩
        simp only [LinearMap.smul_apply, map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
      · rintro ⟨r, rfl⟩
        refine ⟨c • r, ?_⟩
        simp only [LinearMap.smul_apply, map_smul]
    obtain ⟨v₀, hv₀V, hv₀i₁⟩ := T.hactV i₁
    have hv₀i₂ : v₀ i₂ ≠ 0 := by
      intro h0
      have hmem : (⟨v₀, hv₀V⟩ : T.V) ∈ LinearMap.ker (evV i₂) := h0
      rw [← hsame_ker] at hmem
      exact hv₀i₁ hmem
    refine ⟨v₀ i₂ / v₀ i₁, div_ne_zero hv₀i₂ hv₀i₁, fun v hvV => ?_⟩
    let w : T.V := ⟨v, hvV⟩ - (v i₁ / v₀ i₁) • ⟨v₀, hv₀V⟩
    have hw1 : w ∈ LinearMap.ker (evV i₁) := by
      rw [LinearMap.mem_ker]
      change v i₁ - (v i₁ / v₀ i₁) * v₀ i₁ = 0
      rw [div_mul_cancel₀ _ hv₀i₁, sub_self]
    rw [hsame_ker, LinearMap.mem_ker] at hw1
    have hw2 : v i₂ - (v i₁ / v₀ i₁) * v₀ i₂ = 0 := hw1
    have := sub_eq_zero.mp hw2
    rw [this]; ring
  -- Step 3: Homogeneous degree `m - 1` minors for Conclusion 2!
  -- Obtain a basis of `ℛ` directly via `bℛ_vecs : Fin m' → ℛ` (keeping `R_ty := ↥ℛ` opaque to avoid `whnf`!).
  let m' : ℕ := m - 1
  have hm_eq : m' + 1 = m := by omega
  obtain ⟨bℛ⟩ : Nonempty (Module.Basis (Fin m') K ℛ) :=
    ⟨finBasisOfDim (K := K) (V := ℛ) hdimℛ⟩
  obtain ⟨bV⟩ : Nonempty (Module.Basis (Fin (m' + 1)) K T.V) :=
    ⟨finBasisOfDim (K := K) (V := T.V) (by rw [T.hdimV, hm_eq])⟩
  let A_mat : Matrix (Fin m') (Fin (m' + 1)) K := Matrix.of fun r c => bV.repr (bℛ r).1.1 c
  let B_mat : Matrix (Fin m') (Fin (m' + 1)) K := Matrix.of fun r c => bV.repr (bℛ r).1.2 c
  let M_eval : K → K → Matrix (Fin m') (Fin (m' + 1)) K :=
    fun x y => Matrix.of fun r c => x * A_mat r c + y * B_mat r c
  let μ : K → K → Fin (m' + 1) → K :=
    fun x y j => ((M_eval x y).submatrix id j.succAbove).det
  -- For every `(x, y) ≠ (0, 0)`, `v ↦ ∑ j, bV.repr v j * μ x y j` annihilates `range (ψ x y)` and is nonzero.
  have hμ_kill : ∀ (x y : K) (r : ℛ), ∑ j : Fin (m' + 1), bV.repr (ψ x y r) j * μ x y j = 0 := by
    intro x y r
    have hr_repr : r = ∑ t : Fin m', bℛ.repr r t • bℛ t := (bℛ.sum_repr r).symm
    have hψ_coord : ∀ j : Fin (m' + 1), bV.repr (ψ x y r) j =
        ∑ t : Fin m', bℛ.repr r t * M_eval x y t j := by
      intro j
      have hlin := congrArg (bV.coord j ∘ₗ ψ x y) hr_repr
      rw [map_sum] at hlin
      change (bV.coord j ∘ₗ ψ x y) r = _
      rw [hlin]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, smul_eq_mul]
      congr 1
      change bV.repr (x • (bℛ t).1.1 + y • (bℛ t).1.2) j = x * A_mat t j + y * B_mat t j
      simp [map_add, map_smul, A_mat, B_mat]
    simp_rw [hψ_coord, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro t _
    have hfac : ∑ j : Fin (m' + 1), bℛ.repr r t * M_eval x y t j * μ x y j =
        bℛ.repr r t * ∑ j : Fin (m' + 1), M_eval x y t j * μ x y j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac]
    suffices hrow : ∑ j : Fin (m' + 1), M_eval x y t j * μ x y j = 0 by rw [hrow, mul_zero]
    -- Build the `(m'+1) × (m'+1)` matrix with row `0` = row `t` of `M_eval x y` and rows `1..m'` = `M_eval x y`!
    let Q : Matrix (Fin (m' + 1)) (Fin (m' + 1)) K :=
      Matrix.of fun r c => Fin.cases (M_eval x y t c) (fun r' => M_eval x y r' c) r
    have hQdet0 : Q.det = 0 :=
      Matrix.det_zero_of_row_eq (Fin.succ_ne_zero t).symm (by ext c; simp [Q])
    rw [Matrix.det_succ_row_zero] at hQdet0
    have hexp : ∑ j : Fin (m' + 1), (-1 : K) ^ (j : ℕ) * Q 0 j * (Q.submatrix Fin.succ j.succAbove).det =
        ∑ j : Fin (m' + 1), M_eval x y t j * μ x y j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm1 : (-1 : K) ^ (j : ℕ) = 1 := by rw [char2_ring_neg_one, one_pow]
      have hsub : Q.submatrix Fin.succ j.succAbove = (M_eval x y).submatrix id j.succAbove := by
        ext r c; simp [Q]
      rw [hm1, one_mul, hsub]
      rfl
    rw [← hexp, hQdet0]
  have hμ_ne : ∀ x y : K, (x ≠ 0 ∨ y ≠ 0) → ∃ j : Fin (m' + 1), μ x y j ≠ 0 := by
    intro x y hxy
    -- The `m'` rows of `M_eval x y` are linearly independent in `Fin (m'+1) → K` because `ψ x y` is injective!
    have hrows_indep : LinearIndependent K (fun r : Fin m' => fun c : Fin (m' + 1) => M_eval x y r c) := by
      refine Fintype.linearIndependent_iff.mpr fun coef hsum => ?_
      have hψ0 : ψ x y (∑ r : Fin m', coef r • bℛ r) = 0 := by
        apply bV.repr.injective
        ext c
        have hlin : bV.repr (ψ x y (∑ r : Fin m', coef r • bℛ r)) c =
            ∑ r : Fin m', coef r * M_eval x y r c := by
          change (bV.coord c ∘ₗ ψ x y) (∑ r : Fin m', coef r • bℛ r) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_smul, smul_eq_mul]
          congr 1
          change bV.repr (x • (bℛ r).1.1 + y • (bℛ r).1.2) c = M_eval x y r c
          simp [M_eval, A_mat, B_mat, map_add, map_smul]
        rw [hlin, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        have hc := congrFun hsum c
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc
      have hsum0 : ∑ r : Fin m', coef r • bℛ r = 0 := hψ_inj x y hxy (hψ0.trans (map_zero _).symm)
      intro r
      have hrepr0 := congrArg (fun x => bℛ.repr x r) hsum0
      rw [bℛ.repr_sum_self, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hrepr0
      exact hrepr0
    -- By `not_linearIndependent_iff_all_minors_zero`, some `idx : Fin m' → Fin (m'+1)` has nonzero det!
    have hex_idx : ∃ idx : Fin m' → Fin (m' + 1),
        (Matrix.of fun r c : Fin m' => M_eval x y r (idx c)).det ≠ 0 := by
      by_contra hall
      push Not at hall
      have hdep : ¬ LinearIndependent K (fun r : Fin m' => fun c : Fin (m' + 1) => M_eval x y r c) := by
        rw [not_linearIndependent_iff_all_minors_zero]
        intro idx
        have h := hall idx
        have hT : (Matrix.of fun i j : Fin m' => M_eval x y j (idx i)).det =
            (Matrix.of fun r c : Fin m' => M_eval x y r (idx c)).det := by
          rw [← Matrix.det_transpose]
          rfl
        rw [hT]; exact h
      exact hdep hrows_indep
    obtain ⟨idx, hidx_det⟩ := hex_idx
    -- `idx` must be injective (otherwise two columns match ⇒ `det = 0`), so its image omits some `j₀`!
    have hidx_inj : Function.Injective idx := by
      intro c₁ c₂ hEq
      by_contra hne
      exact hidx_det (Matrix.det_zero_of_column_eq hne (fun r => by simp [hEq]))
    have hcard_lt : (Finset.univ.image idx).card < (Finset.univ : Finset (Fin (m' + 1))).card := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
      omega
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    -- `idx` and `j₀.succAbove` have the same image `univ \ {j₀}`, so they differ by a permutation `σ`!
    have himg : Finset.univ.image idx = Finset.univ.image j₀.succAbove := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        rw [Finset.mem_image]
        have hne : k ≠ j₀ := fun h => hj₀ (h ▸ hk)
        obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨t, Finset.mem_univ t, rfl⟩
      · rw [Finset.card_image_of_injective _ hidx_inj,
          Finset.card_image_of_injective _ j₀.succAbove_right_injective]
    have hbi : ∀ c : Fin m', ∃ t : Fin m', j₀.succAbove t = idx c := by
      intro c
      have hc : idx c ∈ Finset.univ.image j₀.succAbove := himg ▸ Finset.mem_image_of_mem idx (Finset.mem_univ c)
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hc
      exact ⟨t, ht⟩
    choose σf hσf using hbi
    have hσf_inj : Function.Injective σf := fun c₁ c₂ h =>
      hidx_inj ((hσf c₁).symm.trans ((congrArg j₀.succAbove h).trans (hσf c₂)))
    let σ : Equiv.Perm (Fin m') := Equiv.ofBijective σf ⟨hσf_inj, Finite.injective_iff_surjective.mp hσf_inj⟩
    have hmat_eq : (Matrix.of fun r c : Fin m' => M_eval x y r (idx c)) =
        ((M_eval x y).submatrix id j₀.succAbove).submatrix id σ := by
      ext r c
      change M_eval x y r (idx c) = M_eval x y r (j₀.succAbove (σf c))
      rw [hσf c]
    refine ⟨j₀, ?_⟩
    intro hμ0
    apply hidx_det
    have hμ0' : ((M_eval x y).submatrix id j₀.succAbove).det = 0 := hμ0
    rw [hmat_eq, Matrix.det_permute', hμ0', mul_zero]
  -- For `i ∈ Ωhk`, `v ↦ ∑ j, bV.repr v j * μ (h i) (k₀ i) j` is a nonzero scalar multiple of `evV i`!
  have hμ_prop_ev : ∀ i ∈ Ωhk,
      ∃ c : K, c ≠ 0 ∧ ∀ v : T.V, ∑ j : Fin (m' + 1), bV.repr v j * μ (h i) (k₀ i) j = c * v.1 i := by
    intro i hi
    have hhi : h i ≠ 0 ∨ k₀ i ≠ 0 := (Finset.mem_filter.mp hi).2
    let fμ : T.V →ₗ[K] K :=
      { toFun := fun v => ∑ j : Fin (m' + 1), bV.repr v j * μ (h i) (k₀ i) j
        map_add' := fun v₁ v₂ => by simp [map_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun s v => by simp [map_smul, mul_assoc, Finset.mul_sum] }
    have hfμ_kill : LinearMap.ker (evV i) ≤ LinearMap.ker fμ := by
      rw [← hrange_ψ_eq_ker i hi]
      rintro _ ⟨r, rfl⟩
      exact hμ_kill (h i) (k₀ i) r
    obtain ⟨v₀, hv₀V, hv₀i⟩ := T.hactV i
    have hfμ_ne : fμ ⟨v₀, hv₀V⟩ ≠ 0 := by
      intro h0
      obtain ⟨j₀, hj₀⟩ := hμ_ne (h i) (k₀ i) hhi
      have hkill_bV : fμ (bV j₀) = 0 := by
        let w : T.V := bV j₀ - ((bV j₀).1 i / v₀ i) • ⟨v₀, hv₀V⟩
        have hw : w ∈ LinearMap.ker (evV i) := by
          rw [LinearMap.mem_ker]
          change (bV j₀).1 i - ((bV j₀).1 i / v₀ i) * v₀ i = 0
          rw [div_mul_cancel₀ _ hv₀i, sub_self]
        have hfw : fμ w = 0 := hfμ_kill hw
        simp only [w, map_sub, map_smul, h0, smul_zero, sub_zero] at hfw
        exact hfw
      have hval : fμ (bV j₀) = μ (h i) (k₀ i) j₀ := by
        change ∑ j : Fin (m' + 1), bV.repr (bV j₀) j * μ (h i) (k₀ i) j = _
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hne; simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne]
        · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
      exact hj₀ (hval.symm.trans hkill_bV)
    refine ⟨fμ ⟨v₀, hv₀V⟩ / v₀ i, div_ne_zero hfμ_ne hv₀i, fun v => ?_⟩
    let w : T.V := v - (v.1 i / v₀ i) • ⟨v₀, hv₀V⟩
    have hw : w ∈ LinearMap.ker (evV i) := by
      rw [LinearMap.mem_ker]
      change v.1 i - (v.1 i / v₀ i) * v₀ i = 0
      rw [div_mul_cancel₀ _ hv₀i, sub_self]
    have hfw : fμ w = 0 := hfμ_kill hw
    simp only [w, map_sub, map_smul, smul_eq_mul] at hfw
    have heq := sub_eq_zero.mp hfw
    change fμ v = _
    rw [heq]; ring
  -- Conclusion 2: Any `m` points in `Ωhk` with pairwise distinct ratios form an eval basis of `V`!
  have hpart2 : ∀ pts : Fin m → Ω, (∀ t : Fin m, pts t ∈ Ωhk) →
      Function.Injective (fun t => canonRatio (h (pts t)) (k₀ (pts t))) →
      ActiveCtx.IsEvalBasis T.V pts := by
    intro pts hpts_mem hpts_inj
    have hinj : Function.Injective (ActiveCtx.evalAt T.V pts) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv_ker
      -- Build univariate polynomial `P(X) = ∑ j, C (bV.repr v j) * μ_poly j` of degree `≤ m'`.
      let M_poly : Matrix (Fin m') (Fin (m' + 1)) K[X] :=
        Matrix.of fun r c => Polynomial.X * Polynomial.C (A_mat r c) + Polynomial.C (B_mat r c)
      let μ_poly : Fin (m' + 1) → K[X] := fun j => (M_poly.submatrix id j.succAbove).det
      let P : K[X] := ∑ j : Fin (m' + 1), Polynomial.C (bV.repr v j) * μ_poly j
      have hP_eval : ∀ r : K, P.eval r = ∑ j : Fin (m' + 1), bV.repr v j * μ r 1 j := by
        intro r
        have h1 : Polynomial.evalRingHom r P =
            ∑ j : Fin (m' + 1), Polynomial.evalRingHom r (Polynomial.C (bV.repr v j) * μ_poly j) :=
          map_sum (Polynomial.evalRingHom r) _ _
        change Polynomial.evalRingHom r P = _
        rw [h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
        congr 1
        have hmap : (μ_poly j).eval r =
            ((M_poly.submatrix id j.succAbove).map (Polynomial.evalRingHom r)).det :=
          RingHom.map_det (Polynomial.evalRingHom r) (M_poly.submatrix id j.succAbove)
        rw [hmap]
        congr 1
        ext a b
        simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, M_poly, M_eval, Matrix.of_apply,
          Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C, one_mul]
      have hP_coeff : (∀ d > m', P.coeff d = 0) ∧
          P.coeff m' = ∑ j : Fin (m' + 1), bV.repr v j * μ 1 0 j := by
        have hcoeff_sum : ∀ d : ℕ, P.coeff d = ∑ j : Fin (m' + 1), bV.repr v j * (μ_poly j).coeff d := by
          intro d
          change Polynomial.lcoeff K d P = _
          dsimp only [P]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
        have hM_sub : ∀ j : Fin (m' + 1),
            M_poly.submatrix id j.succAbove =
              Matrix.of fun r c => Polynomial.X * Polynomial.C ((A_mat.submatrix id j.succAbove) r c) +
                Polynomial.C ((B_mat.submatrix id j.succAbove) r c) := fun j => by
          ext r c; simp [M_poly]
        constructor
        · intro d hd
          rw [hcoeff_sum d]
          apply Finset.sum_eq_zero
          intro j _
          have h0 := (det_linear_pencil_coeff (A_mat.submatrix id j.succAbove)
            (B_mat.submatrix id j.succAbove)).1 d hd
          have hμj : (μ_poly j).coeff d = 0 := by
            dsimp only [μ_poly]; rw [hM_sub j]; exact h0
          rw [hμj, mul_zero]
        · rw [hcoeff_sum m']
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          have hlead := (det_linear_pencil_coeff (A_mat.submatrix id j.succAbove)
            (B_mat.submatrix id j.succAbove)).2
          have hμ10 : μ 1 0 j = (A_mat.submatrix id j.succAbove).det := by
            dsimp only [μ]; congr 1; ext a b; simp [M_eval]
          rw [hμ10]
          dsimp only [μ_poly]; rw [hM_sub j]; exact hlead
      -- Each `pts t` with `k₀ (pts t) ≠ 0` gives a root `h (pts t) / k₀ (pts t)` of `P`!
      have hμ_homog : ∀ (c x y : K) (j : Fin (m' + 1)), μ (c * x) (c * y) j = c ^ m' * μ x y j := by
        intro c x y j
        have hsc : (M_eval (c * x) (c * y)).submatrix id j.succAbove =
            c • ((M_eval x y).submatrix id j.succAbove) := by
          ext a b; simp [M_eval]; ring
        change ((M_eval (c * x) (c * y)).submatrix id j.succAbove).det = _
        rw [hsc, Matrix.det_smul, Fintype.card_fin]
      have hroot_of_fin : ∀ t : Fin m, k₀ (pts t) ≠ 0 → P.eval (h (pts t) / k₀ (pts t)) = 0 := by
        intro t hkt
        rw [hP_eval]
        obtain ⟨c, _, hc⟩ := hμ_prop_ev (pts t) (hpts_mem t)
        have hv0 : v.1 (pts t) = 0 := congrFun (LinearMap.mem_ker.mp hv_ker) t
        have hsum0 : ∑ j : Fin (m' + 1), bV.repr v j * μ (h (pts t)) (k₀ (pts t)) j = 0 := by
          rw [hc v, hv0, mul_zero]
        have hrat : ∀ j, μ (h (pts t)) (k₀ (pts t)) j =
            (k₀ (pts t)) ^ m' * μ (h (pts t) / k₀ (pts t)) 1 j := by
          intro j
          have h1 := hμ_homog (k₀ (pts t)) (h (pts t) / k₀ (pts t)) 1 j
          rw [mul_div_cancel₀ _ hkt, mul_one] at h1
          exact h1
        simp_rw [hrat] at hsum0
        have hfact : (k₀ (pts t)) ^ m' * ∑ j : Fin (m' + 1), bV.repr v j *
            μ (h (pts t) / k₀ (pts t)) 1 j = 0 := by
          rw [Finset.mul_sum, ← hsum0]
          refine Finset.sum_congr rfl fun j _ => by ring
        exact (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero m' hkt)
      have hlead_of_inf : ∀ t : Fin m, k₀ (pts t) = 0 → P.coeff m' = 0 := by
        intro t hkt
        rw [hP_coeff.2]
        have hht : h (pts t) ≠ 0 :=
          ((Finset.mem_filter.mp (hpts_mem t)).2).resolve_right (not_not.mpr hkt)
        obtain ⟨c, _, hc⟩ := hμ_prop_ev (pts t) (hpts_mem t)
        have hv0 : v.1 (pts t) = 0 := congrFun (LinearMap.mem_ker.mp hv_ker) t
        have hsum0 : ∑ j : Fin (m' + 1), bV.repr v j * μ (h (pts t)) (k₀ (pts t)) j = 0 := by
          rw [hc v, hv0, mul_zero]
        have hrat : ∀ j, μ (h (pts t)) (k₀ (pts t)) j = (h (pts t)) ^ m' * μ 1 0 j := by
          intro j
          have h1 := hμ_homog (h (pts t)) 1 0 j
          rw [mul_one, mul_zero] at h1
          rw [hkt]; exact h1
        simp_rw [hrat] at hsum0
        have hfact : (h (pts t)) ^ m' * ∑ j : Fin (m' + 1), bV.repr v j * μ 1 0 j = 0 := by
          rw [Finset.mul_sum]
          calc
            ∑ j : Fin (m' + 1), (h (pts t)) ^ m' * (bV.repr v j * μ 1 0 j)
                = ∑ j : Fin (m' + 1), bV.repr v j * ((h (pts t)) ^ m' * μ 1 0 j) :=
                  Finset.sum_congr rfl fun j _ => by ring
            _ = 0 := hsum0
        exact (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero m' hht)
      -- Deduce `P = 0` by comparing root count with `P.natDegree`!
      have hP_zero : P = 0 := by
        by_contra hPne
        let finIdx : Finset (Fin m) := Finset.univ.filter (fun t => k₀ (pts t) ≠ 0)
        let rSet : Finset K := finIdx.image (fun t => h (pts t) / k₀ (pts t))
        have hrSet_card : rSet.card = finIdx.card := by
          apply Finset.card_image_of_injOn
          intro t₁ ht₁ t₂ ht₂ hEq
          have hk1 : k₀ (pts t₁) ≠ 0 := (Finset.mem_filter.mp ht₁).2
          have hk2 : k₀ (pts t₂) ≠ 0 := (Finset.mem_filter.mp ht₂).2
          apply hpts_inj
          simp [canonRatio, hk1, hk2, hEq]
        have hsub_roots : rSet.val ≤ P.roots := by
          rw [Multiset.le_iff_subset rSet.nodup]
          intro r hr
          rw [Polynomial.mem_roots hPne]
          have hr' : r ∈ rSet := hr
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr'
          exact hroot_of_fin t (Finset.mem_filter.mp ht).2
        have hle_deg : rSet.card ≤ P.natDegree := by
          have h1 : Multiset.card rSet.val ≤ Multiset.card P.roots := Multiset.card_le_card hsub_roots
          have h2 := Polynomial.card_roots' P
          exact h1.trans h2
        have hdeg_le : P.natDegree ≤ m' := by
          by_contra hgt
          push Not at hgt
          exact (Polynomial.leadingCoeff_ne_zero.mpr hPne) (hP_coeff.1 P.natDegree hgt)
        by_cases hall_fin : ∀ t : Fin m, k₀ (pts t) ≠ 0
        · have hfin_univ : finIdx = Finset.univ := by
            ext t; simp [finIdx, hall_fin t]
          rw [hrSet_card, hfin_univ, Finset.card_univ, Fintype.card_fin] at hle_deg
          omega
        · push Not at hall_fin
          obtain ⟨t_inf, ht_inf⟩ := hall_fin
          have hlead0 : P.coeff m' = 0 := hlead_of_inf t_inf ht_inf
          have hdeg_lt : P.natDegree < m' := by
            by_contra hge
            push Not at hge
            have hdeq : P.natDegree = m' := le_antisymm hdeg_le hge
            exact (Polynomial.leadingCoeff_ne_zero.mpr hPne) (by rw [Polynomial.leadingCoeff, hdeq]; exact hlead0)
          -- At most one `t` has `k₀ (pts t) = 0` (since `hpts_inj` is injective on `canonRatio`).
          have hfin_eq : finIdx = Finset.univ.erase t_inf := by
            ext t
            simp only [finIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              and_true]
            constructor
            · intro hkt hEq; exact hkt (hEq ▸ ht_inf)
            · intro hne hkt
              apply hne
              apply hpts_inj
              simp [canonRatio, hkt, ht_inf]
          rw [hrSet_card, hfin_eq, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin] at hle_deg
          omega
      -- Since `P = 0`, `v` vanishes on ALL `i ∈ Ωhk`, hence `h * v = 0`, hence `v = 0`!
      have hv_zero_hk : ∀ i ∈ Ωhk, v.1 i = 0 := by
        intro i hi
        obtain ⟨c, hc, hce⟩ := hμ_prop_ev i hi
        have hsum0 : ∑ j : Fin (m' + 1), bV.repr v j * μ (h i) (k₀ i) j = 0 := by
          by_cases hki : k₀ i ≠ 0
          · have h1 := congrArg (fun p : K[X] => p.eval (h i / k₀ i)) hP_zero
            rw [Polynomial.eval_zero, hP_eval] at h1
            have hrat : ∀ j, μ (h i) (k₀ i) j = (k₀ i) ^ m' * μ (h i / k₀ i) 1 j := fun j => by
              have hsc := hμ_homog (k₀ i) (h i / k₀ i) 1 j
              rwa [mul_div_cancel₀ _ hki, mul_one] at hsc
            simp_rw [hrat]
            calc
              ∑ j : Fin (m' + 1), bV.repr v j * ((k₀ i) ^ m' * μ (h i / k₀ i) 1 j)
                  = (k₀ i) ^ m' * ∑ j : Fin (m' + 1), bV.repr v j * μ (h i / k₀ i) 1 j := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
              _ = (k₀ i) ^ m' * 0 := by rw [h1]
              _ = 0 := mul_zero _
          · push Not at hki
            have h1 := congrArg (fun p : K[X] => p.coeff m') hP_zero
            rw [Polynomial.coeff_zero, hP_coeff.2] at h1
            have hrat : ∀ j, μ (h i) (k₀ i) j = (h i) ^ m' * μ 1 0 j := fun j => by
              have hsc := hμ_homog (h i) 1 0 j
              rw [mul_one, mul_zero] at hsc
              rw [hki]; exact hsc
            simp_rw [hrat]
            calc
              ∑ j : Fin (m' + 1), bV.repr v j * ((h i) ^ m' * μ 1 0 j)
                  = (h i) ^ m' * ∑ j : Fin (m' + 1), bV.repr v j * μ 1 0 j := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
              _ = (h i) ^ m' * 0 := by rw [h1]
              _ = 0 := mul_zero _
        rw [hce v] at hsum0
        exact (mul_eq_zero.mp hsum0).resolve_left hc
      have hhv0 : h * v.1 = 0 := by
        ext i
        by_cases hhi : h i = 0
        · simp [hhi]
        · have hi : i ∈ Ωhk := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hhi⟩
          simp [hv_zero_hk i hi]
      exact Subtype.ext ((T.hno_zd h hhU v.1 v.2 hhv0).resolve_left hh_ne)
    have hdim_eq : finrank K T.V = finrank K (Fin m → K) := by
      rw [T.hdimV, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩
  -- Step 4: Conclusion 3 (`3 * m + 1 ≤ 2 * ratios.card + (m * m - T.D)`).
  have hpart3 : 3 * m + 1 ≤ 2 * ratios.card + (m * m - T.D) := by
    -- Build `M_span = span { h*v_j, k₀*v_j, h*der(v_j), k₀*der(v_j) }` in `Ω → K`.
    let gen : Fin 2 × Fin 2 × Fin m → (Ω → K) := fun ⟨a, b, j⟩ =>
      let u := if a = 0 then h else k₀
      let v := if b = 0 then T.vBase j else T.der.vec (T.vBase j)
      u * v
    let f_span : (Fin 2 × Fin 2 × Fin m → K) →ₗ[K] (Ω → K) :=
      { toFun := fun coef => ∑ x, coef x • gen x
        map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun s c => by simp [mul_smul, Finset.smul_sum] }
    let M_span : Submodule K (Ω → K) := LinearMap.range f_span
    -- Lower bound 1: `h V ⊔ k₀ V ≤ M_span ⊓ ker W_Ω`, so `finrank (M_span ⊓ ker W_Ω) ≥ m + 1`.
    have hM12_le : (T.V.map (diagMul h)) ⊔ (T.V.map (diagMul k₀)) ≤ M_span ⊓ LinearMap.ker T.W_Ω := by
      refine le_inf ?_ ?_
      · refine sup_le ?_ ?_
        · rintro _ ⟨v, hvV, rfl⟩
          have hvV' : v ∈ Submodule.span K (Set.range T.vBase) := by rw [T.hvBase_span]; exact hvV
          rw [Submodule.mem_span_range_iff_exists_fun] at hvV'
          obtain ⟨c, rfl⟩ := hvV'
          refine ⟨fun ⟨a, b, j⟩ => if a = 0 ∧ b = 0 then c j else 0, ?_⟩
          ext i
          simp only [f_span, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, diagMul_apply, Finset.mul_sum]
          rw [Fintype.sum_prod_type, Fintype.sum_eq_single (0 : Fin 2)]
          · rw [Fintype.sum_prod_type, Fintype.sum_eq_single (0 : Fin 2)]
            · refine Finset.sum_congr rfl fun j _ => ?_
              simp [gen]; ring
            · intro b hb; apply Finset.sum_eq_zero; intro j _; simp [hb]
          · intro a ha; apply Finset.sum_eq_zero; rintro ⟨b, j⟩ _; simp [ha]
        · rintro _ ⟨v, hvV, rfl⟩
          have hvV' : v ∈ Submodule.span K (Set.range T.vBase) := by rw [T.hvBase_span]; exact hvV
          rw [Submodule.mem_span_range_iff_exists_fun] at hvV'
          obtain ⟨c, rfl⟩ := hvV'
          refine ⟨fun ⟨a, b, j⟩ => if a = 1 ∧ b = 0 then c j else 0, ?_⟩
          ext i
          simp only [f_span, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, diagMul_apply, Finset.mul_sum]
          rw [Fintype.sum_prod_type, Fintype.sum_eq_single (1 : Fin 2)]
          · rw [Fintype.sum_prod_type, Fintype.sum_eq_single (0 : Fin 2)]
            · refine Finset.sum_congr rfl fun j _ => ?_
              simp [gen]; ring
            · intro b hb; apply Finset.sum_eq_zero; intro j _; simp [hb]
          · intro a ha; apply Finset.sum_eq_zero; rintro ⟨b, j⟩ _; simp [ha]
      · refine sup_le ?_ ?_
        · rintro _ ⟨v, hvV, rfl⟩; exact T.hW_kill h hhU v hvV
        · rintro _ ⟨v, hvV, rfl⟩; exact T.hW_kill k₀ hk0U v hvV
    -- Lower bound 2: `finrank (M_span.map W_Ω) + (m * m - T.D) ≥ 2 * m`!
    -- Extend `{h, k₀}` to a spanning family `{h, k₀, u_2, ..., u_{m-1}}` of `U` via `Submodule.exists_isCompl`!
    let hkSpan : Submodule K T.U := Submodule.span K ({⟨h, hhU⟩, ⟨k₀, hk0U⟩} : Set T.U)
    have hhk_dim : finrank K hkSpan = 2 := by
      let f2 : Fin 2 → T.U := ![⟨h, hhU⟩, ⟨k₀, hk0U⟩]
      have hind2 : LinearIndependent K f2 := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum : c 0 • h + c 1 • k₀ = 0 := by
          have := congrArg Subtype.val hc
          simpa [Fin.sum_univ_two, f2] using this
        obtain ⟨h0, h1⟩ := hhk_indep (c 0) (c 1) hsum
        intro i; fin_cases i <;> assumption
      have hrng : Set.range f2 = ({⟨h, hhU⟩, ⟨k₀, hk0U⟩} : Set T.U) := by
        ext x; constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f2]
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      have hspan_eq : hkSpan = Submodule.span K (Set.range f2) := by
        dsimp only [hkSpan]; rw [hrng]
      rw [hspan_eq, finrank_span_eq_card hind2, Fintype.card_fin]
    obtain ⟨Kcomp, hKcomp⟩ := Submodule.exists_isCompl hkSpan
    have hcomp_sup : hkSpan ⊔ Kcomp = ⊤ := hKcomp.sup_eq_top
    have hcomp_eq : finrank K Kcomp = m - 2 := by
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq hkSpan Kcomp
      rw [hcomp_sup, hKcomp.inf_eq_bot, finrank_top, finrank_bot, add_zero, hhk_dim, T.hdimU] at hgr
      omega
    obtain ⟨bComp⟩ : Nonempty (Module.Basis (Fin (m - 2)) K Kcomp) :=
      ⟨finBasisOfDim (K := K) (V := Kcomp) hcomp_eq⟩
    let tanFull : Submodule K (T.C_sp → K) :=
      Submodule.span K (Set.range fun p : Fin m × Fin m => T.W_Ω (T.uBase p.1 * T.der.vec (T.vBase p.2)))
    let tanRest : Submodule K (T.C_sp → K) :=
      Submodule.span K (Set.range fun p : Fin (m - 2) × Fin m =>
        T.W_Ω ((bComp p.1).1.1 * T.der.vec (T.vBase p.2)))
    have htan_le : tanFull ≤ M_span.map T.W_Ω ⊔ tanRest := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨r, j⟩, rfl⟩
      dsimp only
      have hu_mem : (⟨T.uBase r, T.huBase_mem r⟩ : T.U) ∈ hkSpan ⊔ Kcomp := by
        rw [hcomp_sup]; trivial
      rcases Submodule.mem_sup.mp hu_mem with ⟨u1, hu1, u2, hu2, hu_eq⟩
      have hu1_mem : u1 ∈ Submodule.span K ({⟨h, hhU⟩, ⟨k₀, hk0U⟩} : Set T.U) := hu1
      rw [Submodule.mem_span_pair] at hu1_mem
      obtain ⟨c₁, c₂, hc12⟩ := hu1_mem
      have hu2_repr : (⟨u2, hu2⟩ : Kcomp) = ∑ t : Fin (m - 2), bComp.repr ⟨u2, hu2⟩ t • bComp t :=
        (bComp.sum_repr ⟨u2, hu2⟩).symm
      have hu_split : T.uBase r = c₁ • h + c₂ • k₀ +
          ∑ t : Fin (m - 2), bComp.repr ⟨u2, hu2⟩ t • (bComp t).1.1 := by
        have h1 := congrArg Subtype.val hu_eq
        have h2 := congrArg Subtype.val hc12
        have h3 := congrArg (fun x : Kcomp => x.1.1) hu2_repr
        rw [Submodule.coe_sum] at h3
        simp only [Submodule.coe_add, SetLike.val_smul] at h1 h2 h3
        rw [← h1, ← h2, h3]
        simp
      rw [hu_split, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, Finset.sum_mul,
        map_add, map_add, map_smul, map_smul, map_sum]
      refine Submodule.add_mem_sup ?_ ?_
      · apply Submodule.add_mem
        · apply Submodule.smul_mem
          refine ⟨h * T.der.vec (T.vBase j), ⟨Pi.single (M := fun _ => K) ((0 : Fin 2), (1 : Fin 2), j) (1 : K), ?_⟩, rfl⟩
          change ∑ x : Fin 2 × Fin 2 × Fin m, (Pi.single (M := fun _ => K) ((0 : Fin 2), (1 : Fin 2), j) (1 : K) x) • gen x = _
          rw [Finset.sum_eq_single ((0 : Fin 2), (1 : Fin 2), j)]
          · simp [gen]
          · intro x _ hx; simp [Pi.single_eq_of_ne hx]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · apply Submodule.smul_mem
          refine ⟨k₀ * T.der.vec (T.vBase j), ⟨Pi.single (M := fun _ => K) ((1 : Fin 2), (1 : Fin 2), j) (1 : K), ?_⟩, rfl⟩
          change ∑ x : Fin 2 × Fin 2 × Fin m, (Pi.single (M := fun _ => K) ((1 : Fin 2), (1 : Fin 2), j) (1 : K) x) • gen x = _
          rw [Finset.sum_eq_single ((1 : Fin 2), (1 : Fin 2), j)]
          · simp [gen]
          · intro x _ hx; simp [Pi.single_eq_of_ne hx]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · apply Submodule.sum_mem
        intro t _
        rw [smul_mul_assoc, map_smul]
        exact tanRest.smul_mem _ (Submodule.subset_span ⟨(t, j), rfl⟩)
    have htanRest_le : finrank K tanRest ≤ (m - 2) * m := by
      let gRest : (Fin (m - 2) × Fin m → K) →ₗ[K] (T.C_sp → K) :=
        { toFun := fun c => ∑ p : Fin (m - 2) × Fin m,
            c p • T.W_Ω ((bComp p.1).1.1 * T.der.vec (T.vBase p.2))
          map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun s c => by simp [mul_smul, Finset.smul_sum] }
      have hrg : LinearMap.range gRest = tanRest := by
        ext x; rw [Submodule.mem_span_range_iff_exists_fun]; rfl
      have hrn := gRest.finrank_range_add_finrank_ker
      rw [hrg, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin] at hrn
      omega
    have hM_map_ge : T.D ≤ finrank K (M_span.map T.W_Ω) + (m - 2) * m := by
      have h1 : T.D ≤ finrank K tanFull := T.hD
      have h2 := Submodule.finrank_mono htan_le
      have h3 := finrank_sup_le (M_span.map T.W_Ω) tanRest
      omega
    -- Combine `finrank (M_span ⊓ ker W_Ω) ≥ m + 1` and `finrank (M_span.map W_Ω) ≥ T.D - (m - 2) * m`!
    have hM_dim_ge : 3 * m + 1 ≤ finrank K M_span + (m * m - T.D) := by
      have hW_rn := (T.W_Ω.domRestrict M_span).finrank_range_add_finrank_ker
      have hrg : LinearMap.range (T.W_Ω.domRestrict M_span) = M_span.map T.W_Ω := by
        ext x; simp [Submodule.mem_map]
      have hker : finrank K (LinearMap.ker (T.W_Ω.domRestrict M_span)) =
          finrank K (M_span ⊓ LinearMap.ker T.W_Ω : Submodule K (Ω → K)) := by
        have hmap : (LinearMap.ker (T.W_Ω.domRestrict M_span)).map M_span.subtype =
            M_span ⊓ LinearMap.ker T.W_Ω := by
          ext x; constructor
          · rintro ⟨⟨y, hyM⟩, hyK, rfl⟩; exact ⟨hyM, hyK⟩
          · rintro ⟨hxM, hxK⟩; exact ⟨⟨x, hxM⟩, hxK, rfl⟩
        have heq := (Submodule.equivMapOfInjective M_span.subtype Subtype.val_injective
          (LinearMap.ker (T.W_Ω.domRestrict M_span))).finrank_eq
        rwa [hmap] at heq
      have hinf_ge : m + 1 ≤ finrank K (M_span ⊓ LinearMap.ker T.W_Ω : Submodule K (Ω → K)) := by
        rw [← hsum_dim]
        exact Submodule.finrank_mono hM12_le
      rw [hrg, hker] at hW_rn
      have hmul_sub : (m - 2) * m + 2 * m = m * m := by
        have h := Nat.sub_add_cancel (show 2 ≤ m by omega)
        calc
          (m - 2) * m + 2 * m = ((m - 2) + 2) * m := (Nat.add_mul _ _ _).symm
          _ = m * m := by rw [h]
      omega
    -- Upper bound: `finrank K M_span ≤ 2 * ratios.card` via `ker evRat ≤ ker f_span`!
    -- For each `p ∈ ratios`, choose one representative `rep p ∈ Ωhk` with `canonRatio (h (rep p)) (k₀ (rep p)) = p`.
    have hex_rep : ∀ p : { p // p ∈ ratios }, ∃ i ∈ Ωhk, canonRatio (h i) (k₀ i) = p.1 := by
      intro p
      exact Finset.mem_image.mp p.2
    choose rep hrep_mem hrep_eq using hex_rep
    -- Define `evRat : (Fin 2 × Fin 2 × Fin m → K) →ₗ[K] ({p // p ∈ ratios} × Fin 2 → K)`
    -- storing the two row functionals `R1(p)` (`b = 0` or `b = 1` evaluated at `rep p`) and `R2(p)`!
    let R1 : Ω → (Fin 2 × Fin 2 × Fin m) → K := fun i₀ x => gen x i₀
    let R2 : Ω → (Fin 2 × Fin 2 × Fin m) → K := fun i₀ ⟨a, b, j⟩ =>
      if b = 0 then 0 else (if a = 0 then h i₀ else k₀ i₀) * T.vBase j i₀
    let evRat : (Fin 2 × Fin 2 × Fin m → K) →ₗ[K] ({p // p ∈ ratios} × Fin 2 → K) :=
      { toFun := fun coef ⟨p, s⟩ =>
          if s = 0 then ∑ x, coef x * R1 (rep p) x else ∑ x, coef x * R2 (rep p) x
        map_add' := fun c₁ c₂ => by
          ext ⟨p, s⟩; by_cases hs : s = 0 <;> simp [hs, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c coef => by
          ext ⟨p, s⟩; by_cases hs : s = 0 <;> simp [hs, mul_assoc, Finset.mul_sum] }
    have hker_le : LinearMap.ker evRat ≤ LinearMap.ker f_span := by
      intro coef hcoef
      rw [LinearMap.mem_ker] at hcoef ⊢
      ext i
      simp only [f_span, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]
      by_cases hi : i ∈ Ωhk
      · let p : { p // p ∈ ratios } := ⟨canonRatio (h i) (k₀ i), Finset.mem_image_of_mem _ hi⟩
        let i₀ : Ω := rep p
        have hrat_eq : canonRatio (h i₀) (k₀ i₀) = canonRatio (h i) (k₀ i) := hrep_eq p
        have hi0_mem : i₀ ∈ Ωhk := hrep_mem p
        obtain ⟨c, _, hh_i, hk_i⟩ :=
          (canonRatio_eq_iff (Finset.mem_filter.mp hi0_mem).2 (Finset.mem_filter.mp hi).2).mp hrat_eq
        obtain ⟨d, _, hd_V⟩ := hpart1 i₀ hi0_mem i hi hrat_eq
        have hgen_comb : ∀ x : Fin 2 × Fin 2 × Fin m,
            gen x i = (c * d) * R1 i₀ x + (c * T.der d) * R2 i₀ x := by
          rintro ⟨a, b, j⟩
          have hu_i : (if a = 0 then h else k₀) i = c * (if a = 0 then h else k₀) i₀ := by
            split_ifs <;> assumption
          have hv_i : T.vBase j i = d * T.vBase j i₀ := hd_V (T.vBase j) (T.hvBase_mem j)
          by_cases hb : b = 0
          · subst hb
            have hg_i : gen (a, 0, j) i = (if a = 0 then h else k₀) i * T.vBase j i := by
              by_cases ha : a = 0 <;> simp [gen, ha]
            have hR1 : R1 i₀ (a, 0, j) = (if a = 0 then h else k₀) i₀ * T.vBase j i₀ := by
              by_cases ha : a = 0 <;> simp [R1, gen, ha]
            have hR2 : R2 i₀ (a, 0, j) = 0 := by simp [R2]
            rw [hg_i, hR1, hR2, mul_zero, add_zero, hu_i, hv_i]; ring
          · have hder_v : T.der (T.vBase j i) = T.der d * T.vBase j i₀ + d * T.der (T.vBase j i₀) := by
              rw [hv_i, T.der.leibniz]
            have hg_i : gen (a, b, j) i = (if a = 0 then h else k₀) i * T.der (T.vBase j i) := by
              by_cases ha : a = 0 <;> simp [gen, ha, hb]
            have hR1 : R1 i₀ (a, b, j) = (if a = 0 then h else k₀) i₀ * T.der (T.vBase j i₀) := by
              by_cases ha : a = 0 <;> simp [R1, gen, ha, hb]
            have hR2 : R2 i₀ (a, b, j) = (if a = 0 then h i₀ else k₀ i₀) * T.vBase j i₀ := by
              simp [R2, hb]
            have hcond : (if a = 0 then h else k₀) i₀ = (if a = 0 then h i₀ else k₀ i₀) := by
              split_ifs <;> rfl
            rw [hg_i, hR1, hR2, hu_i, hder_v, hcond]; ring
        have h1 : ∑ x, coef x * R1 i₀ x = 0 := by
          have h := congrFun hcoef (p, 0)
          simpa [evRat, i₀] using h
        have h2 : ∑ x, coef x * R2 i₀ x = 0 := by
          have h := congrFun hcoef (p, 1)
          simpa [evRat, i₀] using h
        simp_rw [hgen_comb, mul_add, Finset.sum_add_distrib]
        have hs1 : ∑ x, coef x * (c * d * R1 i₀ x) = (c * d) * ∑ x, coef x * R1 i₀ x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        have hs2 : ∑ x, coef x * (c * T.der d * R2 i₀ x) = (c * T.der d) * ∑ x, coef x * R2 i₀ x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [hs1, hs2, h1, h2, mul_zero, mul_zero, add_zero]
      · -- `i ∉ Ωhk` ⇒ `h i = 0 ∧ k₀ i = 0`, so every `gen x i = 0`!
        have hi0 : h i = 0 ∧ k₀ i = 0 := by
          simp only [Ωhk, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_ne_iff] at hi
          exact hi
        apply Finset.sum_eq_zero
        rintro ⟨a, b, j⟩ _
        have hg0 : gen (a, b, j) i = 0 := by
          simp only [gen, Pi.mul_apply]
          split_ifs <;> simp [hi0.1, hi0.2]
        rw [hg0, mul_zero]
    have hM_le_2N : finrank K M_span ≤ 2 * ratios.card := by
      have hrn1 := f_span.finrank_range_add_finrank_ker
      have hrn2 := evRat.finrank_range_add_finrank_ker
      have hker_mono := Submodule.finrank_mono hker_le
      have hrg2 : finrank K (LinearMap.range evRat) ≤ 2 * ratios.card := by
        have hle := Submodule.finrank_le (LinearMap.range evRat)
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
          Fintype.card_fin] at hle
        omega
      change finrank K M_span + finrank K (LinearMap.ker f_span) = _ at hrn1
      omega
    omega
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Projective Gluing (Section 2.3)**:
    Under the tangent gap `m * m - D + 3 < m`, every active coordinate `b` agrees projectively
    under `P_h` (no mismatch at any zero of `h`), hence there exists a global linear isomorphism
    `P : U ≃ₗ[K] V` and an everywhere-nonzero scaling vector `z : Ω → K` with `(P u).1 = z * u.1`. -/
theorem exists_global_scaling (T : TangentCtx K Ω m) :
    ∃ (P : T.U ≃ₗ[K] T.V) (z : Ω → K),
      (∀ i : Ω, z i ≠ 0) ∧ ∀ u : T.U, (P u).1 = z * u.1 := by
  have hm4 : 4 ≤ m := T.hm
  obtain ⟨idx, hU, hV⟩ := T.toActiveCtx.exists_common_basis
  let z0 : Fin m := ⟨0, by omega⟩
  obtain ⟨P, hP, hzero_eq, hagree_nz⟩ := T.toActiveCtx.dual_iso idx hU hV z0
  let h : Ω → K := (ActiveCtx.dualVec hU z0).1
  let vh : Ω → K := (ActiveCtx.dualVec hV z0).1
  -- Show projective agreement at EVERY `b : Ω`!
  have hagree_all : ∀ b : Ω, ∃ d : K, d ≠ 0 ∧ ∀ g : T.U, (P g).1 b = d * g.1 b := by
    intro b
    by_cases hhb : h b ≠ 0
    · have hvhb : vh b ≠ 0 := fun h0 => hhb ((hzero_eq b).mpr h0)
      exact ⟨vh b / h b, div_ne_zero hvhb hhb, hagree_nz b hhb⟩
    · push Not at hhb
      -- Extend `b` (a zero of `h`) inside `{h = 0}` to a common basis `idx'` with `idx' 0 = idx 0`, `idx' 1 = b`.
      obtain ⟨idx', hU', hV', hidx'0, hidx'1, hidx'_zero⟩ :=
        T.toActiveCtx.exists_common_basis_with_zero idx hU b hhb
      -- Notice `dualVec hU' z0 = dualVec hU z0` (same evaluations at all `idx' t`)!
      have hh'_eq : ActiveCtx.dualVec hU' z0 = ActiveCtx.dualVec hU z0 := by
        apply hU'.1
        ext t
        change (ActiveCtx.dualVec hU' z0).1 (idx' t) = h (idx' t)
        rw [ActiveCtx.dualVec_apply]
        by_cases ht : t = z0
        · subst ht; simp only [↓reduceIte]
          change (1 : K) = (ActiveCtx.dualVec hU z0).1 (idx' z0)
          rw [hidx'0]
          simpa using (ActiveCtx.dualVec_apply hU z0 z0).symm
        · have ht' : t.1 ≠ 0 := fun h0 => ht (Fin.ext h0)
          simp only [ht, ↓reduceIte]
          exact (hidx'_zero t ht').symm
      -- Also `dualVec hV' z0 = dualVec hV z0` because `h i = 0 ↔ vh i = 0` and `vh (idx 0) = 1`!
      have hvh'_eq : ActiveCtx.dualVec hV' z0 = ActiveCtx.dualVec hV z0 := by
        apply hV'.1
        ext t
        change (ActiveCtx.dualVec hV' z0).1 (idx' t) = vh (idx' t)
        rw [ActiveCtx.dualVec_apply]
        by_cases ht : t = z0
        · subst ht; simp only [↓reduceIte]
          change (1 : K) = (ActiveCtx.dualVec hV z0).1 (idx' z0)
          rw [hidx'0]
          simpa using (ActiveCtx.dualVec_apply hV z0 z0).symm
        · have ht' : t.1 ≠ 0 := fun h0 => ht (Fin.ext h0)
          simp only [ht, ↓reduceIte]
          exact ((hzero_eq (idx' t)).mp (hidx'_zero t ht')).symm
      have hP' : ∀ g : T.U, (ActiveCtx.dualVec hU' z0).1 * (P g).1 =
          g.1 * (ActiveCtx.dualVec hV' z0).1 := by
        intro g; rw [hh'_eq, hvh'_eq]; exact hP g
      -- First prove `∃ c : K, ∀ g : T.U, (P g).1 b = c * g.1 b` by contradiction!
      have hex_c : ∃ c : K, ∀ g : T.U, (P g).1 b = c * g.1 b := by
        by_contra hmis
        have hmis' : ¬ ∃ c : K, ∀ g : T.U,
            (P g).1 (idx' ⟨1, by omega⟩) = c * g.1 (idx' ⟨1, by omega⟩) := by
          simpa [hidx'1] using hmis
        have hsum_dim := T.toActiveCtx.mismatch_gives_sum_dim idx' hU' hV' P hP' hmis'
        let z1 : Fin m := ⟨1, by omega⟩
        let k₀ : Ω → K := (ActiveCtx.dualVec hU' z1).1
        have hhU' : (ActiveCtx.dualVec hU' z0).1 ∈ T.U := (ActiveCtx.dualVec hU' z0).2
        have hk0U' : k₀ ∈ T.U := (ActiveCtx.dualVec hU' z1).2
        have hhk_indep : ∀ c₁ c₂ : K, c₁ • (ActiveCtx.dualVec hU' z0).1 + c₂ • k₀ = 0 →
            c₁ = 0 ∧ c₂ = 0 := by
          intro c₁ c₂ hsum
          have h0 := congrFun hsum (idx' z0)
          have h1 := congrFun hsum (idx' z1)
          have hne : z0 ≠ z1 := fun hEq => by have := congrArg Fin.val hEq; dsimp [z0, z1] at this; omega
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, k₀,
            ActiveCtx.dualVec_apply, ↓reduceIte, hne, hne.symm, mul_one, mul_zero,
            add_zero, zero_add] at h0 h1
          exact ⟨h0, h1⟩
        obtain ⟨hpart1, hpart2, hpart3⟩ :=
          T.exceptional_pencil hhU' hk0U' hhk_indep hsum_dim
        -- Extract `≥ m + 1` overlap points where BOTH `h i ≠ 0` and `k₀ i ≠ 0` with distinct ratios!
        let h' : Ω → K := (ActiveCtx.dualVec hU' z0).1
        let Ωhk : Finset Ω := Finset.univ.filter (fun i => h' i ≠ 0 ∨ k₀ i ≠ 0)
        let ratios : Finset (K × K) := Ωhk.image (fun i => canonRatio (h' i) (k₀ i))
        have hpart3' : 3 * m + 1 ≤ 2 * ratios.card + (m * m - T.D) := hpart3
        have hrat_ge : m + 3 ≤ ratios.card := by
          have hgap := T.hgap
          omega
        let goodRatios : Finset (K × K) := (ratios.erase (1, 0)).erase (0, 1)
        have hgood_ge : m + 1 ≤ goodRatios.card := by
          have h1 : ratios.card - 1 ≤ (ratios.erase (1, 0)).card := Finset.pred_card_le_card_erase
          have h2 : (ratios.erase (1, 0)).card - 1 ≤ goodRatios.card := Finset.pred_card_le_card_erase
          omega
        -- Pick `m + 1` distinct ratios from `goodRatios`, and one point `pts t ∈ Ωhk` for each!
        obtain ⟨subR, hsubR_sub, hsubR_card⟩ := Finset.exists_subset_card_eq hgood_ge
        let eR : Fin (m + 1) ≃ subR := (Fintype.equivFinOfCardEq (by simp [hsubR_card])).symm
        have hex_pt : ∀ t : Fin (m + 1), ∃ i ∈ Ωhk, canonRatio (h' i) (k₀ i) = (eR t).1 := by
          intro t
          have hmem : (eR t).1 ∈ ratios :=
            Finset.erase_subset _ _ (Finset.erase_subset _ _ (hsubR_sub (eR t).2))
          exact Finset.mem_image.mp hmem
        choose pts hpts_mem hpts_rat using hex_pt
        have hpts_inj : Function.Injective (fun t : Fin (m + 1) => canonRatio (h' (pts t)) (k₀ (pts t))) := by
          intro t₁ t₂ hEq
          dsimp only at hEq
          rw [hpts_rat t₁, hpts_rat t₂] at hEq
          exact eR.injective (Subtype.ext hEq)
        -- Every `pts t` has BOTH `h' (pts t) ≠ 0` AND `k₀ (pts t) ≠ 0`!
        have hpts_both : ∀ t : Fin (m + 1), h' (pts t) ≠ 0 ∧ k₀ (pts t) ≠ 0 := by
          intro t
          have hmem : (eR t).1 ∈ goodRatios := hsubR_sub (eR t).2
          have hne01 : (eR t).1 ≠ (0, 1) := (Finset.mem_erase.mp hmem).1
          have hne10 : (eR t).1 ≠ (1, 0) := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
          rw [← hpts_rat t] at hne01 hne10
          have hk_ne : k₀ (pts t) ≠ 0 := by
            intro h0; apply hne10; simp [canonRatio, h0]
          have hh_ne : h' (pts t) ≠ 0 := by
            intro h0; apply hne01; simp [canonRatio, hk_ne, h0]
          exact ⟨hh_ne, hk_ne⟩
        -- The first `m` points `pts0 : Fin m → Ω` form an eval basis of `V` (and of `U`)!
        let pts0 : Fin m → Ω := fun t => pts t.castSucc
        have hV_pts0 : ActiveCtx.IsEvalBasis T.V pts0 :=
          hpart2 pts0 (fun t => hpts_mem t.castSucc) (fun t₁ t₂ hEq =>
            Fin.castSucc_injective m (hpts_inj hEq))
        -- And the `(m+1)`-th point `q := pts (Fin.last m)` has ALL `m` frame coefficients nonzero in `pts0`!
        let q : Ω := pts (Fin.last m)
        let wFrame : Fin m → K := fun t => (ActiveCtx.dualVec hV_pts0 t).1 q
        have hwFrame_nz : ∀ t : Fin m, wFrame t ≠ 0 := by
          intro t h0
          -- Swap `pts0 t` with `q` to get another `m`-tuple of distinct ratios → eval basis of `V`!
          let ptsSw : Fin m → Ω := fun s => if s = t then q else pts0 s
          have hV_sw : ActiveCtx.IsEvalBasis T.V ptsSw := by
            apply hpart2 ptsSw
            · intro s; dsimp only [ptsSw]; split_ifs
              · exact hpts_mem (Fin.last m)
              · exact hpts_mem s.castSucc
            · intro s₁ s₂ hEq
              dsimp only [ptsSw] at hEq
              split_ifs at hEq with h1 h2 h2
              · exact h1.trans h2.symm
              · exfalso
                have := hpts_inj hEq
                exact Fin.castSucc_ne_last s₂ this.symm
              · exfalso
                have := hpts_inj hEq
                exact Fin.castSucc_ne_last s₁ this
              · exact Fin.castSucc_injective m (hpts_inj hEq)
          -- `dualVec hV_pts0 t` vanishes on ALL of `ptsSw`, contradicting `dualVec_ne_zero`!
          have hkill_sw : ActiveCtx.evalAt T.V ptsSw (ActiveCtx.dualVec hV_pts0 t) = 0 := by
            ext s
            change (ActiveCtx.dualVec hV_pts0 t).1 (ptsSw s) = 0
            dsimp only [ptsSw]
            split_ifs with hs
            · exact h0
            · simpa [hs] using ActiveCtx.dualVec_apply hV_pts0 t s
          exact ActiveCtx.dualVec_ne_zero hV_pts0 t
            (congrArg Subtype.val (hV_sw.1 (hkill_sw.trans (map_zero _).symm)))
        -- Compare `P` (from `h'`) with `Pk` (from `k₀`) on the overlap via `frame_scalar`!
        obtain ⟨Pk, hPk, _, hPk_agree⟩ := T.toActiveCtx.dual_iso idx' hU' hV' z1
        let evPts : T.V ≃ₗ[K] (Fin m → K) := LinearEquiv.ofBijective (ActiveCtx.evalAt T.V pts0) hV_pts0
        -- Define `G : (Fin m → K) →ₗ[K] (Fin m → K)` as `evPts ∘ Pk ∘ P⁻¹ ∘ evPts⁻¹`.
        let G : (Fin m → K) →ₗ[K] (Fin m → K) :=
          evPts.toLinearMap ∘ₗ Pk.toLinearMap ∘ₗ P.symm.toLinearMap ∘ₗ evPts.symm.toLinearMap
        let vk' : Ω → K := (ActiveCtx.dualVec hV' z1).1
        let vh' : Ω → K := (ActiveCtx.dualVec hV' z0).1
        -- On every `pts t`, `h' (pts t) ≠ 0` and `k₀ (pts t) ≠ 0`, so `(Pk (P⁻¹ v)) (pts t) = ratio(t) * v (pts t)`!
        have hcomp_pt : ∀ (t : Fin (m + 1)) (v : T.V),
            (Pk (P.symm v)).1 (pts t) =
              ((vk' (pts t) / k₀ (pts t)) * (h' (pts t) / vh' (pts t))) * v.1 (pts t) := by
          intro t v
          have hh_ne := (hpts_both t).1
          have hk_ne := (hpts_both t).2
          have hvh_ne : vh' (pts t) ≠ 0 := by
            rw [show vh' = vh from congrArg Subtype.val hvh'_eq]
            intro h0
            exact hh_ne (by rw [show h' = h from congrArg Subtype.val hh'_eq]; exact (hzero_eq (pts t)).mpr h0)
          have h1 : (Pk (P.symm v)).1 (pts t) = (vk' (pts t) / k₀ (pts t)) * (P.symm v).1 (pts t) :=
            hPk_agree (pts t) hk_ne (P.symm v)
          have h2 : v.1 (pts t) = (vh' (pts t) / h' (pts t)) * (P.symm v).1 (pts t) := by
            have hP_symm := congrFun (hP' (P.symm v)) (pts t)
            have hPP : (P (P.symm v)).1 = v.1 := congrArg Subtype.val (P.apply_symm_apply v)
            change h' (pts t) * (P (P.symm v)).1 (pts t) = (P.symm v).1 (pts t) * vh' (pts t) at hP_symm
            rw [hPP] at hP_symm
            field_simp [hh_ne]
            rw [mul_comm (vh' _), ← hP_symm]; ring
          rw [h1, h2]
          field_simp [hh_ne, hvh_ne, hk_ne]
        let dDiag : Fin m → K := fun t =>
          (vk' (pts0 t) / k₀ (pts0 t)) * (h' (pts0 t) / vh' (pts0 t))
        let cLast : K := (vk' q / k₀ q) * (h' q / vh' q)
        have hG_diag : ∀ (x : Fin m → K) (t : Fin m), G x t = dDiag t * x t := by
          intro x t
          change (Pk (P.symm (evPts.symm x))).1 (pts0 t) = dDiag t * x t
          rw [hcomp_pt t.castSucc (evPts.symm x)]
          have hx : (evPts.symm x).1 (pts0 t) = x t := congrFun (evPts.apply_symm_apply x) t
          rw [hx]
        have hG_last : ∀ x : Fin m → K,
            ∑ t : Fin m, wFrame t * G x t = cLast * ∑ t : Fin m, wFrame t * x t := by
          intro x
          have hrepr : ∀ v : T.V, v.1 q = ∑ t : Fin m, wFrame t * v.1 (pts0 t) := by
            intro v
            have hr := congrFun (ActiveCtx.dualVec_repr hV_pts0 v) q
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr
            rw [hr]
            refine Finset.sum_congr rfl fun t _ => by dsimp [wFrame]; ring
          have hL : (Pk (P.symm (evPts.symm x))).1 q = ∑ t : Fin m, wFrame t * G x t :=
            hrepr (Pk (P.symm (evPts.symm x)))
          have hR : (evPts.symm x).1 q = ∑ t : Fin m, wFrame t * x t := by
            rw [hrepr (evPts.symm x)]
            refine Finset.sum_congr rfl fun t _ => by
              have hx : (evPts.symm x).1 (pts0 t) = x t := congrFun (evPts.apply_symm_apply x) t
              rw [hx]
          rw [← hL, ← hR]
          exact hcomp_pt (Fin.last m) (evPts.symm x)
        have hG_scalar := frame_scalar G dDiag wFrame cLast hG_diag hwFrame_nz hG_last
        -- Hence `Pk = cLast • P` globally on `U`!
        have hPk_eq : ∀ g : T.U, Pk g = cLast • P g := by
          intro g
          apply evPts.injective
          have h1 := hG_scalar (evPts (P g))
          simpa [G] using h1
        -- Evaluating at `b = idx' 1` (where `k₀ b = 1 ≠ 0`!) gives `(P g).1 b = c' * g.1 b` — contradiction!
        have hk0b : k₀ b = 1 := by
          rw [← hidx'1]
          simpa [k₀] using ActiveCtx.dualVec_apply hU' z1 z1
        have hk0b_ne : (ActiveCtx.dualVec hU' z1).1 b ≠ 0 := by
          change k₀ b ≠ 0; rw [hk0b]; exact one_ne_zero
        have hcb_ne : cLast ≠ 0 := by
          intro hc0
          have hPk0 : Pk (ActiveCtx.dualVec hU' z1) = 0 := by rw [hPk_eq, hc0, zero_smul]
          have h1 : (Pk (ActiveCtx.dualVec hU' z1)).1 b = 0 := by rw [hPk0]; rfl
          have h2 : (Pk (ActiveCtx.dualVec hU' z1)).1 b = (vk' b / k₀ b) * k₀ b :=
            hPk_agree b hk0b_ne (ActiveCtx.dualVec hU' z1)
          have hvk1 : vk' b = 1 := by
            rw [← hidx'1]
            simpa [vk'] using ActiveCtx.dualVec_apply hV' z1 z1
          rw [h1, hvk1, hk0b, div_one, one_mul] at h2
          exact one_ne_zero h2.symm
        apply hmis
        refine ⟨cLast⁻¹ * (vk' b / k₀ b), fun g => ?_⟩
        have h1 : (Pk g).1 b = cLast * (P g).1 b := congrFun (congrArg Subtype.val (hPk_eq g)) b
        have h2 : (Pk g).1 b = (vk' b / k₀ b) * g.1 b := hPk_agree b hk0b_ne g
        rw [h1] at h2
        have h3 := congrArg (fun x => cLast⁻¹ * x) h2
        rw [← mul_assoc, inv_mul_cancel₀ hcb_ne, one_mul, ← mul_assoc] at h3
        exact h3
      -- Finally, the scalar `c` must be nonzero because `b` is active in `V` and `P` is surjective!
      obtain ⟨c, hc⟩ := hex_c
      have hc_ne : c ≠ 0 := by
        intro hc0
        obtain ⟨v, hvV, hvb⟩ := T.hactV b
        have h1 := hc (P.symm ⟨v, hvV⟩)
        have hPP : (P (P.symm ⟨v, hvV⟩)).1 = v := congrArg Subtype.val (P.apply_symm_apply ⟨v, hvV⟩)
        rw [hPP, hc0, zero_mul] at h1
        exact hvb h1
      exact ⟨c, hc_ne, hc⟩
  obtain ⟨z, hz_ne, hz_eq⟩ := coordinate_scaling P.toLinearMap T.U.subtype T.V.subtype hagree_all
  exact ⟨P, z, hz_ne, hz_eq⟩

/-! #### 5.4: Logarithmic Derivative and Tangent Dimension Bound (Section 2.4) -/

/-- **Logarithmic-Derivative Tangent Dimension Bound (Section 2.4)**:
    Let `E_Ω := span { u * v | u ∈ U, v ∈ V } ≤ ker W_Ω`. Under `TangentCtx`,
    `m + m.choose 2 ≤ finrank K E_Ω + (m * m - T.D)`. -/
theorem moving_tangent_dim_bound (T : TangentCtx K Ω m) :
    let E_Ω : Submodule K (Ω → K) :=
      Submodule.span K { w : Ω → K | ∃ u ∈ T.U, ∃ v ∈ T.V, w = u * v }
    m + m.choose 2 ≤ finrank K E_Ω + (m * m - T.D) := by
  intro E_Ω
  obtain ⟨P, z, hz_ne, hz_eq⟩ := T.exists_global_scaling
  -- Logarithmic derivative `ℓ i = der (z i) / z i` and linear map `Φ_ℓ : E_Ω →ₗ[K] (C_sp → K)`.
  let ℓ : Ω → K := fun i => T.der (z i) / z i
  let Φ_ℓ : E_Ω →ₗ[K] (T.C_sp → K) := T.W_Ω ∘ₗ diagMul ℓ ∘ₗ E_Ω.subtype
  -- Step 1: `finrank (ker Φ_ℓ) ≥ m` from the `m` independent diagonal squares `z * e_r^2`!
  have hker_ge : m ≤ finrank K (LinearMap.ker Φ_ℓ) := by
    obtain ⟨idx, hU, _⟩ := T.toActiveCtx.exists_common_basis
    let eU : Fin m → T.U := fun r => ActiveCtx.dualVec hU r
    have hdiag_mem_E : ∀ r : Fin m, (eU r).1 * (P (eU r)).1 ∈ E_Ω := fun r =>
      Submodule.subset_span ⟨(eU r).1, (eU r).2, (P (eU r)).1, (P (eU r)).2, rfl⟩
    have hdiag_ker : ∀ r : Fin m, (⟨(eU r).1 * (P (eU r)).1, hdiag_mem_E r⟩ : E_Ω) ∈ LinearMap.ker Φ_ℓ := by
      intro r
      rw [LinearMap.mem_ker]
      change T.W_Ω (ℓ * ((eU r).1 * (P (eU r)).1)) = 0
      -- In char 2, `ℓ * (u * (z * u)) = der (u * (z * u))`!
      have hder_eq : ℓ * ((eU r).1 * (P (eU r)).1) = T.der.vec ((eU r).1 * (P (eU r)).1) := by
        ext i
        have hP_i : (P (eU r)).1 i = z i * (eU r).1 i := congrFun (hz_eq (eU r)) i
        simp only [Pi.mul_apply, Char2Der.vec_apply, hP_i, ℓ]
        rw [T.der.leibniz, T.der.leibniz, mul_add]
        have hcancel : T.der ((eU r).1 i) * (z i * (eU r).1 i) +
            (eU r).1 i * (z i * T.der ((eU r).1 i)) = 0 := by
          have heq : (eU r).1 i * (z i * T.der ((eU r).1 i)) =
              T.der ((eU r).1 i) * (z i * (eU r).1 i) := by ring
          rw [heq, char2_add_self]
        calc
          T.der (z i) / z i * ((eU r).1 i * (z i * (eU r).1 i))
              = (T.der (z i) / z i * z i) * ((eU r).1 i * (eU r).1 i) := by ring
          _ = T.der (z i) * ((eU r).1 i * (eU r).1 i) := by rw [div_mul_cancel₀ _ (hz_ne i)]
          _ = (eU r).1 i * (T.der (z i) * (eU r).1 i) + 0 := by ring
          _ = (eU r).1 i * (T.der (z i) * (eU r).1 i) +
                (T.der ((eU r).1 i) * (z i * (eU r).1 i) +
                  (eU r).1 i * (z i * T.der ((eU r).1 i))) := by rw [hcancel]
          _ = T.der ((eU r).1 i) * (z i * (eU r).1 i) +
                ((eU r).1 i * (T.der (z i) * (eU r).1 i) +
                  (eU r).1 i * (z i * T.der ((eU r).1 i))) := by ring
      rw [hder_eq, ← T.hW_der, T.hW_kill (eU r).1 (eU r).2 (P (eU r)).1 (P (eU r)).2, T.der.vec_zero]
    let dVec : Fin m → (Ω → K) := fun r => (eU r).1 * (P (eU r)).1
    have hdVec_indep : LinearIndependent K dVec := by
      refine Fintype.linearIndependent_iff.mpr fun c hc r => ?_
      have hval := congrFun hc (idx r)
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, dVec,
        Pi.zero_apply] at hval
      have hterm : ∀ s : Fin m, c s * ((eU s).1 (idx r) * (P (eU s)).1 (idx r)) =
          if s = r then c r * z (idx r) else 0 := by
        intro s
        have hP_s : (P (eU s)).1 (idx r) = z (idx r) * (eU s).1 (idx r) :=
          congrFun (hz_eq (eU s)) (idx r)
        have he_s : (eU s).1 (idx r) = if r = s then 1 else 0 := ActiveCtx.dualVec_apply hU s r
        rw [hP_s, he_s]
        by_cases hsr : s = r
        · subst hsr; simp
        · have hrs : r ≠ s := Ne.symm hsr; simp [hsr, hrs]
      simp_rw [hterm] at hval
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
      exact (mul_eq_zero.mp hval).resolve_right (hz_ne (idx r))
    -- Embed `span (range dVec)` into `(ker Φ_ℓ).map E_Ω.subtype` (both submodules of `Ω → K`)!
    have hle_ker : Submodule.span K (Set.range dVec) ≤ (LinearMap.ker Φ_ℓ).map E_Ω.subtype := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      exact ⟨⟨dVec r, hdiag_mem_E r⟩, hdiag_ker r, rfl⟩
    have hdim_span : finrank K (Submodule.span K (Set.range dVec)) = m := by
      rw [finrank_span_eq_card hdVec_indep, Fintype.card_fin]
    have hdim_map : finrank K ((LinearMap.ker Φ_ℓ).map E_Ω.subtype) = finrank K (LinearMap.ker Φ_ℓ) :=
      (Submodule.equivMapOfInjective E_Ω.subtype Subtype.val_injective (LinearMap.ker Φ_ℓ)).finrank_eq.symm
    have hmono := Submodule.finrank_mono hle_ker
    omega
  -- Step 2: `m.choose 2 ≤ finrank (range Φ_ℓ) + (m * m - T.D)` via `SymZero ⊔ UpperTri = ⊤`!
  have hrange_ge : m.choose 2 ≤ finrank K (LinearMap.range Φ_ℓ) + (m * m - T.D) := by
    let uB : Fin m → T.U := fun i => ⟨T.uBase i, T.huBase_mem i⟩
    let vB' : Fin m → T.V := fun j => P (uB j)
    -- `D'_{i, j} = W_Ω (uB i * der (vB' j))` has the SAME span as `D_{i, j} = W_Ω (uB i * der (vBase j))`!
    have hspan_same : Submodule.span K (Set.range fun p : Fin m × Fin m =>
        T.W_Ω (T.uBase p.1 * T.der.vec (T.vBase p.2))) ≤
      Submodule.span K (Set.range fun p : Fin m × Fin m =>
        T.W_Ω ((uB p.1).1 * T.der.vec (vB' p.2).1)) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      dsimp only
      -- Express `P⁻¹ (vBase j) ∈ U` in the spanning family `T.uBase`!
      have hp_mem : (P.symm ⟨T.vBase j, T.hvBase_mem j⟩).1 ∈ Submodule.span K (Set.range T.uBase) := by
        rw [T.huBase_span]; exact (P.symm ⟨T.vBase j, T.hvBase_mem j⟩).2
      rw [Submodule.mem_span_range_iff_exists_fun] at hp_mem
      obtain ⟨c, hc_eq⟩ := hp_mem
      have hv_eq : T.vBase j = ∑ r : Fin m, c r • (vB' r).1 := by
        have hP_pre : P.symm ⟨T.vBase j, T.hvBase_mem j⟩ = ∑ r : Fin m, c r • uB r := by
          apply Subtype.ext
          rw [Submodule.coe_sum]
          simpa [uB] using hc_eq.symm
        have hP_app := congrArg (fun u : T.U => (P u).1) hP_pre
        have hPP : (P (P.symm ⟨T.vBase j, T.hvBase_mem j⟩)).1 = T.vBase j :=
          congrArg Subtype.val (P.apply_symm_apply ⟨T.vBase j, T.hvBase_mem j⟩)
        rw [hPP, map_sum, Submodule.coe_sum] at hP_app
        simpa [vB'] using hP_app
      rw [hv_eq, T.der.vec_sum, Finset.mul_sum, map_sum]
      apply Submodule.sum_mem
      intro r _
      rw [T.der.vec_smul, mul_add, mul_smul_comm, mul_smul_comm, map_add, map_smul, map_smul,
        T.hW_kill (T.uBase i) (T.huBase_mem i) (vB' r).1 (vB' r).2, smul_zero, zero_add]
      exact Submodule.smul_mem _ (c r) (Submodule.subset_span ⟨(i, r), rfl⟩)
    -- Key identity: `Φ_ℓ (uB i * vB' j) = D'_{i, j} + D'_{j, i}`!
    have hΦ_sym : ∀ i j : Fin m,
        T.W_Ω (ℓ * ((uB i).1 * (vB' j).1)) =
          T.W_Ω ((uB i).1 * T.der.vec (vB' j).1) + T.W_Ω ((uB j).1 * T.der.vec (vB' i).1) := by
      intro i j
      rw [← map_add]
      -- In char 2, `ℓ*(u_i * z*u_j) + u_i*der(z*u_j) + u_j*der(z*u_i) = der(u_i * z*u_j)`!
      have hvec : ℓ * ((uB i).1 * (vB' j).1) +
          ((uB i).1 * T.der.vec (vB' j).1 + (uB j).1 * T.der.vec (vB' i).1) =
          T.der.vec ((uB i).1 * (vB' j).1) := by
        ext t
        have hvi : (vB' i).1 t = z t * (uB i).1 t := congrFun (hz_eq (uB i)) t
        have hvj : (vB' j).1 t = z t * (uB j).1 t := congrFun (hz_eq (uB j)) t
        simp only [Pi.add_apply, Pi.mul_apply, Char2Der.vec_apply, ℓ, hvi, hvj, T.der.leibniz]
        have hcancel_z : T.der (z t) / z t * ((uB i).1 t * (z t * (uB j).1 t)) =
            T.der (z t) * (uB i).1 t * (uB j).1 t := by
          calc
            T.der (z t) / z t * ((uB i).1 t * (z t * (uB j).1 t))
                = (T.der (z t) / z t * z t) * (uB i).1 t * (uB j).1 t := by ring
            _ = T.der (z t) * (uB i).1 t * (uB j).1 t := by rw [div_mul_cancel₀ _ (hz_ne t)]
        rw [hcancel_z]
        set a := (uB i).1 t
        set b := (uB j).1 t
        set c := z t
        set da := T.der ((uB i).1 t)
        set db := T.der ((uB j).1 t)
        set dc := T.der (z t)
        have h2a : dc * a * b + dc * a * b = 0 := char2_add_self _
        calc
          dc * a * b + (a * (dc * b + c * db) + b * (dc * a + c * da))
              = (dc * a * b + dc * a * b) + (da * (c * b) + a * (dc * b + c * db)) := by ring
          _ = 0 + (da * (c * b) + a * (dc * b + c * db)) := by rw [h2a]
          _ = da * (c * b) + a * (dc * b + c * db) := zero_add _
      have hW0 : T.W_Ω (T.der.vec ((uB i).1 * (vB' j).1)) = 0 := by
        rw [← T.hW_der, T.hW_kill (uB i).1 (uB i).2 (vB' j).1 (vB' j).2, T.der.vec_zero]
      have hsum0 : T.W_Ω (ℓ * ((uB i).1 * (vB' j).1)) +
          T.W_Ω ((uB i).1 * T.der.vec (vB' j).1 + (uB j).1 * T.der.vec (vB' i).1) = 0 := by
        rw [← map_add, hvec, hW0]
      exact (char2_eq_add_of_eq_add (K := K) hsum0.symm).trans (by simp)
    -- Map `Ψ : (Fin m × Fin m → K) →ₗ[K] (C_sp → K)` sending `X ↦ ∑_{i,j} X(i,j) • D'_{i,j}`.
    let Ψ : (Fin m × Fin m → K) →ₗ[K] (T.C_sp → K) :=
      { toFun := fun X => ∑ p : Fin m × Fin m, X p • T.W_Ω ((uB p.1).1 * T.der.vec (vB' p.2).1)
        map_add' := fun X₁ X₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c X => by simp [mul_smul, Finset.smul_sum] }
    have hΨ_rk : T.D ≤ finrank K (LinearMap.range Ψ) := by
      have hrg : LinearMap.range Ψ =
          Submodule.span K (Set.range fun p : Fin m × Fin m =>
            T.W_Ω ((uB p.1).1 * T.der.vec (vB' p.2).1)) := by
        ext y; rw [Submodule.mem_span_range_iff_exists_fun]; rfl
      rw [hrg]
      exact T.hD.trans (Submodule.finrank_mono hspan_same)
    -- Subspaces `SymZero` (symmetric zero-diagonal) and `UpperTri` (`i ≤ j`), with `SymZero ⊔ UpperTri = ⊤`.
    let SymZero : Submodule K (Fin m × Fin m → K) :=
      { carrier := { X | (∀ i j, X (i, j) = X (j, i)) ∧ (∀ i, X (i, i) = 0) }
        zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
        add_mem' := fun {X₁ X₂} h1 h2 =>
          ⟨fun i j => by simp [h1.1 i j, h2.1 i j], fun i => by simp [h1.2 i, h2.2 i]⟩
        smul_mem' := fun c {X} h =>
          ⟨fun i j => by simp [h.1 i j], fun i => by simp [h.2 i]⟩ }
    let UpperTri : Submodule K (Fin m × Fin m → K) :=
      { carrier := { X | ∀ i j, j < i → X (i, j) = 0 }
        zero_mem' := fun _ _ _ => rfl
        add_mem' := fun {X₁ X₂} h1 h2 i j hij => by simp [h1 i j hij, h2 i j hij]
        smul_mem' := fun c {X} h i j hij => by simp [h i j hij] }
    have hsup_top : SymZero ⊔ UpperTri = ⊤ := by
      rw [eq_top_iff]
      intro X _
      let S : Fin m × Fin m → K := fun p =>
        if p.2 < p.1 then X p else if p.1 < p.2 then X (p.2, p.1) else 0
      have hS_mem : S ∈ SymZero := by
        refine ⟨fun i j => ?_, fun i => by simp [S]⟩
        dsimp only [S]
        rcases lt_trichotomy i j with hij | rfl | hji
        · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hij)
          simp [hij, hnot]
        · simp
        · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hji)
          simp [hji, hnot]
      have hU_mem : X + S ∈ UpperTri := by
        intro i j hij
        simp only [Pi.add_apply, S, hij, ↓reduceIte]
        exact char2_add_self _
      have hX_eq : X = S + (X + S) := by
        ext p
        simp only [Pi.add_apply]
        calc
          X p = X p + (S p + S p) := by rw [char2_add_self, add_zero]
          _ = S p + (X p + S p) := by ring
      rw [hX_eq]
      exact Submodule.add_mem_sup hS_mem hU_mem
    -- `Ψ(SymZero) ≤ range Φ_ℓ`!
    have hSym_map : SymZero.map Ψ ≤ LinearMap.range Φ_ℓ := by
      rintro _ ⟨X, hX, rfl⟩
      let w : Ω → K := ∑ e : Pairs m, X e.1 • ((uB e.1.1).1 * (vB' e.1.2).1)
      have hw_E : w ∈ E_Ω := Submodule.sum_mem _ fun e _ =>
        E_Ω.smul_mem _ (Submodule.subset_span ⟨(uB e.1.1).1, (uB e.1.1).2, (vB' e.1.2).1, (vB' e.1.2).2, rfl⟩)
      refine ⟨⟨w, hw_E⟩, ?_⟩
      change T.W_Ω (ℓ * ∑ e : Pairs m, X e.1 • ((uB e.1.1).1 * (vB' e.1.2).1)) =
        ∑ p : Fin m × Fin m, X p • T.W_Ω ((uB p.1).1 * T.der.vec (vB' p.2).1)
      rw [Finset.mul_sum, map_sum]
      have hL : ∑ e : Pairs m, T.W_Ω (ℓ * (X e.1 • ((uB e.1.1).1 * (vB' e.1.2).1))) =
          ∑ e : Pairs m, (X e.1 • T.W_Ω ((uB e.1.1).1 * T.der.vec (vB' e.1.2).1) +
            X (e.1.2, e.1.1) • T.W_Ω ((uB e.1.2).1 * T.der.vec (vB' e.1.1).1)) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [mul_smul_comm, map_smul, hΦ_sym, smul_add, hX.1 e.1.1 e.1.2]
      rw [hL, Finset.sum_add_distrib]
      -- Partition `Fin m × Fin m` into `{i < j}`, `{j < i}`, and `{i = j}` (where `X(i, i) = 0`)!
      let ltSet : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 < p.2)
      let gtSet : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.2 < p.1)
      have hdisj : Disjoint ltSet gtSet := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
      have hR_split : ∑ p : Fin m × Fin m, X p • T.W_Ω ((uB p.1).1 * T.der.vec (vB' p.2).1) =
          (∑ p ∈ ltSet, X p • T.W_Ω ((uB p.1).1 * T.der.vec (vB' p.2).1)) +
          (∑ p ∈ gtSet, X p • T.W_Ω ((uB p.1).1 * T.der.vec (vB' p.2).1)) := by
        rw [← Finset.sum_union hdisj]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro p _ hpnot
        have hpeq : p.1 = p.2 := by
          rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
          · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlt⟩)) hpnot
          · exact heq
          · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hgt⟩)) hpnot
        have hXp0 : X p = 0 := by rw [show p = (p.1, p.1) from Prod.ext rfl hpeq.symm]; exact hX.2 p.1
        rw [hXp0, zero_smul]
      rw [hR_split]
      congr 1
      · refine Finset.sum_bij (fun (e : Pairs m) _ => e.1) ?_ ?_ ?_ ?_
        · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
        · intro e₁ _ e₂ _ hEq; exact Subtype.ext hEq
        · intro p hp; exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      · refine Finset.sum_bij (fun (e : Pairs m) _ => (e.1.2, e.1.1)) ?_ ?_ ?_ ?_
        · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
        · intro e₁ _ e₂ _ hEq
          exact Subtype.ext (Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq))
        · intro p hp; exact ⟨⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
    -- Compute `finrank UpperTri = m * m - m.choose 2`!
    have hUpper_dim : finrank K UpperTri + m.choose 2 = m * m := by
      let upIdx : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 ≤ p.2)
      let eUp : UpperTri ≃ₗ[K] ({ p // p ∈ upIdx } → K) :=
        { toFun := fun X p => X.1 p.1
          invFun := fun f =>
            ⟨fun p => if hp : p ∈ upIdx then f ⟨p, hp⟩ else 0,
              fun i j hij => by
                have hnot : (i, j) ∉ upIdx := by simp [upIdx, not_le.mpr hij]
                simp [hnot]⟩
          left_inv := fun X => by
            apply Subtype.ext; ext ⟨i, j⟩
            by_cases hij : i ≤ j
            · have hmem : (i, j) ∈ upIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
              simp [hmem]
            · have hnot : (i, j) ∉ upIdx := by simp [upIdx, hij]
              simp only [hnot, ↓reduceDIte]
              exact (X.2 i j (lt_of_not_ge hij)).symm
          right_inv := fun f => by ext ⟨p, hp⟩; simp [hp]
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [eUp.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      -- `upIdx` and `{ p | p.2 < p.1 }` partition `Fin m × Fin m`, and `#{p | p.2 < p.1} = m.choose 2`!
      let lowIdx : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.2 < p.1)
      have hpart : upIdx.card + lowIdx.card = m * m := by
        have hdisj : Disjoint upIdx lowIdx := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact not_le.mpr (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunion : upIdx ∪ lowIdx = Finset.univ := by
          ext p; simp only [upIdx, lowIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          exact le_or_gt p.1 p.2
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin]
      have hlow_card : lowIdx.card = m.choose 2 := by
        have hpc : (Finset.powersetCard 2 (Finset.univ : Finset (Fin m))).card = m.choose 2 := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [← hpc]
        refine Finset.card_bij (fun p _ => ({p.2, p.1} : Finset (Fin m))) ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt (Finset.mem_filter.mp hp).2)⟩
        · intro p₁ hp₁ p₂ hp₂ hEq
          have hlt1 : p₁.2 < p₁.1 := (Finset.mem_filter.mp hp₁).2
          have hlt2 : p₂.2 < p₂.1 := (Finset.mem_filter.mp hp₂).2
          have hm1 : p₁.2 ∈ ({p₂.2, p₂.1} : Finset (Fin m)) := by rw [← hEq]; simp
          have hm2 : p₁.1 ∈ ({p₂.2, p₂.1} : Finset (Fin m)) := by rw [← hEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          rcases hm1 with h22 | h21 <;> rcases hm2 with h12 | h11
          · exact absurd (h22.trans h12.symm) (ne_of_lt hlt1)
          · exact Prod.ext h11 h22
          · exact absurd (lt_trans hlt1 (h12.symm ▸ h21 ▸ hlt2)) (lt_irrefl _)
          · exact absurd (h21.trans h11.symm) (ne_of_lt hlt1)
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs.2
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm y x⟩
      omega
    -- Finish Step 2: `range Ψ = SymZero.map Ψ ⊔ UpperTri.map Ψ`!
    have hrg_eq : LinearMap.range Ψ = SymZero.map Ψ ⊔ UpperTri.map Ψ := by
      rw [← Submodule.map_sup, hsup_top, Submodule.map_top]
    have hrg_le : finrank K (LinearMap.range Ψ) ≤
        finrank K (LinearMap.range Φ_ℓ) + finrank K UpperTri := by
      rw [hrg_eq]
      exact (finrank_sup_le _ _).trans
        (Nat.add_le_add (Submodule.finrank_mono hSym_map) (Submodule.finrank_map_le _ _))
    omega
  -- Step 3: Rank-nullity on `Φ_ℓ`!
  have hrn := Φ_ℓ.finrank_range_add_finrank_ker
  omega

end TangentCtx

/-! #### 5.5: Bridge from `EvalSetup` + Both-Side `ρ < m` to `moving_implication` -/

/-- **Moving Equivalence Implication (Sections 2.2–2.4)**:
    If `w.n = w.m ≥ 4`, `w.m * w.m - w.D + 3 < w.m`, and every feasible skew tuple on BOTH
    orientations at cap `s` has `ρ < w.m`, then any binary decomposition of `T` of length `≤ s`
    satisfies `cRank K T + (w.m + 1).choose 2 ≤ s + (w.m * w.m - w.D)`. -/
theorem moving_implication {K A B C : Type} [Field K] [CharP K 2] [Infinite K]
    [Fintype A] [Fintype B] [Fintype C] {der : Char2Der K} {T : TensorF2 A B C} {s : ℕ}
    (w : GeneralWitness K der T)
    (hsq : w.n = w.m) (hm4 : 4 ≤ w.m)
    (hgap : w.m * w.m - w.D + 3 < w.m)
    (hleft_lt : ∀ h q p ρ : ℕ, cRank K T + w.m + h ≤ s →
      Feasible w.n w.m h (w.D - w.lLeft) q p ρ → ρ < w.m)
    (hright_lt : ∀ h q p ρ : ℕ, cRank K T + w.n + h ≤ s →
      Feasible w.m w.n h (w.D - w.lRight) q p ρ → ρ < w.n)
    (hfits : Fits T s) :
    cRank K T + (w.m + 1).choose 2 ≤ s + (w.m * w.m - w.D) := by
  rcases hfits with ⟨sSet, pTerm, hs_card, hT_eq⟩
  let E : EvalSetup w s := ⟨sSet, pTerm, hs_card, hT_eq⟩
  let Ω := { i : E.Idx // E.Active i }
  let res : (E.Idx → K) →ₗ[K] (Ω → K) :=
    { toFun := fun v i => v i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ext0 : (Ω → K) →ₗ[K] (E.Idx → K) :=
    { toFun := fun v i => if h : E.Active i then v ⟨i, h⟩ else 0
      map_add' := fun v₁ v₂ => by
        ext i; by_cases hi : E.Active i <;> simp [hi]
      map_smul' := fun c v => by
        ext i; by_cases hi : E.Active i <;> simp [hi] }
  have hres_ext : ∀ v : Ω → K, res (ext0 v) = v := fun v => by ext ⟨i, hi⟩; simp [res, ext0, hi]
  have hext_der : ∀ v : Ω → K, der.vec (ext0 v) = ext0 (der.vec v) := fun v => by
    ext i
    simp only [Char2Der.vec_apply, ext0, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp
  -- `ext0 (res u * res v) = u * v` for all `u ∈ U`, `v ∈ V` (and likewise with `der` on either side)!
  have hext_mul : ∀ {u v : E.Idx → K}, u ∈ E.U → v ∈ E.V → ext0 (res u * res v) = u * v := by
    intro u v hu hv
    ext i
    simp only [ext0, res, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply]
    split_ifs with hi
    · rfl
    · exact (E.inactive_kill_prod hi hu hv).symm
  have hext_mul_der : ∀ {u v : E.Idx → K}, u ∈ E.U → v ∈ E.V →
      ext0 (res u * der.vec (res v)) = u * der.vec v := by
    intro u v hu hv
    ext i
    simp only [ext0, res, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Char2Der.vec_apply]
    split_ifs with hi
    · rfl
    · exact (E.inactive_kill_der_right hi hu hv).symm
  -- `res` is injective on `E.U` and on `E.V`!
  have hres_inj_U : ∀ u ∈ E.U, res u = 0 → u = 0 := by
    intro u hu h0
    obtain ⟨v0, hv0V, hv0_ne⟩ : ∃ v ∈ E.V, v ≠ 0 := by
      refine ⟨E.β (w.b ⟨0, by omega⟩), ⟨w.b ⟨0, by omega⟩, Submodule.subset_span ⟨_, rfl⟩, rfl⟩, ?_⟩
      intro h0v
      exact w.b_indep.ne_zero ⟨0, by omega⟩
        (E.β_inj_on_Bsub _ (Submodule.subset_span ⟨_, rfl⟩) h0v)
    have hprod : u * v0 = 0 := by
      rw [← hext_mul hu hv0V, h0, zero_mul, map_zero]
    exact (E.no_zero_div hu hv0V hprod).resolve_right hv0_ne
  have hres_inj_V : ∀ v ∈ E.V, res v = 0 → v = 0 := by
    intro v hv h0
    obtain ⟨u0, hu0U, hu0_ne⟩ : ∃ u ∈ E.U, u ≠ 0 := by
      refine ⟨E.α (w.a ⟨0, by omega⟩), ⟨w.a ⟨0, by omega⟩, Submodule.subset_span ⟨_, rfl⟩, rfl⟩, ?_⟩
      intro h0u
      exact w.a_indep.ne_zero ⟨0, by omega⟩
        (E.α_inj_on_Asub _ (Submodule.subset_span ⟨_, rfl⟩) h0u)
    have hprod : u0 * v = 0 := by
      rw [← hext_mul hu0U hv, h0, mul_zero, map_zero]
    exact (E.no_zero_div hu0U hv hprod).resolve_left hu0_ne
  let U_Ω : Submodule K (Ω → K) := E.U.map res
  let V_Ω : Submodule K (Ω → K) := E.V.map res
  have hdimU_Ω : finrank K U_Ω = w.m := by
    have hinj : Function.Injective (res.domRestrict E.U) := fun u₁ u₂ h =>
      Subtype.ext (sub_eq_zero.mp (hres_inj_U _ (E.U.sub_mem u₁.2 u₂.2) (by rw [map_sub]; exact sub_eq_zero.mpr h)))
    have hrn := (res.domRestrict E.U).finrank_range_add_finrank_ker
    have hrg : LinearMap.range (res.domRestrict E.U) = U_Ω := by ext x; simp [U_Ω, Submodule.mem_map]
    rw [hrg, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, E.finrank_U, hsq] at hrn
    exact hrn
  have hdimV_Ω : finrank K V_Ω = w.m := by
    have hinj : Function.Injective (res.domRestrict E.V) := fun v₁ v₂ h =>
      Subtype.ext (sub_eq_zero.mp (hres_inj_V _ (E.V.sub_mem v₁.2 v₂.2) (by rw [map_sub]; exact sub_eq_zero.mpr h)))
    have hrn := (res.domRestrict E.V).finrank_range_add_finrank_ker
    have hrg : LinearMap.range (res.domRestrict E.V) = V_Ω := by ext x; simp [V_Ω, Submodule.mem_map]
    rw [hrg, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, E.finrank_V] at hrn
    exact hrn
  -- Generic sum-dim `< 2m` on BOTH sides!
  have hleft_gen : ∀ L_Ω ∈ U_Ω, (∀ i : Ω, L_Ω i ≠ 0) → ∀ u_Ω ∈ U_Ω,
      finrank K ((V_Ω.map (diagMul L_Ω)) ⊔ (V_Ω.map (diagMul u_Ω)) : Submodule K (Ω → K)) < 2 * w.m := by
    rintro _ ⟨L, hLU, rfl⟩ hL_nz _ ⟨u, huU, rfl⟩
    have hL_act : ∀ i : E.Idx, E.Active i → L i ≠ 0 := fun i hi => hL_nz ⟨i, hi⟩
    obtain ⟨h_true, q, p, ρ, hle, hfeas, hsum⟩ := E.skew_for_L L hLU hL_act
    have hρ_lt : ρ < w.m := hleft_lt h_true q p ρ hle hfeas
    have hmap_eq : ((E.V.map (diagMul L)) ⊔ (E.V.map (diagMul u))).map res =
        (V_Ω.map (diagMul (res L))) ⊔ (V_Ω.map (diagMul (res u))) := by
      rw [Submodule.map_sup]
      congr 1
      · ext x; simp only [Submodule.mem_map, V_Ω]; constructor
        · rintro ⟨_, ⟨v, hvV, rfl⟩, rfl⟩; exact ⟨res v, ⟨v, hvV, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨v, hvV, rfl⟩, rfl⟩; exact ⟨diagMul L v, ⟨v, hvV, rfl⟩, rfl⟩
      · ext x; simp only [Submodule.mem_map, V_Ω]; constructor
        · rintro ⟨_, ⟨v, hvV, rfl⟩, rfl⟩; exact ⟨res v, ⟨v, hvV, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨v, hvV, rfl⟩, rfl⟩; exact ⟨diagMul u v, ⟨v, hvV, rfl⟩, rfl⟩
    have hmono := Submodule.finrank_map_le res ((E.V.map (diagMul L)) ⊔ (E.V.map (diagMul u)))
    rw [hmap_eq] at hmono
    have hle_sum := hsum u huU
    omega
  -- Symmetric right-side bound via `transposeWitness w` on the same `sSet` with swapped `pTerm`!
  let wT := transposeWitness w
  let pTermT : ℕ → Product B A C := fun i => ⟨(pTerm i).y, (pTerm i).x, (pTerm i).z⟩
  have hT_trans : transposeTensor T = expand sSet pTermT := by
    rw [hT_eq]
    funext b a c
    simp only [transposeTensor, expand, pTermT]
    refine Finset.sum_congr rfl fun i _ => by ring
  let ET : EvalSetup wT s := ⟨sSet, pTermT, hs_card, hT_trans⟩
  have hET_α : ET.α = E.β := rfl
  have hET_β : ET.β = E.α := rfl
  have hET_U : ET.U = E.V := rfl
  have hET_V : ET.V = E.U := rfl
  have hET_act : ∀ i : E.Idx, ET.Active i ↔ E.Active i := fun i => and_comm
  have hright_gen : ∀ L_Ω ∈ V_Ω, (∀ i : Ω, L_Ω i ≠ 0) → ∀ v_Ω ∈ V_Ω,
      finrank K ((U_Ω.map (diagMul L_Ω)) ⊔ (U_Ω.map (diagMul v_Ω)) : Submodule K (Ω → K)) < 2 * w.m := by
    rintro _ ⟨L, hLV, rfl⟩ hL_nz _ ⟨v, hvV, rfl⟩
    have hL_act : ∀ i : ET.Idx, ET.Active i → L i ≠ 0 := fun i hi => hL_nz ⟨i, (hET_act i).mp hi⟩
    obtain ⟨h_true, q, p, ρ, hle, hfeas, hsum⟩ := ET.skew_for_L L hLV hL_act
    have hle' : cRank K T + w.n + h_true ≤ s := by simpa [wT, transposeWitness, cRank_transpose] using hle
    have hfeas' : Feasible w.m w.n h_true (w.D - w.lRight) q p ρ := hfeas
    have hρ_lt : ρ < w.n := hright_lt h_true q p ρ hle' hfeas'
    have hmap_eq : ((ET.V.map (diagMul L)) ⊔ (ET.V.map (diagMul v))).map res =
        (U_Ω.map (diagMul (res L))) ⊔ (U_Ω.map (diagMul (res v))) := by
      rw [Submodule.map_sup]
      congr 1
      · ext x; simp only [Submodule.mem_map, U_Ω, hET_V]; constructor
        · rintro ⟨_, ⟨u, huU, rfl⟩, rfl⟩; exact ⟨res u, ⟨u, huU, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨u, huU, rfl⟩, rfl⟩; exact ⟨diagMul L u, ⟨u, huU, rfl⟩, rfl⟩
      · ext x; simp only [Submodule.mem_map, U_Ω, hET_V]; constructor
        · rintro ⟨_, ⟨u, huU, rfl⟩, rfl⟩; exact ⟨res u, ⟨u, huU, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨u, huU, rfl⟩, rfl⟩; exact ⟨diagMul v u, ⟨u, huU, rfl⟩, rfl⟩
    have hmono := Submodule.finrank_map_le res ((ET.V.map (diagMul L)) ⊔ (ET.V.map (diagMul v)))
    rw [hmap_eq] at hmono
    have hle_sum : finrank K ((ET.V.map (diagMul L)) ⊔ (ET.V.map (diagMul v)) : Submodule K (ET.Idx → K)) ≤
        w.n + ρ := hsum v hvV
    exact lt_of_le_of_lt (hmono.trans hle_sum) (by omega)
  -- Construct `TangentCtx K Ω w.m`!
  let uBase : Fin w.m → (Ω → K) := fun i => res (E.α (w.a (finCongr hsq.symm i)))
  let vBase : Fin w.m → (Ω → K) := fun j => res (E.β (w.b j))
  let W_Ω : (Ω → K) →ₗ[K] (C → K) := E.W.comp ext0
  let hctx : TangentCtx K Ω w.m :=
    { hm := hm4
      U := U_Ω
      V := V_Ω
      hdimU := hdimU_Ω
      hdimV := hdimV_Ω
      hno_zd := by
        rintro _ ⟨u, huU, rfl⟩ _ ⟨v, hvV, rfl⟩ h0
        have hprod : u * v = 0 := by rw [← hext_mul huU hvV, h0, map_zero]
        rcases E.no_zero_div huU hvV hprod with rfl | rfl
        · exact Or.inl (map_zero _)
        · exact Or.inr (map_zero _)
      hactU := fun i => by
        obtain ⟨u, huU, hui⟩ := i.2.1
        exact ⟨res u, ⟨u, huU, rfl⟩, hui⟩
      hactV := fun i => by
        obtain ⟨v, hvV, hvi⟩ := i.2.2
        exact ⟨res v, ⟨v, hvV, rfl⟩, hvi⟩
      hleft_gen := hleft_gen
      hright_gen := hright_gen
      der := der
      C_sp := C
      W_Ω := W_Ω
      hW_der := fun v => by simp only [W_Ω, LinearMap.comp_apply, E.der_W, hext_der]
      hW_kill := by
        rintro _ ⟨u, huU, rfl⟩ _ ⟨v, hvV, rfl⟩
        change E.W (ext0 (res u * res v)) = 0
        rw [hext_mul huU hvV]
        exact E.prod_mem_H huU hvV
      uBase := uBase
      vBase := vBase
      huBase_mem := fun i => ⟨E.α (w.a (finCongr hsq.symm i)),
        ⟨w.a (finCongr hsq.symm i), Submodule.subset_span ⟨_, rfl⟩, rfl⟩, rfl⟩
      hvBase_mem := fun j => ⟨E.β (w.b j), ⟨w.b j, Submodule.subset_span ⟨_, rfl⟩, rfl⟩, rfl⟩
      huBase_span := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
          exact ⟨E.α (w.a (finCongr hsq.symm i)),
            ⟨w.a (finCongr hsq.symm i), Submodule.subset_span ⟨_, rfl⟩, rfl⟩, rfl⟩
        · rintro _ ⟨_, ⟨x, hxA, rfl⟩, rfl⟩
          have hxA' : x ∈ Submodule.span K (Set.range w.a) := hxA
          rw [Submodule.mem_span_range_iff_exists_fun] at hxA'
          obtain ⟨c, rfl⟩ := hxA'
          rw [map_sum, map_sum]
          apply Submodule.sum_mem
          intro i _
          rw [map_smul, map_smul]
          refine Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨finCongr hsq i, ?_⟩)
          simp [uBase]
      hvBase_span := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
          exact ⟨E.β (w.b j), ⟨w.b j, Submodule.subset_span ⟨_, rfl⟩, rfl⟩, rfl⟩
        · rintro _ ⟨_, ⟨y, hyB, rfl⟩, rfl⟩
          have hyB' : y ∈ Submodule.span K (Set.range w.b) := hyB
          rw [Submodule.mem_span_range_iff_exists_fun] at hyB'
          obtain ⟨c, rfl⟩ := hyB'
          rw [map_sum, map_sum]
          apply Submodule.sum_mem
          intro j _
          rw [map_smul, map_smul]
          exact Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, rfl⟩)
      D := w.D
      hD := by
        have htan_eq : tangentSpan K der T w.a w.b =
            Submodule.span K (Set.range fun p : Fin w.m × Fin w.m =>
              W_Ω (uBase p.1 * der.vec (vBase p.2))) := by
          unfold tangentSpan tangentEntry
          apply le_antisymm <;> rw [Submodule.span_le]
          · rintro _ ⟨⟨i, j⟩, rfl⟩
            refine Submodule.subset_span ⟨(finCongr hsq i, j), ?_⟩
            dsimp only [W_Ω, LinearMap.comp_apply, uBase, vBase]
            have hinv : finCongr hsq.symm (finCongr hsq i) = i := by simp
            rw [hinv, hext_mul_der ⟨w.a i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
              ⟨w.b j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩, E.der_β, ← E.slice_fac,
              ← sliceMap_der_symm der T (w.vanish i j)]
          · rintro _ ⟨⟨i, j⟩, rfl⟩
            refine Submodule.subset_span ⟨(finCongr hsq.symm i, j), ?_⟩
            dsimp only [W_Ω, LinearMap.comp_apply, uBase, vBase]
            rw [hext_mul_der ⟨w.a _, Submodule.subset_span ⟨_, rfl⟩, rfl⟩
              ⟨w.b j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩, E.der_β, ← E.slice_fac,
              ← sliceMap_der_symm der T (w.vanish _ j)]
        have hD := w.hD
        unfold tangentRank at hD
        rwa [htan_eq] at hD
      hgap := hgap }
  -- Apply `moving_tangent_dim_bound` and embed `E_Ω` into `E.H = ker E.W` via `ext0`!
  have hbound := hctx.moving_tangent_dim_bound
  let E_Ω : Submodule K (Ω → K) :=
    Submodule.span K { x : Ω → K | ∃ u ∈ U_Ω, ∃ v ∈ V_Ω, x = u * v }
  have hext_inj : Function.Injective ext0 := Function.LeftInverse.injective hres_ext
  have hE_le_H : E_Ω.map ext0 ≤ E.H := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨u, huU, v, hvV, rfl⟩, rfl⟩
    exact hctx.hW_kill u huU v hvV
  have hdimE_le_H : finrank K E_Ω ≤ finrank K E.H := by
    have heq := (Submodule.equivMapOfInjective ext0 hext_inj E_Ω).finrank_eq
    rw [heq]
    exact Submodule.finrank_mono hE_le_H
  have hcRank_H := E.cRank_add_kerW_le
  have hchoose : (w.m + 1).choose 2 = w.m + w.m.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  have hbound' : w.m + w.m.choose 2 ≤ finrank K E_Ω + (w.m * w.m - w.D) := hbound
  omega

end MovingEquivalence

/-! ### Part 6: Top-Level Evidence Structures and Soundness Theorems -/

section Soundness
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- General zero-trust evidence for **MovingSkew (SDT v2 Opcode 41)** over any infinite
    characteristic-2 differential field `(K, der)`. Supports all three exclusion modes:
    1. Left skew feasibility empty at cap `r`;
    2. Right (transposed) skew feasibility empty at cap `r`;
    3. Square moving projective-equivalence jump (`n = m ≥ 4`, `δ = m² - D < m - 3`,
       both sides force `ρ < m`, and `r + δ < d + (m + 1).choose 2`). -/
structure GeneralEvidence (K : Type) [Field K] [CharP K 2] [Infinite K]
    (der : Char2Der K) (T : TensorF2 A B C) (r : ℕ) extends GeneralWitness K der T where
  refute :
    (∀ h q p ρ : ℕ, cRank K T + m + h ≤ r → Feasible n m h (D - lLeft) q p ρ → False) ∨
    (∀ h q p ρ : ℕ, cRank K T + n + h ≤ r → Feasible m n h (D - lRight) q p ρ → False) ∨
    (n = m ∧ 4 ≤ m ∧ m * m - D + 3 < m ∧
      (∀ h q p ρ : ℕ, cRank K T + m + h ≤ r → Feasible n m h (D - lLeft) q p ρ → ρ < m) ∧
      (∀ h q p ρ : ℕ, cRank K T + n + h ≤ r → Feasible m n h (D - lRight) q p ρ → ρ < n) ∧
      r + (m * m - D) < cRank K T + (m + 1).choose 2)

/-- General soundness theorem for **MovingSkew (SDT v2 Opcode 41)** over any infinite
    characteristic-2 differential field `(K, der)`. -/
theorem sound_general {K : Type} [Field K] [CharP K 2] [Infinite K]
    {der : Char2Der K} {T : TensorF2 A B C} {r : ℕ}
    (e : GeneralEvidence K der T r) : Exclusion T r := by
  intro hfits
  rcases e.refute with hLeft | hRight | ⟨hsq, hm4, hgap, hLlt, hRlt, hlt⟩
  · obtain ⟨h_true, q, p, ρ, hle, hfeas⟩ := exists_feasible_left e.toGeneralWitness hfits
    exact hLeft h_true q p ρ hle hfeas
  · obtain ⟨h_true, q, p, ρ, hle, hfeas⟩ := exists_feasible_right e.toGeneralWitness hfits
    exact hRight h_true q p ρ hle hfeas
  · have hbound := moving_implication e.toGeneralWitness hsq hm4 hgap hLlt hRlt hfits
    omega

/-- Concrete moving-annihilator witness over `F2t = RatFunc (ZMod 2)` with the formal rational
    function derivation `ratFuncDer` (zero extra field assumptions!). -/
abbrev Witness (T : TensorF2 A B C) := GeneralWitness F2t ratFuncDer T

/-- Concrete zero-trust evidence for **SDT v2 Opcode 41 (`MovingSkew`)** over `RatFunc (ZMod 2)`. -/
abbrev Evidence (T : TensorF2 A B C) (r : ℕ) := GeneralEvidence F2t ratFuncDer T r

/-- **Main Soundness Theorem (SDT v2 Opcode 41 `MovingSkew`)**:
    Any valid `MovingSkew.Evidence T r` over `RatFunc (ZMod 2)` certifies `Exclusion T r`. -/
theorem sound {T : TensorF2 A B C} {r : ℕ} (e : Evidence T r) : Exclusion T r :=
  sound_general e

end Soundness

end Sudriter.MovingSkew

