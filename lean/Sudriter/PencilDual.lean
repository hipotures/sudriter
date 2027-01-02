module
public import Mathlib.LinearAlgebra.Projection
public import Sudriter.BlockRank
public import Sudriter.OrbitTransport
public import Sudriter.TriplePrices
@[expose] public section

/-!
Universal Idempotent Pencil Rank over F₂ and Weighted Dual Soundness (`PencilDual`, Opcode 35).

Theorem 1A (Universal Idempotent Pencil Rank): for any 2-slice masks `u₀, u₁` on mode `A`
and linear projections `L : N → B → K`, `R : C → N → K` satisfying `L * M(u₀) * R = 1`
and `X = L * M(u₁) * R`, the number of active rank-one terms satisfies
`N(u₀, u₁) ≥ |N| + max (rk(X) - rk(X²)) (max (rk(X+1) - rk((X+1)²)) ⌈rk(X²+X)/2⌉)`.

Theorem 1B (Weighted Dual): combining Contraction cuts, 2-Slice Pencil cuts, general `p × q`
Block/Koszul flattening cuts, and InverseTriple cuts yields `Exclusion T r` whenever the
weighted demand strictly exceeds `r * peak`.
-/
noncomputable section
namespace Sudriter.PencilDual
open Finset Module Submodule
open scoped Classical

private lemma f2_lin_add_self {V : Type*} [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) : ∀ v, f v + f v = 0 := by
  intro v
  have h2 : (2 : K) = 0 := by decide
  have h := congrArg (fun c : K => c • f v) h2
  simpa [two_smul] using h

private lemma f2_lin_eq_of_add_zero {V : Type*} [AddCommGroup V] [Module K V]
    {x y : V} (h : x + y = 0) : x = y := by
  have h2 : y + y = 0 := f2_lin_add_self LinearMap.id y
  calc
    x = x + (y + y) := by rw [h2, add_zero]
    _ = (x + y) + y := by rw [add_assoc]
    _ = y := by rw [h, zero_add]

/-! ### Part 1: Idempotent Lower Bounds on Endomorphisms over F₂ -/

section Endomorphism
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private lemma finrank_range_add_le (f g : V →ₗ[K] V) :
    finrank K (LinearMap.range (f + g)) ≤
      finrank K (LinearMap.range f) + finrank K (LinearMap.range g) := by
  have hle : LinearMap.range (f + g) ≤ LinearMap.range f ⊔ LinearMap.range g := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  calc
    finrank K (LinearMap.range (f + g))
        ≤ finrank K (LinearMap.range f ⊔ LinearMap.range g : Submodule K V) := finrank_mono hle
    _ ≤ finrank K (LinearMap.range f ⊔ LinearMap.range g : Submodule K V) +
          finrank K (LinearMap.range f ⊓ LinearMap.range g : Submodule K V) :=
        Nat.le_add_right _ _
    _ = finrank K (LinearMap.range f) + finrank K (LinearMap.range g) :=
        finrank_sup_add_finrank_inf_eq _ _

/-- Existence of an idempotent linear map `P` approximating `C` when `A + C = id`. -/
private lemma exists_idempotent_approx (A C : V →ₗ[K] V) (hAC : A + C = LinearMap.id) :
    ∃ P : V →ₗ[K] V, P ∘ₗ P = P ∧
      finrank K (LinearMap.range (C + P)) + finrank K V ≤
        finrank K (LinearMap.range A) + finrank K (LinearMap.range C) := by
  let U0 := LinearMap.ker C
  let U1 := LinearMap.ker A
  have hdisj01 : Disjoint U0 U1 := by
    rw [Submodule.disjoint_def]
    intro v hv0 hv1
    have h1 := congrArg (fun f : V →ₗ[K] V => f v) hAC
    simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.mem_ker.mp hv0,
      LinearMap.mem_ker.mp hv1, add_zero] at h1
    exact h1.symm
  obtain ⟨E, hE⟩ := Submodule.exists_isCompl (U0 ⊔ U1)
  have hcompl : IsCompl U1 (U0 ⊔ E) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro v hv1 hv0E
      obtain ⟨u0, hu0, e, he, rfl⟩ := Submodule.mem_sup.mp hv0E
      have he_mem : e ∈ U0 ⊔ U1 := by
        have hsum : u0 + e ∈ U0 ⊔ U1 := Submodule.mem_sup_right hv1
        have := Submodule.sub_mem (U0 ⊔ U1) hsum (Submodule.mem_sup_left hu0)
        simpa [add_sub_cancel_left] using this
      have he0 : e = 0 := Submodule.disjoint_def.mp hE.disjoint e he_mem he
      rw [he0, add_zero] at hv1 ⊢
      exact Submodule.disjoint_def.mp hdisj01 u0 hu0 hv1
    · rw [codisjoint_iff]
      calc
        U1 ⊔ (U0 ⊔ E) = (U1 ⊔ U0) ⊔ E := (sup_assoc U1 U0 E).symm
        _ = (U0 ⊔ U1) ⊔ E := by rw [sup_comm U1 U0]
        _ = ⊤ := hE.sup_eq_top
  let P : V →ₗ[K] V := U1.projection (U0 ⊔ E) hcompl
  refine ⟨P, ?_, ?_⟩
  · exact Submodule.isIdempotentElem_projection hcompl
  · have hker : U0 ⊔ U1 ≤ LinearMap.ker (C + P) := by
      apply sup_le
      · intro v hv0
        rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mem_ker.mp hv0, zero_add]
        exact Submodule.projection_apply_of_mem_right hcompl (Submodule.mem_sup_left hv0)
      · intro v hv1
        rw [LinearMap.mem_ker, LinearMap.add_apply]
        have hCv : C v = v := by
          have h1 := congrArg (fun f : V →ₗ[K] V => f v) hAC
          simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.mem_ker.mp hv1,
            zero_add] at h1
          exact h1
        have hPv : P v = v := (Submodule.projection_eq_self_iff hcompl v).mpr hv1
        rw [hCv, hPv]
        exact f2_lin_add_self LinearMap.id v
    have hdimU : finrank K (U0 ⊔ U1 : Submodule K V) = finrank K (LinearMap.ker C) + finrank K (LinearMap.ker A) := by
      have := finrank_sup_add_finrank_inf_eq U0 U1
      rw [hdisj01.eq_bot, finrank_bot, add_zero] at this
      exact this
    have hmono : finrank K (U0 ⊔ U1 : Submodule K V) ≤ finrank K (LinearMap.ker (C + P)) :=
      finrank_mono hker
    have hrnA := A.finrank_range_add_finrank_ker
    have hrnC := C.finrank_range_add_finrank_ker
    have hrnCP := (C + P).finrank_range_add_finrank_ker
    omega

/-- Bound (i): for any idempotent `P`, `rk(X) - rk(X²) ≤ rk(X + P)`. -/
private lemma idempotent_bound_one (X P : V →ₗ[K] V) (hP : P ∘ₗ P = P) :
    finrank K (LinearMap.range X) - finrank K (LinearMap.range (X ∘ₗ X)) ≤
      finrank K (LinearMap.range (X + P)) := by
  let Ksub := LinearMap.ker (X + P)
  let Z := LinearMap.range X ⊓ LinearMap.ker X
  have hXK_sub_rangeP : Ksub.map X ≤ LinearMap.range P := by
    rintro _ ⟨v, hv, rfl⟩
    have hXv : X v = P v := f2_lin_eq_of_add_zero (LinearMap.mem_ker.mp hv)
    exact ⟨v, hXv.symm⟩
  have hX1K_sub_kerP : Ksub.map (X + LinearMap.id) ≤ LinearMap.ker P := by
    rintro _ ⟨v, hv, rfl⟩
    have hXv : X v = P v := f2_lin_eq_of_add_zero (LinearMap.mem_ker.mp hv)
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_add, hXv]
    have hPP : P (P v) = P v := congrArg (fun f : V →ₗ[K] V => f v) hP
    rw [hPP]
    exact f2_lin_add_self P v
  have hdisj_rangeP_kerP : Disjoint (LinearMap.range P) (LinearMap.ker P) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨v, rfl⟩ hker
    have hPP : P (P v) = P v := congrArg (fun f : V →ₗ[K] V => f v) hP
    rw [LinearMap.mem_ker.mp hker] at hPP
    exact hPP.symm
  have hdisj : Disjoint (Ksub.map X) (Ksub ⊓ Z) := by
    rw [Submodule.disjoint_def]
    intro z hz1 hz2
    have hzP : z ∈ LinearMap.range P := hXK_sub_rangeP hz1
    have hzK : z ∈ Ksub := hz2.1
    have hzkerX : X z = 0 := LinearMap.mem_ker.mp hz2.2.2
    have hzX1 : z ∈ Ksub.map (X + LinearMap.id) :=
      ⟨z, hzK, by simp [hzkerX]⟩
    exact Submodule.disjoint_def.mp hdisj_rangeP_kerP z hzP (hX1K_sub_kerP hzX1)
  have hle_rangeX : Ksub.map X ⊔ (Ksub ⊓ Z) ≤ LinearMap.range X := by
    apply sup_le
    · rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
    · exact inf_le_right.trans inf_le_left
  have hsum_le_rkX : finrank K (Ksub.map X) + finrank K (Ksub ⊓ Z : Submodule K V) ≤
      finrank K (LinearMap.range X) := by
    have hsup := finrank_sup_add_finrank_inf_eq (Ksub.map X) (Ksub ⊓ Z)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
    rw [← hsup]
    exact finrank_mono hle_rangeX
  -- Rank-nullity on `X` restricted to `Ksub`:
  have hrnK : finrank K (Ksub.map X) + finrank K (Ksub ⊓ LinearMap.ker X : Submodule K V) =
      finrank K Ksub := by
    let f := X.domRestrict Ksub
    have hrange : LinearMap.range f = Ksub.map X := by
      ext y; simp [f, Submodule.mem_map]
    have hker : LinearMap.ker f = (Ksub ⊓ LinearMap.ker X).comap Ksub.subtype := by
      ext ⟨v, hv⟩; simp [f]
    have hker_dim : finrank K (LinearMap.ker f) =
        finrank K (Ksub ⊓ LinearMap.ker X : Submodule K V) := by
      rw [hker]
      have hmap : ((Ksub ⊓ LinearMap.ker X).comap Ksub.subtype).map Ksub.subtype =
          Ksub ⊓ LinearMap.ker X :=
        Submodule.map_comap_eq_of_le (by simp [inf_le_left])
      have heq := (Submodule.equivMapOfInjective Ksub.subtype Subtype.val_injective
        ((Ksub ⊓ LinearMap.ker X).comap Ksub.subtype)).finrank_eq
      rwa [hmap] at heq
    have hrn := f.finrank_range_add_finrank_ker
    rw [hrange, hker_dim] at hrn
    exact hrn
  -- Rank-nullity on `X` restricted to `LinearMap.range X`:
  have hZ_dim : finrank K Z + finrank K (LinearMap.range (X ∘ₗ X)) =
      finrank K (LinearMap.range X) := by
    let g := X.domRestrict (LinearMap.range X)
    have hrange : LinearMap.range g = LinearMap.range (X ∘ₗ X) := by
      ext y
      simp only [g, LinearMap.mem_range, LinearMap.domRestrict_apply, LinearMap.comp_apply,
        Subtype.exists]
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, rfl⟩
      · rintro ⟨v, rfl⟩; exact ⟨X v, ⟨v, rfl⟩, rfl⟩
    have hker : LinearMap.ker g = Z.comap (LinearMap.range X).subtype := by
      ext ⟨v, hv⟩; simp [g, Z]
    have hker_dim : finrank K (LinearMap.ker g) = finrank K Z := by
      rw [hker]
      have hmap : (Z.comap (LinearMap.range X).subtype).map (LinearMap.range X).subtype = Z :=
        Submodule.map_comap_eq_of_le (by simp [Z, inf_le_left])
      have heq := (Submodule.equivMapOfInjective (LinearMap.range X).subtype Subtype.val_injective
        (Z.comap (LinearMap.range X).subtype)).finrank_eq
      rwa [hmap] at heq
    have hrn := g.finrank_range_add_finrank_ker
    rw [hrange, hker_dim] at hrn
    omega
  -- Grassmann inside `LinearMap.ker X` for `Ksub ⊓ ker X` and `Z`:
  have hgrass : finrank K (Ksub ⊓ LinearMap.ker X : Submodule K V) + finrank K Z ≤
      finrank K (LinearMap.ker X) + finrank K (Ksub ⊓ Z : Submodule K V) := by
    have hinf_eq : (Ksub ⊓ LinearMap.ker X) ⊓ Z = Ksub ⊓ Z := by
      ext v
      simp only [Submodule.mem_inf, Z]
      tauto
    have hsup_le : (Ksub ⊓ LinearMap.ker X) ⊔ Z ≤ LinearMap.ker X :=
      sup_le inf_le_right inf_le_right
    have h1 := finrank_sup_add_finrank_inf_eq (Ksub ⊓ LinearMap.ker X) Z
    rw [hinf_eq] at h1
    have h2 : finrank K ((Ksub ⊓ LinearMap.ker X) ⊔ Z : Submodule K V) ≤
        finrank K (LinearMap.ker X) := finrank_mono hsup_le
    omega
  have hrnX := X.finrank_range_add_finrank_ker
  have hrnXP := (X + P).finrank_range_add_finrank_ker
  change finrank K (LinearMap.range (X + P)) + finrank K Ksub = finrank K V at hrnXP
  omega

/-- Bound (ii): for any idempotent `P`, `rk(X+1) - rk((X+1)²) ≤ rk(X + P)`. -/
private lemma idempotent_bound_two (X P : V →ₗ[K] V) (hP : P ∘ₗ P = P) :
    finrank K (LinearMap.range (X + LinearMap.id)) -
      finrank K (LinearMap.range ((X + LinearMap.id) ∘ₗ (X + LinearMap.id))) ≤
      finrank K (LinearMap.range (X + P)) := by
  have hP1 : (P + LinearMap.id) ∘ₗ (P + LinearMap.id) = P + LinearMap.id := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add]
    have hPP : P (P v) = P v := congrArg (fun f : V →ₗ[K] V => f v) hP
    rw [hPP]
    have hPv0 : P v + P v = 0 := f2_lin_add_self P v
    calc
      (P v + P v) + (P v + v) = 0 + (P v + v) := by rw [hPv0]
      _ = P v + v := zero_add _
  have hsum : (X + LinearMap.id) + (P + LinearMap.id) = X + P := by
    ext v
    simp only [LinearMap.add_apply, LinearMap.id_apply]
    have hv0 : v + v = 0 := f2_lin_add_self LinearMap.id v
    calc
      (X v + v) + (P v + v) = (X v + P v) + (v + v) := by abel
      _ = X v + P v := by rw [hv0, add_zero]
  have hb := idempotent_bound_one (X + LinearMap.id) (P + LinearMap.id) hP1
  rwa [hsum] at hb

/-- Bound (iii): for any idempotent `P`, `rk(X² + X) ≤ 2 * rk(X + P)`. -/
private lemma idempotent_bound_three (X P : V →ₗ[K] V) (hP : P ∘ₗ P = P) :
    finrank K (LinearMap.range (X ∘ₗ X + X)) ≤ 2 * finrank K (LinearMap.range (X + P)) := by
  let Ksub := LinearMap.ker (X + P)
  let K2 := Ksub ⊓ LinearMap.ker ((X + P) ∘ₗ X)
  have hK2_le : K2 ≤ LinearMap.ker (X ∘ₗ X + X) := by
    intro v hv
    have hv1 : X v = P v := f2_lin_eq_of_add_zero (LinearMap.mem_ker.mp hv.1)
    have hv2 : X (X v) = P (X v) :=
      f2_lin_eq_of_add_zero (LinearMap.mem_ker.mp hv.2)
    have hPP : P (P v) = P v := congrArg (fun f : V →ₗ[K] V => f v) hP
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.comp_apply, hv2, hv1, hPP]
    exact f2_lin_add_self P v
  have hcomp_rk : finrank K (LinearMap.range ((X + P) ∘ₗ X)) ≤
      finrank K (LinearMap.range (X + P)) := by
    apply finrank_mono
    rintro _ ⟨v, rfl⟩
    exact ⟨X v, rfl⟩
  have hsup := finrank_sup_add_finrank_inf_eq Ksub (LinearMap.ker ((X + P) ∘ₗ X))
  have hsup_le : finrank K (Ksub ⊔ LinearMap.ker ((X + P) ∘ₗ X) : Submodule K V) ≤ finrank K V :=
    Submodule.finrank_le _
  have hmono : finrank K K2 ≤ finrank K (LinearMap.ker (X ∘ₗ X + X)) := finrank_mono hK2_le
  have hrn1 := (X + P).finrank_range_add_finrank_ker
  have hrn2 := ((X + P) ∘ₗ X).finrank_range_add_finrank_ker
  have hrn3 := (X ∘ₗ X + X).finrank_range_add_finrank_ker
  change finrank K (LinearMap.ker (X + P) ⊔ LinearMap.ker ((X + P) ∘ₗ X) : Submodule K V) +
    finrank K (LinearMap.ker (X + P) ⊓ LinearMap.ker ((X + P) ∘ₗ X) : Submodule K V) =
    finrank K (LinearMap.ker (X + P)) + finrank K (LinearMap.ker ((X + P) ∘ₗ X)) at hsup
  change finrank K (LinearMap.ker (X + P) ⊓ LinearMap.ker ((X + P) ∘ₗ X) : Submodule K V) ≤
    finrank K (LinearMap.ker (X ∘ₗ X + X)) at hmono
  change finrank K (LinearMap.ker (X + P) ⊔ LinearMap.ker ((X + P) ∘ₗ X) : Submodule K V) ≤
    finrank K V at hsup_le
  omega

end Endomorphism

/-! ### Part 2: Matrix Form of Theorem 1A (Universal Idempotent Pencil Rank) -/

/-- Exact F₂ pencil lower bound `D_pencil(n, X)` for an `N × N` binary matrix `X`. -/
def pencilBound {N : Type} [Fintype N] (X : Matrix N N K) : ℕ :=
  Fintype.card N +
    max (X.rank - (X * X).rank)
      (max ((X + 1).rank - ((X + 1) * (X + 1)).rank)
        (((X * X + X).rank + 1) / 2))

private lemma rank_decomp_bound {N : Type} [Fintype N]
    (s : Finset ℕ) (p : ℕ → Product (Fin 2) N N)
    (X : Matrix N N K)
    (h0 : expand s p 0 = (1 : Matrix N N K))
    (h1 : expand s p 1 = X) :
    pencilBound X ≤ s.card := by
  let sA := s.filter fun i => (p i).x 0 ≠ 0 ∧ (p i).x 1 = 0
  let sB := s.filter fun i => (p i).x 0 = 0 ∧ (p i).x 1 ≠ 0
  let sC := s.filter fun i => (p i).x 0 ≠ 0 ∧ (p i).x 1 ≠ 0
  let termM : ℕ → Matrix N N K := fun i => Matrix.of fun j k => (p i).y j * (p i).z k
  let A : Matrix N N K := ∑ i ∈ sA, termM i
  let B : Matrix N N K := ∑ i ∈ sB, termM i
  let C : Matrix N N K := ∑ i ∈ sC, termM i
  have hAC : A + C = 1 := by
    ext j k
    have h0jk := congrFun (congrFun h0 j) k
    rw [← h0jk]
    simp only [A, C, termM, Matrix.add_apply, Matrix.sum_apply, expand, sA, sC, sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h0i : (p i).x 0 = 0
    · simp [h0i]
    · have h01 : (p i).x 0 = 1 := (by decide : ∀ c : K, c ≠ 0 → c = 1) _ h0i
      by_cases h1i : (p i).x 1 = 0
      · simp [h01, h1i]
      · simp [h01, h1i]
  have hBC : B + C = X := by
    ext j k
    have h1jk := congrFun (congrFun h1 j) k
    rw [← h1jk]
    simp only [B, C, termM, Matrix.add_apply, Matrix.sum_apply, expand, sB, sC, sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h1i : (p i).x 1 = 0
    · simp [h1i]
    · have h11 : (p i).x 1 = 1 := (by decide : ∀ c : K, c ≠ 0 → c = 1) _ h1i
      by_cases h0i : (p i).x 0 = 0
      · simp [h0i, h11]
      · simp [h0i, h11]
  have hrank_sum : ∀ t : Finset ℕ, (∑ i ∈ t, termM i).rank ≤ t.card := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [sum_insert ha, card_insert_of_notMem ha]
      have h1r : (termM a).rank ≤ 1 := by
        have eq : termM a = Matrix.vecMulVec (p a).y (p a).z := by
          ext j k; rfl
        rw [eq]
        exact Matrix.rank_vecMulVec_le _ _
      exact (Inverse.rankAdd _ _).trans (by omega)
  have hcard : sA.card + sB.card + sC.card ≤ s.card := by
    have hdisjAB : Disjoint sA sB := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      exact (mem_filter.mp hiA).2.1 (mem_filter.mp hiB).2.1
    have hdisjABC : Disjoint (sA ∪ sB) sC := by
      rw [Finset.disjoint_left]
      intro i hiAB hiC
      rcases mem_union.mp hiAB with hiA | hiB
      · exact (mem_filter.mp hiC).2.2 (mem_filter.mp hiA).2.2
      · exact (mem_filter.mp hiC).2.1 (mem_filter.mp hiB).2.1
    have hsub : (sA ∪ sB) ∪ sC ⊆ s :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    calc
      sA.card + sB.card + sC.card = (sA ∪ sB).card + sC.card := by
        rw [card_union_of_disjoint hdisjAB]
      _ = ((sA ∪ sB) ∪ sC).card := (card_union_of_disjoint hdisjABC).symm
      _ ≤ s.card := card_le_card hsub
  have hAC_lin : A.mulVecLin + C.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_add, hAC, Matrix.mulVecLin_one]
  obtain ⟨P, hP, hCP⟩ := exists_idempotent_approx A.mulVecLin C.mulVecLin hAC_lin
  have hBC_lin : B.mulVecLin + C.mulVecLin = X.mulVecLin := by
    rw [← Matrix.mulVecLin_add, hBC]
  have hXP_eq : X.mulVecLin + P = B.mulVecLin + (C.mulVecLin + P) := by
    rw [← hBC_lin, add_assoc]
  have hXP_le : finrank K (LinearMap.range (X.mulVecLin + P)) ≤
      finrank K (LinearMap.range B.mulVecLin) +
        finrank K (LinearMap.range (C.mulVecLin + P)) := by
    rw [hXP_eq]
    exact finrank_range_add_le _ _
  have hcardN : finrank K (N → K) = Fintype.card N := Module.finrank_fintype_fun_eq_card K
  have hrkA : finrank K (LinearMap.range A.mulVecLin) ≤ sA.card := hrank_sum sA
  have hrkB : finrank K (LinearMap.range B.mulVecLin) ≤ sB.card := hrank_sum sB
  have hrkC : finrank K (LinearMap.range C.mulVecLin) ≤ sC.card := hrank_sum sC
  have hk_bound : Fintype.card N + finrank K (LinearMap.range (X.mulVecLin + P)) ≤ s.card := by
    omega
  have hb1 := idempotent_bound_one X.mulVecLin P hP
  have hb2 := idempotent_bound_two X.mulVecLin P hP
  have hb3 := idempotent_bound_three X.mulVecLin P hP
  have hrkX : finrank K (LinearMap.range X.mulVecLin) = X.rank := rfl
  have hrkX2 : finrank K (LinearMap.range (X.mulVecLin ∘ₗ X.mulVecLin)) = (X * X).rank := by
    rw [← Matrix.mulVecLin_mul]; rfl
  have hrkX1 : finrank K (LinearMap.range (X.mulVecLin + LinearMap.id)) = (X + 1).rank := by
    rw [← Matrix.mulVecLin_one, ← Matrix.mulVecLin_add]; rfl
  have hrkX1sq : finrank K (LinearMap.range
      ((X.mulVecLin + LinearMap.id) ∘ₗ (X.mulVecLin + LinearMap.id))) =
      ((X + 1) * (X + 1)).rank := by
    rw [← Matrix.mulVecLin_one, ← Matrix.mulVecLin_add, ← Matrix.mulVecLin_mul]; rfl
  have hrkX2X : finrank K (LinearMap.range (X.mulVecLin ∘ₗ X.mulVecLin + X.mulVecLin)) =
      (X * X + X).rank := by
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_add]; rfl
  rw [hrkX, hrkX2] at hb1
  rw [hrkX1, hrkX1sq] at hb2
  rw [hrkX2X] at hb3
  unfold pencilBound
  omega

/-- Active terms for a 2-slice pencil `(u0, u1)`. -/
def pencilActive {A B C : Type} [Fintype A]
    (s : Finset ℕ) (p : ℕ → Product A B C) (u0 u1 : Vec A) : Finset ℕ :=
  s.filter fun i => dot u0 (p i).x ≠ 0 ∨ dot u1 (p i).x ≠ 0

/-- Per-vector indicator load for a 2-slice pencil `(u0, u1)`. -/
def pencilLoad {A : Type} [Fintype A] (u0 u1 : Vec A) (x : Vec A) : ℕ :=
  if dot u0 x ≠ 0 ∨ dot u1 x ≠ 0 then 1 else 0

/-- **Theorem 1A (Universal Idempotent Pencil Rank over F₂)**:
    If `L * M(u0) * R = 1` and `X = L * M(u1) * R`, then every decomposition `T = expand s p`
    has at least `pencilBound X` terms active on `u0` or `u1`. -/
theorem pencil_lower {A B C N : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype N]
    (s : Finset ℕ) (p : ℕ → Product A B C)
    (u0 u1 : Vec A) (L : Matrix N B K) (R : Matrix C N K)
    (hI : L * Matrix.of (Contraction (expand s p) u0) * R = 1) :
    pencilBound (L * Matrix.of (Contraction (expand s p) u1) * R) ≤
      ∑ i ∈ s, pencilLoad u0 u1 (p i).x := by
  let u : Fin 2 → Vec A := ![u0, u1]
  let act := pencilActive s p u0 u1
  have hact_card : act.card = ∑ i ∈ s, pencilLoad u0 u1 (p i).x := by
    unfold act pencilActive pencilLoad
    rw [Finset.card_filter]
  rw [← hact_card]
  -- Step 1: `Substitution (expand s p) u` fits in `act.card`.
  have hsub_fits : Fits (Substitution (expand s p) u) act.card := by
    refine ⟨act, fun i => ⟨fun d => dot (u d) (p i).x, (p i).y, (p i).z⟩, le_rfl, ?_⟩
    funext d j k
    simp only [Substitution, Contraction, expand, mul_sum]
    rw [sum_comm]
    have hterm : ∀ i, (∑ a, u d a * ((p i).x a * (p i).y j * (p i).z k)) =
        dot (u d) (p i).x * (p i).y j * (p i).z k := by
      intro i
      simp [dot, sum_mul, mul_assoc]
    simp_rw [hterm]
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hnot
    have hzero : dot u0 (p i).x = 0 ∧ dot u1 (p i).x = 0 := by
      have : ¬(dot u0 (p i).x ≠ 0 ∨ dot u1 (p i).x ≠ 0) := fun h =>
        hnot (mem_filter.mpr ⟨hi, h⟩)
      tauto
    fin_cases d
    · simp [u, hzero.1]
    · simp [u, hzero.2]
  -- Step 2: Map via `(I₂, L, Rᵀ)` using `OrbitTransport.map3_fits`.
  let I2 : Fin 2 → Fin 2 → K := fun d e => if d = e then 1 else 0
  have hmapped := OrbitTransport.map3_fits I2 (fun i b => L i b) (fun j c => R c j) hsub_fits
  obtain ⟨t, q, ht_card, ht_eq⟩ := hmapped
  -- Show the two slices of the mapped tensor are `1` and `X`.
  have hslice : ∀ d : Fin 2,
      expand t q d = L * Matrix.of (Contraction (expand s p) (u d)) * R := by
    intro d
    funext i j
    have h := congrFun (congrFun (congrFun ht_eq d) i) j
    rw [← h]
    simp only [OrbitTransport.map3, Substitution, I2, Matrix.mul_apply, Matrix.of_apply]
    have hsum_d :
        (∑ a : Fin 2, ∑ b, ∑ c, (if d = a then (1 : K) else 0) * L i b * R c j *
          Contraction (expand s p) (u a) b c) =
        ∑ b, ∑ c, L i b * R c j * Contraction (expand s p) (u d) b c := by
      rw [Finset.sum_eq_single d]
      · simp
      · intro a _ had
        have hne : d ≠ a := had.symm
        simp [hne]
      · intro hd; exact (hd (mem_univ d)).elim
    rw [hsum_d]
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro c _
    ring
  have h0 : expand t q 0 = (1 : Matrix N N K) := by
    simpa [u, hI] using hslice 0
  have h1 : expand t q 1 = L * Matrix.of (Contraction (expand s p) u1) * R := by
    simpa [u] using hslice 1
  exact (rank_decomp_bound t q _ h0 h1).trans ht_card

/-! ### Part 3: Theorem 1B (Weighted Dual Combining Contraction, Pencil, Block, and InverseTriple) -/

/-- A universal cut on mode `A` of a binary tensor `T : TensorF2 A B C`. -/
inductive Cut (A B C : Type) [Fintype A] [Fintype B] [Fintype C] where
  /-- Single contraction cut `Contr(h)`: load `1[h · x ≠ 0]`, demand `rk(M(h))`. -/
  | contr (h : Vec A)
  /-- 2-slice pencil cut `Pencil(u0, u1, L, R)`: requires `L * M(u0) * R = I_N`. -/
  | pencil (N : Type) (_ : Fintype N) (u0 u1 : Vec A) (L : Matrix N B K) (R : Matrix C N K)
  /-- General `p × q` Block / Koszul flattening cut `Block(φ)`. -/
  | block (D E : Type) (_ : Fintype D) (_ : Fintype E) (phi : Block.Map A D E)
  /-- Inner-inverse triple cut `Inverse(e)`. -/
  | inverse (e : Inverse.Test A)

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- Side-condition validity of a cut for a given tensor `T`. -/
def Cut.valid (T : TensorF2 A B C) : Cut A B C → Prop
  | .contr _ => True
  | .pencil _ _ u0 _ L R => L * Matrix.of (Contraction T u0) * R = 1
  | .block _ _ _ _ _ => True
  | .inverse e => Inverse.compatible T e

/-- Certified lower-bound demand `D_j` of a cut on tensor `T`. -/
def Cut.demand (T : TensorF2 A B C) : Cut A B C → ℕ
  | .contr h => (Matrix.of (Contraction T h)).rank
  | .pencil _ _ _ u1 L R => pencilBound (L * Matrix.of (Contraction T u1) * R)
  | .block _ _ _ _ phi => (Block.flat T phi).rank
  | .inverse e => Inverse.demand T e

/-- Per-vector load `load_j(x)` of a cut on a first-mode vector `x : Vec A`. -/
def Cut.load : Cut A B C → Vec A → ℕ
  | .contr h, x => if dot h x ≠ 0 then 1 else 0
  | .pencil _ _ u0 u1 _ _, x => pencilLoad u0 u1 x
  | .block _ _ _ _ phi, x => Block.cost phi x
  | .inverse e, x => Inverse.load e x

/-- Every valid cut bounds its demand by the sum of its per-vector loads over any decomposition. -/
theorem Cut.lower (s : Finset ℕ) (p : ℕ → Product A B C) (c : Cut A B C)
    (hc : c.valid (expand s p)) :
    c.demand (expand s p) ≤ ∑ i ∈ s, c.load (p i).x := by
  cases c with
  | contr h =>
    have hcr := contraction s p h
    have hrk : (Matrix.of (Contraction (expand s p) h)).rank =
        finrank K (colSpan (Contraction (expand s p) h)) := by
      rw [Matrix.rank_eq_finrank_span_cols]
      rfl
    have hcard : (active s p h).card = ∑ i ∈ s, (if dot h (p i).x ≠ 0 then 1 else 0) := by
      unfold active
      rw [Finset.card_filter]
    simpa [Cut.demand, Cut.load, hrk, hcard] using hcr
  | pencil N instN u0 u1 L R =>
    let _ := instN
    exact pencil_lower s p u0 u1 L R hc
  | block D E instD instE phi =>
    let _ := instD
    let _ := instE
    exact Block.lower s p phi
  | inverse e =>
    exact Inverse.localBound s p e hc

/-- Every cut has load `0` on the zero vector `0 : Vec A`. -/
theorem Cut.load_zero (c : Cut A B C) : c.load 0 = 0 := by
  have hdot0 : ∀ h : Vec A, dot h (0 : Vec A) = 0 := fun h => by
    change ∑ a, h a * (0 : K) = 0
    simp
  cases c with
  | contr h => simp [Cut.load, hdot0]
  | pencil N instN u0 u1 L R => simp [Cut.load, pencilLoad, hdot0]
  | block D E instD instE phi =>
    let _ := instD
    let _ := instE
    have hm0 : (Matrix.of fun i j => dot (phi i j) (0 : Vec A)) = 0 := by
      ext i j; simp [hdot0]
    simp [Cut.load, Block.cost, hm0]
  | inverse e =>
    simp [Cut.load, Inverse.load, Inverse.hit, hdot0]

/-- Certified weighted dual evidence for `PencilDual` (Opcode 35) on mode `A`.
    Only nonzero vectors `x ≠ 0` need to be checked against `peak`, since `load 0 = 0`. -/
structure Evidence (T : TensorF2 A B C) (r : ℕ) where
  rows : Finset ℕ
  cuts : ℕ → Cut A B C
  weight : ℕ → ℕ
  peak : ℕ
  valid : ∀ j ∈ rows, (cuts j).valid T
  budget : ∀ x : Vec A, x ≠ 0 → ∑ j ∈ rows, weight j * (cuts j).load x ≤ peak
  gap : r * peak < ∑ j ∈ rows, weight j * (cuts j).demand T

/-- Total weighted load of an `Evidence` on `x : Vec A`. -/
def Evidence.totalLoad {T : TensorF2 A B C} {r : ℕ} (e : Evidence T r) (x : Vec A) : ℕ :=
  ∑ j ∈ e.rows, e.weight j * (e.cuts j).load x

theorem Evidence.budget_all {T : TensorF2 A B C} {r : ℕ} (e : Evidence T r) (x : Vec A) :
    e.totalLoad x ≤ e.peak := by
  by_cases hx : x = 0
  · subst hx
    have h0 : e.totalLoad 0 = 0 := by
      unfold Evidence.totalLoad
      apply sum_eq_zero
      intro j _
      simp [Cut.load_zero]
    rw [h0]
    exact Nat.zero_le _
  · exact e.budget x hx

/-- **Theorem 1B (Weighted Dual Soundness)**:
    `∑ w_j D_j > r * max_{x ≠ 0} W(x)` certifies `Exclusion T r`. -/
theorem sound {T : TensorF2 A B C} {r : ℕ} (e : Evidence T r) : Exclusion T r := by
  rintro ⟨s, p, hs, rfl⟩
  apply e.gap.not_ge
  calc
    ∑ j ∈ e.rows, e.weight j * (e.cuts j).demand (expand s p)
        ≤ ∑ j ∈ e.rows, e.weight j * ∑ i ∈ s, (e.cuts j).load (p i).x :=
          sum_le_sum fun j hj => Nat.mul_le_mul_left _ (Cut.lower s p (e.cuts j) (e.valid j hj))
    _ = ∑ i ∈ s, e.totalLoad (p i).x := by
          simp only [Evidence.totalLoad, mul_sum]
          rw [sum_comm]
    _ ≤ s.card • e.peak := sum_le_card_nsmul _ _ _ (fun i _ => e.budget_all (p i).x)
    _ ≤ r * e.peak := Nat.mul_le_mul_right _ hs

end Sudriter.PencilDual
