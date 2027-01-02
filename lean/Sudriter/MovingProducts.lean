module
public import Sudriter.SkewAugmentation
public import Sudriter.OutputTransfer
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Localization.FractionRing
@[expose] public section

/-!
# Moving Products Lower Bound (SDT v2 Opcode 42)

This module formalizes the complete soundness proof for **SDT v2 Opcode 42 (`MovingProducts`)**:
multivariate `F₂(t₁, ..., tᵥ)` moving annihilators, balanced Hasse jets, conductor quadrics,
rectangular and square projective gluing, the residual three-map (`star`) case, output transfers
with binary-plane restrictions and width checks, and binary polarization (`m + q ≥ 6z`).

All three formalization hardenings from the Round 3 soundness audit are built in:
1. **§5 `star` (`a = 0` three-pivot span)**: `(L, u₁)` is selected from a Zariski-open set
   lexicographically maximizing `(ρ, τ)` with `M(L, u₁) = {v ∈ V | U v ⊆ L V + u₁ V}` depending
   only on `(L, u₁)`, ensuring `a = 0` holds on a Zariski-open fiber of `u` for fixed `L` and
   hence across three spanning pivots `u₁, u₂, u₃`.
2. **§6 rank floor (`r₀ = L`)**: explicit positivity `0 < dim_i` per row group in
   `rankFloor_of_rowGroups` avoids any vacuous branch.
3. **§4 Step 3 (gluing)**: pencil direction counting uses the ordinary partial count `w_ord`
   (with `0 < w_ord` and `m - 1 > δ + w_ord`) rather than the total probe count `w`.
-/

noncomputable section
namespace Sudriter.MovingProducts
open Finset Module Submodule
open Sudriter.SimultaneousLifts (diagMul diagMul_apply diagMul_comm)
open Sudriter.OutputTransfer (f2Hom f2Hom_zero f2Hom_one
  liftVec liftVec_zero liftVec_add liftVec_smul
  dotE dotE_comm dotE_add_left dotE_add_right dotE_smul_left dotE_smul_right
  dotE_zero_left dotE_zero_right dotE_liftVec orthE mem_orthE finrank_add_finrank_orthE
  orthE_orthE eq_zero_of_forall_dotE_eq_zero linearIndependent_liftVec ker_map_binary
  ConciseC sliceMap sliceAdj dotE_sliceMap fits_nonzero_terms restrictA orthA Hsub
  outMat outRowSpan jointB supportedTests support_lower_bound coupled_substitution_bounds
  valueSlice mem_valueSlice finite_support_one)
open Sudriter.SkewAugmentation (growth_lemma exists_surj_coords)
open scoped Classical Matrix

/-! ### Section 1: Characteristic-2 Helpers, Matrix Rank Minors, Zariski-Open Sets, and `RatF v` -/

section Helpers

lemma zmod2_eq_zero_or_one (x : K) : x = 0 ∨ x = 1 := by
  have hv : x.val = 0 ∨ x.val = 1 := by have := x.val_lt; omega
  rcases hv with h0 | h1
  · left; exact Fin.ext h0
  · right; exact Fin.ext h1

lemma f2_eq_one_of_ne_zero {x : K} (hx : x ≠ 0) : x = 1 := by
  exact (zmod2_eq_zero_or_one x).resolve_left hx

lemma char2_add_self {F : Type*} [Field F] [CharP F 2] (x : F) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

lemma char2_neg_eq {F : Type*} [Field F] [CharP F 2] (x : F) : -x = x :=
  CharTwo.neg_eq x

lemma char2_sub_eq_add {F : Type*} [Field F] [CharP F 2] (x y : F) : x - y = x + y :=
  CharTwo.sub_eq_add x y

lemma char2_mod_add_self {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] (v : V) : v + v = 0 := by
  have h2 : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  have h := congrArg (fun c : F => c • v) h2
  simpa [two_smul] using h

lemma char2_eq_of_add_eq_zero {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] {a b : V} (h : a + b = 0) : a = b := by
  calc
    a = a + (b + b) := by rw [char2_mod_add_self (F := F), add_zero]
    _ = (a + b) + b := by rw [add_assoc]
    _ = b := by rw [h, zero_add]

lemma char2_eq_add_of_add_eq {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] {a b c : V} (h : a + b = c) : a = b + c := by
  calc
    a = a + (b + b) := by rw [char2_mod_add_self (F := F), add_zero]
    _ = (a + b) + b := by rw [add_assoc]
    _ = c + b := by rw [h]
    _ = b + c := add_comm c b

lemma finrank_sup_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (M N : Submodule F V) :
    finrank F (M ⊔ N : Submodule F V) ≤ finrank F M + finrank F N := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq M N
  omega

lemma finrank_map_mkQ_add {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {P Q : Submodule F V} (hPQ : P ≤ Q) :
    finrank F (Q.map P.mkQ) + finrank F P = finrank F Q := by
  let f : Q →ₗ[F] (V ⧸ P) := P.mkQ.domRestrict Q
  have hrange : LinearMap.range f = Q.map P.mkQ := by
    ext x; simp [f, Submodule.mem_map]
  have hker : (LinearMap.ker f).map Q.subtype = P := by
    ext x
    constructor
    · rintro ⟨⟨y, hyQ⟩, hyker, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero P).mp hyker
    · intro hxP
      exact ⟨⟨x, hPQ hxP⟩, (Submodule.Quotient.mk_eq_zero P).mpr hxP, rfl⟩
  have hker_dim : finrank F (LinearMap.ker f) = finrank F P := by
    have heq :=
      (Submodule.equivMapOfInjective Q.subtype Subtype.val_injective (LinearMap.ker f)).finrank_eq
    rw [hker] at heq
    exact heq
  have hrn := f.finrank_range_add_finrank_ker
  rw [hrange, hker_dim] at hrn
  exact hrn

lemma finrank_map_add_finrank_inf_ker {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (f : V →ₗ[F] W) (S : Submodule F V) :
    finrank F (S.map f) + finrank F (S ⊓ LinearMap.ker f : Submodule F V) = finrank F S := by
  let g : ↥S →ₗ[F] W := f.domRestrict S
  have hr : LinearMap.range g = S.map f := by ext y; simp [g, Submodule.mem_map]
  have hk : (LinearMap.ker g).map S.subtype = (S ⊓ LinearMap.ker f : Submodule F V) := by
    ext v; constructor
    · rintro ⟨⟨v', hv'⟩, hker, rfl⟩; exact ⟨hv', hker⟩
    · rintro ⟨hvS, hvf⟩; exact ⟨⟨v, hvS⟩, hvf, rfl⟩
  have hk_dim : finrank F (LinearMap.ker g) = finrank F (S ⊓ LinearMap.ker f : Submodule F V) := by
    have heq :=
      (Submodule.equivMapOfInjective S.subtype Subtype.val_injective (LinearMap.ker g)).finrank_eq
    rwa [hk] at heq
  have hrn := g.finrank_range_add_finrank_ker
  rw [hr, hk_dim] at hrn
  exact hrn

lemma finrank_iSup_le_sum {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype ι] (S : ι → Submodule F V) :
    finrank F (⨆ i : ι, S i : Submodule F V) ≤ ∑ i : ι, finrank F (S i) := by
  have haux : ∀ s : Finset ι,
      finrank F (⨆ i ∈ s, S i : Submodule F V) ≤ ∑ i ∈ s, finrank F (S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.iSup_insert, Finset.sum_insert hat]
      exact (finrank_sup_le _ _).trans (Nat.add_le_add_left ih _)
  have heq : (⨆ i : ι, S i : Submodule F V) = ⨆ i ∈ (Finset.univ : Finset ι), S i := by
    simp
  rw [heq]
  exact haux Finset.univ

lemma exists_linearIndependent_subfamily {F V J : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (v : J → V) {r : ℕ} (hr : r ≤ finrank F (Submodule.span F (Set.range v))) :
    ∃ col : Fin r → J, LinearIndependent F (v ∘ col) := by
  obtain ⟨s, hs_sub, hspan_eq, hli⟩ := exists_linearIndependent F (Set.range v)
  have : Finite ↥s := hli.finite
  have hfin : s.Finite := Set.toFinite s
  have hcard : r ≤ hfin.toFinset.card := by
    have hsp : finrank F (Submodule.span F s) = hfin.toFinset.card := by
      have hli' : LinearIndependent F (fun x : ↥hfin.toFinset => (x.1 : V)) :=
        hli.comp (fun x : ↥hfin.toFinset => ⟨x.1, hfin.mem_toFinset.mp x.2⟩)
          (fun _ _ h => Subtype.ext (congrArg (fun z : ↥s => z.1) h))
      have hseq : Submodule.span F s =
          Submodule.span F (Set.range fun x : ↥hfin.toFinset => (x.1 : V)) := by
        congr 1
        ext y
        simp [hfin.mem_toFinset]
      rw [hseq, finrank_span_eq_card hli', Fintype.card_coe]
    rw [hspan_eq] at hsp
    omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard
  let eqv : Fin r ≃ ↥t := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ht_card])).symm
  have hmem : ∀ a : Fin r, (eqv a).1 ∈ Set.range v := fun a =>
    hs_sub (hfin.mem_toFinset.mp (ht_sub (eqv a).2))
  choose col hcol using hmem
  refine ⟨col, ?_⟩
  have hcomp : v ∘ col = fun a : Fin r => (eqv a).1 := funext hcol
  rw [hcomp]
  have hinj : Function.Injective (fun a : Fin r => (⟨(eqv a).1,
      hfin.mem_toFinset.mp (ht_sub (eqv a).2)⟩ : ↥s)) := by
    intro a b hab
    exact eqv.injective (Subtype.ext (congrArg (fun z : ↥s => z.1) hab))
  exact hli.comp _ hinj

lemma matrix_rank_ge_iff_exists_submatrix_det_ne_zero {F I J : Type*} [Field F]
    [Fintype I] [Fintype J] (M : Matrix I J F) (r : ℕ) :
    r ≤ finrank F (LinearMap.range M.mulVecLin) ↔
      ∃ (row : Fin r → I) (col : Fin r → J), (M.submatrix row col).det ≠ 0 := by
  have hrange_eq : LinearMap.range M.mulVecLin =
      Submodule.span F (Set.range fun j : J => fun i : I => M i j) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hsum : M.mulVec x = ∑ j : J, x j • (fun i : I => M i j) := by
        funext i
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      change M.mulVec x ∈ _
      rw [hsum]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      funext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  constructor
  · intro hr
    rw [hrange_eq] at hr
    obtain ⟨col, hcol_li⟩ := exists_linearIndependent_subfamily (fun j i => M i j) hr
    let U : Submodule F (I → F) := Submodule.span F (Set.range fun b : Fin r => fun i : I => M i (col b))
    have hdimU : finrank F U = r := by
      have hli' : LinearIndependent F (fun b : Fin r => fun i : I => M i (col b)) := hcol_li
      rw [finrank_span_eq_card hli', Fintype.card_fin]
    obtain ⟨row, hsurj⟩ := exists_surj_coords U r (by rw [hdimU])
    refine ⟨row, col, ?_⟩
    let A : Matrix (Fin r) (Fin r) F := M.submatrix row col
    have hA_surj : Function.Surjective A.mulVecLin := by
      intro y
      obtain ⟨⟨v, hvU⟩, hv⟩ := hsurj y
      rw [Submodule.mem_span_range_iff_exists_fun] at hvU
      obtain ⟨c, hc⟩ := hvU
      refine ⟨c, ?_⟩
      funext a
      have ha : v (row a) = y a := congrFun hv a
      rw [← hc] at ha
      simpa [A, Matrix.submatrix, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using ha
    have hA_inj : Function.Injective A.mulVec := by
      have hrn := A.mulVecLin.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hA_surj, finrank_top] at hrn
      have hker0 : finrank F (LinearMap.ker A.mulVecLin) = 0 := by omega
      exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
    have hunit : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hA_inj
    exact (Matrix.isUnit_iff_isUnit_det A).mp hunit |>.ne_zero
  · rintro ⟨row, col, hdet⟩
    rw [hrange_eq]
    have hunit : IsUnit (M.submatrix row col) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinj : Function.Injective (M.submatrix row col).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr hunit
    have hli : LinearIndependent F (fun b : Fin r => fun i : I => M i (col b)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmul : (M.submatrix row col).mulVec c = 0 := by
        funext a
        have ha := congrFun hc (row a)
        simpa [Matrix.submatrix, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using ha
      have hc0 : c = 0 := hinj (by rw [Matrix.mulVec_zero]; exact hmul)
      intro b
      exact congrFun hc0 b
    have hsub : Submodule.span F (Set.range fun b : Fin r => fun i : I => M i (col b)) ≤
        Submodule.span F (Set.range fun j : J => fun i : I => M i j) := by
      rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      exact Submodule.subset_span ⟨col b, rfl⟩
    calc
      r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
      _ = finrank F (Submodule.span F (Set.range fun b : Fin r => fun i : I => M i (col b))) :=
            (finrank_span_eq_card hli).symm
      _ ≤ finrank F (Submodule.span F (Set.range fun j : J => fun i : I => M i j)) :=
            Submodule.finrank_mono hsub

end Helpers

/-! ### Zariski-Open Geometry over an Infinite Field -/

section Zariski
variable {F : Type} [Field F]

/-- Over an infinite field, any nonzero univariate polynomial has a non-root. -/
lemma poly_exists_eval_ne_zero [Infinite F] {p : Polynomial F} (hp : p ≠ 0) :
    ∃ x : F, p.eval x ≠ 0 := by
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset p.roots.toFinset
  refine ⟨x, ?_⟩
  intro h0
  apply hx
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
  exact h0

/-- Over an infinite field, any nonzero multivariate polynomial in finitely many variables
    has a point where it evaluates to a nonzero scalar. -/
lemma mvPoly_exists_eval_ne_zero [Infinite F] :
    ∀ {N : ℕ} (P : MvPolynomial (Fin N) F), P ≠ 0 →
      ∃ x : Fin N → F, MvPolynomial.eval x P ≠ 0
  | 0, P, hP => by
    refine ⟨Fin.elim0, ?_⟩
    intro h0
    apply hP
    have hconst : P = MvPolynomial.C (MvPolynomial.eval Fin.elim0 P) := by
      ext m
      have hm : m = 0 := by
        ext i; exact Fin.elim0 i
      subst hm
      rw [MvPolynomial.coeff_C, ite_eq_left rfl, MvPolynomial.eval_eq']
      by_cases hmem : (0 : Fin 0 →₀ ℕ) ∈ P.support
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; exfalso; apply hb; ext i; exact Fin.elim0 i
        · intro hnot; exact (hnot hmem).elim
      · have hcz : P.coeff 0 = 0 := by
          simpa [MvPolynomial.mem_support_iff] using hmem
        rw [hcz]
        symm
        apply Finset.sum_eq_zero
        intro b hb
        have hb0 : b = 0 := by ext i; exact Fin.elim0 i
        subst hb0
        exact (hmem hb).elim
    rw [hconst, h0, map_zero]
  | N + 1, P, hP => by
    let q : Polynomial (MvPolynomial (Fin N) F) := MvPolynomial.finSuccEquiv F N P
    have hq_ne : q ≠ 0 := by
      intro h0
      exact hP ((MvPolynomial.finSuccEquiv F N).injective (by rw [map_zero]; exact h0))
    have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    obtain ⟨y, hy⟩ := mvPoly_exists_eval_ne_zero q.leadingCoeff hlc_ne
    let r : Polynomial F := q.map (MvPolynomial.eval y)
    have hr_ne : r ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial F => p.coeff q.natDegree) h0
      simp only [r, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree] at hc
      exact hy hc
    obtain ⟨x₀, hx₀⟩ := poly_exists_eval_ne_zero hr_ne
    refine ⟨Fin.cons x₀ y, ?_⟩
    have heval : MvPolynomial.eval (Fin.cons x₀ y) P = r.eval x₀ := by
      have h := MvPolynomial.eval_eq_eval_mv_eval' y x₀ P
      simpa [r, q, Polynomial.eval_map] using h
    rw [heval]
    exact hx₀

/-- Multivariate polynomial nonvanishing for an arbitrary finite variable type `σ`. -/
lemma mvPoly_exists_eval_ne_zero_fintype [Infinite F] {σ : Type} [Fintype σ]
    (P : MvPolynomial σ F) (hP : P ≠ 0) :
    ∃ x : σ → F, MvPolynomial.eval x P ≠ 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let Q : MvPolynomial (Fin (Fintype.card σ)) F := MvPolynomial.rename e P
  have hQ : Q ≠ 0 := by
    intro h0
    apply hP
    have h1 := congrArg (MvPolynomial.rename e.symm) h0
    simp only [Q, MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id,
      map_zero] at h1
    exact h1
  obtain ⟨y, hy⟩ := mvPoly_exists_eval_ne_zero Q hQ
  refine ⟨y ∘ e, ?_⟩
  have heq : MvPolynomial.eval (y ∘ e) P = MvPolynomial.eval y Q := by
    simp [Q, MvPolynomial.eval_rename]
  rw [heq]
  exact hy

/-- A subset `S ⊆ (σ → F)` is `ZariskiOpen` (nonempty Zariski-open) if it contains the
    nonvanishing locus of some nonzero polynomial `P : MvPolynomial σ F`. -/
def ZariskiOpen {σ : Type} (S : Set (σ → F)) : Prop :=
  ∃ P : MvPolynomial σ F, P ≠ 0 ∧ ∀ x : σ → F, MvPolynomial.eval x P ≠ 0 → x ∈ S

lemma ZariskiOpen.mono {σ : Type} {S T : Set (σ → F)}
    (hS : ZariskiOpen S) (hST : S ⊆ T) : ZariskiOpen T := by
  obtain ⟨P, hP, hsub⟩ := hS
  exact ⟨P, hP, fun x hx => hST (hsub x hx)⟩

lemma ZariskiOpen.univ {σ : Type} : ZariskiOpen (Set.univ : Set (σ → F)) :=
  ⟨1, one_ne_zero, fun _ _ => trivial⟩

lemma ZariskiOpen.inter {σ : Type} {S T : Set (σ → F)}
    (hS : ZariskiOpen S) (hT : ZariskiOpen T) : ZariskiOpen (S ∩ T) := by
  obtain ⟨P, hP, hPS⟩ := hS
  obtain ⟨Q, hQ, hQT⟩ := hT
  refine ⟨P * Q, mul_ne_zero hP hQ, fun x hx => ?_⟩
  rw [map_mul] at hx
  exact ⟨hPS x (left_ne_zero_of_mul hx), hQT x (right_ne_zero_of_mul hx)⟩

lemma ZariskiOpen.iInter_finset {σ ι : Type} (s : Finset ι) (S : ι → Set (σ → F))
    (hS : ∀ i ∈ s, ZariskiOpen (S i)) :
    ZariskiOpen (⋂ i ∈ s, S i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (ZariskiOpen.univ (F := F) (σ := σ))
  | @insert a t hat ih =>
    have ha : ZariskiOpen (S a) := hS a (Finset.mem_insert_self a t)
    have ht : ZariskiOpen (⋂ i ∈ t, S i) := ih (fun i hi => hS i (Finset.mem_insert_of_mem hi))
    have heq : (⋂ i ∈ insert a t, S i) = S a ∩ (⋂ i ∈ t, S i) := by
      ext x; simp
    rw [heq]
    exact ha.inter ht

lemma ZariskiOpen.nonempty [Infinite F] {σ : Type} [Fintype σ] {S : Set (σ → F)}
    (hS : ZariskiOpen S) : S.Nonempty := by
  obtain ⟨P, hP, hsub⟩ := hS
  obtain ⟨x, hx⟩ := mvPoly_exists_eval_ne_zero_fintype P hP
  exact ⟨x, hsub x hx⟩

/-- If a polynomial vanishes on a nonempty Zariski-open set over an infinite field, it is zero. -/
lemma ZariskiOpen.poly_eq_zero [Infinite F] {σ : Type} [Fintype σ] {S : Set (σ → F)}
    (hS : ZariskiOpen S) {Q : MvPolynomial σ F}
    (hQ : ∀ x ∈ S, MvPolynomial.eval x Q = 0) : Q = 0 := by
  by_contra hQne
  obtain ⟨P, hP, hsub⟩ := hS
  obtain ⟨x, hx⟩ := mvPoly_exists_eval_ne_zero_fintype (P * Q) (mul_ne_zero hP hQne)
  rw [map_mul] at hx
  exact right_ne_zero_of_mul hx (hQ x (hsub x (left_ne_zero_of_mul hx)))

/-- Any nonzero linear functional is nonzero on a Zariski-open set. -/
lemma ZariskiOpen.of_linear_ne_zero {σ : Type} [Fintype σ] {v : σ → F} (hv : v ≠ 0) :
    ZariskiOpen { c : σ → F | ∑ i : σ, c i * v i ≠ 0 } := by
  let P : MvPolynomial σ F := ∑ i : σ, MvPolynomial.C (v i) * MvPolynomial.X i
  have hP : P ≠ 0 := by
    intro h0
    apply hv
    funext i
    have hi := congrArg (fun p : MvPolynomial σ F => MvPolynomial.eval (Pi.single i (1 : F)) p) h0
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_zero] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  refine ⟨P, hP, fun c hc => ?_⟩
  change ∑ i : σ, c i * v i ≠ 0
  have hev : MvPolynomial.eval c P = ∑ i : σ, c i * v i := by
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    apply Finset.sum_congr rfl; intro i _; ring
  rwa [← hev]

/-- Any nonempty Zariski-open set in `σ → F` spans the whole space `⊤`. -/
lemma ZariskiOpen.span_eq_top [Infinite F] {σ : Type} [Fintype σ] {S : Set (σ → F)}
    (hS : ZariskiOpen S) : Submodule.span F S = ⊤ := by
  by_contra hne
  have hlt : finrank F (Submodule.span F S) < Fintype.card σ := by
    have hle : finrank F (Submodule.span F S) ≤ Fintype.card σ := by
      have := Submodule.finrank_le (Submodule.span F S)
      rwa [Module.finrank_fintype_fun_eq_card F] at this
    by_contra hge
    have heq : finrank F (Submodule.span F S) = Fintype.card σ := by omega
    exact hne (Submodule.eq_top_of_finrank_eq (by
      rwa [Module.finrank_fintype_fun_eq_card F]))
  have horth_pos : 0 < finrank F (orthE (Submodule.span F S)) := by
    have h := finrank_add_finrank_orthE (Submodule.span F S)
    omega
  have horth_ne : orthE (Submodule.span F S) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at horth_pos; omega
  obtain ⟨v, hv_orth, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  obtain ⟨c, hcS, hcv⟩ := (hS.inter (ZariskiOpen.of_linear_ne_zero hv_ne)).nonempty
  have hdot : dotE c v = 0 := hv_orth c (Submodule.subset_span hcS)
  exact hcv hdot

/-- Fiber projection for Zariski-open sets on `σ₁ ⊕ σ₂`: the set of first coordinates whose
    second-coordinate fiber is Zariski-open is itself Zariski-open! -/
lemma ZariskiOpen.fiber {σ₁ σ₂ : Type} {S : Set (σ₁ ⊕ σ₂ → F)}
    (hS : ZariskiOpen S) :
    ZariskiOpen { x₁ : σ₁ → F | ZariskiOpen { x₂ : σ₂ → F | Sum.elim x₁ x₂ ∈ S } } := by
  obtain ⟨P, hP, hsub⟩ := hS
  let Pswap : MvPolynomial (σ₂ ⊕ σ₁) F := MvPolynomial.rename (Equiv.sumComm σ₁ σ₂) P
  let Q : MvPolynomial σ₂ (MvPolynomial σ₁ F) := MvPolynomial.sumAlgEquiv F σ₂ σ₁ Pswap
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hP
    have hps : Pswap = 0 :=
      (MvPolynomial.sumAlgEquiv F σ₂ σ₁).injective (by rw [map_zero]; exact h0)
    have h1 := congrArg (MvPolynomial.rename (Equiv.sumComm σ₁ σ₂).symm) hps
    simpa [Pswap, MvPolynomial.rename_rename] using h1
  have hex_m : ∃ m : σ₂ →₀ ℕ, Q.coeff m ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hQ_ne (MvPolynomial.ext _ _ fun m => by simp [hall m])
  obtain ⟨m₀, hm₀⟩ := hex_m
  let C₀ : MvPolynomial σ₁ F := Q.coeff m₀
  refine ⟨C₀, hm₀, fun x₁ hx₁ => ?_⟩
  let Qx : MvPolynomial σ₂ F := MvPolynomial.map (MvPolynomial.eval x₁) Q
  have hQx_ne : Qx ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : MvPolynomial σ₂ F => f.coeff m₀) h0
    simp only [Qx, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact hx₁ hc
  refine ⟨Qx, hQx_ne, fun x₂ hx₂ => ?_⟩
  change Sum.elim x₁ x₂ ∈ S
  apply hsub (Sum.elim x₁ x₂)
  have heval_eq : MvPolynomial.eval (Sum.elim x₁ x₂) P = MvPolynomial.eval x₂ Qx := by
    have h1 : MvPolynomial.eval (Sum.elim x₁ x₂) P = MvPolynomial.eval (Sum.elim x₂ x₁) Pswap := by
      simp only [Pswap, MvPolynomial.eval_rename]
      have hcomp : Sum.elim x₁ x₂ = Sum.elim x₂ x₁ ∘ ⇑(Equiv.sumComm σ₁ σ₂) := by
        funext z; cases z <;> rfl
      rw [hcomp]
    rw [h1]
    have hgen : ∀ f : MvPolynomial (σ₂ ⊕ σ₁) F,
        MvPolynomial.eval (Sum.elim x₂ x₁) f =
        MvPolynomial.eval x₂ (MvPolynomial.map (MvPolynomial.eval x₁)
          (MvPolynomial.sumAlgEquiv F σ₂ σ₁ f)) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p s hp =>
        cases s with
        | inl s₂ => simp [map_mul, hp]
        | inr s₁ => simp [map_mul, hp]
    exact hgen Pswap
  rwa [heval_eq]

/-- Matrix rank `≥ r` for a polynomial-entry matrix is Zariski-open whenever attained at one point. -/
lemma ZariskiOpen.of_matrix_rank_ge {σ I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial σ F)) (r : ℕ)
    (hex : ∃ x₀ : σ → F,
      r ≤ finrank F (LinearMap.range (M.map (MvPolynomial.eval x₀)).mulVecLin)) :
    ZariskiOpen { x : σ → F |
      r ≤ finrank F (LinearMap.range (M.map (MvPolynomial.eval x)).mulVecLin) } := by
  obtain ⟨x₀, hx₀⟩ := hex
  obtain ⟨row, col, hdet₀⟩ :=
    (matrix_rank_ge_iff_exists_submatrix_det_ne_zero (M.map (MvPolynomial.eval x₀)) r).mp hx₀
  let P : MvPolynomial σ F := (M.submatrix row col).det
  have hP_eval : ∀ x : σ → F,
      MvPolynomial.eval x P = ((M.map (MvPolynomial.eval x)).submatrix row col).det := by
    intro x
    change (MvPolynomial.eval x) ((M.submatrix row col).det) = _
    rw [RingHom.map_det]
    rfl
  have hP_ne : P ≠ 0 := by
    intro h0
    have := hP_eval x₀
    rw [h0, map_zero] at this
    exact hdet₀ this.symm
  refine ⟨P, hP_ne, fun x hx => ?_⟩
  change r ≤ finrank F (LinearMap.range (M.map (MvPolynomial.eval x)).mulVecLin)
  rw [matrix_rank_ge_iff_exists_submatrix_det_ne_zero]
  refine ⟨row, col, ?_⟩
  rwa [← hP_eval x]

end Zariski

/-! ### Concrete Instantiation: Multivariate Rational Function Field `F₂(t₁, ..., tᵥ)` -/

section ConcreteRatFunc

/-- Multivariate polynomial ring `F₂[t₁, ..., tᵥ]`. -/
abbrev Poly (v : ℕ) := MvPolynomial (Fin v) K

/-- Multivariate rational function field `F₂(t₁, ..., tᵥ)`. -/
abbrev RatF (v : ℕ) := FractionRing (Poly v)

instance charP_ratF (v : ℕ) : CharP (RatF v) 2 := by
  refine ⟨fun n => ?_⟩
  have hcast : (n : RatF v) = algebraMap K (RatF v) (n : K) := by
    rw [map_natCast]
  rw [hcast, map_eq_zero_iff (algebraMap K (RatF v)) (RingHom.injective _)]
  exact CharP.cast_eq_zero_iff K 2 n

instance infinite_ratF (v : ℕ) [NeZero v] : Infinite (RatF v) := by
  have hi : Infinite (Poly v) := by
    let idx : Fin v := ⟨0, Nat.pos_of_ne_zero (NeZero.ne v)⟩
    have hinj : Function.Injective (fun n : ℕ => (MvPolynomial.X idx : Poly v) ^ n) := by
      intro a b hab
      have hc := congrArg (fun p : Poly v => p.coeff (Finsupp.single idx a)) hab
      dsimp only at hc
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hc
      simp only [↓reduceIte] at hc
      by_contra hne
      have hne' : Finsupp.single idx b ≠ Finsupp.single idx a := fun h =>
        hne (Finsupp.single_injective idx h).symm
      rw [ite_eq_right hne'] at hc
      exact one_ne_zero hc
    exact Infinite.of_injective _ hinj
  exact Infinite.of_injective (algebraMap (Poly v) (RatF v))
    (IsFractionRing.injective (Poly v) (RatF v))

/-- Extend any `K`-derivation `D` on an integral domain `R` to its `FractionRing R`
    via the quotient rule `D(a / b) = (D(a) * b - a * D(b)) / b^2`. -/
def extendDerivToFractionRing {R : Type*} [CommRing R] [IsDomain R] [Algebra K R]
    (D : Derivation K R R) : Derivation K (FractionRing R) (FractionRing R) := by
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hι_nz : ∀ b : nonZeroDivisors R, ι b.1 ≠ 0 := fun b =>
    (map_ne_zero_iff ι (IsFractionRing.injective R (FractionRing R))).mpr
      (nonZeroDivisors.ne_zero b.2)
  let f : FractionRing R → FractionRing R := fun x =>
    Localization.liftOn x (fun (a : R) (b : nonZeroDivisors R) =>
      (ι (D a) * ι b.1 - ι a * ι (D b.1)) / (ι b.1 ^ 2)) (by
        intro a₁ a₂ b₁ b₂ h
        have heq : a₁ * b₂.1 = a₂ * b₁.1 := by
          obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp h
          exact mul_left_cancel₀ (nonZeroDivisors.ne_zero c.2) (by
            calc
              c.1 * (a₁ * b₂.1) = c.1 * (b₂.1 * a₁) := by ring
              _ = c.1 * (b₁.1 * a₂) := hc
              _ = c.1 * (a₂ * b₁.1) := by ring)
        have hD := congrArg D heq
        simp only [Derivation.leibniz, smul_eq_mul] at hD
        have hb₁ : ι b₁.1 ≠ 0 := hι_nz b₁
        have hb₂ : ι b₂.1 ≠ 0 := hι_nz b₂
        rw [div_eq_div_iff (pow_ne_zero 2 hb₁) (pow_ne_zero 2 hb₂)]
        have hιeq : ι a₁ * ι b₂.1 = ι a₂ * ι b₁.1 := by
          rw [← map_mul, ← map_mul, heq]
        have hιD : ι a₁ * ι (D b₂.1) + ι b₂.1 * ι (D a₁) =
            ι a₂ * ι (D b₁.1) + ι b₁.1 * ι (D a₂) := by
          have := congrArg ι hD
          simpa [map_add, map_mul] using this
        calc
          (ι (D a₁) * ι b₁.1 - ι a₁ * ι (D b₁.1)) * ι b₂.1 ^ 2
              = ι b₁.1 * ι b₂.1 * (ι b₂.1 * ι (D a₁) + ι a₁ * ι (D b₂.1))
                - ι b₁.1 * ι b₂.1 * (ι a₁ * ι (D b₂.1))
                - ι a₁ * ι b₂.1 * ι b₂.1 * ι (D b₁.1) := by ring
          _ = ι b₁.1 * ι b₂.1 * (ι b₁.1 * ι (D a₂) + ι a₂ * ι (D b₁.1))
                - ι b₁.1 * (ι a₁ * ι b₂.1) * ι (D b₂.1)
                - (ι a₁ * ι b₂.1) * ι b₂.1 * ι (D b₁.1) := by
                  rw [show ι b₂.1 * ι (D a₁) + ι a₁ * ι (D b₂.1) =
                    ι a₁ * ι (D b₂.1) + ι b₂.1 * ι (D a₁) by ring, hιD]; ring
          _ = ι b₁.1 * ι b₂.1 * (ι b₁.1 * ι (D a₂) + ι a₂ * ι (D b₁.1))
                - ι b₁.1 * (ι a₂ * ι b₁.1) * ι (D b₂.1)
                - (ι a₂ * ι b₁.1) * ι b₂.1 * ι (D b₁.1) := by rw [hιeq]
          _ = (ι (D a₂) * ι b₂.1 - ι a₂ * ι (D b₂.1)) * ι b₁.1 ^ 2 := by ring)
  have hf_mk : ∀ (a : R) (b : nonZeroDivisors R),
      f (Localization.mk a b) = (ι (D a) * ι b.1 - ι a * ι (D b.1)) / (ι b.1 ^ 2) := fun _ _ => rfl
  refine
    { toFun := f
      map_add' := fun x y => by
        induction x using Localization.induction_on with
        | H p =>
          induction y using Localization.induction_on with
          | H q =>
            rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
            rw [Localization.add_mk, hf_mk, hf_mk, hf_mk]
            have hb₁ : ι b₁.1 ≠ 0 := hι_nz b₁
            have hb₂ : ι b₂.1 ≠ 0 := hι_nz b₂
            simp only [Submonoid.coe_mul, map_add, map_mul, Derivation.leibniz, smul_eq_mul]
            field_simp [hb₁, hb₂]
            ring
      map_smul' := fun c x => by
        induction x using Localization.induction_on with
        | H p =>
          rcases p with ⟨a, b⟩
          have hsm : c • Localization.mk a b = Localization.mk (c • a) b := by
            rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K R (FractionRing R),
              ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
            simp [Algebra.smul_def]
          have hDc : D (c • a) = c • D a := D.toLinearMap.map_smul c a
          rw [hsm, hf_mk, hf_mk, hDc, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
          simp only [RingHom.id_apply, Algebra.smul_def,
            IsScalarTower.algebraMap_apply K R (FractionRing R)]
          change (ι (algebraMap K R c) * ι (D a) * ι b.1 -
              ι (algebraMap K R c) * ι a * ι (D b.1)) / ι b.1 ^ 2 =
            ι (algebraMap K R c) * ((ι (D a) * ι b.1 - ι a * ι (D b.1)) / ι b.1 ^ 2)
          ring
      map_one_eq_zero' := by
        change f 1 = 0
        rw [← Localization.mk_one, hf_mk]
        simp
      leibniz' := fun x y => by
        induction x using Localization.induction_on with
        | H p =>
          induction y using Localization.induction_on with
          | H q =>
            rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
            change f (Localization.mk a₁ b₁ * Localization.mk a₂ b₂) =
              Localization.mk a₁ b₁ • f (Localization.mk a₂ b₂) +
              Localization.mk a₂ b₂ • f (Localization.mk a₁ b₁)
            rw [Localization.mk_mul, hf_mk, hf_mk, hf_mk]
            have hmk : ∀ (a : R) (b : nonZeroDivisors R),
                Localization.mk a b = ι a / ι b.1 := fun a b => by
              rw [eq_div_iff (hι_nz b)]
              change Localization.mk a b * algebraMap R (FractionRing R) b.1 =
                algebraMap R (FractionRing R) a
              rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
                Localization.mk_mul, mul_one]
              exact Localization.mk_eq_mk_iff.mpr
                (Localization.r_iff_exists.mpr ⟨1, by simp [mul_comm]⟩)
            rw [hmk a₁ b₁, hmk a₂ b₂]
            have hb₁ : ι b₁.1 ≠ 0 := hι_nz b₁
            have hb₂ : ι b₂.1 ≠ 0 := hι_nz b₂
            simp only [Submonoid.coe_mul, map_add, map_mul, Derivation.leibniz, smul_eq_mul]
            field_simp [hb₁, hb₂]
            ring }

/-- Ordinary partial derivative `∂_λ` on `F₂(t₁, ..., tᵥ)`. -/
def pderivFrac (v : ℕ) (lam : Fin v) : Derivation K (RatF v) (RatF v) :=
  extendDerivToFractionRing (MvPolynomial.pderiv lam)

lemma pderivFrac_algebraMap (v : ℕ) (lam : Fin v) (p : Poly v) :
    pderivFrac v lam (algebraMap (Poly v) (RatF v) p) =
      algebraMap (Poly v) (RatF v) (MvPolynomial.pderiv lam p) := by
  have h1 : algebraMap (Poly v) (RatF v) p = Localization.mk p 1 :=
    (Localization.mk_one_eq_algebraMap p).symm
  rw [h1]
  change (algebraMap (Poly v) (RatF v) (MvPolynomial.pderiv lam p) *
      algebraMap (Poly v) (RatF v) 1 -
    algebraMap (Poly v) (RatF v) p *
      algebraMap (Poly v) (RatF v) (MvPolynomial.pderiv lam 1)) /
    (algebraMap (Poly v) (RatF v) 1) ^ 2 = _
  simp

/-- Hasse derivative operator `D^η : F₂[t₁, ..., tᵥ] →ₗ[K] F₂[t₁, ..., tᵥ]` defined on monomials
    by `D^η(X^α) = (∏_i choose (α i) (η i)) • X^(α - η)` (matching Lucas bit-dominance in char 2). -/
def hasseOp (v : ℕ) (η : Fin v → ℕ) : Poly v →ₗ[K] Poly v where
  toFun p := ∑ α ∈ p.support,
    if ∀ i : Fin v, η i ≤ α i then
      MvPolynomial.monomial (α - Finsupp.equivFunOnFinite.symm η)
        (p.coeff α * (∏ i : Fin v, ((Nat.choose (α i) (η i) : ℕ) : K)))
    else 0
  map_add' p q := by
    let term : (Fin v →₀ ℕ) → K → Poly v := fun α c =>
      if ∀ i : Fin v, η i ≤ α i then
        MvPolynomial.monomial (α - Finsupp.equivFunOnFinite.symm η)
          (c * (∏ i : Fin v, ((Nat.choose (α i) (η i) : ℕ) : K)))
      else 0
    have h0 : ∀ α, term α 0 = 0 := fun α => by simp [term]
    have hadd : ∀ α c₁ c₂, term α (c₁ + c₂) = term α c₁ + term α c₂ := fun α c₁ c₂ => by
      simp only [term]; split_ifs
      · rw [add_mul, map_add]
      · simp
    let U := p.support ∪ q.support
    have hpq : (p + q).support ⊆ U := Finsupp.support_add
    have hp : p.support ⊆ U := Finset.subset_union_left
    have hq : q.support ⊆ U := Finset.subset_union_right
    have hsum : ∀ (f : Poly v) (hf : f.support ⊆ U),
        (∑ α ∈ f.support, term α (f.coeff α)) = ∑ α ∈ U, term α (f.coeff α) := fun f hf => by
      apply Finset.sum_subset hf
      intro α _ hnot
      have hc0 : f.coeff α = 0 := by simpa [MvPolynomial.mem_support_iff] using hnot
      rw [hc0, h0]
    change ∑ α ∈ (p + q).support, term α ((p + q).coeff α) =
      (∑ α ∈ p.support, term α (p.coeff α)) + ∑ α ∈ q.support, term α (q.coeff α)
    rw [hsum (p + q) hpq, hsum p hp, hsum q hq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hadd]
  map_smul' r p := by
    let term : (Fin v →₀ ℕ) → K → Poly v := fun α c =>
      if ∀ i : Fin v, η i ≤ α i then
        MvPolynomial.monomial (α - Finsupp.equivFunOnFinite.symm η)
          (c * (∏ i : Fin v, ((Nat.choose (α i) (η i) : ℕ) : K)))
      else 0
    have h0 : ∀ α, term α 0 = 0 := fun α => by simp [term]
    have hsm : ∀ α c, term α (r * c) = r • term α c := fun α c => by
      simp only [term]; split_ifs
      · rw [mul_assoc, ← smul_eq_mul, ← MvPolynomial.smul_monomial]
      · simp
    have hsub : (r • p).support ⊆ p.support := Finsupp.support_smul
    change ∑ α ∈ (r • p).support, term α ((r • p).coeff α) =
      r • ∑ α ∈ p.support, term α (p.coeff α)
    rw [Finset.smul_sum]
    have h1 : (∑ α ∈ (r • p).support, term α ((r • p).coeff α)) =
        ∑ α ∈ p.support, term α ((r • p).coeff α) := by
      apply Finset.sum_subset hsub
      intro α _ hnot
      have hc0 : (r • p).coeff α = 0 := MvPolynomial.notMem_support_iff.mp hnot
      rw [hc0, h0]
    rw [h1]
    apply Finset.sum_congr rfl
    intro α _
    rw [MvPolynomial.coeff_smul, smul_eq_mul, hsm]

lemma hasseOp_zero (v : ℕ) (η : Fin v → ℕ) : hasseOp v η 0 = 0 := map_zero _

/-- In `RatF 1 = F₂(t)`, the indeterminate `t = X 0` satisfies `∂₀(t) = 1` and `1, t, t²` are
    `F₂`-linearly independent. -/
lemma ratF1_var_props :
    let t : RatF 1 := algebraMap (Poly 1) (RatF 1) (MvPolynomial.X 0)
    pderivFrac 1 0 t = 1 ∧ LinearIndependent K ![1, t, t ^ 2] := by
  intro t
  constructor
  · rw [pderivFrac_algebraMap, MvPolynomial.pderiv_X_self, map_one]
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hpoly : algebraMap (Poly 1) (RatF 1)
        (MvPolynomial.C (c 0) + MvPolynomial.C (c 1) * MvPolynomial.X 0 +
          MvPolynomial.C (c 2) * (MvPolynomial.X 0) ^ 2) = 0 := by
      have hsum : ∑ i : Fin 3, c i • (![1, t, t ^ 2] : Fin 3 → RatF 1) i =
          algebraMap (Poly 1) (RatF 1)
            (MvPolynomial.C (c 0) + MvPolynomial.C (c 1) * MvPolynomial.X 0 +
              MvPolynomial.C (c 2) * (MvPolynomial.X 0) ^ 2) := by
        rw [Fin.sum_univ_three]
        have hv0 : (![1, t, t ^ 2] : Fin 3 → RatF 1) 0 = 1 := rfl
        have hv1 : (![1, t, t ^ 2] : Fin 3 → RatF 1) 1 = t := rfl
        have hv2 : (![1, t, t ^ 2] : Fin 3 → RatF 1) 2 = t ^ 2 := rfl
        rw [hv0, hv1, hv2]
        simp only [map_add, map_mul, map_pow, t]
        have hC : ∀ a : K, algebraMap (Poly 1) (RatF 1) (MvPolynomial.C a) =
            algebraMap K (RatF 1) a := fun a => rfl
        simp only [hC, Algebra.smul_def, mul_one]
      rw [← hsum]
      exact hc
    have hp0 : (MvPolynomial.C (c 0) + MvPolynomial.C (c 1) * MvPolynomial.X 0 +
        MvPolynomial.C (c 2) * (MvPolynomial.X 0) ^ 2 : Poly 1) = 0 :=
      IsFractionRing.injective (Poly 1) (RatF 1) (hpoly.trans (map_zero _).symm)
    intro i
    fin_cases i
    · have h0 := congrArg (fun p : Poly 1 => p.coeff 0) hp0
      simp [MvPolynomial.coeff_C, MvPolynomial.coeff_X, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_C_mul] at h0
      exact h0
    · have h1 := congrArg (fun p : Poly 1 => p.coeff (Finsupp.single 0 1)) hp0
      have hne01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h; simp at this
      simp [MvPolynomial.coeff_C, MvPolynomial.coeff_X, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_C_mul, hne01] at h1
      exact h1
    · have h2 := congrArg (fun p : Poly 1 => p.coeff (Finsupp.single 0 2)) hp0
      have hne02 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := by
        intro h; have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h; simp at this
      have hne12 : Finsupp.single (0 : Fin 1) 1 ≠ Finsupp.single 0 2 := by
        intro h; have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h; simp at this
      simp [MvPolynomial.coeff_C, MvPolynomial.coeff_X, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_C_mul, hne02, hne12] at h2
      exact h2

end ConcreteRatFunc

/-! ### Section 2: General-`k` Alternating Skew Rank, Moving Charts, and Balanced Jets -/

section GeneralSkew
variable {F J D : Type*} [Field F] [CharP F 2]
  [AddCommGroup J] [Module F J] [FiniteDimensional F J]
  [AddCommGroup D] [Module F D] [FiniteDimensional F D]

/-- Upper-triangular pair index `{ (i, j) : Fin k × Fin k // i < j }`. -/
abbrev AltIdx (k : ℕ) := { p : Fin k × Fin k // p.1 < p.2 }

lemma card_altIdx (k : ℕ) : Fintype.card (AltIdx k) = k * (k - 1) / 2 := by
  have hbij : 2 * Fintype.card (AltIdx k) = k * (k - 1) := by
    let off : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 ≠ p.2
    let lo : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
    let hi : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.2 < p.1
    have hdisj : Disjoint lo hi := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hunion : lo ∪ hi = off := by
      ext p
      simp only [lo, hi, off, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt.symm
    have hhi_eq : hi.card = lo.card := by
      apply Finset.card_bij (fun p _ => (p.2, p.1))
      · intro p hp; simp only [lo, hi, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [lo, hi, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    have hoff_card : off.card + k = k * k := by
      let diag : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 = p.2
      have hd : Disjoint off diag := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        exact (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
      have hu : off ∪ diag = Finset.univ := by
        ext p; simp only [off, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; exact ne_or_eq p.1 p.2
      have hdiag : diag.card = k := by
        have : diag.card = (Finset.univ : Finset (Fin k)).card := by
          apply Finset.card_bij (fun p _ => p.1)
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ h
            have e1 := (Finset.mem_filter.mp hp₁).2
            have e2 := (Finset.mem_filter.mp hp₂).2
            exact Prod.ext h (e1.symm.trans (h.trans e2))
          · intro i _; exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        simpa using this
      have hc := Finset.card_union_of_disjoint hd
      rw [hu, hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
      exact hc.symm
    have hlo_eq : lo.card = Fintype.card (AltIdx k) := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      exact
        { toFun := fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
          invFun := fun p => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, hhi_eq, hlo_eq] at hc
    cases k with
    | zero =>
      have : IsEmpty (AltIdx 0) := ⟨fun p => Fin.elim0 p.1.1⟩
      simp [Fintype.card_eq_zero]
    | succ k' =>
      have hk : (k' + 1) * (k' + 1) = (k' + 1) * k' + (k' + 1) := by ring
      simp only [Nat.add_sub_cancel]
      omega
  omega

/-- Alternating array operator `(v_{ij})_{i < j} ↦ (∑_{j ≠ i} F_j v_{ij})_i` in char 2. -/
def skewMap {k : ℕ} (Fmaps : Fin k → (J →ₗ[F] D)) :
    (AltIdx k → J) →ₗ[F] (Fin k → D) where
  toFun v i :=
    ∑ p : AltIdx k,
      if p.1.1 = i then Fmaps p.1.2 (v p)
      else if p.1.2 = i then Fmaps p.1.1 (v p)
      else 0
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _
    split_ifs <;> simp [map_add]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro p _
    split_ifs <;> simp [map_smul]

omit [CharP F 2] [FiniteDimensional F J] [FiniteDimensional F D] in
lemma skewMap_apply_eq_symm {k : ℕ} (Fmaps : Fin k → (J →ₗ[F] D))
    (v : AltIdx k → J) (i : Fin k) :
    skewMap Fmaps v i =
      ∑ j : Fin k, Fmaps j
        (if h : i < j then v ⟨(i, j), h⟩
         else if h' : j < i then v ⟨(j, i), h'⟩
         else 0) := by
  -- Both sides evaluate `∑_{j ≠ i} Fmaps j (v_{min(i,j), max(i,j)})`.
  let g : Fin k → D := fun j =>
    Fmaps j (if h : i < j then v ⟨(i, j), h⟩ else if h' : j < i then v ⟨(j, i), h'⟩ else 0)
  change ∑ p : AltIdx k, (if p.1.1 = i then Fmaps p.1.2 (v p)
    else if p.1.2 = i then Fmaps p.1.1 (v p) else 0) = ∑ j : Fin k, g j
  have hL : (∑ p : AltIdx k, if p.1.1 = i then Fmaps p.1.2 (v p)
      else if p.1.2 = i then Fmaps p.1.1 (v p) else 0) =
      (∑ p ∈ Finset.univ.filter (fun p : AltIdx k => p.1.1 = i ∨ p.1.2 = i),
        if p.1.1 = i then Fmaps p.1.2 (v p) else Fmaps p.1.1 (v p)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : AltIdx k => p.1.1 = i ∨ p.1.2 = i)]
    have h0 : (∑ p ∈ Finset.univ.filter (fun p : AltIdx k => ¬(p.1.1 = i ∨ p.1.2 = i)),
        if p.1.1 = i then Fmaps p.1.2 (v p) else if p.1.2 = i then Fmaps p.1.1 (v p) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro p hp
      have hnot := (Finset.mem_filter.mp hp).2
      push Not at hnot
      simp [hnot.1, hnot.2]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl; intro p hp
    rcases (Finset.mem_filter.mp hp).2 with h1 | h2
    · simp [h1]
    · have hne : p.1.1 ≠ i := fun h1 => ne_of_lt p.2 (h1.trans h2.symm)
      simp [hne, h2]
  have hR : (∑ j : Fin k, g j) = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j ≠ i), g j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => j ≠ i)]
    have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬j ≠ i), g j) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have heq : j = i := by simpa using (Finset.mem_filter.mp hj).2
      subst heq; simp [g]
    rw [h0, add_zero]
  rw [hL, hR]
  apply Finset.sum_bij (fun p _ => if p.1.1 = i then p.1.2 else p.1.1)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with h1 | h2
    · rw [ite_eq_left h1]; exact (h1 ▸ p.2).ne'
    · have hne : p.1.1 ≠ i := fun h1 => ne_of_lt p.2 (h1.trans h2.symm)
      rw [ite_eq_right hne]; exact (h2 ▸ p.2).ne
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases hp₁ with h1a | h1b <;> rcases hp₂ with h2a | h2b
    · simp only [h1a, h2a, ↓reduceIte] at heq
      exact Subtype.ext (Prod.ext (h1a.trans h2a.symm) heq)
    · have h2ne : p₂.1.1 ≠ i := fun h => ne_of_lt p₂.2 (h.trans h2b.symm)
      simp only [h1a, h2ne, ↓reduceIte] at heq
      exfalso; exact lt_asymm (h1a ▸ p₁.2) (heq ▸ (h2b ▸ p₂.2))
    · have h1ne : p₁.1.1 ≠ i := fun h => ne_of_lt p₁.2 (h.trans h1b.symm)
      simp only [h1ne, h2a, ↓reduceIte] at heq
      exfalso; exact lt_asymm (h2a ▸ p₂.2) (heq ▸ (h1b ▸ p₁.2))
    · have h1ne : p₁.1.1 ≠ i := fun h => ne_of_lt p₁.2 (h.trans h1b.symm)
      have h2ne : p₂.1.1 ≠ i := fun h => ne_of_lt p₂.2 (h.trans h2b.symm)
      simp only [h1ne, h2ne, ↓reduceIte] at heq
      exact Subtype.ext (Prod.ext heq (h1b.trans h2b.symm))
  · intro j hj
    have hne : j ≠ i := (Finset.mem_filter.mp hj).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨⟨(j, i), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, ?_⟩
      simp [hne]
    · refine ⟨⟨(i, j), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, ?_⟩
      simp
  · intro p hp
    rcases p with ⟨⟨a, b⟩, hab⟩
    rcases (Finset.mem_filter.mp hp).2 with h1 | h2
    · dsimp only at h1 ⊢
      subst h1
      simp only [↓reduceIte, g, dite_eq_left hab]
    · dsimp only at h2 ⊢
      subst h2
      have hne : a ≠ b := ne_of_lt hab
      have hnot : ¬ b < a := not_lt_of_gt hab
      simp only [hne, ↓reduceIte, g, dite_eq_right hnot, dite_eq_left hab]

omit [CharP F 2] in
/-- Simple upper bounds: `rk(skewMap) ≤ min (k * q) (C(k,2) * dim J)`. -/
lemma skewMap_rank_le {k : ℕ} (Fmaps : Fin k → (J →ₗ[F] D)) :
    finrank F (LinearMap.range (skewMap Fmaps)) ≤
      min (k * finrank F (⨆ i : Fin k, LinearMap.range (Fmaps i) : Submodule F D))
        ((k * (k - 1) / 2) * finrank F J) := by
  refine le_min ?_ ?_
  · let Q : Submodule F D := ⨆ i : Fin k, LinearMap.range (Fmaps i)
    let Qk : Submodule F (Fin k → D) := Submodule.pi Set.univ (fun _ : Fin k => Q)
    have hle : LinearMap.range (skewMap Fmaps) ≤ Qk := by
      rintro _ ⟨v, rfl⟩ i _
      rw [skewMap_apply_eq_symm]
      exact Submodule.sum_mem Q fun j _ =>
        le_iSup (fun r : Fin k => LinearMap.range (Fmaps r)) j ⟨_, rfl⟩
    have hdim : finrank F Qk = k * finrank F Q := by
      let e : Qk ≃ₗ[F] (Fin k → Q) :=
        { toFun := fun x i => ⟨x.1 i, x.2 i trivial⟩
          invFun := fun y => ⟨fun i => (y i).1, fun i _ => (y i).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    exact (Submodule.finrank_mono hle).trans_eq hdim
  · have hrn := (skewMap Fmaps).finrank_range_add_finrank_ker
    have hdom : finrank F (AltIdx k → J) = (k * (k - 1) / 2) * finrank F J := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, card_altIdx, smul_eq_mul]
    omega

omit [FiniteDimensional F J] in
/-- Alternating congruence inequality: for any invertible matrix `A ∈ GL_k(F)` in char 2,
    replacing `Fmaps` by `Gmaps i = ∑ r, A i r • Fmaps r` preserves `rk(skewMap)`! -/
lemma skewMap_congruence_le {k : ℕ} (Fmaps : Fin k → (J →ₗ[F] D))
    (A : Matrix (Fin k) (Fin k) F) (hA : IsUnit A) :
    finrank F (LinearMap.range (skewMap (fun i => ∑ r : Fin k, A i r • Fmaps r))) ≤
      finrank F (LinearMap.range (skewMap Fmaps)) := by
  let Gmaps : Fin k → (J →ₗ[F] D) := fun i => ∑ r : Fin k, A i r • Fmaps r
  -- Action of `Aᵀ` on `(Fin k → D)`.
  let leftAT : (Fin k → D) →ₗ[F] (Fin k → D) :=
    { toFun := fun y a => ∑ i : Fin k, A i a • y i
      map_add' := fun y₁ y₂ => by
        funext a; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        funext a
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul, mul_comm] }
  have hAT_inj : Function.Injective leftAT := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    have hATu : IsUnit Aᵀ := (Matrix.isUnit_iff_isUnit_det Aᵀ).mpr (by
      rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det A).mp hA)
    obtain ⟨B, hBA⟩ := isUnit_iff_exists_inv'.mp hATu
    funext i
    have h1 : ∑ a : Fin k, B i a • leftAT y a = 0 := by
      apply Finset.sum_eq_zero; intro a _
      have ha : leftAT y a = 0 := congrFun hy a
      rw [ha, smul_zero]
    have h2 : ∑ a : Fin k, B i a • leftAT y a = y i := by
      simp only [leftAT, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hba : ∀ j : Fin k, (∑ a : Fin k, (B i a * A j a) • y j) =
          (if i = j then (1 : F) else 0) • y j := by
        intro j
        rw [← Finset.sum_smul]
        congr 1
        have hij := congrFun (congrFun hBA i) j
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij
      simp_rw [hba]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    rw [← h2]; exact h1
  -- Congruence map `cong : (AltIdx k → J) →ₗ[F] (AltIdx k → J)`.
  let cong : (AltIdx k → J) →ₗ[F] (AltIdx k → J) :=
    { toFun := fun v p =>
        ∑ q : AltIdx k, (A q.1.1 p.1.1 * A q.1.2 p.1.2 + A q.1.2 p.1.1 * A q.1.1 p.1.2) • v q
      map_add' := fun u v => by
        funext p; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext p; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul, mul_comm] }
  have hcomm : ∀ v : AltIdx k → J, leftAT (skewMap Gmaps v) = skewMap Fmaps (cong v) := by
    intro v
    funext a
    -- Expand both sides into sums over `q : AltIdx k` and `b : Fin k`.
    have hL : leftAT (skewMap Gmaps v) a =
        ∑ q : AltIdx k, ∑ b : Fin k,
          (A q.1.1 a * A q.1.2 b + A q.1.2 a * A q.1.1 b) • Fmaps b (v q) := by
      simp only [leftAT, LinearMap.coe_mk, AddHom.coe_mk, skewMap, Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _
      -- Isolate `i = q.1.1` and `i = q.1.2` (distinct since `q.1.1 < q.1.2`).
      have hne : q.1.1 ≠ q.1.2 := ne_of_lt q.2
      have hsplit : (∑ i : Fin k, A i a •
          if q.1.1 = i then Gmaps q.1.2 (v q) else if q.1.2 = i then Gmaps q.1.1 (v q) else 0) =
          A q.1.1 a • Gmaps q.1.2 (v q) + A q.1.2 a • Gmaps q.1.1 (v q) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q.1.1)]
        have hmem2 : q.1.2 ∈ Finset.univ.erase q.1.1 :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem2]
        have hrest : (∑ i ∈ (Finset.univ.erase q.1.1).erase q.1.2,
            A i a • if q.1.1 = i then Gmaps q.1.2 (v q)
            else if q.1.2 = i then Gmaps q.1.1 (v q) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          have h2 : i ≠ q.1.2 := (Finset.mem_erase.mp hi).1
          have h1 : i ≠ q.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [h1.symm, h2.symm]
        rw [hrest, add_zero, ite_eq_left rfl, ite_eq_right hne, ite_eq_left rfl]
      rw [hsplit]
      simp only [Gmaps, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, add_smul]
    have hR : skewMap Fmaps (cong v) a =
        ∑ q : AltIdx k, ∑ b : Fin k,
          (A q.1.1 a * A q.1.2 b + A q.1.2 a * A q.1.1 b) • Fmaps b (v q) := by
      rw [skewMap_apply_eq_symm]
      have hterm : ∀ b : Fin k,
          Fmaps b (if h : a < b then cong v ⟨(a, b), h⟩
                   else if h' : b < a then cong v ⟨(b, a), h'⟩
                   else 0) =
          ∑ q : AltIdx k, (A q.1.1 a * A q.1.2 b + A q.1.2 a * A q.1.1 b) • Fmaps b (v q) := by
        intro b
        by_cases h1 : a < b
        · simp only [dite_eq_left h1, cong, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
        · by_cases h2 : b < a
          · simp only [dite_eq_right h1, dite_eq_left h2, cong, LinearMap.coe_mk, AddHom.coe_mk,
              map_sum, map_smul]
            apply Finset.sum_congr rfl; intro q _
            congr 1; ring
          · have hab : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
            subst hab
            simp only [dite_eq_right h1, map_zero]
            symm
            apply Finset.sum_eq_zero; intro q _
            have h0 : A q.1.1 a * A q.1.2 a + A q.1.2 a * A q.1.1 a = 0 := by
              rw [mul_comm (A q.1.2 a) (A q.1.1 a)]
              exact char2_add_self _
            rw [h0, zero_smul]
      simp_rw [hterm]
      exact Finset.sum_comm
    rw [hL, hR]
  have hmap_le : (LinearMap.range (skewMap Gmaps)).map leftAT ≤ LinearMap.range (skewMap Fmaps) := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨cong v, (hcomm v).symm⟩
  have hdim : finrank F ((LinearMap.range (skewMap Gmaps)).map leftAT) =
      finrank F (LinearMap.range (skewMap Gmaps)) :=
    (Submodule.equivMapOfInjective leftAT hAT_inj _).finrank_eq.symm
  rw [← hdim]
  exact Submodule.finrank_mono hmap_le

omit [FiniteDimensional F J] in
/-- Exact congruence invariance of `skewMap` rank under `GL_k(F)`. -/
theorem skewMap_congruence_eq {k : ℕ} (Fmaps : Fin k → (J →ₗ[F] D))
    (A : Matrix (Fin k) (Fin k) F) (hA : IsUnit A) :
    finrank F (LinearMap.range (skewMap (fun i => ∑ r : Fin k, A i r • Fmaps r))) =
      finrank F (LinearMap.range (skewMap Fmaps)) := by
  apply le_antisymm (skewMap_congruence_le Fmaps A hA)
  obtain ⟨B, hBA⟩ := isUnit_iff_exists_inv'.mp hA
  have hBu : IsUnit B := isUnit_iff_exists_inv.mpr ⟨A, hBA⟩
  have hrec : Fmaps = fun i => ∑ r : Fin k, B i r • (∑ s : Fin k, A r s • Fmaps s) := by
    funext i
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hs : ∀ s : Fin k, (∑ r : Fin k, (B i r * A r s) • Fmaps s) =
        (if i = s then (1 : F) else 0) • Fmaps s := by
      intro s
      rw [← Finset.sum_smul]
      congr 1
      have his := congrFun (congrFun hBA i) s
      simpa [Matrix.mul_apply, Matrix.one_apply] using his
    simp_rw [hs]
    rw [Finset.sum_eq_single i]
    · simp
    · intro s _ hsi; simp [Ne.symm hsi]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  conv_lhs => rw [hrec]
  exact skewMap_congruence_le (fun i => ∑ s : Fin k, A i s • Fmaps s) B hBu

omit [FiniteDimensional F J] in
/-- Reindexing `Fmaps` by any permutation `e : Fin k ≃ Fin k` preserves `rk(skewMap)`. -/
lemma skewMap_perm_eq {k : ℕ} (Fmaps : Fin k → (J →ₗ[F] D)) (e : Fin k ≃ Fin k) :
    finrank F (LinearMap.range (skewMap (Fmaps ∘ e))) =
      finrank F (LinearMap.range (skewMap Fmaps)) := by
  let P : Matrix (Fin k) (Fin k) F := fun i j => if e i = j then 1 else 0
  let Q : Matrix (Fin k) (Fin k) F := fun i j => if e.symm i = j then 1 else 0
  have hPQ : P * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [P, Q, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i)]
    · simp
    · intro r _ hne; simp [Ne.symm hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hPu : IsUnit P := isUnit_iff_exists_inv.mpr ⟨Q, hPQ⟩
  have hFe : Fmaps ∘ e = fun i => ∑ r : Fin k, P i r • Fmaps r := by
    funext i
    simp only [Function.comp_apply, P]
    rw [Finset.sum_eq_single (e i)]
    · simp
    · intro r _ hne; simp [Ne.symm hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hFe]
  exact skewMap_congruence_eq Fmaps P hPu

omit [CharP F 2] [FiniteDimensional F D] in
/-- **Pivot Decomposition Lemma** for `skewMap` on `k + 1` maps:
    pivoting on `Fmaps 0` (image `I₀`, rank `ρ`) yields `k * ρ + σ + rk(skewMap Fbar) ≤ rk(skewMap Fmaps)`
    where `σ = dim (∑_{j ≥ 1} F_j(ker F₀))` and `Fbar j = I₀.mkQ ∘ F_{j+1}`. -/
theorem skewMap_pivot_bound {k : ℕ} (Fmaps : Fin (k + 1) → (J →ₗ[F] D)) :
    let I₀ : Submodule F D := LinearMap.range (Fmaps 0)
    let Fbar : Fin k → (J →ₗ[F] (D ⧸ I₀)) := fun j => I₀.mkQ.comp (Fmaps j.succ)
    let σSub : Submodule F D := ⨆ j : Fin k, (LinearMap.ker (Fmaps 0)).map (Fmaps j.succ)
    k * finrank F I₀ + finrank F σSub + finrank F (LinearMap.range (skewMap Fbar)) ≤
      finrank F (LinearMap.range (skewMap Fmaps)) := by
  intro I₀ Fbar σSub
  let R : Submodule F (Fin (k + 1) → D) := LinearMap.range (skewMap Fmaps)
  -- Projection `π : (Fin (k + 1) → D) →ₗ[F] (Fin k → D ⧸ I₀)` onto slots `1..k` modulo `I₀`.
  let π : (Fin (k + 1) → D) →ₗ[F] (Fin k → D ⧸ I₀) :=
    { toFun := fun y j => I₀.mkQ (y j.succ)
      map_add' := fun _ _ => by funext j; simp
      map_smul' := fun _ _ => by funext j; simp }
  let πR : R →ₗ[F] (Fin k → D ⧸ I₀) := π.domRestrict R
  -- Step 1: `range (skewMap Fbar) ≤ range πR`.
  have hbar_le : LinearMap.range (skewMap Fbar) ≤ LinearMap.range πR := by
    rintro _ ⟨w, rfl⟩
    let v : AltIdx (k + 1) → J := fun p =>
      if h : ∃ (a b : Fin k), p.1 = (a.succ, b.succ) then
        w ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)), by
          have heq := Classical.choose_spec (Classical.choose_spec h)
          have hlt := p.2
          rw [heq] at hlt
          exact Fin.succ_lt_succ_iff.mp hlt⟩
      else 0
    refine ⟨⟨skewMap Fmaps v, ⟨v, rfl⟩⟩, ?_⟩
    funext j
    change I₀.mkQ (skewMap Fmaps v j.succ) = skewMap Fbar w j
    rw [skewMap_apply_eq_symm, skewMap_apply_eq_symm, map_sum, Fin.sum_univ_succ]
    have h0 : ∀ x : J, I₀.mkQ (Fmaps 0 x) = 0 := fun x =>
      (Submodule.Quotient.mk_eq_zero I₀).mpr ⟨x, rfl⟩
    rw [h0, zero_add]
    apply Finset.sum_congr rfl; intro r _
    change I₀.mkQ (Fmaps r.succ _) = I₀.mkQ (Fmaps r.succ _)
    congr 2
    by_cases h1 : j < r
    · have h1s : j.succ < r.succ := Fin.succ_lt_succ_iff.mpr h1
      rw [dite_eq_left h1, dite_eq_left h1s]
      have hex : ∃ a b : Fin k, (j.succ, r.succ) = (a.succ, b.succ) := ⟨j, r, rfl⟩
      simp only [v, dite_eq_left hex]
      congr 1
      have heq := Classical.choose_spec (Classical.choose_spec hex)
      have ha : Classical.choose hex = j := Fin.succ_injective _ (congrArg Prod.fst heq).symm
      have hb : Classical.choose (Classical.choose_spec hex) = r :=
        Fin.succ_injective _ (congrArg Prod.snd heq).symm
      exact Subtype.ext (Prod.ext ha hb)
    · by_cases h2 : r < j
      · have h1s : ¬ j.succ < r.succ := fun h => h1 (Fin.succ_lt_succ_iff.mp h)
        have h2s : r.succ < j.succ := Fin.succ_lt_succ_iff.mpr h2
        rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h1s, dite_eq_left h2s]
        have hex : ∃ a b : Fin k, (r.succ, j.succ) = (a.succ, b.succ) := ⟨r, j, rfl⟩
        simp only [v, dite_eq_left hex]
        congr 1
        have heq := Classical.choose_spec (Classical.choose_spec hex)
        have ha : Classical.choose hex = r := Fin.succ_injective _ (congrArg Prod.fst heq).symm
        have hb : Classical.choose (Classical.choose_spec hex) = j :=
          Fin.succ_injective _ (congrArg Prod.snd heq).symm
        exact Subtype.ext (Prod.ext ha hb)
      · have h1s : ¬ j.succ < r.succ := fun h => h1 (Fin.succ_lt_succ_iff.mp h)
        have h2s : ¬ r.succ < j.succ := fun h => h2 (Fin.succ_lt_succ_iff.mp h)
        rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1s, dite_eq_right h2s]
  -- Step 2: Construct `ψ : (Fin k → J) →ₗ[F] (Fin (k + 1) → D)` using only `(0, j.succ)` slots;
  -- its image lies in `R ⊓ ker π` and has dimension `k * dim I₀ + dim σSub`.
  let ψ : (Fin k → J) →ₗ[F] (Fin (k + 1) → D) :=
    { toFun := fun u => Fin.cons (∑ j : Fin k, Fmaps j.succ (u j)) (fun j => Fmaps 0 (u j))
      map_add' := fun u₁ u₂ => by
        funext i; refine Fin.cases ?_ ?_ i
        · simp [map_add, Finset.sum_add_distrib]
        · intro j; simp [map_add]
      map_smul' := fun c u => by
        funext i; refine Fin.cases ?_ ?_ i
        · simp [map_smul, Finset.smul_sum]
        · intro j; simp [map_smul] }
  have hψ_mem : ∀ u : Fin k → J, ψ u ∈ R ∧ π (ψ u) = 0 := by
    intro u
    refine ⟨?_, ?_⟩
    · let v : AltIdx (k + 1) → J := fun p =>
        if h : p.1.1 = 0 then u (p.1.2.pred (ne_of_gt (h ▸ p.2))) else 0
      refine ⟨v, ?_⟩
      funext i
      rw [skewMap_apply_eq_symm]
      refine Fin.cases ?_ ?_ i
      · rw [Fin.sum_univ_succ]
        have h00 : ¬ (0 : Fin (k + 1)) < 0 := lt_irrefl 0
        simp only [dite_eq_right h00, map_zero, zero_add, ψ, LinearMap.coe_mk, AddHom.coe_mk,
          Fin.cons_zero]
        apply Finset.sum_congr rfl; intro j _
        have hlt : (0 : Fin (k + 1)) < j.succ := Fin.succ_pos j
        rw [dite_eq_left hlt]
        simp [v]
      · intro j
        rw [Fin.sum_univ_succ]
        have hnot : ¬ j.succ < (0 : Fin (k + 1)) := Fin.not_lt_zero j.succ
        have hpos : (0 : Fin (k + 1)) < j.succ := Fin.succ_pos j
        have htail : (∑ r : Fin k, Fmaps r.succ (if h : j.succ < r.succ then v ⟨(j.succ, r.succ), h⟩
            else if h' : r.succ < j.succ then v ⟨(r.succ, j.succ), h'⟩ else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro r _
          split_ifs <;> simp [v]
        rw [htail, add_zero, dite_eq_right hnot, dite_eq_left hpos]
        simp [ψ, v]
    · funext j
      exact (Submodule.Quotient.mk_eq_zero I₀).mpr ⟨u j, rfl⟩
  -- Compute `finrank F (range ψ) = k * dim I₀ + dim σSub` via projection onto slots `1..k`.
  let projTail : (Fin (k + 1) → D) →ₗ[F] (Fin k → D) :=
    { toFun := fun y j => y j.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let tailR : LinearMap.range ψ →ₗ[F] (Fin k → D) := projTail.domRestrict (LinearMap.range ψ)
  have htail_range : LinearMap.range tailR = Submodule.pi Set.univ (fun _ : Fin k => I₀) := by
    apply le_antisymm
    · rintro _ ⟨⟨_, ⟨u, rfl⟩⟩, rfl⟩ j _
      exact ⟨u j, rfl⟩
    · intro y hy
      have hpre : ∀ j : Fin k, ∃ u : J, Fmaps 0 u = y j := fun j => hy j trivial
      choose u hu using hpre
      refine ⟨⟨ψ u, ⟨u, rfl⟩⟩, ?_⟩
      funext j; exact hu j
  have htail_dim : finrank F (LinearMap.range tailR) = k * finrank F I₀ := by
    rw [htail_range]
    let e : (Submodule.pi Set.univ (fun _ : Fin k => I₀) : Submodule F (Fin k → D)) ≃ₗ[F]
        (Fin k → I₀) :=
      { toFun := fun x j => ⟨x.1 j, x.2 j trivial⟩
        invFun := fun y => ⟨fun j => (y j).1, fun j _ => (y j).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hker_dim : finrank F σSub ≤ finrank F (LinearMap.ker tailR) := by
    let sumKer : (Fin k → LinearMap.ker (Fmaps 0)) →ₗ[F] D :=
      { toFun := fun u => ∑ j : Fin k, Fmaps j.succ (u j).1
        map_add' := fun u₁ u₂ => by simp [map_add, Finset.sum_add_distrib]
        map_smul' := fun c u => by simp [map_smul, Finset.smul_sum] }
    have hsup : σSub = LinearMap.range sumKer := by
      apply le_antisymm
      · apply iSup_le; intro j
        rintro _ ⟨v, hv, rfl⟩
        refine ⟨Pi.single (M := fun _ => LinearMap.ker (Fmaps 0)) j ⟨v, hv⟩, ?_⟩
        change ∑ r : Fin k, Fmaps r.succ
          (Pi.single (M := fun _ => LinearMap.ker (Fmaps 0)) j ⟨v, hv⟩ r).1 = Fmaps j.succ v
        rw [Finset.sum_eq_single j]
        · simp
        · intro r _ hrj; simp [hrj]
        · intro hnot; exact (hnot (Finset.mem_univ j)).elim
      · rintro _ ⟨u, rfl⟩
        change ∑ j : Fin k, Fmaps j.succ (u j).1 ∈ σSub
        exact Submodule.sum_mem σSub fun j _ =>
          le_iSup (fun r : Fin k => (LinearMap.ker (Fmaps 0)).map (Fmaps r.succ)) j
            ⟨(u j).1, (u j).2, rfl⟩
    let emb : σSub →ₗ[F] LinearMap.ker tailR :=
      { toFun := fun x =>
          have hx : Fin.cons x.1 (0 : Fin k → D) ∈ LinearMap.range ψ := by
            have hmem : x.1 ∈ LinearMap.range sumKer := hsup ▸ x.2
            obtain ⟨u, hu⟩ := hmem
            refine ⟨fun j => (u j).1, ?_⟩
            funext i; refine Fin.cases ?_ ?_ i
            · exact hu
            · intro j; exact (u j).2
          ⟨⟨Fin.cons x.1 0, hx⟩, by
            rw [LinearMap.mem_ker]; funext j; rfl⟩
        map_add' := fun x₁ x₂ => by
          apply Subtype.ext; apply Subtype.ext; funext i
          refine Fin.cases rfl (fun j => by simp) i
        map_smul' := fun c x => by
          apply Subtype.ext; apply Subtype.ext; funext i
          refine Fin.cases rfl (fun j => by simp) i }
    have hemb_inj : Function.Injective emb := by
      intro x₁ x₂ h
      apply Subtype.ext
      have h0 := congrFun (congrArg (fun z : LinearMap.ker tailR => z.1.1) h) 0
      simpa [emb] using h0
    have heq := (LinearEquiv.ofInjective emb hemb_inj).finrank_eq
    have hle := Submodule.finrank_le (LinearMap.range emb)
    omega
  have hψ_dim : k * finrank F I₀ + finrank F σSub ≤ finrank F (LinearMap.range ψ) := by
    have hrn := tailR.finrank_range_add_finrank_ker
    rw [htail_dim] at hrn
    omega
  -- Map `range ψ` injectively into `ker πR`.
  have hψ_le_ker : finrank F (LinearMap.range ψ) ≤ finrank F (LinearMap.ker πR) := by
    let incl : LinearMap.range ψ →ₗ[F] LinearMap.ker πR :=
      { toFun := fun y =>
          have h1 : y.1 ∈ R ∧ π y.1 = 0 := by
            obtain ⟨u, hu⟩ := y.2; rw [← hu]; exact hψ_mem u
          ⟨⟨y.1, h1.1⟩, h1.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := fun _ _ h =>
      Subtype.ext (congrArg (fun z : LinearMap.ker πR => z.1.1) h)
    have heq := (LinearEquiv.ofInjective incl hinj).finrank_eq
    have hle := Submodule.finrank_le (LinearMap.range incl)
    omega
  have hrn_πR : finrank F (LinearMap.range πR) + finrank F (LinearMap.ker πR) =
      finrank F (LinearMap.range (skewMap Fmaps)) := πR.finrank_range_add_finrank_ker
  have hbar_dim := Submodule.finrank_mono hbar_le
  omega

/-- **Three-line Inductive General-`m` Skew Bound**:
    for ANY `m` linear maps `G : Fin m → (J →ₗ[F] D)` over a char-2 field,
    `(m - 1) * dim(∑_i im G_i) ≤ 2 * rk(skewMap G)`. -/
theorem two_mul_skewMap_rank_ge :
    ∀ {m : ℕ} {D : Type*} [AddCommGroup D] [Module F D] [FiniteDimensional F D]
      (G : Fin m → (J →ₗ[F] D)),
      (m - 1) * finrank F (⨆ i : Fin m, LinearMap.range (G i) : Submodule F D) ≤
        2 * finrank F (LinearMap.range (skewMap G))
  | 0, _, _, _, _, _ => by simp
  | 1, _, _, _, _, _ => by simp
  | m + 2, D, _, _, _, G => by
    -- Pick `i₀` maximizing `finrank F (range (G i))`.
    have hne : (Finset.univ : Finset (Fin (m + 2))).Nonempty := ⟨0, Finset.mem_univ 0⟩
    obtain ⟨i₀, _, hi₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i : Fin (m + 2) => finrank F (LinearMap.range (G i))) hne
    let e : Fin (m + 2) ≃ Fin (m + 2) := Equiv.swap 0 i₀
    let G' : Fin (m + 2) → (J →ₗ[F] D) := G ∘ e
    have hQ_eq : (⨆ i : Fin (m + 2), LinearMap.range (G' i) : Submodule F D) =
        ⨆ i : Fin (m + 2), LinearMap.range (G i) := by
      apply le_antisymm
      · exact iSup_le fun i => le_iSup (fun j => LinearMap.range (G j)) (e i)
      · exact iSup_le fun j => le_iSup_of_le (e.symm j) (by simp [G'])
    have hmax' : ∀ i : Fin (m + 2),
        finrank F (LinearMap.range (G' i)) ≤ finrank F (LinearMap.range (G' 0)) := by
      intro i
      have h0 : G' 0 = G i₀ := by simp [G', e]
      rw [h0]
      exact hi₀_max (e i) (Finset.mem_univ _)
    let Q := finrank F (⨆ i : Fin (m + 2), LinearMap.range (G' i) : Submodule F D)
    let r := finrank F (LinearMap.range (G' 0))
    have hmr : Q ≤ (m + 2) * r := by
      calc
        Q ≤ ∑ i : Fin (m + 2), finrank F (LinearMap.range (G' i)) := finrank_iSup_le_sum _
        _ ≤ ∑ _i : Fin (m + 2), r := Finset.sum_le_sum fun i _ => hmax' i
        _ = (m + 2) * r := by simp
    let I₀ : Submodule F D := LinearMap.range (G' 0)
    let Gbar : Fin (m + 1) → (J →ₗ[F] (D ⧸ I₀)) := fun j => I₀.mkQ.comp (G' j.succ)
    have hpiv := skewMap_pivot_bound G'
    have hIH := two_mul_skewMap_rank_ge Gbar
    -- Compute `finrank F (⨆ j, range (Gbar j)) = Q - r`.
    have hI0_le : I₀ ≤ ⨆ i : Fin (m + 2), LinearMap.range (G' i) :=
      le_iSup (fun i => LinearMap.range (G' i)) 0
    have hQbar_eq : (⨆ j : Fin (m + 1), LinearMap.range (Gbar j) : Submodule F (D ⧸ I₀)) =
        (⨆ i : Fin (m + 2), LinearMap.range (G' i) : Submodule F D).map I₀.mkQ := by
      apply le_antisymm
      · apply iSup_le; intro j
        rintro _ ⟨x, rfl⟩
        exact ⟨G' j.succ x, le_iSup (fun i => LinearMap.range (G' i)) j.succ ⟨x, rfl⟩, rfl⟩
      · rw [Submodule.map_le_iff_le_comap]
        apply iSup_le; intro i
        refine Fin.cases ?_ ?_ i
        · rintro _ ⟨x, rfl⟩
          change Submodule.Quotient.mk (G' 0 x) ∈
            (⨆ j : Fin (m + 1), LinearMap.range (Gbar j) : Submodule F (D ⧸ I₀))
          rw [(Submodule.Quotient.mk_eq_zero I₀).mpr ⟨x, rfl⟩]
          exact Submodule.zero_mem _
        · intro j
          rintro _ ⟨x, rfl⟩
          exact le_iSup (fun t => LinearMap.range (Gbar t)) j ⟨x, rfl⟩
    have hQbar_dim : finrank F (⨆ j : Fin (m + 1), LinearMap.range (Gbar j) : Submodule F (D ⧸ I₀)) + r = Q := by
      rw [hQbar_eq]
      exact finrank_map_mkQ_add hI0_le
    have hsk_eq : finrank F (LinearMap.range (skewMap G')) =
        finrank F (LinearMap.range (skewMap G)) := skewMap_perm_eq G e
    rw [← hQ_eq, ← hsk_eq]
    change (m + 1) * Q ≤ 2 * finrank F (LinearMap.range (skewMap G'))
    have hIH' : m * (Q - r) ≤ 2 * finrank F (LinearMap.range (skewMap Gbar)) := by
      have : finrank F (⨆ j : Fin (m + 1), LinearMap.range (Gbar j) : Submodule F (D ⧸ I₀)) = Q - r := by
        omega
      simpa [this] using hIH
    have hpiv' : (m + 1) * r + finrank F (LinearMap.range (skewMap Gbar)) ≤
        finrank F (LinearMap.range (skewMap G')) := by
      change (m + 1) * r +
        finrank F (⨆ j : Fin (m + 1), (LinearMap.ker (G' 0)).map (G' j.succ) : Submodule F D) +
        finrank F (LinearMap.range (skewMap Gbar)) ≤ finrank F (LinearMap.range (skewMap G')) at hpiv
      omega
    have hmul : (m + 1) * Q ≤ 2 * ((m + 1) * r) + m * (Q - r) := by
      have hQr : r ≤ Q := Submodule.finrank_mono hI0_le
      have h1 : m * (Q - r) + m * r = m * Q := by rw [← Nat.mul_add, Nat.sub_add_cancel hQr]
      nlinarith
    omega

/-- **Complete §2 General-`k` Skew & Kernel Inequalities** (`k = k' + 2 ≥ 2`):
    `(k' + 1) * ρ + σ + (k' * (q - ρ) + 1) / 2 ≤ p`,
    and `dim J ≤ ρ + z + (k' + 1) * σ` with `ρ + z ≤ dim J`. -/
theorem skewMap_general_bounds {k' : ℕ} (Fmaps : Fin (k' + 2) → (J →ₗ[F] D)) :
    let q := finrank F (⨆ i : Fin (k' + 2), LinearMap.range (Fmaps i) : Submodule F D)
    let ρ := finrank F (LinearMap.range (Fmaps 0))
    let p := finrank F (LinearMap.range (skewMap Fmaps))
    let σ := finrank F (⨆ j : Fin (k' + 1),
      (LinearMap.ker (Fmaps 0)).map (Fmaps j.succ) : Submodule F D)
    let z := finrank F (⨅ i : Fin (k' + 2), LinearMap.ker (Fmaps i) : Submodule F J)
    (k' + 1) * ρ + σ + (k' * (q - ρ) + 1) / 2 ≤ p ∧
    ρ + z ≤ finrank F J ∧
    finrank F J ≤ ρ + z + (k' + 1) * σ := by
  intro q ρ p σ z
  let I₀ : Submodule F D := LinearMap.range (Fmaps 0)
  let Fbar : Fin (k' + 1) → (J →ₗ[F] (D ⧸ I₀)) := fun j => I₀.mkQ.comp (Fmaps j.succ)
  have hpiv := skewMap_pivot_bound Fmaps
  have hIH := two_mul_skewMap_rank_ge Fbar
  have hI0_le : I₀ ≤ ⨆ i : Fin (k' + 2), LinearMap.range (Fmaps i) :=
    le_iSup (fun i => LinearMap.range (Fmaps i)) 0
  have hQbar_eq : (⨆ j : Fin (k' + 1), LinearMap.range (Fbar j) : Submodule F (D ⧸ I₀)) =
      (⨆ i : Fin (k' + 2), LinearMap.range (Fmaps i) : Submodule F D).map I₀.mkQ := by
    apply le_antisymm
    · apply iSup_le; intro j
      rintro _ ⟨x, rfl⟩
      exact ⟨Fmaps j.succ x, le_iSup (fun i => LinearMap.range (Fmaps i)) j.succ ⟨x, rfl⟩, rfl⟩
    · rw [Submodule.map_le_iff_le_comap]
      apply iSup_le; intro i
      refine Fin.cases ?_ ?_ i
      · rintro _ ⟨x, rfl⟩
        change Submodule.Quotient.mk (Fmaps 0 x) ∈
          (⨆ j : Fin (k' + 1), LinearMap.range (Fbar j) : Submodule F (D ⧸ I₀))
        rw [(Submodule.Quotient.mk_eq_zero I₀).mpr ⟨x, rfl⟩]
        exact Submodule.zero_mem _
      · intro j; rintro _ ⟨x, rfl⟩
        exact le_iSup (fun t => LinearMap.range (Fbar t)) j ⟨x, rfl⟩
  have hQbar_dim : finrank F (⨆ j : Fin (k' + 1), LinearMap.range (Fbar j) : Submodule F (D ⧸ I₀)) + ρ = q := by
    rw [hQbar_eq]
    exact finrank_map_mkQ_add hI0_le
  have h1 : (k' + 1) * ρ + σ + (k' * (q - ρ) + 1) / 2 ≤ p := by
    have hQr : finrank F (⨆ j : Fin (k' + 1), LinearMap.range (Fbar j) : Submodule F (D ⧸ I₀)) = q - ρ := by
      omega
    have hIH' : k' * (q - ρ) ≤ 2 * finrank F (LinearMap.range (skewMap Fbar)) := by
      simpa [hQr] using hIH
    have hσ' : (k' + 1) * ρ + σ + finrank F (LinearMap.range (skewMap Fbar)) ≤ p := hpiv
    omega
  let σSub : Submodule F D := ⨆ j : Fin (k' + 1), (LinearMap.ker (Fmaps 0)).map (Fmaps j.succ)
  have hσSub_dim : finrank F σSub = σ := rfl
  let φ : LinearMap.ker (Fmaps 0) →ₗ[F] (Fin (k' + 1) → σSub) :=
    { toFun := fun v j =>
        ⟨Fmaps j.succ v.1, le_iSup (fun r : Fin (k' + 1) =>
          (LinearMap.ker (Fmaps 0)).map (Fmaps r.succ)) j ⟨v.1, v.2, rfl⟩⟩
      map_add' := fun _ _ => by funext j; apply Subtype.ext; simp [map_add]
      map_smul' := fun _ _ => by funext j; apply Subtype.ext; simp [map_smul] }
  have hker_eq : (LinearMap.ker φ).map (LinearMap.ker (Fmaps 0)).subtype =
      ⨅ i : Fin (k' + 2), LinearMap.ker (Fmaps i) := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_iInf]
    constructor
    · rintro ⟨⟨w, hw0⟩, hwφ, rfl⟩ i
      refine Fin.cases hw0 (fun j => ?_) i
      exact congrArg Subtype.val (congrFun hwφ j)
    · intro hv
      refine ⟨⟨v, hv 0⟩, ?_, rfl⟩
      funext j; apply Subtype.ext; exact hv j.succ
  have hker_dim : finrank F (LinearMap.ker φ) = z := by
    have heq := (Submodule.equivMapOfInjective (LinearMap.ker (Fmaps 0)).subtype
      Subtype.val_injective (LinearMap.ker φ)).finrank_eq
    rw [hker_eq] at heq
    exact heq
  have hφ_rn := φ.finrank_range_add_finrank_ker
  have hφ_le : finrank F (LinearMap.range φ) ≤ (k' + 1) * σ := by
    have h := Submodule.finrank_le (LinearMap.range φ)
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hσSub_dim] at h
    exact h
  have hF0_rn : ρ + finrank F (LinearMap.ker (Fmaps 0)) = finrank F J :=
    (Fmaps 0).finrank_range_add_finrank_ker
  rw [hker_dim] at hφ_rn
  refine ⟨h1, by omega, by omega⟩

end GeneralSkew

/-! ### Section 2B: Moving Charts, Balanced Jets, No-Zero-Divisors, and Generic Frame -/

section ChartAndDecomp
variable {F A B C : Type} [Field F] [CharP F 2]
  [Fintype A] [Fintype B] [Fintype C]

/-- Evaluate an `F`-valued mask `u : A → F` on a binary vector `a : Vec A`. -/
def evalMaskF (u : A → F) (a : Vec A) : F :=
  ∑ i : A, f2Hom F (a i) * u i

lemma evalMaskF_add_mask (u₁ u₂ : A → F) (a : Vec A) :
    evalMaskF (u₁ + u₂) a = evalMaskF u₁ a + evalMaskF u₂ a := by
  simp [evalMaskF, mul_add, Finset.sum_add_distrib]

lemma evalMaskF_smul_mask (c : F) (u : A → F) (a : Vec A) :
    evalMaskF (c • u) a = c * evalMaskF u a := by
  simp only [evalMaskF, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

lemma fin_sum_split_zero {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 0 < n) (f : Fin n → M) :
    ∑ t : Fin n, f t = f ⟨0, hn⟩ + ∑ r : Fin (n - 1), f ⟨r.1 + 1, by omega⟩ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  congr 1
  apply Finset.sum_bij (fun t ht => ⟨t.1 - 1, by
    have hpos : 0 < t.1 := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
    omega⟩)
  · intro _ _; exact Finset.mem_univ _
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : 0 < t₁.1 := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp ht₁).1 (Fin.ext h)
    have h2 : 0 < t₂.1 := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp ht₂).1 (Fin.ext h)
    have hv : t₁.1 - 1 = t₂.1 - 1 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro r _
    refine ⟨⟨r.1 + 1, by omega⟩, Finset.mem_erase.mpr
      ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
      Fin.ext (by simp)⟩
  · intro t ht
    have h1 : 0 < t.1 := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
    have hteq : (⟨t.1 - 1 + 1, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
    rw [hteq]

/-- Any `K`-derivation `dF : Derivation K F F` commutes with `evalMaskF` on binary labels. -/
lemma deriv_evalMaskF [Algebra K F] (dF : Derivation K F F) (u : A → F) (a : Vec A) :
    dF (evalMaskF u a) = evalMaskF (fun i => dF (u i)) a := by
  simp only [evalMaskF, map_sum]
  apply Finset.sum_congr rfl; intro i _
  have hconst : dF (f2Hom F (a i)) = 0 := by
    have h : f2Hom F (a i) = algebraMap K F (a i) := by
      rcases zmod2_eq_zero_or_one (a i) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [h, Derivation.map_algebraMap]
  rw [Derivation.leibniz, hconst, smul_zero, add_zero, smul_eq_mul]

/-- Binary output span `⟨T(A, B)⟩ ≤ Vec C`. -/
def outputSpan (T : TensorF2 A B C) : Submodule K (Vec C) :=
  Submodule.span K (Set.range fun ab : A × B => fun c : C => T ab.1 ab.2 c)

/-- Binary injectivity: for every nonzero binary `y : Vec B`, the `n` slices `T(a_i, y) ∈ C_F`
    are `F`-linearly independent. -/
def BinaryInjective (T : TensorF2 A B C) {n : ℕ} (a : Fin n → A → F) : Prop :=
  ∀ y : Vec B, y ≠ 0 →
    LinearIndependent F (fun i : Fin n => sliceMap T (a i) (liftVec F y))

/-- Helper: the `chart.py` `uniform` condition (constant `t`-space with `nt` independent entries
    and trivial joint binary kernel across all coefficient maps) implies `BinaryInjective`. -/
theorem binaryInjective_of_uniform [Algebra K F] {T : TensorF2 A B C} {n L t : ℕ}
    (monos : Fin L → F) (hmonos : LinearIndependent K monos)
    (aCoeff : Fin n → Fin L → Vec A)
    (E : Fin t → Fin n → Vec C)
    (hE_li : LinearIndependent K (fun p : Fin t × Fin n => E p.1 p.2))
    (hrange : ∀ (ℓ : Fin L) (y : Vec B),
      (fun i c => ∑ x : A, aCoeff i ℓ x * ∑ b : B, T x b c * y b) ∈
        Submodule.span K (Set.range E))
    (hker : ∀ y : Vec B,
      (∀ (i : Fin n) (ℓ : Fin L) (c : C),
        ∑ x : A, aCoeff i ℓ x * ∑ b : B, T x b c * y b = 0) → y = 0) :
    BinaryInjective T (fun i x => ∑ ℓ : Fin L, monos ℓ * f2Hom F (aCoeff i ℓ x)) := by
  intro y hy
  let sliceBin : Fin L → Fin n → Vec C := fun ℓ i c =>
    ∑ x : A, aCoeff i ℓ x * ∑ b : B, T x b c * y b
  have hexX : ∀ ℓ : Fin L, ∃ X : Fin t → K, ∑ r : Fin t, X r • E r = sliceBin ℓ := fun ℓ =>
    (Submodule.mem_span_range_iff_exists_fun K).mp (hrange ℓ y)
  choose X hX using hexX
  have hslice_eq : ∀ i : Fin n,
      sliceMap T (fun x => ∑ ℓ : Fin L, monos ℓ * f2Hom F (aCoeff i ℓ x)) (liftVec F y) =
      ∑ r : Fin t, (∑ ℓ : Fin L, f2Hom F (X ℓ r) * monos ℓ) • liftVec F (E r i) := by
    intro i; funext c
    simp only [sliceMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, liftVec]
    have hL : (∑ x : A, ∑ b : B, (∑ ℓ : Fin L, monos ℓ * f2Hom F (aCoeff i ℓ x)) *
        f2Hom F (T x b c) * f2Hom F (y b)) =
        ∑ ℓ : Fin L, monos ℓ * f2Hom F (sliceBin ℓ i c) := by
      have h1 : ∀ x : A, (∑ b : B, (∑ ℓ : Fin L, monos ℓ * f2Hom F (aCoeff i ℓ x)) *
          f2Hom F (T x b c) * f2Hom F (y b)) =
          ∑ ℓ : Fin L, monos ℓ * (f2Hom F (aCoeff i ℓ x) * ∑ b : B, f2Hom F (T x b c) * f2Hom F (y b)) := by
        intro x
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ℓ _
        apply Finset.sum_congr rfl; intro b _; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ℓ _
      rw [← Finset.mul_sum]
      congr 1
      simp only [sliceBin, map_sum, map_mul]
    rw [hL]
    have hX_c : ∀ ℓ : Fin L, sliceBin ℓ i c = ∑ r : Fin t, X ℓ r * E r i c := fun ℓ => by
      have h := congrFun (congrFun (hX ℓ) i) c
      simpa [Finset.sum_apply, smul_eq_mul] using h.symm
    simp_rw [hX_c, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro ℓ _; ring
  -- Since `y ≠ 0`, `∃ ℓ₀ r₀, X ℓ₀ r₀ ≠ 0`.
  have hex_nz : ∃ (ℓ₀ : Fin L) (r₀ : Fin t), X ℓ₀ r₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hy
    apply hker y
    intro i ℓ c
    have h := congrFun (congrFun (hX ℓ) i) c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    have hz : ∑ r : Fin t, X ℓ r * E r i c = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [hall ℓ r, zero_mul]
    exact h.symm.trans hz
  obtain ⟨ℓ₀, r₀, hXnz⟩ := hex_nz
  -- Hence `∑ ℓ, f2Hom F (X ℓ r₀) * monos ℓ ≠ 0` by `hmonos`.
  have hcoeff_nz : (∑ ℓ : Fin L, f2Hom F (X ℓ r₀) * monos ℓ) ≠ 0 := by
    intro h0
    have hsm : ∑ ℓ : Fin L, X ℓ r₀ • monos ℓ = 0 := by
      have hterm : ∀ ℓ : Fin L, X ℓ r₀ • monos ℓ = f2Hom F (X ℓ r₀) * monos ℓ := fun ℓ => by
        rcases zmod2_eq_zero_or_one (X ℓ r₀) with h' | h' <;> simp [h']
      simp_rw [hterm]
      exact h0
    exact hXnz (Fintype.linearIndependent_iff.mp hmonos (fun ℓ => X ℓ r₀) hsm ℓ₀)
  -- Apply `linearIndependent_liftVec` to `E`.
  have hE_F : LinearIndependent F (fun p : Fin t × Fin n => liftVec F (E p.1 p.2)) :=
    linearIndependent_liftVec F hE_li
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum0 : ∑ p : Fin t × Fin n,
      (c p.2 * ∑ ℓ : Fin L, f2Hom F (X ℓ p.1) * monos ℓ) • liftVec F (E p.1 p.2) = 0 := by
    rw [Fintype.sum_prod_type_right]
    convert hc using 1
    apply Finset.sum_congr rfl; intro i _
    rw [hslice_eq i, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [smul_smul]
  intro i
  have hp0 := Fintype.linearIndependent_iff.mp hE_F _ hsum0 (r₀, i)
  exact (mul_eq_zero.mp hp0).resolve_right hcoeff_nz

/-- Certified polynomial moving chart over a characteristic-2 field `F` with balanced Hasse jets
    and ordinary partial derivations. -/
structure Chart (F : Type) [Field F] [CharP F 2] [Algebra K F]
    {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) where
  n : ℕ
  m : ℕ
  hn : 2 ≤ n
  hm : 2 ≤ m
  a : Fin n → A → F
  b : Fin m → B → F
  ha_li : LinearIndependent F a
  hb_li : LinearIndependent F b
  hzero : ∀ (i : Fin n) (j : Fin m), sliceMap T (a i) (b j) = 0
  w : ℕ
  hw : 0 < w
  w_ord : ℕ
  ordEmb : Fin w_ord ↪ Fin w
  deriv : Fin w_ord → Derivation K F F
  aLift : Fin w → Fin n → A → F
  bLift : Fin w → Fin m → B → F
  hbalance : ∀ (η : Fin w) (i : Fin n) (j : Fin m),
    sliceMap T (aLift η i) (b j) = sliceMap T (a i) (bLift η j)
  hsuppLift : ∀ (x : Vec A), (∀ i : Fin n, evalMaskF (a i) x = 0) →
    ∀ (η : Fin w) (i : Fin n), evalMaskF (aLift η i) x = 0
  hordA : ∀ (lam : Fin w_ord) (i : Fin n) (x : A),
    aLift (ordEmb lam) i x = deriv lam (a i x)
  hordB : ∀ (lam : Fin w_ord) (j : Fin m) (y : B),
    bLift (ordEmb lam) j y = deriv lam (b j y)
  d : ℕ
  hd : d ≤ finrank K (outputSpan T)
  G : ℕ
  ell : ℕ
  defect : ℕ
  hG : G ≤ finrank F (LinearMap.range
    ({ toFun := fun (X : Fin n × Fin m → F) (η : Fin w) (c : C) =>
         ∑ i : Fin n, ∑ j : Fin m, X (i, j) * sliceMap T (aLift η i) (b j) c
       map_add' := fun X₁ X₂ => by
         funext η c; simp [add_mul, Finset.sum_add_distrib]
       map_smul' := fun r X => by
         funext η c
         simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
         apply Finset.sum_congr rfl; intro i _
         apply Finset.sum_congr rfl; intro j _; ring } :
      (Fin n × Fin m → F) →ₗ[F] (Fin w → C → F)))
  hell : ∀ (u : Fin n → F),
    finrank F (LinearMap.range
      ({ toFun := fun (y : Fin m → F) (η : Fin w) (c : C) =>
           ∑ i : Fin n, ∑ j : Fin m, u i * y j * sliceMap T (aLift η i) (b j) c
         map_add' := fun y₁ y₂ => by
           funext η c
           simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
         map_smul' := fun r y => by
           funext η c
           simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
           apply Finset.sum_congr rfl; intro i _
           apply Finset.sum_congr rfl; intro j _; ring } :
        (Fin m → F) →ₗ[F] (Fin w → C → F))) ≤ ell
  hdefect : finrank F (LinearMap.ker
    ({ toFun := fun (X : Fin n × Fin m → F) (lam : Fin w_ord) (c : C) =>
         ∑ i : Fin n, ∑ j : Fin m, X (i, j) * sliceMap T (aLift (ordEmb lam) i) (b j) c
       map_add' := fun X₁ X₂ => by
         funext lam c; simp [add_mul, Finset.sum_add_distrib]
       map_smul' := fun r X => by
         funext lam c
         simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
         apply Finset.sum_congr rfl; intro i _
         apply Finset.sum_congr rfl; intro j _; ring } :
      (Fin n × Fin m → F) →ₗ[F] (Fin w_ord → C → F))) ≤ defect
  hfree : defect = 0 ∨ BinaryInjective T a

namespace Chart
variable [Algebra K F]

def stackMap {T : TensorF2 A B C} (ch : Chart F T) :
    (Fin ch.n × Fin ch.m → F) →ₗ[F] (Fin ch.w → C → F) where
  toFun X η c := ∑ i : Fin ch.n, ∑ j : Fin ch.m, X (i, j) * sliceMap T (ch.aLift η i) (ch.b j) c
  map_add' X₁ X₂ := by funext η c; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r X := by
    funext η c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring

def rowStackMap {T : TensorF2 A B C} (ch : Chart F T) (u : Fin ch.n → F) :
    (Fin ch.m → F) →ₗ[F] (Fin ch.w → C → F) where
  toFun y η c := ∑ i : Fin ch.n, ∑ j : Fin ch.m, u i * y j * sliceMap T (ch.aLift η i) (ch.b j) c
  map_add' y₁ y₂ := by
    funext η c; simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r y := by
    funext η c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring

def ordStackMap {T : TensorF2 A B C} (ch : Chart F T) :
    (Fin ch.n × Fin ch.m → F) →ₗ[F] (Fin ch.w_ord → C → F) where
  toFun X lam c :=
    ∑ i : Fin ch.n, ∑ j : Fin ch.m, X (i, j) * sliceMap T (ch.aLift (ch.ordEmb lam) i) (ch.b j) c
  map_add' X₁ X₂ := by funext lam c; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r X := by
    funext lam c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring

end Chart

/-- Unnormalized active decomposition data over `F` (retaining all nonzero terms, even where
    first-factor evaluations vanish). -/
structure MPDecomp (F : Type) [Field F] [CharP F 2]
    {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) where
  s : Finset ℕ
  p : ℕ → Product A B C
  eq : T = expand s p
  nz : ∀ i ∈ s, (p i).x ≠ 0 ∧ (p i).y ≠ 0 ∧ (p i).z ≠ 0

namespace MPDecomp
variable {T : TensorF2 A B C}

abbrev Idx (D : MPDecomp F T) := ↥D.s

def alphaLin (D : MPDecomp F T) : (A → F) →ₗ[F] (D.Idx → F) where
  toFun u i := evalMaskF u (D.p i.1).x
  map_add' u₁ u₂ := by funext i; exact evalMaskF_add_mask u₁ u₂ _
  map_smul' c u := by funext i; exact evalMaskF_smul_mask c u _

def betaLin (D : MPDecomp F T) : (B → F) →ₗ[F] (D.Idx → F) where
  toFun y i := evalMaskF y (D.p i.1).y
  map_add' y₁ y₂ := by funext i; exact evalMaskF_add_mask y₁ y₂ _
  map_smul' c y := by funext i; exact evalMaskF_smul_mask c y _

def WLin (D : MPDecomp F T) : (D.Idx → F) →ₗ[F] (C → F) where
  toFun v c := ∑ i : D.Idx, v i * f2Hom F ((D.p i.1).z c)
  map_add' u v := by funext c; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    funext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring

def gammaLin (D : MPDecomp F T) : (C → F) →ₗ[F] (D.Idx → F) where
  toFun h i := ∑ c : C, h c * f2Hom F ((D.p i.1).z c)
  map_add' h₁ h₂ := by funext i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r h := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _; ring

lemma sliceMap_eq (D : MPDecomp F T) (u : A → F) (y : B → F) :
    sliceMap T u y = D.WLin (D.alphaLin u * D.betaLin y) := by
  funext c
  conv_lhs => rw [D.eq]
  simp only [sliceMap, WLin, alphaLin, betaLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply,
    evalMaskF, expand, map_sum, map_mul]
  have h1 : ∀ a : A,
      (∑ b : B, u a * (∑ n ∈ D.s, f2Hom F ((D.p n).x a) * f2Hom F ((D.p n).y b) *
        f2Hom F ((D.p n).z c)) * y b) =
      ∑ n ∈ D.s, ∑ b : B, u a * (f2Hom F ((D.p n).x a) * f2Hom F ((D.p n).y b) *
        f2Hom F ((D.p n).z c)) * y b := by
    intro a; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  simp_rw [h1]
  rw [Finset.sum_comm, ← Finset.sum_coe_sort D.s]
  apply Finset.sum_congr rfl; intro i _
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _; ring

lemma dotE_gammaLin (D : MPDecomp F T) (h : C → F) (v : D.Idx → F) :
    dotE (D.gammaLin h) v = dotE h (D.WLin v) := by
  simp only [dotE, gammaLin, WLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro i _; ring

lemma sliceAdj_eq (D : MPDecomp F T) (u : A → F) (h : C → F) :
    sliceAdj T u h = fun b => ∑ i : D.Idx, f2Hom F ((D.p i.1).y b) * D.alphaLin u i * D.gammaLin h i := by
  funext b
  have hdot := dotE_sliceMap T u h (Pi.single b (1 : F))
  rw [D.sliceMap_eq, ← D.dotE_gammaLin] at hdot
  have hlhs : dotE (sliceAdj T u h) (Pi.single b (1 : F)) = sliceAdj T u h b := by
    simp [dotE, Pi.single_apply]
  rw [hlhs] at hdot
  rw [← hdot]
  simp only [dotE, Pi.mul_apply, betaLin, evalMaskF, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  apply Finset.sum_congr rfl; intro i _
  have hb : (∑ b' : B, f2Hom F ((D.p i.1).y b') * (if b' = b then (1 : F) else 0)) =
      f2Hom F ((D.p i.1).y b) := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb']
    · intro hnot; exact (hnot (Finset.mem_univ b)).elim
  rw [hb]; ring

lemma finrank_outputSpan_le_range_WLin (D : MPDecomp F T) :
    finrank K (outputSpan T) ≤ finrank F (LinearMap.range D.WLin) := by
  let bK := Module.finBasis K (outputSpan T)
  have hliF : LinearIndependent F (fun j => liftVec F (bK j).1) :=
    linearIndependent_liftVec F (bK.linearIndependent.map' (outputSpan T).subtype (Submodule.ker_subtype _))
  have hmem : ∀ w ∈ outputSpan T, liftVec F w ∈ LinearMap.range D.WLin := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨a, b⟩, rfl⟩
      refine ⟨fun i => f2Hom F ((D.p i.1).x a) * f2Hom F ((D.p i.1).y b), ?_⟩
      funext c
      change ∑ i : D.Idx, (f2Hom F ((D.p i.1).x a) * f2Hom F ((D.p i.1).y b)) *
        f2Hom F ((D.p i.1).z c) = f2Hom F (T a b c)
      have hTab : T a b c = expand D.s D.p a b c := congrFun (congrFun (congrFun D.eq a) b) c
      rw [hTab]
      simp only [expand, map_sum, map_mul]
      exact Finset.sum_coe_sort D.s (fun n => f2Hom F ((D.p n).x a) * f2Hom F ((D.p n).y b) *
        f2Hom F ((D.p n).z c))
    | zero => rw [liftVec_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [liftVec_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [liftVec_smul]; exact Submodule.smul_mem _ _ hx
  have hsub : Submodule.span F (Set.range fun j => liftVec F (bK j).1) ≤ LinearMap.range D.WLin := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hmem (bK j).1 (bK j).2
  have hdim := finrank_span_eq_card hliF
  rw [Fintype.card_fin] at hdim
  exact hdim.symm.le.trans (Submodule.finrank_mono hsub)

section WithChart
variable [Algebra K F]

/-- First-factor evaluation words `uVec i = α(a_i)` and second-factor words `vVec j = β(b_j)`. -/
def uVec (D : MPDecomp F T) (ch : Chart F T) (i : Fin ch.n) : D.Idx → F := D.alphaLin (ch.a i)
def vVec (D : MPDecomp F T) (ch : Chart F T) (j : Fin ch.m) : D.Idx → F := D.betaLin (ch.b j)
def Usub (D : MPDecomp F T) (ch : Chart F T) : Submodule F (D.Idx → F) :=
  Submodule.span F (Set.range (D.uVec ch))
def Vsub (D : MPDecomp F T) (ch : Chart F T) : Submodule F (D.Idx → F) :=
  Submodule.span F (Set.range (D.vVec ch))
def UVsub (D : MPDecomp F T) (ch : Chart F T) : Submodule F (D.Idx → F) :=
  ⨆ i : Fin ch.n, (D.Vsub ch).map (diagMul (D.uVec ch i))
def Hker (D : MPDecomp F T) : Submodule F (D.Idx → F) := LinearMap.ker D.WLin

lemma mul_mem_UVsub (D : MPDecomp F T) (ch : Chart F T)
    {u v : D.Idx → F} (hu : u ∈ D.Usub ch) (hv : v ∈ D.Vsub ch) :
    u * v ∈ D.UVsub ch := by
  rw [Usub, Submodule.mem_span_range_iff_exists_fun] at hu
  obtain ⟨c, rfl⟩ := hu
  have hsplit : (∑ i : Fin ch.n, c i • D.uVec ch i) * v =
      ∑ i : Fin ch.n, c i • diagMul (D.uVec ch i) v := by
    funext s'; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
  rw [hsplit]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (le_iSup (fun r : Fin ch.n => (D.Vsub ch).map (diagMul (D.uVec ch r))) i
      ⟨v, hv, rfl⟩)

lemma UVsub_le_Hker (D : MPDecomp F T) (ch : Chart F T) : D.UVsub ch ≤ D.Hker := by
  apply iSup_le; intro i
  rintro _ ⟨v, hv, rfl⟩
  have hv' : v ∈ Submodule.span F (Set.range (D.vVec ch)) := hv
  rw [Submodule.mem_span_range_iff_exists_fun] at hv'
  obtain ⟨d, rfl⟩ := hv'
  change D.WLin (D.uVec ch i * ∑ j : Fin ch.m, d j • D.vVec ch j) = 0
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero; intro j _
  have hsm : D.uVec ch i * (d j • D.vVec ch j) = d j • (D.uVec ch i * D.vVec ch j) := by
    funext s'; simp [mul_left_comm]
  rw [hsm, map_smul, uVec, vVec, ← D.sliceMap_eq, ch.hzero i j, smul_zero]

/-- **No-zero-divisors theorem**: for any `c : Fin n → F` and `d : Fin m → F`,
    `(∑ i, c_i u_i) * (∑ j, d_j v_j) = 0 → c = 0 ∨ d = 0`. -/
theorem no_zero_divisors (D : MPDecomp F T) (ch : Chart F T)
    (c : Fin ch.n → F) (d : Fin ch.m → F)
    (hkill : (∑ i : Fin ch.n, c i • D.uVec ch i) * (∑ j : Fin ch.m, d j • D.vVec ch j) = 0) :
    c = 0 ∨ d = 0 := by
  rcases ch.hfree with hdef0 | hbin
  · -- Route 1 (`defect = 0`): apply every ordinary derivation `∂_λ` coordinatewise.
    have hker_bot : LinearMap.ker ch.ordStackMap = ⊥ := by
      have h0 : finrank F (LinearMap.ker ch.ordStackMap) = 0 := by
        have hdef : finrank F (LinearMap.ker ch.ordStackMap) ≤ ch.defect := ch.hdefect
        omega
      exact Submodule.finrank_eq_zero.mp h0
    let u : D.Idx → F := ∑ i : Fin ch.n, c i • D.uVec ch i
    let v : D.Idx → F := ∑ j : Fin ch.m, d j • D.vVec ch j
    have hmem_ker : (fun ij : Fin ch.n × Fin ch.m => c ij.1 * d ij.2) ∈ LinearMap.ker ch.ordStackMap := by
      rw [LinearMap.mem_ker]
      funext lam cOut
      -- Coordinatewise: `u s' * v s' = 0 → ∂(u s') * v s' = 0`.
      have hduv : (fun s' : D.Idx => ch.deriv lam (u s') * v s') = 0 := by
        funext s'
        have h0 : u s' * v s' = 0 := congrFun hkill s'
        rcases mul_eq_zero.mp h0 with hu0 | hv0
        · simp [hu0]
        · simp [hv0]
      have hW0 : D.WLin (fun s' : D.Idx => ch.deriv lam (u s') * v s') cOut = 0 := by
        rw [hduv, map_zero]; rfl
      -- Expand `ch.deriv lam (u s')` by Leibniz!
      have hdu_exp : (fun s' : D.Idx => ch.deriv lam (u s')) =
          (∑ i : Fin ch.n, ch.deriv lam (c i) • D.uVec ch i) +
          (∑ i : Fin ch.n, c i • D.alphaLin (ch.aLift (ch.ordEmb lam) i)) := by
        funext s'
        simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        have hd_u : ch.deriv lam (D.uVec ch i s') = D.alphaLin (ch.aLift (ch.ordEmb lam) i) s' := by
          change ch.deriv lam (evalMaskF (ch.a i) (D.p s'.1).x) =
            evalMaskF (ch.aLift (ch.ordEmb lam) i) (D.p s'.1).x
          rw [deriv_evalMaskF]
          congr 1; funext a; exact (ch.hordA lam i a).symm
        rw [hd_u]; ring
      have hpart1 : D.WLin ((∑ i : Fin ch.n, ch.deriv lam (c i) • D.uVec ch i) * v) = 0 := by
        have hmem : (∑ i : Fin ch.n, ch.deriv lam (c i) • D.uVec ch i) * v ∈ D.UVsub ch := by
          apply D.mul_mem_UVsub ch
          · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        exact D.UVsub_le_Hker ch hmem
      have hW_split : D.WLin (fun s' : D.Idx => ch.deriv lam (u s') * v s') =
          D.WLin ((∑ i : Fin ch.n, c i • D.alphaLin (ch.aLift (ch.ordEmb lam) i)) * v) := by
        have hmul : (fun s' : D.Idx => ch.deriv lam (u s') * v s') =
            (∑ i : Fin ch.n, ch.deriv lam (c i) • D.uVec ch i) * v +
            (∑ i : Fin ch.n, c i • D.alphaLin (ch.aLift (ch.ordEmb lam) i)) * v := by
          funext s'
          have hs := congrFun hdu_exp s'
          simp only [Pi.add_apply, Pi.mul_apply] at hs ⊢
          rw [hs, add_mul]
        rw [hmul, map_add, hpart1, zero_add]
      rw [hW_split] at hW0
      -- Express RHS as `ch.ordStackMap (c ⊗ d) lam cOut`.
      have hstack : D.WLin ((∑ i : Fin ch.n, c i • D.alphaLin (ch.aLift (ch.ordEmb lam) i)) * v) cOut =
          ch.ordStackMap (fun ij => c ij.1 * d ij.2) lam cOut := by
        simp only [v, Finset.mul_sum, Finset.sum_mul, map_sum, Finset.sum_apply, Chart.ordStackMap,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        have hsm : (c i • D.alphaLin (ch.aLift (ch.ordEmb lam) i)) * (d j • D.vVec ch j) =
            (c i * d j) • (D.alphaLin (ch.aLift (ch.ordEmb lam) i) * D.betaLin (ch.b j)) := by
          funext s'; simp [vVec]; ring
        rw [hsm, map_smul, ← D.sliceMap_eq]
        rfl
      rw [← hstack]
      exact hW0
    rw [hker_bot] at hmem_ker
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, c i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hc (funext hall)
      funext j
      have h0 : c i₀ * d j = 0 := congrFun hmem_ker (i₀, j)
      exact (mul_eq_zero.mp h0).resolve_left hi₀
  · -- Route 2 (`BinaryInjective T ch.a`): binary support descent via `orthE_orthE`.
    by_cases hd : d = 0
    · exact Or.inr hd
    · left
      let x : B → F := ∑ j : Fin ch.m, d j • ch.b j
      have hx_ne : x ≠ 0 := by
        intro hx0
        exact hd (funext (Fintype.linearIndependent_iff.mp ch.hb_li d hx0))
      obtain ⟨b₀, hb₀⟩ : ∃ b₀ : B, x b₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hx_ne (funext hall)
      let kerX : Submodule K (Vec B) :=
        { carrier := { y | evalMaskF x y = 0 }
          zero_mem' := by simp [evalMaskF]
          add_mem' := fun {y₁ y₂} h1 h2 => by
            change evalMaskF x (y₁ + y₂) = 0
            have h1' : evalMaskF x y₁ = 0 := h1
            have h2' : evalMaskF x y₂ = 0 := h2
            simp only [evalMaskF, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
            change evalMaskF x y₁ + evalMaskF x y₂ = 0
            rw [h1', h2', add_zero]
          smul_mem' := fun r y hy => by
            change evalMaskF x (r • y) = 0
            have hy' : evalMaskF x y = 0 := hy
            simp only [evalMaskF, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
            change f2Hom F r * evalMaskF x y = 0
            rw [hy', mul_zero] }
      have he_not : Pi.single (M := fun _ => K) b₀ (1 : K) ∉ kerX := by
        intro hmem
        have h0 : ∑ b : B, f2Hom F (Pi.single (M := fun _ => K) b₀ (1 : K) b) * x b = 0 := hmem
        rw [Finset.sum_eq_single b₀] at h0
        · simp only [Pi.single_eq_same, f2Hom_one, one_mul] at h0; exact hb₀ h0
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro hnot; exact (hnot (Finset.mem_univ b₀)).elim
      rw [← orthE_orthE kerX] at he_not
      simp only [mem_orthE] at he_not
      push Not at he_not
      obtain ⟨y₀, hy₀_orth, hy₀_dot⟩ := he_not
      have hy₀_ne : y₀ ≠ 0 := by
        intro h0; rw [h0, dotE_zero_left] at hy₀_dot; exact hy₀_dot rfl
      have hbeta_x : D.betaLin x = ∑ j : Fin ch.m, d j • D.vVec ch j := by
        simp [x, map_sum, map_smul, vVec]
      have hbeta_supp : ∀ s' : D.Idx, D.betaLin x s' = 0 → D.betaLin (liftVec F y₀) s' = 0 := by
        intro s' hbx
        have hy_mem : (D.p s'.1).y ∈ kerX := hbx
        have hdot0 : dotE (D.p s'.1).y y₀ = 0 := hy₀_orth (D.p s'.1).y hy_mem
        change ∑ b : B, f2Hom F ((D.p s'.1).y b) * f2Hom F (y₀ b) = 0
        have hhom : (∑ b : B, f2Hom F ((D.p s'.1).y b) * f2Hom F (y₀ b)) =
            f2Hom F (dotE (D.p s'.1).y y₀) := by simp only [dotE, map_sum, map_mul]
        rw [hhom, hdot0, f2Hom_zero]
      have hkill₀ : (∑ i : Fin ch.n, c i • D.uVec ch i) * D.betaLin (liftVec F y₀) = 0 := by
        funext s'
        have hs := congrFun hkill s'
        rw [← hbeta_x] at hs
        simp only [Pi.mul_apply, Pi.zero_apply] at hs ⊢
        rcases mul_eq_zero.mp hs with hu0 | hbx0
        · rw [hu0, zero_mul]
        · rw [hbeta_supp s' hbx0, mul_zero]
      have hlin : ∑ i : Fin ch.n, c i • sliceMap T (ch.a i) (liftVec F y₀) = 0 := by
        calc
          ∑ i : Fin ch.n, c i • sliceMap T (ch.a i) (liftVec F y₀)
              = ∑ i : Fin ch.n, c i • D.WLin (D.uVec ch i * D.betaLin (liftVec F y₀)) := by
                simp_rw [uVec, D.sliceMap_eq]
          _ = D.WLin ((∑ i : Fin ch.n, c i • D.uVec ch i) * D.betaLin (liftVec F y₀)) := by
                rw [Finset.sum_mul, map_sum]
                apply Finset.sum_congr rfl; intro i _
                rw [← map_smul]; congr 1; funext s'; simp [mul_assoc]
          _ = 0 := by rw [hkill₀, map_zero]
      exact funext (Fintype.linearIndependent_iff.mp (hbin y₀ hy₀_ne) c hlin)

lemma uVec_linearIndependent (D : MPDecomp F T) (ch : Chart F T) :
    LinearIndependent F (D.uVec ch) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hm0 : 0 < ch.m := by have := ch.hm; omega
  let d : Fin ch.m → F := fun j => if j = ⟨0, hm0⟩ then 1 else 0
  have hd_ne : d ≠ 0 := fun h => by
    have h1 : d ⟨0, hm0⟩ = 0 := congrFun h ⟨0, hm0⟩
    simp [d] at h1
  have hkill : (∑ i : Fin ch.n, c i • D.uVec ch i) * (∑ j : Fin ch.m, d j • D.vVec ch j) = 0 := by
    rw [hc, zero_mul]
  have hc0 := (D.no_zero_divisors ch c d hkill).resolve_right hd_ne
  intro i; exact congrFun hc0 i

lemma vVec_linearIndependent (D : MPDecomp F T) (ch : Chart F T) :
    LinearIndependent F (D.vVec ch) := by
  rw [Fintype.linearIndependent_iff]
  intro d hd
  have hn0 : 0 < ch.n := by have := ch.hn; omega
  let c : Fin ch.n → F := fun i => if i = ⟨0, hn0⟩ then 1 else 0
  have hc_ne : c ≠ 0 := fun h => by
    have h1 : c ⟨0, hn0⟩ = 0 := congrFun h ⟨0, hn0⟩
    simp [c] at h1
  have hkill : (∑ i : Fin ch.n, c i • D.uVec ch i) * (∑ j : Fin ch.m, d j • D.vVec ch j) = 0 := by
    rw [hd, mul_zero]
  have hd0 := (D.no_zero_divisors ch c d hkill).resolve_left hc_ne
  intro j; exact congrFun hd0 j

lemma finrank_Usub (D : MPDecomp F T) (ch : Chart F T) :
    finrank F (D.Usub ch) = ch.n := by
  rw [Usub, finrank_span_eq_card (D.uVec_linearIndependent ch), Fintype.card_fin]

lemma finrank_Vsub (D : MPDecomp F T) (ch : Chart F T) :
    finrank F (D.Vsub ch) = ch.m := by
  rw [Vsub, finrank_span_eq_card (D.vVec_linearIndependent ch), Fintype.card_fin]

lemma mul_ne_zero_of_mem_U_V (D : MPDecomp F T) (ch : Chart F T)
    {u v : D.Idx → F} (hu : u ∈ D.Usub ch) (hu0 : u ≠ 0)
    (hv : v ∈ D.Vsub ch) (hv0 : v ≠ 0) : u * v ≠ 0 := by
  rw [Usub, Submodule.mem_span_range_iff_exists_fun] at hu
  rw [Vsub, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hu
  obtain ⟨d, rfl⟩ := hv
  intro hkill
  rcases D.no_zero_divisors ch c d hkill with rfl | rfl
  · exact hu0 (by simp)
  · exact hv0 (by simp)

/-- Active first-factor support `sU` and common active support `sUV`. -/
def sU (D : MPDecomp F T) (ch : Chart F T) : Finset D.Idx :=
  Finset.univ.filter fun s' => ∃ i : Fin ch.n, D.uVec ch i s' ≠ 0

def sUV (D : MPDecomp F T) (ch : Chart F T) : Finset D.Idx :=
  (D.sU ch).filter fun s' => ∃ j : Fin ch.m, D.vVec ch j s' ≠ 0

def projU (D : MPDecomp F T) (ch : Chart F T) : (D.Idx → F) →ₗ[F] (D.Idx → F) where
  toFun v s' := if s' ∈ D.sU ch then v s' else 0
  map_add' u v := by funext s'; by_cases hs : s' ∈ D.sU ch <;> simp [hs]
  map_smul' c v := by funext s'; by_cases hs : s' ∈ D.sU ch <;> simp [hs]

/-- Diagonal division by `L`, set to `0` where `L s' = 0`. -/
def divL {D : MPDecomp F T} (L w : D.Idx → F) : D.Idx → F :=
  fun s' => if L s' = 0 then 0 else w s' / L s'

lemma mem_Usub_eq_zero_off_sU (D : MPDecomp F T) (ch : Chart F T)
    {u : D.Idx → F} (hu : u ∈ D.Usub ch) {s' : D.Idx} (hs' : s' ∉ D.sU ch) :
    u s' = 0 := by
  rw [Usub, Submodule.mem_span_range_iff_exists_fun] at hu
  obtain ⟨c, rfl⟩ := hu
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero; intro i _
  have hi0 : D.uVec ch i s' = 0 := by
    by_contra hne
    exact hs' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hne⟩)
  simp [hi0]

lemma mul_projU_eq_mul (D : MPDecomp F T) (ch : Chart F T)
    {u : D.Idx → F} (hu : u ∈ D.Usub ch) (v : D.Idx → F) :
    u * D.projU ch v = u * v := by
  funext s'
  simp only [Pi.mul_apply, projU, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hs' : s' ∈ D.sU ch
  · simp [hs']
  · simp [hs', D.mem_Usub_eq_zero_off_sU ch hu hs']

lemma divL_mul_eq_of_supp (D : MPDecomp F T) (ch : Chart F T)
    {L w : D.Idx → F} (hL : ∀ s' ∈ D.sU ch, L s' ≠ 0)
    (hw : ∀ s' : D.Idx, s' ∉ D.sU ch → w s' = 0) :
    divL L w * L = w := by
  funext s'
  simp only [Pi.mul_apply, divL]
  by_cases hs' : s' ∈ D.sU ch
  · have hLs := hL s' hs'
    rw [ite_eq_right hLs, div_mul_cancel₀ _ hLs]
  · rw [hw s' hs']
    split_ifs <;> simp

lemma uLift_eq_zero_off_sU (D : MPDecomp F T) (ch : Chart F T)
    (η : Fin ch.w) (i : Fin ch.n) {s' : D.Idx} (hs' : s' ∉ D.sU ch) :
    D.alphaLin (ch.aLift η i) s' = 0 := by
  apply ch.hsuppLift (D.p s'.1).x
  · intro r
    by_contra hne
    exact hs' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hne⟩)

/-- `projU` is injective on `Vsub`. -/
lemma projU_inj_on_Vsub (D : MPDecomp F T) (ch : Chart F T)
    {v₁ v₂ : D.Idx → F} (hv₁ : v₁ ∈ D.Vsub ch) (hv₂ : v₂ ∈ D.Vsub ch)
    (heq : D.projU ch v₁ = D.projU ch v₂) : v₁ = v₂ := by
  by_contra hne
  have hsub : v₁ - v₂ ∈ D.Vsub ch := Submodule.sub_mem _ hv₁ hv₂
  have hsub_ne : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
  have hn0 : 0 < ch.n := by have := ch.hn; omega
  have hu0 : D.uVec ch ⟨0, hn0⟩ ∈ D.Usub ch := Submodule.subset_span ⟨⟨0, hn0⟩, rfl⟩
  have hu0_ne : D.uVec ch ⟨0, hn0⟩ ≠ 0 := (D.uVec_linearIndependent ch).ne_zero ⟨0, hn0⟩
  have h0 : D.uVec ch ⟨0, hn0⟩ * (v₁ - v₂) = 0 := by
    rw [← D.mul_projU_eq_mul ch hu0, map_sub, heq, sub_self, mul_zero]
  exact D.mul_ne_zero_of_mem_U_V ch hu0 hu0_ne hsub hsub_ne h0

/-- The set of coefficient vectors `c : Fin n → F` whose combination `∑ c_i u_i` is nonzero on
    every coordinate of `sU` is Zariski-open! -/
lemma zariskiOpen_nonzero_on_sU (D : MPDecomp F T) (ch : Chart F T) :
    ZariskiOpen { c : Fin ch.n → F | ∀ s' ∈ D.sU ch, (∑ i : Fin ch.n, c i • D.uVec ch i) s' ≠ 0 } := by
  have heq : { c : Fin ch.n → F | ∀ s' ∈ D.sU ch, (∑ i : Fin ch.n, c i • D.uVec ch i) s' ≠ 0 } =
      ⋂ s' ∈ D.sU ch, { c : Fin ch.n → F | ∑ i : Fin ch.n, c i * D.uVec ch i s' ≠ 0 } := by
    ext c; simp [Finset.sum_apply, smul_eq_mul]
  rw [heq]
  apply ZariskiOpen.iInter_finset
  intro s' hs'
  obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hs').2
  have hv_ne : (fun i : Fin ch.n => D.uVec ch i s') ≠ 0 := fun h => hi₀ (congrFun h i₀)
  exact ZariskiOpen.of_linear_ne_zero hv_ne

/-- Helper: `finrank F (u₁ V ⊔ u₂ V)` as the rank of an explicit polynomial-entry matrix in `(c₁, c₂)`. -/
def pairSpanMat (D : MPDecomp F T) (ch : Chart F T) :
    Matrix D.Idx (Fin ch.m ⊕ Fin ch.m) (MvPolynomial (Fin ch.n ⊕ Fin ch.n) F) :=
  fun s' col =>
    match col with
    | Sum.inl j => ∑ i : Fin ch.n, MvPolynomial.C (D.uVec ch i s' * D.vVec ch j s') *
        MvPolynomial.X (Sum.inl i)
    | Sum.inr j => ∑ i : Fin ch.n, MvPolynomial.C (D.uVec ch i s' * D.vVec ch j s') *
        MvPolynomial.X (Sum.inr i)

lemma pairSpanMat_range_eq (D : MPDecomp F T) (ch : Chart F T) (c₁ c₂ : Fin ch.n → F) :
    LinearMap.range ((D.pairSpanMat ch).map (MvPolynomial.eval (Sum.elim c₁ c₂))).mulVecLin =
      (D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c₁ i • D.uVec ch i)) ⊔
      (D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c₂ i • D.uVec ch i)) := by
  let u₁ := ∑ i : Fin ch.n, c₁ i • D.uVec ch i
  let u₂ := ∑ i : Fin ch.n, c₂ i • D.uVec ch i
  have hcol : ∀ (s' : D.Idx) (col : Fin ch.m ⊕ Fin ch.m),
      ((D.pairSpanMat ch).map (MvPolynomial.eval (Sum.elim c₁ c₂))) s' col =
      match col with
      | Sum.inl j => u₁ s' * D.vVec ch j s'
      | Sum.inr j => u₂ s' * D.vVec ch j s' := by
    intro s' col
    cases col with
    | inl j =>
      simp only [pairSpanMat, Matrix.map_apply, map_sum, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Sum.elim_inl, u₁, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; ring
    | inr j =>
      simp only [pairSpanMat, Matrix.map_apply, map_sum, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Sum.elim_inr, u₂, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; ring
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hsplit : ((D.pairSpanMat ch).map (MvPolynomial.eval (Sum.elim c₁ c₂))).mulVec x =
        diagMul u₁ (∑ j : Fin ch.m, x (Sum.inl j) • D.vVec ch j) +
        diagMul u₂ (∑ j : Fin ch.m, x (Sum.inr j) • D.vVec ch j) := by
      funext s'
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hcol, Pi.add_apply,
        diagMul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      congr 1 <;> (apply Finset.sum_congr rfl; intro j _; ring)
    change ((D.pairSpanMat ch).map (MvPolynomial.eval (Sum.elim c₁ c₂))).mulVec x ∈ _
    rw [hsplit]
    exact Submodule.add_mem_sup
      ⟨_, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), rfl⟩
      ⟨_, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), rfl⟩
  · refine sup_le ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      have hv' : v ∈ Submodule.span F (Set.range (D.vVec ch)) := hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv'
      obtain ⟨d, rfl⟩ := hv'
      refine ⟨Sum.elim d 0, ?_⟩
      funext s'
      change ((D.pairSpanMat ch).map (MvPolynomial.eval (Sum.elim c₁ c₂))).mulVec (Sum.elim d 0) s' = _
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hcol, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, diagMul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, u₁]
      apply Finset.sum_congr rfl; intro j _; ring
    · rintro _ ⟨v, hv, rfl⟩
      have hv' : v ∈ Submodule.span F (Set.range (D.vVec ch)) := hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv'
      obtain ⟨d, rfl⟩ := hv'
      refine ⟨Sum.elim 0 d, ?_⟩
      funext s'
      change ((D.pairSpanMat ch).map (MvPolynomial.eval (Sum.elim c₁ c₂))).mulVec (Sum.elim 0 d) s' = _
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hcol, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, diagMul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, u₂]
      apply Finset.sum_congr rfl; intro j _; ring

/-- Maximum pair growth `ρ = max_{u₁, u₂ ∈ U} (dim(u₁ V + u₂ V) - m)`. -/
def rhoMax (D : MPDecomp F T) (ch : Chart F T) : ℕ :=
  let S : Finset ℕ := (Finset.range (ch.m + 1)).filter fun r =>
    ∃ c₁ c₂ : Fin ch.n → F,
      ch.m + r ≤ finrank F
        ((D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c₁ i • D.uVec ch i)) ⊔
         (D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c₂ i • D.uVec ch i)) : Submodule F (D.Idx → F))
  if h : S.Nonempty then S.max' h else 0

lemma rhoMax_spec (D : MPDecomp F T) (ch : Chart F T) :
    (∃ c₁ c₂ : Fin ch.n → F,
      ch.m + D.rhoMax ch ≤ finrank F
        ((D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c₁ i • D.uVec ch i)) ⊔
         (D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c₂ i • D.uVec ch i)) : Submodule F (D.Idx → F))) ∧
    (∀ u₁ ∈ D.Usub ch, ∀ u₂ ∈ D.Usub ch,
      finrank F ((D.Vsub ch).map (diagMul u₁) ⊔ (D.Vsub ch).map (diagMul u₂) : Submodule F (D.Idx → F)) ≤
        ch.m + D.rhoMax ch) := by
  let S : Finset ℕ := (Finset.range (ch.m + 1)).filter fun r =>
    ∃ c₁ c₂ : Fin ch.n → F,
      ch.m + r ≤ finrank F
        ((D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c₁ i • D.uVec ch i)) ⊔
         (D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c₂ i • D.uVec ch i)) : Submodule F (D.Idx → F))
  have h0_mem : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
    have hn0 : 0 < ch.n := by have := ch.hn; omega
    refine ⟨fun i => if i = ⟨0, hn0⟩ then 1 else 0, 0, ?_⟩
    have h1 : (∑ i : Fin ch.n, (if i = ⟨0, hn0⟩ then (1 : F) else 0) • D.uVec ch i) =
        D.uVec ch ⟨0, hn0⟩ := by
      rw [Finset.sum_eq_single ⟨0, hn0⟩]
      · simp
      · intro i _ hi; simp [hi]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [h1, add_zero]
    have hinj : Function.Injective ((diagMul (D.uVec ch ⟨0, hn0⟩)).domRestrict (D.Vsub ch)) := by
      intro v₁ v₂ h
      apply Subtype.ext
      have hdiff : D.uVec ch ⟨0, hn0⟩ * (v₁.1 - v₂.1) = 0 := by
        change diagMul _ (v₁.1 - v₂.1) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr h
      by_contra hne
      exact D.mul_ne_zero_of_mem_U_V ch (Submodule.subset_span ⟨⟨0, hn0⟩, rfl⟩)
        ((D.uVec_linearIndependent ch).ne_zero ⟨0, hn0⟩)
        (Submodule.sub_mem _ v₁.2 v₂.2) (sub_ne_zero.mpr hne) hdiff
    have hrn := ((diagMul (D.uVec ch ⟨0, hn0⟩)).domRestrict (D.Vsub ch)).finrank_range_add_finrank_ker
    have hrange : LinearMap.range ((diagMul (D.uVec ch ⟨0, hn0⟩)).domRestrict (D.Vsub ch)) =
        (D.Vsub ch).map (diagMul (D.uVec ch ⟨0, hn0⟩)) := by ext y; simp [Submodule.mem_map]
    rw [hrange, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Vsub ch] at hrn
    exact hrn.symm.le.trans (Submodule.finrank_mono le_sup_left)
  have hSne : S.Nonempty := ⟨0, h0_mem⟩
  have hdef : D.rhoMax ch = S.max' hSne := dite_eq_left hSne
  rw [hdef]
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, ?_⟩
  intro u₁ hu₁ u₂ hu₂
  rw [Usub, Submodule.mem_span_range_iff_exists_fun] at hu₁ hu₂
  obtain ⟨c₁, rfl⟩ := hu₁
  obtain ⟨c₂, rfl⟩ := hu₂
  have hle2m : finrank F ((D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c₁ i • D.uVec ch i)) ⊔
      (D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c₂ i • D.uVec ch i)) : Submodule F (D.Idx → F)) ≤
      ch.m + ch.m := by
    have h1 := finrank_sup_le ((D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c₁ i • D.uVec ch i)))
      ((D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c₂ i • D.uVec ch i)))
    have ha : finrank F ((D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c₁ i • D.uVec ch i))) ≤ ch.m := by
      rw [← D.finrank_Vsub ch]; exact Submodule.finrank_map_le _ _
    have hb : finrank F ((D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c₂ i • D.uVec ch i))) ≤ ch.m := by
      rw [← D.finrank_Vsub ch]; exact Submodule.finrank_map_le _ _
    omega
  set d0 := finrank F ((D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c₁ i • D.uVec ch i)) ⊔
      (D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c₂ i • D.uVec ch i)) : Submodule F (D.Idx → F))
  by_cases hd0 : d0 ≤ ch.m
  · omega
  · have hmem : d0 - ch.m ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), c₁, c₂, by omega⟩
    have hle := Finset.le_max' S (d0 - ch.m) hmem
    omega

/-- The set of `(c₁, c₂)` where `u(c₁)` is nonzero on `sU` and `dim(u(c₁) V ⊔ u(c₂) V) = m + ρ`
    is Zariski-open in `(Fin n ⊕ Fin n) → F`. -/
lemma zariskiOpen_rhoMax (D : MPDecomp F T) (ch : Chart F T) :
    ZariskiOpen { cc : Fin ch.n ⊕ Fin ch.n → F |
      (∀ s' ∈ D.sU ch, (∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i) s' ≠ 0) ∧
      finrank F ((D.Vsub ch).map (diagMul (∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i)) ⊔
        (D.Vsub ch).map (diagMul (∑ i : Fin ch.n, cc (Sum.inr i) • D.uVec ch i)) :
          Submodule F (D.Idx → F)) = ch.m + D.rhoMax ch } := by
  -- 1. First factor nonzero on `sU`: pull back `zariskiOpen_nonzero_on_sU`.
  obtain ⟨P₁, hP₁, hsub₁⟩ := D.zariskiOpen_nonzero_on_sU ch
  let Q₁ : MvPolynomial (Fin ch.n ⊕ Fin ch.n) F := MvPolynomial.rename Sum.inl P₁
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro h0
    apply hP₁
    have h1 := congrArg (MvPolynomial.rename (Sum.elim id id)) h0
    simp only [Q₁, MvPolynomial.rename_rename, map_zero] at h1
    have hcomp : Sum.elim (id : Fin ch.n → Fin ch.n) id ∘ Sum.inl = id := rfl
    rwa [hcomp, MvPolynomial.rename_id] at h1
  have hZ₁ : ZariskiOpen { cc : Fin ch.n ⊕ Fin ch.n → F |
      ∀ s' ∈ D.sU ch, (∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i) s' ≠ 0 } := by
    refine ⟨Q₁, hQ₁_ne, fun cc hcc => ?_⟩
    apply hsub₁ (fun i => cc (Sum.inl i))
    have hev : MvPolynomial.eval cc Q₁ = MvPolynomial.eval (fun i => cc (Sum.inl i)) P₁ := by
      simp [Q₁, MvPolynomial.eval_rename, Function.comp_def]
    rwa [← hev]
  -- 2. Rank `≥ m + rhoMax` is Zariski-open by `of_matrix_rank_ge`.
  obtain ⟨c₁₀, c₂₀, hmax₀⟩ := (D.rhoMax_spec ch).1
  have hZ₂ := ZariskiOpen.of_matrix_rank_ge (D.pairSpanMat ch) (ch.m + D.rhoMax ch) ⟨Sum.elim c₁₀ c₂₀, by
    rw [D.pairSpanMat_range_eq ch c₁₀ c₂₀]; exact hmax₀⟩
  apply (hZ₁.inter hZ₂).mono
  intro cc ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  have hcc_eq : cc = Sum.elim (fun i => cc (Sum.inl i)) (fun i => cc (Sum.inr i)) := by
    funext x; cases x <;> rfl
  have hge : ch.m + D.rhoMax ch ≤ finrank F
      ((D.Vsub ch).map (diagMul (∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i)) ⊔
       (D.Vsub ch).map (diagMul (∑ i : Fin ch.n, cc (Sum.inr i) • D.uVec ch i)) :
         Submodule F (D.Idx → F)) := by
    rw [← D.pairSpanMat_range_eq ch, ← hcc_eq]
    exact h2
  have hle := (D.rhoMax_spec ch).2
    (∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (∑ i : Fin ch.n, cc (Sum.inr i) • D.uVec ch i)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  omega

/-- Lower bound `min (n - 1) m ≤ rhoMax` and upper bound `rhoMax ≤ min m q`. -/
lemma rhoMax_bounds [Infinite F] (D : MPDecomp F T) (ch : Chart F T) :
    min (ch.n - 1) ch.m ≤ D.rhoMax ch ∧
    D.rhoMax ch ≤ min ch.m (finrank F (D.UVsub ch) - ch.m) := by
  have hspec := D.rhoMax_spec ch
  refine ⟨?_, ?_⟩
  · -- Pick `r0 = min (n - 1) m` independent coordinate tests on `projU(Vsub)`.
    let r0 := min (ch.n - 1) ch.m
    let Vp : Submodule F (D.Idx → F) := (D.Vsub ch).map (D.projU ch)
    have hVp_dim : finrank F Vp = ch.m := by
      have hinj : Function.Injective ((D.projU ch).domRestrict (D.Vsub ch)) := fun v₁ v₂ h =>
        Subtype.ext (D.projU_inj_on_Vsub ch v₁.2 v₂.2 h)
      have hrn := ((D.projU ch).domRestrict (D.Vsub ch)).finrank_range_add_finrank_ker
      have hr : LinearMap.range ((D.projU ch).domRestrict (D.Vsub ch)) = Vp := by
        ext y; simp [Vp, Submodule.mem_map]
      rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Vsub ch] at hrn
      exact hrn
    obtain ⟨idx, hsurj⟩ := exists_surj_coords Vp r0 (by rw [hVp_dim]; exact min_le_right _ _)
    -- Every `idx t` lies in `sU` (otherwise `Vp` vanishes there, contradicting surjectivity).
    have hidx_sU : ∀ t : Fin r0, idx t ∈ D.sU ch := by
      intro t
      by_contra hnot
      obtain ⟨⟨w, hw⟩, hwt⟩ := hsurj (Pi.single t 1)
      obtain ⟨v, _, rfl⟩ := hw
      have h1 := congrFun hwt t
      simp only [projU, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same, hnot, ↓reduceIte] at h1
      exact zero_ne_one h1
    -- Find `0 ≠ h ∈ Usub` vanishing at `idx 0, ..., idx (r0 - 1)` (since `r0 < n`).
    let evU : (Fin ch.n → F) →ₗ[F] (Fin r0 → F) :=
      { toFun := fun c t => (∑ i : Fin ch.n, c i • D.uVec ch i) (idx t)
        map_add' := fun c₁ c₂ => by
          funext t; simp [Finset.sum_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          funext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply,
            Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring }
    have hker_ne : LinearMap.ker evU ≠ ⊥ := by
      intro hbot
      have hrn := evU.finrank_range_add_finrank_ker
      rw [hbot, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
      have hle : finrank F (LinearMap.range evU) ≤ r0 := by
        have := Submodule.finrank_le (LinearMap.range evU)
        rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
      have hn2 := ch.hn
      omega
    obtain ⟨c_h, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let h : D.Idx → F := ∑ i : Fin ch.n, c_h i • D.uVec ch i
    have hh_mem : h ∈ D.Usub ch :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hh_ne : h ≠ 0 := fun h0 =>
      hc_ne (funext (Fintype.linearIndependent_iff.mp (D.uVec_linearIndependent ch) c_h h0))
    have hh_zero : ∀ t : Fin r0, h (idx t) = 0 := fun t => congrFun hc_ker t
    -- Pick `L ∈ Usub` nonzero on all of `sU`.
    obtain ⟨c_L, hc_L⟩ := (D.zariskiOpen_nonzero_on_sU ch).nonempty
    let L : D.Idx → F := ∑ i : Fin ch.n, c_L i • D.uVec ch i
    have hL_mem : L ∈ D.Usub ch :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    -- Evaluation at `idx` kills `h V` and maps `L V` surjectively onto `Fin r0 → F`!
    let W : Submodule F (D.Idx → F) := (D.Vsub ch).map (diagMul h) ⊔ (D.Vsub ch).map (diagMul L)
    let evW : W →ₗ[F] (Fin r0 → F) :=
      { toFun := fun w t => w.1 (idx t)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hevW_surj : Function.Surjective evW := by
      intro y
      obtain ⟨⟨w, hw⟩, hwy⟩ := hsurj (fun t => y t / L (idx t))
      obtain ⟨v, hvV, rfl⟩ := hw
      refine ⟨⟨L * v, Submodule.mem_sup_right ⟨v, hvV, rfl⟩⟩, ?_⟩
      funext t
      have hLt : L (idx t) ≠ 0 := hc_L (idx t) (hidx_sU t)
      have hvt : v (idx t) = y t / L (idx t) := by
        have := congrFun hwy t
        simpa [projU, hidx_sU t] using this
      change L (idx t) * v (idx t) = y t
      rw [hvt, mul_div_cancel₀ _ hLt]
    have hkerW_ge : ch.m ≤ finrank F (LinearMap.ker evW) := by
      let emb : D.Vsub ch →ₗ[F] LinearMap.ker evW :=
        { toFun := fun v =>
            ⟨⟨h * v.1, Submodule.mem_sup_left ⟨v.1, v.2, rfl⟩⟩, by
              rw [LinearMap.mem_ker]; funext t; change h (idx t) * v.1 (idx t) = 0
              rw [hh_zero t, zero_mul]⟩
          map_add' := fun v₁ v₂ => by
            apply Subtype.ext; apply Subtype.ext; funext s'; simp [mul_add]
          map_smul' := fun r v => by
            apply Subtype.ext; apply Subtype.ext; funext s'; simp [mul_left_comm] }
      have hemb_inj : Function.Injective emb := by
        intro v₁ v₂ hEq
        apply Subtype.ext
        have hdiff : h * (v₁.1 - v₂.1) = 0 := by
          rw [mul_sub]
          exact sub_eq_zero.mpr (congrArg (fun z : LinearMap.ker evW => z.1.1) hEq)
        by_contra hne
        exact D.mul_ne_zero_of_mem_U_V ch hh_mem hh_ne
          (Submodule.sub_mem _ v₁.2 v₂.2) (sub_ne_zero.mpr hne) hdiff
      have heq := (LinearEquiv.ofInjective emb hemb_inj).finrank_eq
      have hle := Submodule.finrank_le (LinearMap.range emb)
      rw [D.finrank_Vsub ch] at heq
      omega
    have hrn := evW.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hevW_surj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    have hW_le : finrank F W ≤ ch.m + D.rhoMax ch := hspec.2 h hh_mem L hL_mem
    omega
  · obtain ⟨c₁, c₂, hmax⟩ := hspec.1
    let u₁ := ∑ i : Fin ch.n, c₁ i • D.uVec ch i
    let u₂ := ∑ i : Fin ch.n, c₂ i • D.uVec ch i
    have hmax' : ch.m + D.rhoMax ch ≤
        finrank F ((D.Vsub ch).map (diagMul u₁) ⊔ (D.Vsub ch).map (diagMul u₂) :
          Submodule F (D.Idx → F)) := hmax
    have hu₁ : u₁ ∈ D.Usub ch :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hu₂ : u₂ ∈ D.Usub ch :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hsub_UV : (D.Vsub ch).map (diagMul u₁) ⊔ (D.Vsub ch).map (diagMul u₂) ≤ D.UVsub ch := by
      refine sup_le ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩; exact D.mul_mem_UVsub ch hu₁ hv
      · rintro _ ⟨v, hv, rfl⟩; exact D.mul_mem_UVsub ch hu₂ hv
    have hle_UV := Submodule.finrank_mono hsub_UV
    have hle_2m : finrank F ((D.Vsub ch).map (diagMul u₁) ⊔ (D.Vsub ch).map (diagMul u₂) :
        Submodule F (D.Idx → F)) ≤ ch.m + ch.m := by
      have h1 := finrank_sup_le ((D.Vsub ch).map (diagMul u₁)) ((D.Vsub ch).map (diagMul u₂))
      have ha : finrank F ((D.Vsub ch).map (diagMul u₁)) ≤ ch.m := by
        rw [← D.finrank_Vsub ch]; exact Submodule.finrank_map_le _ _
      have hb : finrank F ((D.Vsub ch).map (diagMul u₂)) ≤ ch.m := by
        rw [← D.finrank_Vsub ch]; exact Submodule.finrank_map_le _ _
      omega
    exact le_min (by omega) (by omega)

/-- **§2 Frame Setup**: given any invertible basis change `C : Matrix (Fin n) (Fin n) F` of `U`
    such that `L = uBase 0` is nonzero on all of `sU`, build `J = L V`, `S_r = uBase (r+1) / L`,
    `F_r : J → H/J`, and establish ALL §2 inequalities (growth, rank surplus `h`, balanced jet bound,
    skew/kernel bounds, and `k = 1, 2` specializations). -/
structure Frame (D : MPDecomp F T) (ch : Chart F T) where
  C : Matrix (Fin ch.n) (Fin ch.n) F
  hC : IsUnit C
  hL_nz : ∀ s' ∈ D.sU ch, (∑ i : Fin ch.n, C ⟨0, by have := ch.hn; omega⟩ i • D.uVec ch i) s' ≠ 0

namespace Frame
variable {D : MPDecomp F T} {ch : Chart F T}

def uBase (fr : Frame D ch) (r : Fin ch.n) : D.Idx → F :=
  ∑ i : Fin ch.n, fr.C r i • D.uVec ch i

def L (fr : Frame D ch) : D.Idx → F := fr.uBase ⟨0, by have := ch.hn; omega⟩

lemma uBase_mem_Usub (fr : Frame D ch) (r : Fin ch.n) : fr.uBase r ∈ D.Usub ch :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma uBase_linearIndependent (fr : Frame D ch) : LinearIndependent F fr.uBase := by
  rw [Fintype.linearIndependent_iff]
  intro d hd
  have hsum : ∑ i : Fin ch.n, (∑ r : Fin ch.n, d r * fr.C r i) • D.uVec ch i = 0 := by
    rw [← hd]
    simp only [uBase, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hc := Fintype.linearIndependent_iff.mp (D.uVec_linearIndependent ch) _ hsum
  have hCT : IsUnit fr.Cᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp fr.hC)
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hCT
  have hmul : fr.Cᵀ.mulVec d = 0 := by
    funext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using hc i
  have hd0 : d = 0 := hinj (by rw [Matrix.mulVec_zero]; exact hmul)
  intro r; exact congrFun hd0 r

lemma span_uBase (fr : Frame D ch) : Submodule.span F (Set.range fr.uBase) = D.Usub ch := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact fr.uBase_mem_Usub r
  · rw [finrank_span_eq_card fr.uBase_linearIndependent, Fintype.card_fin, D.finrank_Usub ch]

def Jsub (fr : Frame D ch) : Submodule F (D.Idx → F) := (D.Vsub ch).map (diagMul fr.L)

lemma Jsub_le_UVsub (fr : Frame D ch) : fr.Jsub ≤ D.UVsub ch := by
  rintro _ ⟨v, hv, rfl⟩
  exact D.mul_mem_UVsub ch (fr.uBase_mem_Usub _) hv

lemma Jsub_le_Hker (fr : Frame D ch) : fr.Jsub ≤ D.Hker :=
  fr.Jsub_le_UVsub.trans (D.UVsub_le_Hker ch)

lemma finrank_Jsub (fr : Frame D ch) : finrank F fr.Jsub = ch.m := by
  have hL_ne : fr.L ≠ 0 := by
    change fr.uBase ⟨0, by have := ch.hn; omega⟩ ≠ 0
    exact fr.uBase_linearIndependent.ne_zero ⟨0, by have := ch.hn; omega⟩
  have hinj : Function.Injective ((diagMul fr.L).domRestrict (D.Vsub ch)) := by
    intro v₁ v₂ h
    apply Subtype.ext
    have hdiff : fr.L * (v₁.1 - v₂.1) = 0 := by
      change diagMul fr.L (v₁.1 - v₂.1) = 0
      rw [map_sub]; exact sub_eq_zero.mpr h
    by_contra hne
    exact D.mul_ne_zero_of_mem_U_V ch (fr.uBase_mem_Usub _) hL_ne
      (Submodule.sub_mem _ v₁.2 v₂.2) (sub_ne_zero.mpr hne) hdiff
  have hrn := ((diagMul fr.L).domRestrict (D.Vsub ch)).finrank_range_add_finrank_ker
  have hr : LinearMap.range ((diagMul fr.L).domRestrict (D.Vsub ch)) = fr.Jsub := by
    ext y; simp [Jsub, Submodule.mem_map]
  rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Vsub ch] at hrn
  exact hrn

def SWord (fr : Frame D ch) (r : Fin (ch.n - 1)) : D.Idx → F :=
  divL fr.L (fr.uBase ⟨r.1 + 1, by omega⟩)

lemma SWord_mul_L (fr : Frame D ch) (r : Fin (ch.n - 1)) :
    fr.SWord r * fr.L = fr.uBase ⟨r.1 + 1, by omega⟩ :=
  D.divL_mul_eq_of_supp ch fr.hL_nz (fun _ hs' => D.mem_Usub_eq_zero_off_sU ch (fr.uBase_mem_Usub _) hs')

def JinH (fr : Frame D ch) : Submodule F D.Hker := fr.Jsub.comap D.Hker.subtype

abbrev Dquot (fr : Frame D ch) := D.Hker ⧸ fr.JinH

lemma finrank_Dquot_le (fr : Frame D ch) :
    finrank F fr.Dquot + ch.d + ch.m ≤ D.s.card := by
  have h1 := Submodule.finrank_quotient_add_finrank fr.JinH
  have hJinH : finrank F fr.JinH = ch.m := by
    have hmap : fr.JinH.map D.Hker.subtype = fr.Jsub :=
      Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact fr.Jsub_le_Hker)
    have heq := (Submodule.equivMapOfInjective D.Hker.subtype Subtype.val_injective fr.JinH).finrank_eq
    rw [hmap, fr.finrank_Jsub] at heq
    exact heq
  have hrnW := D.WLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrnW
  have hd_le : ch.d ≤ finrank F (LinearMap.range D.WLin) :=
    ch.hd.trans D.finrank_outputSpan_le_range_WLin
  change finrank F fr.Dquot + finrank F fr.JinH = finrank F D.Hker at h1
  change finrank F (LinearMap.range D.WLin) + finrank F D.Hker = D.s.card at hrnW
  omega

/-- Displacement maps `F_r : J → H/J`, `x ↦ [S_r x] mod J`. -/
def Fmap (fr : Frame D ch) (r : Fin (ch.n - 1)) : fr.Jsub →ₗ[F] fr.Dquot where
  toFun v := fr.JinH.mkQ ⟨diagMul (fr.SWord r) v.1, by
    obtain ⟨w, hwV, hvw⟩ := v.2
    rw [← hvw]
    have hmul : diagMul (fr.SWord r) (diagMul fr.L w) = fr.uBase ⟨r.1 + 1, by omega⟩ * w := by
      funext s'
      have hSL := congrFun (fr.SWord_mul_L r) s'
      simp only [diagMul_apply, Pi.mul_apply] at hSL ⊢
      rw [← mul_assoc, hSL]
    rw [hmul]
    exact D.UVsub_le_Hker ch (D.mul_mem_UVsub ch (fr.uBase_mem_Usub _) hwV)⟩
  map_add' v₁ v₂ := by
    rw [← map_add]; congr 1; apply Subtype.ext; simp [map_add]
  map_smul' c v := by
    rw [← map_smul]; congr 1; apply Subtype.ext; simp [map_smul]

/-- `⨆ r, range (Fmap r)` has dimension `q = dim(UV) - m`. -/
lemma finrank_sup_range_Fmap (fr : Frame D ch) :
    finrank F (⨆ r : Fin (ch.n - 1), LinearMap.range (fr.Fmap r) : Submodule F fr.Dquot) + ch.m =
      finrank F (D.UVsub ch) := by
  let UVinH : Submodule F D.Hker := (D.UVsub ch).comap D.Hker.subtype
  have hUVinH_dim : finrank F UVinH = finrank F (D.UVsub ch) := by
    have hmap : UVinH.map D.Hker.subtype = D.UVsub ch :=
      Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact D.UVsub_le_Hker ch)
    have heq := (Submodule.equivMapOfInjective D.Hker.subtype Subtype.val_injective UVinH).finrank_eq
    rwa [hmap] at heq
  have hJinH_le : fr.JinH ≤ UVinH := fun x hx => fr.Jsub_le_UVsub hx
  have hJinH_dim : finrank F fr.JinH = ch.m := by
    have hmap : fr.JinH.map D.Hker.subtype = fr.Jsub :=
      Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact fr.Jsub_le_Hker)
    have heq := (Submodule.equivMapOfInjective D.Hker.subtype Subtype.val_injective fr.JinH).finrank_eq
    rw [hmap, fr.finrank_Jsub] at heq
    exact heq
  have hsup_eq : (⨆ r : Fin (ch.n - 1), LinearMap.range (fr.Fmap r) : Submodule F fr.Dquot) =
      UVinH.map fr.JinH.mkQ := by
    apply le_antisymm
    · apply iSup_le; intro r
      rintro _ ⟨⟨x, hxJ⟩, rfl⟩
      obtain ⟨w, hwV, rfl⟩ := hxJ
      refine ⟨⟨fr.SWord r * (fr.L * w), ?_⟩, ?_, rfl⟩
      · have hmul : fr.SWord r * (fr.L * w) = fr.uBase ⟨r.1 + 1, by omega⟩ * w := by
          rw [← mul_assoc, fr.SWord_mul_L]
        rw [hmul]
        exact D.UVsub_le_Hker ch (D.mul_mem_UVsub ch (fr.uBase_mem_Usub _) hwV)
      · change fr.SWord r * (fr.L * w) ∈ D.UVsub ch
        rw [← mul_assoc, fr.SWord_mul_L]
        exact D.mul_mem_UVsub ch (fr.uBase_mem_Usub _) hwV
    · rintro _ ⟨⟨x, hxH⟩, hxUV, rfl⟩
      -- Expand `x ∈ UVsub` using the basis `fr.uBase` of `Usub`!
      have hx_span : x ∈ ⨆ t : Fin ch.n, (D.Vsub ch).map (diagMul (fr.uBase t)) := by
        have hle : D.UVsub ch ≤ ⨆ t : Fin ch.n, (D.Vsub ch).map (diagMul (fr.uBase t)) := by
          apply iSup_le; intro i
          rintro _ ⟨v, hvV, rfl⟩
          have hu_mem : D.uVec ch i ∈ Submodule.span F (Set.range fr.uBase) := by
            rw [fr.span_uBase]; exact Submodule.subset_span ⟨i, rfl⟩
          rw [Submodule.mem_span_range_iff_exists_fun] at hu_mem
          obtain ⟨α, hα⟩ := hu_mem
          have hmul : diagMul (D.uVec ch i) v = ∑ t : Fin ch.n, α t • diagMul (fr.uBase t) v := by
            rw [← hα]; funext s'; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
          rw [hmul]
          exact Submodule.sum_mem _ fun t _ =>
            Submodule.smul_mem _ _ (le_iSup (fun s => (D.Vsub ch).map (diagMul (fr.uBase s))) t
              ⟨v, hvV, rfl⟩)
        exact hle hxUV
      -- Express `x = ∑ t : Fin n, uBase t * w t` with `w t ∈ Vsub`.
      have hrange_eq : (⨆ t : Fin ch.n, (D.Vsub ch).map (diagMul (fr.uBase t)) : Submodule F (D.Idx → F)) =
          LinearMap.range
            ({ toFun := fun (ws : Fin ch.n → D.Vsub ch) => ∑ t : Fin ch.n, fr.uBase t * (ws t).1
               map_add' := fun w₁ w₂ => by funext s'; simp [Finset.sum_apply, mul_add, Finset.sum_add_distrib]
               map_smul' := fun c ws => by
                 funext s'; simp only [Pi.smul_apply, SetLike.val_smul, Finset.sum_apply,
                   smul_eq_mul, RingHom.id_apply, Finset.mul_sum, Pi.mul_apply]
                 apply Finset.sum_congr rfl; intro t _; ring } :
              (Fin ch.n → D.Vsub ch) →ₗ[F] (D.Idx → F)) := by
        apply le_antisymm
        · apply iSup_le; intro t
          rintro _ ⟨v, hv, rfl⟩
          refine ⟨Pi.single (M := fun _ => D.Vsub ch) t ⟨v, hv⟩, ?_⟩
          change ∑ s : Fin ch.n, fr.uBase s * (Pi.single (M := fun _ => D.Vsub ch) t ⟨v, hv⟩ s).1 =
            fr.uBase t * v
          rw [Finset.sum_eq_single t]
          · simp
          · intro s _ hst; simp [hst]
          · intro hnot; exact (hnot (Finset.mem_univ t)).elim
        · rintro _ ⟨ws, rfl⟩
          change ∑ t : Fin ch.n, fr.uBase t * (ws t).1 ∈ _
          exact Submodule.sum_mem _ fun t _ =>
            le_iSup (fun s => (D.Vsub ch).map (diagMul (fr.uBase s))) t ⟨(ws t).1, (ws t).2, rfl⟩
      rw [hrange_eq] at hx_span
      obtain ⟨ws, hws⟩ := hx_span
      have hsplit : fr.JinH.mkQ ⟨x, hxH⟩ =
          ∑ r : Fin (ch.n - 1), fr.Fmap r ⟨fr.L * (ws ⟨r.1 + 1, by omega⟩).1,
            ⟨(ws ⟨r.1 + 1, by omega⟩).1, (ws ⟨r.1 + 1, by omega⟩).2, rfl⟩⟩ := by
        have hdiff : (⟨x, hxH⟩ : D.Hker) -
            ∑ r : Fin (ch.n - 1), ⟨fr.SWord r * (fr.L * (ws ⟨r.1 + 1, by omega⟩).1),
              by
                rw [← mul_assoc, fr.SWord_mul_L]
                exact D.UVsub_le_Hker ch (D.mul_mem_UVsub ch (fr.uBase_mem_Usub _)
                  (ws ⟨r.1 + 1, by omega⟩).2)⟩ ∈ fr.JinH := by
          change ((⟨x, hxH⟩ : D.Hker) -
            ∑ r : Fin (ch.n - 1), (⟨fr.SWord r * (fr.L * (ws ⟨r.1 + 1, by omega⟩).1), _⟩ : D.Hker)).1 ∈ fr.Jsub
          simp only [Submodule.coe_sub, Submodule.coe_sum]
          have hsum_eq : (∑ r : Fin (ch.n - 1), fr.SWord r * (fr.L * (ws ⟨r.1 + 1, by omega⟩).1)) =
              ∑ r : Fin (ch.n - 1), fr.uBase ⟨r.1 + 1, by omega⟩ * (ws ⟨r.1 + 1, by omega⟩).1 := by
            apply Finset.sum_congr rfl; intro r _
            rw [← mul_assoc, fr.SWord_mul_L]
          have hws' : ∑ t : Fin ch.n, fr.uBase t * (ws t).1 = x := hws
          rw [hsum_eq, ← hws', fin_sum_split_zero (by have := ch.hn; omega) (fun t => fr.uBase t * (ws t).1),
            add_sub_cancel_right]
          exact ⟨(ws ⟨0, by have := ch.hn; omega⟩).1, (ws ⟨0, by have := ch.hn; omega⟩).2, rfl⟩
        have hmk0 : fr.JinH.mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero fr.JinH).mpr hdiff
        rw [map_sub, map_sum, sub_eq_zero] at hmk0
        exact hmk0
      rw [hsplit]
      exact Submodule.sum_mem _ fun r _ =>
        le_iSup (fun s : Fin (ch.n - 1) => LinearMap.range (fr.Fmap s)) r ⟨_, rfl⟩
  rw [hsup_eq]
  have hadd := finrank_map_mkQ_add hJinH_le
  rw [hJinH_dim, hUVinH_dim] at hadd
  exact hadd

/-- Growth lower bound `n - 1 ≤ q` and upper bounds `q ≤ (n - 1) * m`, `q ≤ finrank F Dquot`. -/
lemma q_bounds (fr : Frame D ch) :
    let q := finrank F (D.UVsub ch) - ch.m
    ch.n - 1 ≤ q ∧ q ≤ min ((ch.n - 1) * ch.m) (finrank F fr.Dquot) := by
  intro q
  have hq_add := fr.finrank_sup_range_Fmap
  have hq_eq : q = finrank F (⨆ r : Fin (ch.n - 1), LinearMap.range (fr.Fmap r) : Submodule F fr.Dquot) := by
    omega
  refine ⟨?_, le_min ?_ ?_⟩
  · -- Apply `growth_lemma` to `fr.Jsub` and `fr.SWord`!
    have hJne : fr.Jsub ≠ ⊥ := by
      intro hbot
      have h := fr.finrank_Jsub
      rw [hbot, finrank_bot] at h
      have := ch.hm; omega
    have hmult : ∀ v ∈ fr.Jsub, v ≠ 0 →
        ∀ (c₀ : F) (c : Fin (ch.n - 1) → F),
          diagMul (c₀ • (fun _ => (1 : F)) + ∑ r : Fin (ch.n - 1), c r • fr.SWord r) v = 0 →
          c₀ = 0 ∧ ∀ r : Fin (ch.n - 1), c r = 0 := by
      intro v hvJ hv0 c₀ c hkill
      obtain ⟨w, hwV, rfl⟩ := hvJ
      have hw0 : w ≠ 0 := fun h => hv0 (by rw [h, map_zero])
      have hmul_eq : diagMul (c₀ • (fun _ => (1 : F)) + ∑ r : Fin (ch.n - 1), c r • fr.SWord r) (diagMul fr.L w) =
          (c₀ • fr.L + ∑ r : Fin (ch.n - 1), c r • fr.uBase ⟨r.1 + 1, by omega⟩) * w := by
        funext s'
        simp only [diagMul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          Pi.mul_apply, mul_one, add_mul, Finset.sum_mul]
        congr 1
        · ring
        · apply Finset.sum_congr rfl; intro r _
          have hSL := congrFun (fr.SWord_mul_L r) s'
          simp only [Pi.mul_apply] at hSL
          calc
            c r * fr.SWord r s' * (fr.L s' * w s') = c r * (fr.SWord r s' * fr.L s') * w s' := by ring
            _ = c r * fr.uBase ⟨r.1 + 1, by omega⟩ s' * w s' := by rw [hSL]
      rw [hmul_eq] at hkill
      let uComb : D.Idx → F := c₀ • fr.L + ∑ r : Fin (ch.n - 1), c r • fr.uBase ⟨r.1 + 1, by omega⟩
      have huComb_mem : uComb ∈ D.Usub ch :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ (fr.uBase_mem_Usub _))
          (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (fr.uBase_mem_Usub _))
      have huComb0 : uComb = 0 := by
        by_contra hne
        exact D.mul_ne_zero_of_mem_U_V ch huComb_mem hne hwV hw0 hkill
      let coef : Fin ch.n → F := fun t =>
        if h0 : t.1 = 0 then c₀ else c ⟨t.1 - 1, by omega⟩
      have hcomb_eq : ∑ t : Fin ch.n, coef t • fr.uBase t = uComb := by
        rw [fin_sum_split_zero (by have := ch.hn; omega) (fun t => coef t • fr.uBase t)]
        change coef ⟨0, _⟩ • fr.uBase ⟨0, _⟩ + _ = c₀ • fr.L + _
        simp only [coef, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, L]
      have hcoef0 := Fintype.linearIndependent_iff.mp fr.uBase_linearIndependent coef
        (hcomb_eq.trans huComb0)
      refine ⟨?_, fun r => ?_⟩
      · simpa [coef] using hcoef0 ⟨0, by have := ch.hn; omega⟩
      · have hr := hcoef0 ⟨r.1 + 1, by omega⟩
        simpa [coef] using hr
    have hgr := growth_lemma fr.SWord hJne hmult
    have hle_UV : (fr.Jsub ⊔ ⨆ r : Fin (ch.n - 1), fr.Jsub.map (diagMul (fr.SWord r))) ≤ D.UVsub ch := by
      refine sup_le fr.Jsub_le_UVsub (iSup_le fun r => ?_)
      rintro _ ⟨_, ⟨w, hwV, rfl⟩, rfl⟩
      have hmul : diagMul (fr.SWord r) (diagMul fr.L w) = fr.uBase ⟨r.1 + 1, by omega⟩ * w := by
        funext s'; have hSL := congrFun (fr.SWord_mul_L r) s'
        simp only [diagMul_apply, Pi.mul_apply] at hSL ⊢; rw [← mul_assoc, hSL]
      rw [hmul]; exact D.mul_mem_UVsub ch (fr.uBase_mem_Usub _) hwV
    have hmono := Submodule.finrank_mono hle_UV
    rw [fr.finrank_Jsub] at hgr
    omega
  · rw [hq_eq]
    calc
      finrank F (⨆ r : Fin (ch.n - 1), LinearMap.range (fr.Fmap r) : Submodule F fr.Dquot)
          ≤ ∑ r : Fin (ch.n - 1), finrank F (LinearMap.range (fr.Fmap r)) := finrank_iSup_le_sum _
      _ ≤ ∑ _r : Fin (ch.n - 1), ch.m := Finset.sum_le_sum fun r _ => by
            have hrn := (fr.Fmap r).finrank_range_add_finrank_ker
            rw [fr.finrank_Jsub] at hrn; omega
      _ = (ch.n - 1) * ch.m := by simp
  · rw [hq_eq]
    exact Submodule.finrank_le _

/-- Linear map `Ψ : (Fin (n - 1) → Dquot) →ₗ[F] (C → F)` sending `(x_r) ↦ ∑_r W(S_r x_r)`.
    Well-defined on `H / J` and kills `range (skewMap Fmap)` in char 2! -/
def skewAnnMap (fr : Frame D ch) : (Fin (ch.n - 1) → fr.Dquot) →ₗ[F] (C → F) := by
  let single : Fin (ch.n - 1) → fr.Dquot →ₗ[F] (C → F) := fun r =>
    fr.JinH.liftQ ((D.WLin.comp (diagMul (fr.SWord r))).comp D.Hker.subtype) (by
      intro x hxJ
      rw [LinearMap.mem_ker]
      obtain ⟨w, hwV, hxw⟩ := hxJ
      have hxw' : fr.L * w = x.1 := hxw
      change D.WLin (fr.SWord r * x.1) = 0
      rw [← hxw']
      have hmul : fr.SWord r * (fr.L * w) = fr.uBase ⟨r.1 + 1, by omega⟩ * w := by
        rw [← mul_assoc, fr.SWord_mul_L]
      rw [hmul]
      exact D.UVsub_le_Hker ch (D.mul_mem_UVsub ch (fr.uBase_mem_Usub _) hwV))
  exact
    { toFun := fun xs => ∑ r : Fin (ch.n - 1), single r (xs r)
      map_add' := fun x₁ x₂ => by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun c xs => by simp [map_smul, Finset.smul_sum] }

lemma skewAnnMap_apply_mkQ (fr : Frame D ch) (xs : Fin (ch.n - 1) → D.Hker) :
    fr.skewAnnMap (fun r => fr.JinH.mkQ (xs r)) =
      ∑ r : Fin (ch.n - 1), D.WLin (fr.SWord r * (xs r).1) := rfl

lemma skewAnnMap_kills_skew (fr : Frame D ch) (v : AltIdx (ch.n - 1) → fr.Jsub) :
    fr.skewAnnMap (skewMap fr.Fmap v) = 0 := by
  have hmk : ∀ r : Fin (ch.n - 1),
      skewMap fr.Fmap v r = fr.JinH.mkQ
        ⟨∑ p : AltIdx (ch.n - 1),
          if p.1.1 = r then fr.SWord p.1.2 * (v p).1
          else if p.1.2 = r then fr.SWord p.1.1 * (v p).1
          else 0, by
          apply Submodule.sum_mem D.Hker; intro p _
          split_ifs
          · obtain ⟨w, hwV, hvw⟩ := (v p).2
            have hvw' : fr.L * w = (v p).1 := hvw
            rw [← hvw', ← mul_assoc, fr.SWord_mul_L]
            exact D.UVsub_le_Hker ch (D.mul_mem_UVsub ch (fr.uBase_mem_Usub _) hwV)
          · obtain ⟨w, hwV, hvw⟩ := (v p).2
            have hvw' : fr.L * w = (v p).1 := hvw
            rw [← hvw', ← mul_assoc, fr.SWord_mul_L]
            exact D.UVsub_le_Hker ch (D.mul_mem_UVsub ch (fr.uBase_mem_Usub _) hwV)
          · exact Submodule.zero_mem _⟩ := by
    intro r
    let term : AltIdx (ch.n - 1) → D.Hker := fun p =>
      ⟨if p.1.1 = r then fr.SWord p.1.2 * (v p).1
       else if p.1.2 = r then fr.SWord p.1.1 * (v p).1
       else 0, by
        split_ifs
        · obtain ⟨w, hwV, hvw⟩ := (v p).2; have hvw' : fr.L * w = (v p).1 := hvw
          rw [← hvw', ← mul_assoc, fr.SWord_mul_L]
          exact D.UVsub_le_Hker ch (D.mul_mem_UVsub ch (fr.uBase_mem_Usub _) hwV)
        · obtain ⟨w, hwV, hvw⟩ := (v p).2; have hvw' : fr.L * w = (v p).1 := hvw
          rw [← hvw', ← mul_assoc, fr.SWord_mul_L]
          exact D.UVsub_le_Hker ch (D.mul_mem_UVsub ch (fr.uBase_mem_Usub _) hwV)
        · exact Submodule.zero_mem _⟩
    have hsum_eq : (∑ p : AltIdx (ch.n - 1),
        if p.1.1 = r then fr.Fmap p.1.2 (v p) else if p.1.2 = r then fr.Fmap p.1.1 (v p) else 0) =
        ∑ p : AltIdx (ch.n - 1), fr.JinH.mkQ (term p) := by
      apply Finset.sum_congr rfl; intro p _
      by_cases h1 : p.1.1 = r
      · simp only [h1, ↓reduceIte]
        exact congrArg fr.JinH.mkQ (Subtype.ext (by simp [term, h1]; rfl))
      · by_cases h2 : p.1.2 = r
        · simp only [h1, h2, ↓reduceIte]
          exact congrArg fr.JinH.mkQ (Subtype.ext (by simp [term, h1, h2]; rfl))
        · simp only [h1, h2, ↓reduceIte]
          have h0 : term p = 0 := Subtype.ext (by simp [term, h1, h2])
          rw [h0, map_zero]
    change (∑ p : AltIdx (ch.n - 1),
      if p.1.1 = r then fr.Fmap p.1.2 (v p) else if p.1.2 = r then fr.Fmap p.1.1 (v p) else 0) = _
    rw [hsum_eq, ← map_sum]
    congr 1; apply Subtype.ext; simp [term]
  have hfun : skewMap fr.Fmap v = fun r => fr.JinH.mkQ _ := funext hmk
  rw [hfun, fr.skewAnnMap_apply_mkQ]
  simp only [Finset.mul_sum, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro p _
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1.1)]
  have hmem2 : p.1.2 ∈ Finset.univ.erase p.1.1 :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem2]
  have hrest : (∑ r ∈ (Finset.univ.erase p.1.1).erase p.1.2,
      D.WLin (fr.SWord r * if p.1.1 = r then fr.SWord p.1.2 * (v p).1
        else if p.1.2 = r then fr.SWord p.1.1 * (v p).1 else 0)) = 0 := by
    apply Finset.sum_eq_zero; intro r hr
    have h2 : r ≠ p.1.2 := (Finset.mem_erase.mp hr).1
    have h1 : r ≠ p.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp [h1.symm, h2.symm]
  rw [hrest, add_zero, ite_eq_left rfl, ite_eq_right hne, ite_eq_left rfl, ← map_add]
  have h0 : fr.SWord p.1.1 * (fr.SWord p.1.2 * (v p).1) +
      fr.SWord p.1.2 * (fr.SWord p.1.1 * (v p).1) = 0 := by
    have hcomm : fr.SWord p.1.2 * (fr.SWord p.1.1 * (v p).1) =
        fr.SWord p.1.1 * (fr.SWord p.1.2 * (v p).1) := by funext s'; simp [mul_left_comm]
    rw [hcomm]
    exact char2_mod_add_self (F := F) _
  rw [h0, map_zero]

lemma finrank_range_skewAnnMap (fr : Frame D ch) :
    finrank F (LinearMap.range fr.skewAnnMap) +
      finrank F (LinearMap.range (skewMap fr.Fmap)) ≤
      (ch.n - 1) * finrank F fr.Dquot := by
  have hrn := fr.skewAnnMap.finrank_range_add_finrank_ker
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hrn
  have hle : LinearMap.range (skewMap fr.Fmap) ≤ LinearMap.ker fr.skewAnnMap := by
    rintro _ ⟨v, rfl⟩; exact fr.skewAnnMap_kills_skew v
  have hmono := Submodule.finrank_mono hle
  omega

/-- **§2 Balanced Jet Bound**: `G + w * p ≤ ell + q + w * ((n - 1) * dim(H/J))`. -/
theorem jet_bound (fr : Frame D ch) :
    let q := finrank F (D.UVsub ch) - ch.m
    let p := finrank F (LinearMap.range (skewMap fr.Fmap))
    ch.G + ch.w * p ≤ ch.ell + q + ch.w * ((ch.n - 1) * finrank F fr.Dquot) := by
  intro q p
  -- Split `UVsub = Jsub ⊕ Q` with `finrank F Q = q`.
  obtain ⟨Q, hJQ⟩ := Submodule.exists_isCompl (fr.Jsub.comap (D.UVsub ch).subtype)
  let Qamb : Submodule F (D.Idx → F) := Q.map (D.UVsub ch).subtype
  have hQ_dim : finrank F Qamb = q := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hJQ
    have hJ_dim : finrank F (fr.Jsub.comap (D.UVsub ch).subtype) = ch.m := by
      have hmap : (fr.Jsub.comap (D.UVsub ch).subtype).map (D.UVsub ch).subtype = fr.Jsub :=
        Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact fr.Jsub_le_UVsub)
      have heq := (Submodule.equivMapOfInjective (D.UVsub ch).subtype Subtype.val_injective
        (fr.Jsub.comap (D.UVsub ch).subtype)).finrank_eq
      rw [hmap, fr.finrank_Jsub] at heq; exact heq
    have heq := (Submodule.equivMapOfInjective (D.UVsub ch).subtype Subtype.val_injective Q).finrank_eq
    have h1' : finrank F (fr.Jsub.comap (D.UVsub ch).subtype) + finrank F Q = finrank F (D.UVsub ch) := h1
    rw [hJ_dim] at h1'
    have hQamb_eq : finrank F Qamb = finrank F Q := heq.symm
    omega
  have hUV_split : ∀ x ∈ D.UVsub ch, ∃ (w : Fin ch.m → F) (uQ : D.Idx → F),
      uQ ∈ Qamb ∧ x = fr.L * (∑ j : Fin ch.m, w j • D.vVec ch j) + uQ := by
    intro x hx
    have hmem : (⟨x, hx⟩ : D.UVsub ch) ∈ (fr.Jsub.comap (D.UVsub ch).subtype) ⊔ Q := by
      rw [hJQ.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hmem
    obtain ⟨a, haJ, b, hbQ, hab⟩ := hmem
    obtain ⟨v, hvV, hva⟩ := haJ
    have hvV' : v ∈ Submodule.span F (Set.range (D.vVec ch)) := hvV
    rw [Submodule.mem_span_range_iff_exists_fun] at hvV'
    obtain ⟨w, rfl⟩ := hvV'
    refine ⟨w, b.1, ⟨b, hbQ, rfl⟩, ?_⟩
    have hx_eq : x = a.1 + b.1 := (congrArg Subtype.val hab).symm
    have hva' : fr.L * (∑ j : Fin ch.m, w j • D.vVec ch j) = a.1 := hva
    rw [hx_eq, ← hva']
  -- Define lifted `L`-word `Z_η = ∑ i, C 0 i • α(aLift η i)`, supported on `sU`!
  let i0 : Fin ch.n := ⟨0, by have := ch.hn; omega⟩
  let Zword : Fin ch.w → D.Idx → F := fun η =>
    ∑ i : Fin ch.n, fr.C i0 i • D.alphaLin (ch.aLift η i)
  have hZ_divL : ∀ η : Fin ch.w, divL fr.L (Zword η) * fr.L = Zword η := fun η =>
    D.divL_mul_eq_of_supp ch fr.hL_nz fun s' hs' => by
      simp only [Zword, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_eq_zero; intro i _
      rw [D.uLift_eq_zero_off_sU ch η i hs', mul_zero]
  -- Three target subspaces of `Fin w → C → F`:
  -- (1) `S_skew`: `(Fin w → range skewAnnMap)` of dim `≤ w * ((n-1)*dim Dquot - p)`
  -- (2) `S_row`: `range (ch.rowStackMap (fun i => fr.C i0 i))` of dim `≤ ch.ell`
  -- (3) `S_Q`: image of `Qamb` under `uQ ↦ (η ↦ WLin (divL L (Z_η) * uQ))` of dim `≤ q`.
  let S_skew : Submodule F (Fin ch.w → C → F) :=
    Submodule.pi Set.univ fun _ : Fin ch.w => LinearMap.range fr.skewAnnMap
  let S_row : Submodule F (Fin ch.w → C → F) :=
    LinearMap.range (ch.rowStackMap (fun i => fr.C i0 i))
  let qMap : Qamb →ₗ[F] (Fin ch.w → C → F) :=
    { toFun := fun uQ η => D.WLin (divL fr.L (Zword η) * uQ.1)
      map_add' := fun u₁ u₂ => by funext η; simp [mul_add, map_add]
      map_smul' := fun c uQ => by
        funext η
        have h : divL fr.L (Zword η) * (c • uQ).1 = c • (divL fr.L (Zword η) * uQ.1) := by
          funext s'; simp [mul_left_comm]
        change D.WLin (divL fr.L (Zword η) * (c • uQ).1) = c • D.WLin (divL fr.L (Zword η) * uQ.1)
        rw [h, map_smul] }
  let S_Q : Submodule F (Fin ch.w → C → F) := LinearMap.range qMap
  -- Show `range ch.stackMap ≤ S_skew ⊔ S_row ⊔ S_Q`!
  have hrange_le : LinearMap.range ch.stackMap ≤ S_skew ⊔ S_row ⊔ S_Q := by
    -- Express every `X : Fin n × Fin m → F` in the `fr.C` row basis (`fr.C` is invertible!).
    obtain ⟨B, hBC⟩ := isUnit_iff_exists_inv'.mp fr.hC
    rintro _ ⟨X, rfl⟩
    -- Put `Y r j = ∑ i, B i r * X (i, j)` so `X (i, j) = ∑ r, Y r j * fr.C r i`.
    let Y : Fin ch.n → Fin ch.m → F := fun r j => ∑ i : Fin ch.n, X (i, j) * B i r
    have hX_rec : ∀ i j, X (i, j) = ∑ r : Fin ch.n, fr.C r i * Y r j := by
      intro i j
      simp only [Y, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ a : Fin ch.n, (∑ r : Fin ch.n, fr.C r i * (X (a, j) * B a r)) =
          X (a, j) * (if a = i then 1 else 0) := by
        intro a
        have hmul : (∑ r : Fin ch.n, fr.C r i * (X (a, j) * B a r)) =
            X (a, j) * (B * fr.C) a i := by
          simp only [Matrix.mul_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _; ring
        rw [hmul, hBC, Matrix.one_apply]
      simp_rw [h1]
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hai; simp [hai]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    -- Rewrite `ch.stackMap X η = WLin (L * v0_η) + ∑ r : Fin (n-1), WLin (uBase (r+1) * v_{r+1, η})`.
    let vWord : Fin ch.n → D.Idx → F := fun r => ∑ j : Fin ch.m, Y r j • D.vVec ch j
    let vLift : Fin ch.w → Fin ch.n → D.Idx → F := fun η r =>
      ∑ j : Fin ch.m, Y r j • D.betaLin (ch.bLift η j)
    have hstack_eq : ∀ η : Fin ch.w,
        ch.stackMap X η =
          D.WLin (fr.L * vLift η i0) +
          ∑ r : Fin (ch.n - 1), D.WLin (fr.uBase ⟨r.1 + 1, by omega⟩ * vLift η ⟨r.1 + 1, by omega⟩) := by
      intro η
      have h1 : ch.stackMap X η = ∑ t : Fin ch.n, D.WLin (fr.uBase t * vLift η t) := by
        funext cOut
        simp only [Chart.stackMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
        have hterm : ∀ t : Fin ch.n,
            D.WLin (fr.uBase t * vLift η t) cOut =
            ∑ i : Fin ch.n, ∑ j : Fin ch.m, fr.C t i * Y t j * sliceMap T (ch.aLift η i) (ch.b j) cOut := by
          intro t
          simp only [uBase, vLift, Finset.mul_sum, Finset.sum_mul, map_sum, Finset.sum_apply]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          have hsm : (fr.C t i • D.uVec ch i) * (Y t j • D.betaLin (ch.bLift η j)) =
              (fr.C t i * Y t j) • (D.alphaLin (ch.a i) * D.betaLin (ch.bLift η j)) := by
            funext s'; simp [uVec]; ring
          rw [hsm, map_smul, ← D.sliceMap_eq, ← ch.hbalance η i j]; rfl
        simp_rw [hterm]
        calc
          ∑ i : Fin ch.n, ∑ j : Fin ch.m, X (i, j) * sliceMap T (ch.aLift η i) (ch.b j) cOut
              = ∑ i : Fin ch.n, ∑ j : Fin ch.m, ∑ t : Fin ch.n,
                  fr.C t i * Y t j * sliceMap T (ch.aLift η i) (ch.b j) cOut := by
                apply Finset.sum_congr rfl; intro i _
                apply Finset.sum_congr rfl; intro j _
                rw [hX_rec i j, Finset.sum_mul]
          _ = ∑ i : Fin ch.n, ∑ t : Fin ch.n, ∑ j : Fin ch.m,
                  fr.C t i * Y t j * sliceMap T (ch.aLift η i) (ch.b j) cOut :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ t : Fin ch.n, ∑ i : Fin ch.n, ∑ j : Fin ch.m,
                  fr.C t i * Y t j * sliceMap T (ch.aLift η i) (ch.b j) cOut := Finset.sum_comm
      rw [h1]
      exact fin_sum_split_zero (by have := ch.hn; omega) (fun t => D.WLin (fr.uBase t * vLift η t))
    -- Key balance lemma: for ANY `w : Fin m → F` and `η`, `L * vLift(w) + Z_η * v(w) ∈ Hker`!
    have hxi_ker : ∀ (η : Fin ch.w) (w : Fin ch.m → F),
        fr.L * (∑ j : Fin ch.m, w j • D.betaLin (ch.bLift η j)) +
        Zword η * (∑ j : Fin ch.m, w j • D.vVec ch j) ∈ D.Hker := by
      intro η w
      change D.WLin _ = 0
      rw [map_add]
      have h1 : D.WLin (fr.L * ∑ j : Fin ch.m, w j • D.betaLin (ch.bLift η j)) =
          D.WLin (Zword η * ∑ j : Fin ch.m, w j • D.vVec ch j) := by
        simp only [L, uBase, Zword, Finset.mul_sum, Finset.sum_mul, map_sum]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro i _
        have hA : (fr.C i0 i • D.uVec ch i) * (w j • D.betaLin (ch.bLift η j)) =
            (fr.C i0 i * w j) • (D.alphaLin (ch.a i) * D.betaLin (ch.bLift η j)) := by
          funext s'; simp [uVec]; ring
        have hB : (fr.C i0 i • D.alphaLin (ch.aLift η i)) * (w j • D.vVec ch j) =
            (fr.C i0 i * w j) • (D.alphaLin (ch.aLift η i) * D.betaLin (ch.b j)) := by
          funext s'; simp [vVec]; ring
        rw [hA, hB, map_smul, map_smul, ← D.sliceMap_eq, ← D.sliceMap_eq, ch.hbalance η i j]
      rw [h1]
      exact char2_mod_add_self (F := F) _
    -- Also for any `w : Fin m → F`, `(η ↦ WLin (L * ∑ j, w j • β(bLift η j))) ∈ S_row`!
    have hrow_mem : ∀ w : Fin ch.m → F,
        (fun η => D.WLin (fr.L * ∑ j : Fin ch.m, w j • D.betaLin (ch.bLift η j))) ∈ S_row := by
      intro w
      refine ⟨w, ?_⟩
      funext η cOut
      simp only [Chart.rowStackMap, LinearMap.coe_mk, AddHom.coe_mk, L, uBase, Finset.mul_sum,
        Finset.sum_mul, map_sum, Finset.sum_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i _
      have hA : (fr.C i0 i • D.uVec ch i) * (w j • D.betaLin (ch.bLift η j)) =
          (fr.C i0 i * w j) • (D.alphaLin (ch.a i) * D.betaLin (ch.bLift η j)) := by
        funext s'; simp [uVec]; ring
      rw [hA, map_smul, ← D.sliceMap_eq, ← ch.hbalance η i j]; rfl
    -- Split `uSum := ∑ r, uBase (r+1) * vWord (r+1) ∈ UVsub` into `L * v(w) + uQ`!
    let uSum : D.Idx → F :=
      ∑ r : Fin (ch.n - 1), fr.uBase ⟨r.1 + 1, by omega⟩ * vWord ⟨r.1 + 1, by omega⟩
    have huSum_mem : uSum ∈ D.UVsub ch :=
      Submodule.sum_mem _ fun r _ => D.mul_mem_UVsub ch (fr.uBase_mem_Usub _)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨wQ, uQ, huQ_mem, huSum_eq⟩ := hUV_split uSum huSum_mem
    -- Key identity: `uBase (r+1) * vLift η (r+1) = S_r * xi_η(r+1) + divL L (Z_η) * (uBase (r+1) * vWord (r+1))`!
    let xi : Fin ch.w → Fin (ch.n - 1) → D.Hker := fun η r =>
      ⟨fr.L * vLift η ⟨r.1 + 1, by omega⟩ + Zword η * vWord ⟨r.1 + 1, by omega⟩,
        hxi_ker η (Y ⟨r.1 + 1, by omega⟩)⟩
    have hsplit_all : ch.stackMap X =
        (fun η => fr.skewAnnMap (fun r => fr.JinH.mkQ (xi η r))) +
        (fun η => D.WLin (fr.L * ∑ j : Fin ch.m, (Y i0 j + wQ j) • D.betaLin (ch.bLift η j))) +
        qMap ⟨uQ, huQ_mem⟩ := by
      funext η
      rw [hstack_eq η]
      simp only [Pi.add_apply, fr.skewAnnMap_apply_mkQ, qMap, LinearMap.coe_mk, AddHom.coe_mk]
      -- Compute `∑ r, WLin (uBase (r+1) * vLift η (r+1))` via `xi` and `uSum`:
      have hterm_eq : ∀ r : Fin (ch.n - 1),
          fr.uBase ⟨r.1 + 1, by omega⟩ * vLift η ⟨r.1 + 1, by omega⟩ =
          fr.SWord r * (xi η r).1 +
            divL fr.L (Zword η) * (fr.uBase ⟨r.1 + 1, by omega⟩ * vWord ⟨r.1 + 1, by omega⟩) := by
        intro r
        funext s'
        have hSL := congrFun (fr.SWord_mul_L r) s'
        have hZL := congrFun (hZ_divL η) s'
        simp only [xi, Pi.mul_apply, Pi.add_apply] at hSL hZL ⊢
        have h1 : fr.SWord r s' * (fr.L s' * vLift η ⟨r.1 + 1, by omega⟩ s' +
            Zword η s' * vWord ⟨r.1 + 1, by omega⟩ s') =
            fr.uBase ⟨r.1 + 1, by omega⟩ s' * vLift η ⟨r.1 + 1, by omega⟩ s' +
            divL fr.L (Zword η) s' * (fr.uBase ⟨r.1 + 1, by omega⟩ s' * vWord ⟨r.1 + 1, by omega⟩ s') := by
          calc
            fr.SWord r s' * (fr.L s' * vLift η ⟨r.1 + 1, by omega⟩ s' +
                Zword η s' * vWord ⟨r.1 + 1, by omega⟩ s')
                = (fr.SWord r s' * fr.L s') * vLift η ⟨r.1 + 1, by omega⟩ s' +
                  divL fr.L (Zword η) s' * ((fr.SWord r s' * fr.L s') * vWord ⟨r.1 + 1, by omega⟩ s') := by
                    rw [← hZL]; ring
            _ = _ := by rw [hSL]
        rw [h1, add_assoc, char2_add_self, add_zero]
      simp_rw [hterm_eq, map_add, Finset.sum_add_distrib]
      have huSum_W : (∑ r : Fin (ch.n - 1),
          D.WLin (divL fr.L (Zword η) * (fr.uBase ⟨r.1 + 1, by omega⟩ * vWord ⟨r.1 + 1, by omega⟩))) =
          D.WLin (divL fr.L (Zword η) * uSum) := by
        rw [← map_sum, ← Finset.mul_sum]
      rw [huSum_W, huSum_eq, mul_add, map_add]
      have hZwQ : D.WLin (divL fr.L (Zword η) * (fr.L * ∑ j : Fin ch.m, wQ j • D.vVec ch j)) =
          D.WLin (fr.L * ∑ j : Fin ch.m, wQ j • D.betaLin (ch.bLift η j)) := by
        rw [← mul_assoc, hZ_divL η]
        have hk : D.WLin (fr.L * ∑ j : Fin ch.m, wQ j • D.betaLin (ch.bLift η j) +
            Zword η * ∑ j : Fin ch.m, wQ j • D.vVec ch j) = 0 := hxi_ker η wQ
        rw [map_add] at hk
        exact (char2_eq_of_add_eq_zero (F := F) hk).symm
      rw [hZwQ]
      have hLadd : D.WLin (fr.L * ∑ j : Fin ch.m, (Y i0 j + wQ j) • D.betaLin (ch.bLift η j)) =
          D.WLin (fr.L * vLift η i0) +
          D.WLin (fr.L * ∑ j : Fin ch.m, wQ j • D.betaLin (ch.bLift η j)) := by
        rw [← map_add, ← mul_add, ← Finset.sum_add_distrib]
        congr 2; apply Finset.sum_congr rfl; intro j _; rw [add_smul]
      rw [hLadd]
      abel
    rw [hsplit_all]
    refine Submodule.add_mem_sup (Submodule.add_mem_sup ?_ ?_) ⟨⟨uQ, huQ_mem⟩, rfl⟩
    · intro η _; exact ⟨_, rfl⟩
    · exact hrow_mem (fun j => Y i0 j + wQ j)
  -- Sum dimensions!
  have hS_skew_dim : finrank F S_skew = ch.w * finrank F (LinearMap.range fr.skewAnnMap) := by
    let e : S_skew ≃ₗ[F] (Fin ch.w → LinearMap.range fr.skewAnnMap) :=
      { toFun := fun x η => ⟨x.1 η, x.2 η trivial⟩
        invFun := fun y => ⟨fun η => (y η).1, fun η _ => (y η).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hS_row_le : finrank F S_row ≤ ch.ell := ch.hell (fun i => fr.C i0 i)
  have hS_Q_le : finrank F S_Q ≤ q := by
    have hrn := qMap.finrank_range_add_finrank_ker
    have hrn' : finrank F S_Q + finrank F (LinearMap.ker qMap) = finrank F Qamb := hrn
    rw [hQ_dim] at hrn'
    omega
  have hmono := Submodule.finrank_mono hrange_le
  have hsup1 := finrank_sup_le (S_skew ⊔ S_row) S_Q
  have hsup2 := finrank_sup_le S_skew S_row
  have hG_le : ch.G ≤ finrank F (LinearMap.range ch.stackMap) := ch.hG
  have hskew_rn := fr.finrank_range_skewAnnMap
  have hmul_le : ch.w * finrank F (LinearMap.range fr.skewAnnMap) + ch.w * p ≤
      ch.w * ((ch.n - 1) * finrank F fr.Dquot) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left ch.w hskew_rn
  have hG_bound : ch.G ≤ finrank F S_skew + finrank F S_row + finrank F S_Q := by omega
  have hG_bound2 : ch.G ≤ ch.w * finrank F (LinearMap.range fr.skewAnnMap) + ch.ell + q := by omega
  omega

/-- Specialization `k = 1` (`n = 2`): `q = ρ` and `z + ρ = m`. -/
lemma k1_specialization (fr : Frame D ch) (hn2 : ch.n = 2) :
    let q := finrank F (D.UVsub ch) - ch.m
    let ρ := finrank F (LinearMap.range (fr.Fmap ⟨0, by omega⟩))
    let z := finrank F (⨅ r : Fin (ch.n - 1), LinearMap.ker (fr.Fmap r) : Submodule F fr.Jsub)
    q = ρ ∧ z + ρ = ch.m := by
  intro q ρ z
  have hq_add := fr.finrank_sup_range_Fmap
  have hsup : (⨆ r : Fin (ch.n - 1), LinearMap.range (fr.Fmap r) : Submodule F fr.Dquot) =
      LinearMap.range (fr.Fmap ⟨0, by omega⟩) := by
    apply le_antisymm
    · apply iSup_le; intro r
      have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hr0]
    · exact le_iSup (fun r => LinearMap.range (fr.Fmap r)) ⟨0, by omega⟩
  have hinf : (⨅ r : Fin (ch.n - 1), LinearMap.ker (fr.Fmap r) : Submodule F fr.Jsub) =
      LinearMap.ker (fr.Fmap ⟨0, by omega⟩) := by
    apply le_antisymm
    · exact iInf_le (fun r => LinearMap.ker (fr.Fmap r)) ⟨0, by omega⟩
    · apply le_iInf; intro r
      have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hr0]
  have hrn := (fr.Fmap ⟨0, by omega⟩).finrank_range_add_finrank_ker
  rw [fr.finrank_Jsub] at hrn
  rw [hsup] at hq_add
  have hz : z = finrank F (LinearMap.ker (fr.Fmap ⟨0, by omega⟩)) := by rw [← hinf]
  omega

/-- Specialization `k = 2` (`n = 3`): `p + z = m`, `p ≤ min m (2 * q)`, and `q + min 2 z ≤ 2 * p`. -/
lemma k2_specialization (fr : Frame D ch) (hn3 : ch.n = 3) :
    let q := finrank F (D.UVsub ch) - ch.m
    let p := finrank F (LinearMap.range (skewMap fr.Fmap))
    let z := finrank F (⨅ r : Fin (ch.n - 1), LinearMap.ker (fr.Fmap r) : Submodule F fr.Jsub)
    p + z = ch.m ∧ p ≤ min ch.m (2 * q) ∧ q + min 2 z ≤ 2 * p := by
  intro q p z
  have hq_add := fr.finrank_sup_range_Fmap
  have hcard_alt : Fintype.card (AltIdx (ch.n - 1)) = 1 := by
    rw [card_altIdx, hn3]
  let idx0 : AltIdx (ch.n - 1) := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by show (0 : ℕ) < 1; omega⟩
  have halt_eq : ∀ a : AltIdx (ch.n - 1), a = idx0 := by
    rintro ⟨⟨a, b⟩, hab⟩
    have hlt : a.1 < b.1 := hab
    have ha : a.1 = 0 := by omega
    have hb : b.1 = 1 := by omega
    exact Subtype.ext (Prod.ext (Fin.ext ha) (Fin.ext hb))
  let F0 := fr.Fmap ⟨0, by omega⟩
  let F1 := fr.Fmap ⟨1, by omega⟩
  -- `vert : J → Dquot × Dquot`, `v ↦ (F1 v, F0 v)` has rank `p` and kernel `⋂ ker F_r`.
  let vert : fr.Jsub →ₗ[F] (fr.Dquot × fr.Dquot) := F1.prod F0
  have hp_eq : p = finrank F (LinearMap.range vert) := by
    let eDom : fr.Jsub ≃ₗ[F] (AltIdx (ch.n - 1) → fr.Jsub) :=
      { toFun := fun v _ => v
        invFun := fun f => f idx0
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun a => by rw [halt_eq a]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let eCod : (Fin (ch.n - 1) → fr.Dquot) ≃ₗ[F] (fr.Dquot × fr.Dquot) :=
      { toFun := fun y => (y ⟨0, by omega⟩, y ⟨1, by omega⟩)
        invFun := fun y r => if r.1 = 0 then y.1 else y.2
        left_inv := fun y => by
          funext r; by_cases hr : r.1 = 0
          · have : r = ⟨0, by omega⟩ := Fin.ext hr; simp [this]
          · have hr1 : r.1 = 1 := by omega
            have : r = ⟨1, by omega⟩ := Fin.ext hr1; simp [this]
        right_inv := fun ⟨_, _⟩ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcomp : ∀ v : fr.Jsub, eCod (skewMap fr.Fmap (eDom v)) = vert v := by
      intro v
      apply Prod.ext
      · change skewMap fr.Fmap (eDom v) ⟨0, by omega⟩ = F1 v
        change ∑ a : AltIdx (ch.n - 1), _ = F1 v
        rw [Finset.sum_eq_single idx0]
        · simp [idx0, eDom, F1]
        · intro a _ hne; exact (hne (halt_eq a)).elim
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · change skewMap fr.Fmap (eDom v) ⟨1, by omega⟩ = F0 v
        change ∑ a : AltIdx (ch.n - 1), _ = F0 v
        rw [Finset.sum_eq_single idx0]
        · simp [idx0, eDom, F0]
        · intro a _ hne; exact (hne (halt_eq a)).elim
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have hmap : (LinearMap.range (skewMap fr.Fmap)).map eCod.toLinearMap = LinearMap.range vert := by
      ext y
      constructor
      · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
        refine ⟨f idx0, ?_⟩
        have hf : f = eDom (f idx0) := funext fun a => by rw [halt_eq a]; rfl
        rw [hf]; exact (hcomp (f idx0)).symm
      · rintro ⟨v, rfl⟩
        exact ⟨skewMap fr.Fmap (eDom v), ⟨eDom v, rfl⟩, hcomp v⟩
    have heq := (Submodule.equivMapOfInjective eCod.toLinearMap eCod.injective
      (LinearMap.range (skewMap fr.Fmap))).finrank_eq
    rw [hmap] at heq
    exact heq
  have hker_vert : LinearMap.ker vert = ⨅ r : Fin (ch.n - 1), LinearMap.ker (fr.Fmap r) := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_iInf]
    constructor
    · intro hv r
      by_cases hr : r.1 = 0
      · have : r = ⟨0, by omega⟩ := Fin.ext hr; rw [this]; exact congrArg Prod.snd hv
      · have hr1 : r.1 = 1 := by omega
        have : r = ⟨1, by omega⟩ := Fin.ext hr1; rw [this]; exact congrArg Prod.fst hv
    · intro hv
      exact Prod.ext (hv ⟨1, by omega⟩) (hv ⟨0, by omega⟩)
  have hpz : p + z = ch.m := by
    have hrn := vert.finrank_range_add_finrank_ker
    rw [← hp_eq, hker_vert, fr.finrank_Jsub] at hrn
    exact hrn
  have hp_le_2q : p ≤ 2 * q := by
    have h := (skewMap_rank_le fr.Fmap).trans (min_le_left _ _)
    have hq_eq : q = finrank F (⨆ r : Fin (ch.n - 1), LinearMap.range (fr.Fmap r) : Submodule F fr.Dquot) := by
      omega
    have hkn : ch.n - 1 = 2 := by omega
    have h' : p ≤ (ch.n - 1) * q := by simpa [p, hq_eq] using h
    rw [hkn] at h'
    exact h'
  -- Horizontal pair `horiz2 : J × J → Dquot`, `(v₁, v₂) ↦ F0 v₁ + F1 v₂` has range dim `q`.
  let horiz2 : (fr.Jsub × fr.Jsub) →ₗ[F] fr.Dquot :=
    { toFun := fun pair => F0 pair.1 + F1 pair.2
      map_add' := fun _ _ => by simp [map_add]; abel
      map_smul' := fun _ _ => by simp [map_smul] }
  have hhoriz_range : LinearMap.range horiz2 =
      ⨆ r : Fin (ch.n - 1), LinearMap.range (fr.Fmap r) := by
    apply le_antisymm
    · rintro _ ⟨⟨v₁, v₂⟩, rfl⟩
      exact Submodule.add_mem _
        (le_iSup (fun r => LinearMap.range (fr.Fmap r)) ⟨0, by omega⟩ ⟨v₁, rfl⟩)
        (le_iSup (fun r => LinearMap.range (fr.Fmap r)) ⟨1, by omega⟩ ⟨v₂, rfl⟩)
    · apply iSup_le; intro r
      rintro _ ⟨v, rfl⟩
      by_cases hr : r.1 = 0
      · have : r = ⟨0, by omega⟩ := Fin.ext hr
        rw [this]; refine ⟨(v, 0), by simp [horiz2, F0]⟩
      · have hr1 : r.1 = 1 := by omega
        have : r = ⟨1, by omega⟩ := Fin.ext hr1
        rw [this]; refine ⟨(0, v), by simp [horiz2, F1]⟩
  have hdimKH : q + finrank F (LinearMap.ker horiz2) = 2 * ch.m := by
    have hrn := horiz2.finrank_range_add_finrank_ker
    rw [hhoriz_range, Module.finrank_prod, fr.finrank_Jsub] at hrn
    omega
  -- Map `N₀ = ker vert` into `ker horiz2 / (N₀ × N₀)` via `v ↦ (S₁ v, S₀ v)`.
  let N₀ : Submodule F fr.Jsub := LinearMap.ker vert
  have hN₀_S0 : ∀ v : N₀, diagMul (fr.SWord ⟨0, by omega⟩) v.1.1 ∈ fr.Jsub := fun v =>
    (Submodule.Quotient.mk_eq_zero fr.JinH).mp (congrArg Prod.snd (LinearMap.mem_ker.mp v.2))
  have hN₀_S1 : ∀ v : N₀, diagMul (fr.SWord ⟨1, by omega⟩) v.1.1 ∈ fr.Jsub := fun v =>
    (Submodule.Quotient.mk_eq_zero fr.JinH).mp (congrArg Prod.fst (LinearMap.mem_ker.mp v.2))
  let Namb : Submodule F (D.Idx → F) := N₀.map fr.Jsub.subtype
  have hNamb_dim : finrank F Namb = z := by
    have heq := (Submodule.equivMapOfInjective fr.Jsub.subtype Subtype.val_injective N₀).finrank_eq
    rw [← heq]; exact congrArg (fun M : Submodule F fr.Jsub => finrank F M) hker_vert
  let KHamb : Submodule F ((D.Idx → F) × (D.Idx → F)) :=
    (LinearMap.ker horiz2).map (fr.Jsub.subtype.prodMap fr.Jsub.subtype)
  have hKHamb_dim : finrank F KHamb = finrank F (LinearMap.ker horiz2) := by
    have hinj : Function.Injective (fr.Jsub.subtype.prodMap fr.Jsub.subtype) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  let N2amb : Submodule F ((D.Idx → F) × (D.Idx → F)) := Namb.prod Namb
  have hN2amb_dim : finrank F N2amb = 2 * z := by
    let e : N2amb ≃ₗ[F] (Namb × Namb) :=
      { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun y => ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_prod, hNamb_dim]; omega
  have hN2_le_KH : N2amb ≤ KHamb := by
    rintro ⟨x₁, x₂⟩ ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, rfl⟩⟩
    refine ⟨(v₁, v₂), ?_, rfl⟩
    change F0 v₁ + F1 v₂ = 0
    have h0 : F0 v₁ = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hv₁)
    have h1 : F1 v₂ = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hv₂)
    rw [h0, h1, add_zero]
  have hquot_dim : finrank F (KHamb.map N2amb.mkQ) + q = 2 * p := by
    have hadd := finrank_map_mkQ_add hN2_le_KH
    rw [hN2amb_dim, hKHamb_dim] at hadd
    omega
  let φ : Namb →ₗ[F] (((D.Idx → F) × (D.Idx → F)) ⧸ N2amb) :=
    N2amb.mkQ ∘ₗ ((diagMul (fr.SWord ⟨1, by omega⟩)).prod (diagMul (fr.SWord ⟨0, by omega⟩))) ∘ₗ
      Namb.subtype
  have hφ_range_le : LinearMap.range φ ≤ KHamb.map N2amb.mkQ := by
    rintro _ ⟨⟨x, v, hvN, rfl⟩, rfl⟩
    refine ⟨(diagMul (fr.SWord ⟨1, by omega⟩) v.1, diagMul (fr.SWord ⟨0, by omega⟩) v.1),
      ⟨(⟨diagMul (fr.SWord ⟨1, by omega⟩) v.1, hN₀_S1 ⟨v, hvN⟩⟩,
        ⟨diagMul (fr.SWord ⟨0, by omega⟩) v.1, hN₀_S0 ⟨v, hvN⟩⟩), ?_, rfl⟩, rfl⟩
    change fr.JinH.mkQ _ + fr.JinH.mkQ _ = 0
    rw [← map_add]
    have hmem0 : diagMul (fr.SWord ⟨0, by omega⟩) (diagMul (fr.SWord ⟨1, by omega⟩) v.1) ∈ D.Hker := by
      obtain ⟨w, hwV, hvw⟩ := hN₀_S1 ⟨v, hvN⟩
      have hvw' : fr.L * w = diagMul (fr.SWord ⟨1, by omega⟩) v.1 := hvw
      change fr.SWord ⟨0, by omega⟩ * diagMul (fr.SWord ⟨1, by omega⟩) v.1 ∈ D.Hker
      rw [← hvw', ← mul_assoc, fr.SWord_mul_L]
      exact D.UVsub_le_Hker ch (D.mul_mem_UVsub ch (fr.uBase_mem_Usub _) hwV)
    have hmem1 : diagMul (fr.SWord ⟨1, by omega⟩) (diagMul (fr.SWord ⟨0, by omega⟩) v.1) ∈ D.Hker := by
      obtain ⟨w, hwV, hvw⟩ := hN₀_S0 ⟨v, hvN⟩
      have hvw' : fr.L * w = diagMul (fr.SWord ⟨0, by omega⟩) v.1 := hvw
      change fr.SWord ⟨1, by omega⟩ * diagMul (fr.SWord ⟨0, by omega⟩) v.1 ∈ D.Hker
      rw [← hvw', ← mul_assoc, fr.SWord_mul_L]
      exact D.UVsub_le_Hker ch (D.mul_mem_UVsub ch (fr.uBase_mem_Usub _) hwV)
    have h0 : (⟨diagMul (fr.SWord ⟨0, by omega⟩) (diagMul (fr.SWord ⟨1, by omega⟩) v.1), hmem0⟩ : D.Hker) +
        ⟨diagMul (fr.SWord ⟨1, by omega⟩) (diagMul (fr.SWord ⟨0, by omega⟩) v.1), hmem1⟩ = 0 := by
      apply Subtype.ext
      change diagMul (fr.SWord ⟨0, by omega⟩) (diagMul (fr.SWord ⟨1, by omega⟩) v.1) +
        diagMul (fr.SWord ⟨1, by omega⟩) (diagMul (fr.SWord ⟨0, by omega⟩) v.1) = 0
      rw [diagMul_comm (fr.SWord ⟨1, by omega⟩) (fr.SWord ⟨0, by omega⟩)]
      exact char2_mod_add_self (F := F) _
    rw [h0, map_zero]
  have hbound2 : q + min 2 z ≤ 2 * p := by
    have hφ_rn := φ.finrank_range_add_finrank_ker
    have hφ_le := Submodule.finrank_mono hφ_range_le
    by_cases hU0 : LinearMap.ker φ = ⊥
    · rw [hU0, finrank_bot, add_zero, hNamb_dim] at hφ_rn
      omega
    · let Uamb : Submodule F (D.Idx → F) := (LinearMap.ker φ).map Namb.subtype
      have hUamb_dim : finrank F Uamb = finrank F (LinearMap.ker φ) :=
        (Submodule.equivMapOfInjective Namb.subtype Subtype.val_injective _).finrank_eq.symm
      have hUamb_ne : Uamb ≠ ⊥ := by
        obtain ⟨u, huU, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
        intro hbot
        have hu0 : u.1 ∈ (⊥ : Submodule F (D.Idx → F)) := by
          rw [← hbot]; exact ⟨u, huU, rfl⟩
        exact hune (Subtype.ext hu0)
      have hUamb_le_J : Uamb ≤ fr.Jsub := by
        rintro _ ⟨u, _, rfl⟩
        obtain ⟨v, _, hv⟩ := u.2
        change u.1 ∈ fr.Jsub
        rw [← hv]; exact v.2
      have hMU_le : (Uamb ⊔ ⨆ r : Fin (ch.n - 1), Uamb.map (diagMul (fr.SWord r))) ≤ Namb := by
        refine sup_le ?_ (iSup_le fun r => ?_)
        · rintro _ ⟨u, _, rfl⟩; exact u.2
        · rintro _ ⟨_, ⟨u, huU, rfl⟩, rfl⟩
          have hker := (Submodule.Quotient.mk_eq_zero N2amb).mp (LinearMap.mem_ker.mp huU)
          by_cases hr : r.1 = 0
          · have : r = ⟨0, by omega⟩ := Fin.ext hr; rw [this]; exact hker.2
          · have hr1 : r.1 = 1 := by omega
            have : r = ⟨1, by omega⟩ := Fin.ext hr1; rw [this]; exact hker.1
      have hmult_U : ∀ v ∈ Uamb, v ≠ 0 →
          ∀ (c₀ : F) (c : Fin (ch.n - 1) → F),
            diagMul (c₀ • (fun _ => (1 : F)) + ∑ r : Fin (ch.n - 1), c r • fr.SWord r) v = 0 →
            c₀ = 0 ∧ ∀ r : Fin (ch.n - 1), c r = 0 := by
        intro v hvU hv0 c₀ c hkill
        obtain ⟨w, hwV, rfl⟩ := hUamb_le_J hvU
        have hw0 : w ≠ 0 := fun h => hv0 (by rw [h, map_zero])
        have hmul_eq : diagMul (c₀ • (fun _ => (1 : F)) + ∑ r : Fin (ch.n - 1), c r • fr.SWord r) (diagMul fr.L w) =
            (c₀ • fr.L + ∑ r : Fin (ch.n - 1), c r • fr.uBase ⟨r.1 + 1, by omega⟩) * w := by
          funext s'
          simp only [diagMul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
            Pi.mul_apply, mul_one, add_mul, Finset.sum_mul]
          congr 1
          · ring
          · apply Finset.sum_congr rfl; intro r _
            have hSL := congrFun (fr.SWord_mul_L r) s'
            simp only [Pi.mul_apply] at hSL
            calc
              c r * fr.SWord r s' * (fr.L s' * w s') = c r * (fr.SWord r s' * fr.L s') * w s' := by ring
              _ = c r * fr.uBase ⟨r.1 + 1, by omega⟩ s' * w s' := by rw [hSL]
        rw [hmul_eq] at hkill
        let uComb : D.Idx → F := c₀ • fr.L + ∑ r : Fin (ch.n - 1), c r • fr.uBase ⟨r.1 + 1, by omega⟩
        have huComb0 : uComb = 0 := by
          by_contra hne
          exact D.mul_ne_zero_of_mem_U_V ch
            (Submodule.add_mem _ (Submodule.smul_mem _ _ (fr.uBase_mem_Usub _))
              (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (fr.uBase_mem_Usub _)))
            hne hwV hw0 hkill
        let coef : Fin ch.n → F := fun t => if h0 : t.1 = 0 then c₀ else c ⟨t.1 - 1, by omega⟩
        have hcomb_eq : ∑ t : Fin ch.n, coef t • fr.uBase t = uComb := by
          rw [fin_sum_split_zero (by have := ch.hn; omega) (fun t => coef t • fr.uBase t)]
          change coef ⟨0, _⟩ • fr.uBase ⟨0, _⟩ + _ = c₀ • fr.L + _
          simp only [coef, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel, L]
        have hcoef0 := Fintype.linearIndependent_iff.mp fr.uBase_linearIndependent coef
          (hcomb_eq.trans huComb0)
        refine ⟨by simpa [coef] using hcoef0 ⟨0, by have := ch.hn; omega⟩, fun r => ?_⟩
        simpa [coef] using hcoef0 ⟨r.1 + 1, by omega⟩
      have hgr := growth_lemma fr.SWord hUamb_ne hmult_U
      have hmono := Submodule.finrank_mono hMU_le
      rw [hUamb_dim] at hgr
      rw [hNamb_dim] at hmono
      omega
  exact ⟨hpz, le_min (by omega) hp_le_2q, hbound2⟩

end Frame

/-! ### Section 3: Conductor Quadric Bound, Pair Intersection, and Second-Conductor Test -/

section Conductor
variable {D : MPDecomp F T} {ch : Chart F T}

lemma Frame.L_mem_Usub (fr : Frame D ch) : fr.L ∈ D.Usub ch := fr.uBase_mem_Usub _

lemma Frame.L_nz (fr : Frame D ch) : ∀ s' ∈ D.sU ch, fr.L s' ≠ 0 := fr.hL_nz

/-- The conductor subspace `Z = { x supported on sU | U x ⊆ projU(V) }`. -/
def Zsub (D : MPDecomp F T) (ch : Chart F T) : Submodule F (D.Idx → F) where
  carrier := { x | (∀ s' : D.Idx, s' ∉ D.sU ch → x s' = 0) ∧
    ∀ u ∈ D.Usub ch, u * x ∈ (D.Vsub ch).map (D.projU ch) }
  add_mem' := fun {x y} hx hy =>
    ⟨fun s' hs' => by simp [hx.1 s' hs', hy.1 s' hs'],
     fun u hu => by
      rw [mul_add]
      exact Submodule.add_mem _ (hx.2 u hu) (hy.2 u hu)⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => by rw [mul_zero]; exact Submodule.zero_mem _⟩
  smul_mem' := fun c {x} hx =>
    ⟨fun s' hs' => by simp [hx.1 s' hs'],
     fun u hu => by
      have hmul : u * (c • x) = c • (u * x) := by funext s'; simp [mul_left_comm]
      rw [hmul]
      exact Submodule.smul_mem _ c (hx.2 u hu)⟩

def UZsub (D : MPDecomp F T) (ch : Chart F T) : Submodule F (D.Idx → F) :=
  ⨆ i : Fin ch.n, (D.Zsub ch).map (diagMul (D.uVec ch i))

def U2Zsub (D : MPDecomp F T) (ch : Chart F T) : Submodule F (D.Idx → F) :=
  ⨆ i : Fin ch.n, (D.UZsub ch).map (diagMul (D.uVec ch i))

lemma mul_mem_UZsub (D : MPDecomp F T) (ch : Chart F T)
    {u x : D.Idx → F} (hu : u ∈ D.Usub ch) (hx : x ∈ D.Zsub ch) :
    u * x ∈ D.UZsub ch := by
  rw [Usub, Submodule.mem_span_range_iff_exists_fun] at hu
  obtain ⟨c, rfl⟩ := hu
  have hsplit : (∑ i : Fin ch.n, c i • D.uVec ch i) * x =
      ∑ i : Fin ch.n, c i • diagMul (D.uVec ch i) x := by
    funext s'; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
  rw [hsplit]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (le_iSup (fun r : Fin ch.n => (D.Zsub ch).map (diagMul (D.uVec ch r))) i
      ⟨x, hx, rfl⟩)

lemma UZsub_le_Vproj (D : MPDecomp F T) (ch : Chart F T) :
    D.UZsub ch ≤ (D.Vsub ch).map (D.projU ch) := by
  apply iSup_le; intro i
  rintro _ ⟨x, hx, rfl⟩
  exact hx.2 (D.uVec ch i) (Submodule.subset_span ⟨i, rfl⟩)

lemma mul_mul_mem_U2Zsub (D : MPDecomp F T) (ch : Chart F T)
    {u₁ u₂ x : D.Idx → F} (hu₁ : u₁ ∈ D.Usub ch) (hu₂ : u₂ ∈ D.Usub ch) (hx : x ∈ D.Zsub ch) :
    u₁ * (u₂ * x) ∈ D.U2Zsub ch := by
  have hux : u₂ * x ∈ D.UZsub ch := D.mul_mem_UZsub ch hu₂ hx
  rw [Usub, Submodule.mem_span_range_iff_exists_fun] at hu₁
  obtain ⟨c, rfl⟩ := hu₁
  have hsplit : (∑ i : Fin ch.n, c i • D.uVec ch i) * (u₂ * x) =
      ∑ i : Fin ch.n, c i • diagMul (D.uVec ch i) (u₂ * x) := by
    funext s'; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
  rw [hsplit]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (le_iSup (fun r : Fin ch.n => (D.UZsub ch).map (diagMul (D.uVec ch r))) i
      ⟨u₂ * x, hux, rfl⟩)

lemma U2Zsub_le_UVsub (D : MPDecomp F T) (ch : Chart F T) :
    D.U2Zsub ch ≤ D.UVsub ch := by
  apply iSup_le; intro i
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨v, hvV, hvw⟩ := D.UZsub_le_Vproj ch hw
  change D.uVec ch i * w ∈ D.UVsub ch
  rw [← hvw, D.mul_projU_eq_mul ch (Submodule.subset_span ⟨i, rfl⟩)]
  exact D.mul_mem_UVsub ch (Submodule.subset_span ⟨i, rfl⟩) hvV

/-- No zero divisors between `Usub` and `Zsub`. -/
lemma mul_ne_zero_of_mem_U_Z (D : MPDecomp F T) (ch : Chart F T)
    {u x : D.Idx → F} (hu : u ∈ D.Usub ch) (hu0 : u ≠ 0)
    (hx : x ∈ D.Zsub ch) (hx0 : x ≠ 0) : u * x ≠ 0 := by
  intro hkill
  have hex : ∃ s' : D.Idx, x s' ≠ 0 := by
    by_contra hall; push Not at hall; exact hx0 (funext hall)
  obtain ⟨s', hxs'⟩ := hex
  have hs'U : s' ∈ D.sU ch := by
    by_contra hnot; exact hxs' (hx.1 s' hnot)
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hs'U).2
  have hne : D.uVec ch i * x ≠ 0 := fun h0 =>
    mul_ne_zero hi hxs' (congrFun h0 s')
  obtain ⟨v, hvV, hv_eq⟩ := hx.2 (D.uVec ch i) (Submodule.subset_span ⟨i, rfl⟩)
  have hv0 : v ≠ 0 := fun h => hne (by rw [← hv_eq, h, map_zero])
  have hkill_uv : u * v = 0 := by
    calc
      u * v = u * D.projU ch v := (D.mul_projU_eq_mul ch hu v).symm
      _ = u * (D.uVec ch i * x) := by rw [hv_eq]
      _ = D.uVec ch i * (u * x) := by funext t; simp [mul_left_comm]
      _ = 0 := by rw [hkill, mul_zero]
  exact D.mul_ne_zero_of_mem_U_V ch hu hu0 hvV hv0 hkill_uv

/-- Linear equivalence `Zsub ≃ₗ[F] ⋂ r, ker (fr.Fmap r)` via `x ↦ L * (L * x)`. -/
def ZsubEquivKerFmap (fr : Frame D ch) :
    D.Zsub ch ≃ₗ[F] (⨅ r : Fin (ch.n - 1), LinearMap.ker (fr.Fmap r) : Submodule F fr.Jsub) where
  toFun x :=
    ⟨⟨fr.L * (fr.L * x.1), by
        obtain ⟨v, hvV, hvp⟩ := x.2.2 fr.L fr.L_mem_Usub
        refine ⟨v, hvV, ?_⟩
        change fr.L * v = fr.L * (fr.L * x.1)
        rw [← hvp, D.mul_projU_eq_mul ch fr.L_mem_Usub]⟩, by
      rw [Submodule.mem_iInf]; intro r
      rw [LinearMap.mem_ker]
      change fr.JinH.mkQ _ = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      obtain ⟨w, hwV, hwp⟩ := x.2.2 (fr.uBase ⟨r.1 + 1, by omega⟩) (fr.uBase_mem_Usub _)
      refine ⟨w, hwV, ?_⟩
      change fr.L * w = fr.SWord r * (fr.L * (fr.L * x.1))
      calc
        fr.L * w = fr.L * D.projU ch w := (D.mul_projU_eq_mul ch fr.L_mem_Usub w).symm
        _ = fr.L * (fr.uBase ⟨r.1 + 1, by omega⟩ * x.1) := by rw [hwp]
        _ = fr.L * ((fr.SWord r * fr.L) * x.1) := by rw [fr.SWord_mul_L]
        _ = fr.SWord r * (fr.L * (fr.L * x.1)) := by funext s'; simp; ring⟩
  invFun y :=
    ⟨divL fr.L (divL fr.L y.1.1), by
      refine ⟨fun s' hs' => ?_, fun u hu => ?_⟩
      · have hL0 : fr.L s' = 0 := D.mem_Usub_eq_zero_off_sU ch fr.L_mem_Usub hs'
        simp [divL, hL0]
      · rw [← fr.span_uBase, Submodule.mem_span_range_iff_exists_fun] at hu
        obtain ⟨c, rfl⟩ := hu
        have hsplit : (∑ t : Fin ch.n, c t • fr.uBase t) * divL fr.L (divL fr.L y.1.1) =
            ∑ t : Fin ch.n, c t • (fr.uBase t * divL fr.L (divL fr.L y.1.1)) := by
          funext s'; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
        rw [hsplit]
        refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
        by_cases ht0 : t.1 = 0
        · have ht_eq : t = ⟨0, by have := ch.hn; omega⟩ := Fin.ext ht0
          rw [ht_eq]
          obtain ⟨v, hvV, hvy⟩ := y.1.2
          refine ⟨v, hvV, ?_⟩
          funext s'
          change (if s' ∈ D.sU ch then v s' else 0) = fr.L s' * divL fr.L (divL fr.L y.1.1) s'
          simp only [divL]
          by_cases hs' : s' ∈ D.sU ch
          · have hLs' := fr.L_nz s' hs'
            have hv_eq : fr.L s' * v s' = y.1.1 s' := congrFun hvy s'
            rw [ite_eq_left hs', ite_eq_right hLs', ite_eq_right hLs', ← hv_eq]
            field_simp [hLs']
          · have hL0 : fr.L s' = 0 := D.mem_Usub_eq_zero_off_sU ch fr.L_mem_Usub hs'
            simp [hs', hL0]
        · let r : Fin (ch.n - 1) := ⟨t.1 - 1, by omega⟩
          have ht_eq : t = ⟨r.1 + 1, by omega⟩ := Fin.ext (by simp [r]; omega)
          rw [ht_eq]
          have hker := (Submodule.mem_iInf _).mp y.2 r
          rw [LinearMap.mem_ker] at hker
          have hmemJ : diagMul (fr.SWord r) y.1.1 ∈ fr.Jsub :=
            (Submodule.Quotient.mk_eq_zero fr.JinH).mp hker
          obtain ⟨w, hwV, hwy⟩ := hmemJ
          refine ⟨w, hwV, ?_⟩
          funext s'
          simp only [projU, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, divL]
          by_cases hs' : s' ∈ D.sU ch
          · have hLs' := fr.L_nz s' hs'
            have hSL := congrFun (fr.SWord_mul_L r) s'
            have hw_eq : fr.L s' * w s' = fr.SWord r s' * y.1.1 s' := congrFun hwy s'
            simp only [Pi.mul_apply] at hSL
            rw [ite_eq_left hs', ite_eq_right hLs', ite_eq_right hLs', ← hSL]
            calc
              w s' = (fr.L s' * w s') / fr.L s' := by field_simp [hLs']
              _ = (fr.SWord r s' * y.1.1 s') / fr.L s' := by rw [hw_eq]
              _ = fr.SWord r s' * fr.L s' * (y.1.1 s' / fr.L s' / fr.L s') := by field_simp [hLs']
          · have hu0 : fr.uBase ⟨r.1 + 1, by omega⟩ s' = 0 :=
              D.mem_Usub_eq_zero_off_sU ch (fr.uBase_mem_Usub _) hs'
            simp [hs', hu0]⟩
  left_inv x := by
    apply Subtype.ext; funext s'
    simp only [divL, Pi.mul_apply]
    by_cases hs' : s' ∈ D.sU ch
    · have hLs' := fr.L_nz s' hs'
      rw [ite_eq_right hLs', ite_eq_right hLs']
      field_simp [hLs']
    · have hL0 : fr.L s' = 0 := D.mem_Usub_eq_zero_off_sU ch fr.L_mem_Usub hs'
      simp [hL0, x.2.1 s' hs']
  right_inv y := by
    apply Subtype.ext; apply Subtype.ext; funext s'
    simp only [divL, Pi.mul_apply]
    by_cases hs' : s' ∈ D.sU ch
    · have hLs' := fr.L_nz s' hs'
      rw [ite_eq_right hLs', ite_eq_right hLs']
      field_simp [hLs']
    · have hL0 : fr.L s' = 0 := D.mem_Usub_eq_zero_off_sU ch fr.L_mem_Usub hs'
      obtain ⟨v, _, hvy⟩ := y.1.2
      have hy0 : y.1.1 s' = 0 := by
        have := congrFun hvy s'; simp only [diagMul_apply, hL0, zero_mul] at this; exact this.symm
      simp [hL0, hy0]
  map_add' x₁ x₂ := by
    apply Subtype.ext; apply Subtype.ext; funext s'; simp; ring
  map_smul' c x := by
    apply Subtype.ext; apply Subtype.ext; funext s'; simp; ring

lemma finrank_Zsub_eq_ker_Fmap (fr : Frame D ch) :
    finrank F (D.Zsub ch) =
      finrank F (⨅ r : Fin (ch.n - 1), LinearMap.ker (fr.Fmap r) : Submodule F fr.Jsub) :=
  (ZsubEquivKerFmap fr).finrank_eq

/-- Index set `{ (a, b) ∈ Fin n × Fin n | a ≤ b }` of size `C(n + 1, 2) = n * (n + 1) / 2`. -/
abbrev SymIdx (n : ℕ) := { p : Fin n × Fin n // p.1 ≤ p.2 }

lemma card_symIdx (n : ℕ) : Fintype.card (SymIdx n) = n * (n + 1) / 2 := by
  have h1 : 2 * Fintype.card (SymIdx n) = n * (n + 1) := by
    let diag : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 = p.2
    let ltSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
    let gtSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.2 < p.1
    have hcard_all : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by simp
    have hcard_diag : diag.card = n := by
      have : diag.card = (Finset.univ : Finset (Fin n)).card :=
        Finset.card_bij (fun p _ => p.1)
          (fun _ _ => Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ heq => by
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            exact Prod.ext heq (h1.symm.trans (heq.trans h2)))
          (fun a _ => ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      simpa using this
    have hcard_sym : ltSet.card = gtSet.card :=
      Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => ⟨(p.2, p.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
    have hdisj1 : Disjoint ltSet gtSet := Finset.disjoint_left.mpr fun p h1 h2 =>
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hdisj2 : Disjoint (ltSet ∪ gtSet) diag := Finset.disjoint_left.mpr fun p h1 h2 => by
      have hd := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hlt | hgt
      · exact (ne_of_lt (Finset.mem_filter.mp hlt).2) hd
      · exact (ne_of_gt (Finset.mem_filter.mp hgt).2) hd
    have hunion : (ltSet ∪ gtSet) ∪ diag = Finset.univ := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        ltSet, gtSet, diag]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hsum : ltSet.card + gtSet.card + diag.card = n * n := by
      rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
        hunion, hcard_all]
    have hsym_union : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2) = ltSet ∪ diag := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, ltSet, diag]
      exact le_iff_lt_or_eq
    have hdisj_ld : Disjoint ltSet diag := Finset.disjoint_left.mpr fun p h1 h2 =>
      (ne_of_lt (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
    have hcard_le : Fintype.card (SymIdx n) = ltSet.card + diag.card := by
      rw [Fintype.card_subtype, hsym_union, Finset.card_union_of_disjoint hdisj_ld]
    have hnn : n * (n + 1) = n * n + n := by ring
    omega
  omega

/-- For any `x ∈ Zsub`, the `x U^2` quadric subspace spanned by `{ x * (u₁ * u₂) | u₁, u₂ ∈ Usub }`. -/
def xU2sub (D : MPDecomp F T) (ch : Chart F T) (x : D.Idx → F) : Submodule F (D.Idx → F) :=
  Submodule.span F (Set.range fun p : SymIdx ch.n => x * (D.uVec ch p.1.1 * D.uVec ch p.1.2))

lemma xU2sub_eq_span_of_basis (D : MPDecomp F T) (ch : Chart F T) (x : D.Idx → F)
    (e : Fin ch.n → D.Idx → F) (he_span : Submodule.span F (Set.range e) = D.Usub ch) :
    D.xU2sub ch x = Submodule.span F (Set.range fun p : SymIdx ch.n => x * (e p.1.1 * e p.1.2)) := by
  have hmem_of_span : ∀ (g : Fin ch.n → D.Idx → F),
      Submodule.span F (Set.range g) = D.Usub ch →
      ∀ u₁ ∈ D.Usub ch, ∀ u₂ ∈ D.Usub ch,
        x * (u₁ * u₂) ∈ Submodule.span F (Set.range fun p : SymIdx ch.n => x * (g p.1.1 * g p.1.2)) := by
    intro g hg u₁ hu₁ u₂ hu₂
    rw [← hg, Submodule.mem_span_range_iff_exists_fun] at hu₁ hu₂
    obtain ⟨c₁, rfl⟩ := hu₁
    obtain ⟨c₂, rfl⟩ := hu₂
    have hmul : x * ((∑ a : Fin ch.n, c₁ a • g a) * (∑ b : Fin ch.n, c₂ b • g b)) =
        ∑ a : Fin ch.n, ∑ b : Fin ch.n, (c₁ a * c₂ b) • (x * (g a * g b)) := by
      funext s'
      simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; ring
    rw [hmul]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_
    by_cases hab : a ≤ b
    · exact Submodule.subset_span ⟨⟨(a, b), hab⟩, rfl⟩
    · have hba : b ≤ a := le_of_not_ge hab
      have hcomm : x * (g a * g b) = x * (g b * g a) := by funext s'; simp [mul_comm]
      rw [hcomm]
      exact Submodule.subset_span ⟨⟨(b, a), hba⟩, rfl⟩
  apply le_antisymm
  · rw [xU2sub, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact hmem_of_span e he_span _ (Submodule.subset_span ⟨p.1.1, rfl⟩)
      _ (Submodule.subset_span ⟨p.1.2, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    have hmem : ∀ r : Fin ch.n, e r ∈ D.Usub ch := fun r => by
      rw [← he_span]; exact Submodule.subset_span ⟨r, rfl⟩
    exact hmem_of_span (D.uVec ch) rfl _ (hmem p.1.1) _ (hmem p.1.2)

/-- **§3.1 Single-Conductor Quadric Defect Bound**:
    for any nonzero `x ∈ Zsub`, `C(n + 1, 2) ≤ dim (x U^2) + defect`. -/
theorem quadric_dim_ge_sub_defect (D : MPDecomp F T) (ch : Chart F T)
    {x : D.Idx → F} (hx : x ∈ D.Zsub ch) (hx0 : x ≠ 0) :
    ch.n * (ch.n + 1) / 2 ≤ finrank F (D.xU2sub ch x) + ch.defect := by
  -- 1. Build a normalized basis `ubar` of `Usub` using `n` surjective coords on `x * Usub`.
  let xU : Submodule F (D.Idx → F) := (D.Usub ch).map (diagMul x)
  have hxU_dim : finrank F xU = ch.n := by
    have hinj : Function.Injective ((diagMul x).domRestrict (D.Usub ch)) := by
      intro u₁ u₂ h
      apply Subtype.ext
      have hdiff : (u₁.1 - u₂.1) * x = 0 := by
        have : x * (u₁.1 - u₂.1) = 0 := by
          change diagMul x (u₁.1 - u₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr h
        rwa [mul_comm] at this
      by_contra hne
      exact D.mul_ne_zero_of_mem_U_Z ch (Submodule.sub_mem _ u₁.2 u₂.2) (sub_ne_zero.mpr hne) hx hx0 hdiff
    have hrn := ((diagMul x).domRestrict (D.Usub ch)).finrank_range_add_finrank_ker
    have hr : LinearMap.range ((diagMul x).domRestrict (D.Usub ch)) = xU := by
      ext y; simp [xU, Submodule.mem_map]
    rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Usub ch] at hrn
    exact hrn
  obtain ⟨idx, hsurj⟩ := exists_surj_coords xU ch.n (by rw [hxU_dim])
  have hex_u : ∀ r : Fin ch.n, ∃ u ∈ D.Usub ch, ∀ t : Fin ch.n, (x * u) (idx t) = if t = r then 1 else 0 := by
    intro r
    obtain ⟨⟨w, u, hu, rfl⟩, hwt⟩ := hsurj (Pi.single r 1)
    exact ⟨u, hu, fun t => by simpa [Pi.single_apply] using congrFun hwt t⟩
  choose ubar hubar_mem hubar_eval using hex_u
  have hubar_li : LinearIndependent F ubar := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    have hmul : (x * ∑ r : Fin ch.n, c r • ubar r) (idx t) = 0 := by rw [hc, mul_zero]; rfl
    have hexp : (x * ∑ r : Fin ch.n, c r • ubar r) (idx t) = c t := by
      simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_eq_single t]
      · have h1 := hubar_eval t t
        simp only [Pi.mul_apply, ↓reduceIte] at h1
        calc x (idx t) * (c t * ubar t (idx t)) = c t * (x (idx t) * ubar t (idx t)) := by ring
          _ = c t := by rw [h1, mul_one]
      · intro r _ hrt
        have h0 := hubar_eval r t
        simp only [Pi.mul_apply, ite_eq_right (Ne.symm hrt)] at h0
        calc x (idx t) * (c r * ubar r (idx t)) = c r * (x (idx t) * ubar r (idx t)) := by ring
          _ = 0 := by rw [h0, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ t)).elim
    exact hexp.symm.trans hmul
  have hubar_span : Submodule.span F (Set.range ubar) = D.Usub ch := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact hubar_mem r
    · rw [finrank_span_eq_card hubar_li, Fintype.card_fin, D.finrank_Usub ch]
  have hx_idx_nz : ∀ r : Fin ch.n, x (idx r) ≠ 0 := fun r h0 => by
    have h1 := hubar_eval r r
    simp only [Pi.mul_apply, h0, zero_mul, ↓reduceIte] at h1
    exact zero_ne_one h1
  have hubar_diag_nz : ∀ r : Fin ch.n, ubar r (idx r) ≠ 0 := fun r h0 => by
    have h1 := hubar_eval r r
    simp only [Pi.mul_apply, h0, mul_zero, ↓reduceIte] at h1
    exact zero_ne_one h1
  have hubar_off_zero : ∀ r t : Fin ch.n, t ≠ r → ubar r (idx t) = 0 := fun r t htr => by
    have h0 := hubar_eval r t
    simp only [Pi.mul_apply, ite_eq_right htr] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hx_idx_nz t)
  -- Express `ubar r = ∑ i, C_u r i • uVec i` with invertible `C_u`, and `vbar r = ∑ j, D_v r j • vVec j`.
  have hexC : ∀ r : Fin ch.n, ∃ c : Fin ch.n → F, ∑ i : Fin ch.n, c i • D.uVec ch i = ubar r := fun r =>
    (Submodule.mem_span_range_iff_exists_fun F).mp (hubar_mem r)
  choose Cu hCu using hexC
  let Cmat : Matrix (Fin ch.n) (Fin ch.n) F := fun r i => Cu r i
  have hCmat_unit : IsUnit Cmat := by
    have hCT_inj : Function.Injective Cmatᵀ.mulVec := by
      change Function.Injective Cmatᵀ.mulVecLin
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro d hd
      have hcomb : ∑ r : Fin ch.n, d r • ubar r = 0 := by
        simp_rw [← hCu, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro i _
        rw [← Finset.sum_smul]
        have hi : (∑ r : Fin ch.n, d r * Cu r i) = 0 := by
          have h := congrFun hd i
          change ∑ r : Fin ch.n, Cmat r i * d r = 0 at h
          simpa [Cmat, mul_comm] using h
        rw [hi, zero_smul]
      exact funext (Fintype.linearIndependent_iff.mp hubar_li d hcomb)
    have hCT_unit : IsUnit Cmatᵀ := Matrix.mulVec_injective_iff_isUnit.mp hCT_inj
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [← Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hCT_unit)
  have hexV : ∀ r : Fin ch.n, ∃ v ∈ D.Vsub ch, D.projU ch v = ubar r * x := fun r =>
    hx.2 (ubar r) (hubar_mem r)
  choose vbar hvbar_mem hvbar_proj using hexV
  have hvbar_li : LinearIndependent F vbar := by
    rw [Fintype.linearIndependent_iff]
    intro d hd
    have hproj0 : (∑ r : Fin ch.n, d r • ubar r) * x = 0 := by
      have h1 : D.projU ch (∑ r : Fin ch.n, d r • vbar r) = 0 := by rw [hd, map_zero]
      rw [map_sum] at h1
      have h2 : ∑ r : Fin ch.n, D.projU ch (d r • vbar r) = (∑ r : Fin ch.n, d r • ubar r) * x := by
        simp_rw [map_smul, hvbar_proj]
        funext s'; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
      exact h2.symm.trans h1
    have hu0 : ∑ r : Fin ch.n, d r • ubar r = 0 := by
      by_contra hne
      exact D.mul_ne_zero_of_mem_U_Z ch
        (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hubar_mem r)) hne hx hx0 hproj0
    exact Fintype.linearIndependent_iff.mp hubar_li d hu0
  have hexD : ∀ r : Fin ch.n, ∃ d : Fin ch.m → F, ∑ j : Fin ch.m, d j • D.vVec ch j = vbar r := fun r =>
    (Submodule.mem_span_range_iff_exists_fun F).mp (hvbar_mem r)
  choose Dv hDv using hexD
  -- 2. Define the quadric map `Φbar : (SymIdx n → F) →ₗ[F] (D.Idx → F)` and map its kernel into `ker ordStackMap`.
  let Φbar : (SymIdx ch.n → F) →ₗ[F] (D.Idx → F) :=
    { toFun := fun α => ∑ p : SymIdx ch.n, α p • (x * (ubar p.1.1 * ubar p.1.2))
      map_add' := fun α₁ α₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c α => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hΦ_range : LinearMap.range Φbar = D.xU2sub ch x := by
    rw [D.xU2sub_eq_span_of_basis ch x ubar hubar_span]
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun, Φbar, LinearMap.coe_mk,
      AddHom.coe_mk]
  have hdiag_zero : ∀ α ∈ LinearMap.ker Φbar, ∀ r : Fin ch.n, α ⟨(r, r), le_rfl⟩ = 0 := by
    intro α hα r
    have h0 : Φbar α (idx r) = 0 := congrFun (LinearMap.mem_ker.mp hα) (idx r)
    simp only [Φbar, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      Pi.mul_apply, smul_eq_mul] at h0
    rw [Finset.sum_eq_single ⟨(r, r), le_rfl⟩] at h0
    · have h1 := hubar_eval r r
      simp only [Pi.mul_apply, ↓reduceIte] at h1
      have hterm : α ⟨(r, r), le_rfl⟩ * (x (idx r) * (ubar r (idx r) * ubar r (idx r))) =
          α ⟨(r, r), le_rfl⟩ * ubar r (idx r) := by
        calc α ⟨(r, r), le_rfl⟩ * (x (idx r) * (ubar r (idx r) * ubar r (idx r)))
            = α ⟨(r, r), le_rfl⟩ * ((x (idx r) * ubar r (idx r)) * ubar r (idx r)) := by ring
          _ = α ⟨(r, r), le_rfl⟩ * ubar r (idx r) := by rw [h1, one_mul]
      rw [hterm] at h0
      exact (mul_eq_zero.mp h0).resolve_right (hubar_diag_nz r)
    · intro p _ hp
      by_cases h1 : p.1.1 = r
      · have h2 : p.1.2 ≠ r := fun h2 => hp (Subtype.ext (Prod.ext h1 h2))
        rw [hubar_off_zero p.1.2 r (Ne.symm h2), mul_zero, mul_zero, mul_zero]
      · rw [hubar_off_zero p.1.1 r (Ne.symm h1), zero_mul, mul_zero, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  let Xmap : (SymIdx ch.n → F) →ₗ[F] (Fin ch.n × Fin ch.m → F) :=
    { toFun := fun α ij =>
        ∑ p : SymIdx ch.n,
          if p.1.1 < p.1.2 then α p * (Cu p.1.1 ij.1 * Dv p.1.2 ij.2 + Cu p.1.2 ij.1 * Dv p.1.1 ij.2)
          else 0
      map_add' := fun α₁ α₂ => by
        funext ij; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro p _; split_ifs <;> ring
      map_smul' := fun c α => by
        funext ij; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _; split_ifs <;> ring }
  -- `Xmap` maps `ker Φbar` into `ker ch.ordStackMap`!
  have hX_ker : ∀ α ∈ LinearMap.ker Φbar, Xmap α ∈ LinearMap.ker ch.ordStackMap := by
    intro α hα
    rw [LinearMap.mem_ker]
    funext lam c
    let dF := ch.deriv lam
    let du : Fin ch.n → D.Idx → F := fun a s' => dF (ubar a s')
    let dv : Fin ch.n → D.Idx → F := fun b s' => dF (vbar b s')
    -- Key identity 1: `D.WLin (du a * vbar b) = ∑ i, ∑ j, Cu a i * Dv b j * sliceMap (aLift lam i) (b j)`.
    have hW_du : ∀ (a b : Fin ch.n),
        D.WLin (du a * vbar b) =
        ∑ i : Fin ch.n, ∑ j : Fin ch.m, (Cu a i * Dv b j) •
          sliceMap T (ch.aLift (ch.ordEmb lam) i) (ch.b j) := by
      intro a b
      have hdu_split : du a =
          (∑ i : Fin ch.n, Cu a i • D.alphaLin (ch.aLift (ch.ordEmb lam) i)) +
          (∑ i : Fin ch.n, dF (Cu a i) • D.uVec ch i) := by
        funext s'
        simp only [du, ← hCu a, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, map_sum]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        have hda : dF (D.uVec ch i s') = D.alphaLin (ch.aLift (ch.ordEmb lam) i) s' := by
          change dF (evalMaskF (ch.a i) (D.p s'.1).x) = evalMaskF (ch.aLift (ch.ordEmb lam) i) (D.p s'.1).x
          rw [deriv_evalMaskF]
          congr 1; funext x₀; exact (ch.hordA lam i x₀).symm
        rw [hda]; ring
      have hUV0 : D.WLin ((∑ i : Fin ch.n, dF (Cu a i) • D.uVec ch i) * vbar b) = 0 :=
        D.UVsub_le_Hker ch (D.mul_mem_UVsub ch
          (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
          (hvbar_mem b))
      rw [hdu_split, add_mul, map_add, hUV0, add_zero, ← hDv b]
      have hmul : (∑ i : Fin ch.n, Cu a i • D.alphaLin (ch.aLift (ch.ordEmb lam) i)) *
          (∑ j : Fin ch.m, Dv b j • D.vVec ch j) =
          ∑ i : Fin ch.n, ∑ j : Fin ch.m, (Cu a i * Dv b j) •
            (D.alphaLin (ch.aLift (ch.ordEmb lam) i) * D.vVec ch j) := by
        funext s'
        simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hmul, map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [map_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [map_smul, vVec, ← D.sliceMap_eq]
    -- Key identity 2: `D.WLin (ubar a * dv b) = ∑ i, ∑ j, Cu a i * Dv b j * sliceMap (aLift lam i) (b j)`.
    have hW_dv : ∀ (a b : Fin ch.n),
        D.WLin (ubar a * dv b) =
        ∑ i : Fin ch.n, ∑ j : Fin ch.m, (Cu a i * Dv b j) •
          sliceMap T (ch.aLift (ch.ordEmb lam) i) (ch.b j) := by
      intro a b
      have hdv_split : dv b =
          (∑ j : Fin ch.m, Dv b j • D.betaLin (ch.bLift (ch.ordEmb lam) j)) +
          (∑ j : Fin ch.m, dF (Dv b j) • D.vVec ch j) := by
        funext s'
        simp only [dv, ← hDv b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, map_sum]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        have hdb : dF (D.vVec ch j s') = D.betaLin (ch.bLift (ch.ordEmb lam) j) s' := by
          change dF (evalMaskF (ch.b j) (D.p s'.1).y) = evalMaskF (ch.bLift (ch.ordEmb lam) j) (D.p s'.1).y
          rw [deriv_evalMaskF]
          congr 1; funext y₀; exact (ch.hordB lam j y₀).symm
        rw [hdb]; ring
      have hUV0 : D.WLin (ubar a * (∑ j : Fin ch.m, dF (Dv b j) • D.vVec ch j)) = 0 :=
        D.UVsub_le_Hker ch (D.mul_mem_UVsub ch (hubar_mem a)
          (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
      rw [hdv_split, mul_add, map_add, hUV0, add_zero, ← hCu a]
      have hmul : (∑ i : Fin ch.n, Cu a i • D.uVec ch i) *
          (∑ j : Fin ch.m, Dv b j • D.betaLin (ch.bLift (ch.ordEmb lam) j)) =
          ∑ i : Fin ch.n, ∑ j : Fin ch.m, (Cu a i * Dv b j) •
            (D.uVec ch i * D.betaLin (ch.bLift (ch.ordEmb lam) j)) := by
        funext s'
        simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hmul, map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [map_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [map_smul, uVec, ← D.sliceMap_eq, ← ch.hbalance]
    -- Pointwise identity: `(ubar a * dv b + du b * vbar a) s' = dF (x s') * ubar a s' * ubar b s'`.
    have hpt : ∀ (a b : Fin ch.n) (s' : D.Idx),
        (ubar a * dv b + du b * vbar a) s' = dF (x s') * ubar a s' * ubar b s' := by
      intro a b s'
      by_cases hs' : s' ∈ D.sU ch
      · have hva : vbar a s' = ubar a s' * x s' := by
          have := congrFun (hvbar_proj a) s'
          simpa [projU, hs'] using this
        have hvb : vbar b s' = ubar b s' * x s' := by
          have := congrFun (hvbar_proj b) s'
          simpa [projU, hs'] using this
        have hdvb : dv b s' = du b s' * x s' + ubar b s' * dF (x s') := by
          change dF (vbar b s') = _
          rw [hvb, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          change ubar b s' * dF (x s') + x s' * du b s' = _
          ring
        simp only [Pi.add_apply, Pi.mul_apply, hdvb, hva]
        have hcancel : ubar a s' * (du b s' * x s') + du b s' * (ubar a s' * x s') = 0 := by
          have heq : du b s' * (ubar a s' * x s') = ubar a s' * (du b s' * x s') := by ring
          rw [heq]; exact char2_add_self (F := F) _
        calc
          ubar a s' * (du b s' * x s' + ubar b s' * dF (x s')) + du b s' * (ubar a s' * x s')
              = (ubar a s' * (du b s' * x s') + du b s' * (ubar a s' * x s')) +
                dF (x s') * ubar a s' * ubar b s' := by ring
          _ = dF (x s') * ubar a s' * ubar b s' := by rw [hcancel, zero_add]
      · have hua0 : ubar a s' = 0 := D.mem_Usub_eq_zero_off_sU ch (hubar_mem a) hs'
        have hub0 : ubar b s' = 0 := D.mem_Usub_eq_zero_off_sU ch (hubar_mem b) hs'
        have hdub0 : du b s' = 0 := by change dF (ubar b s') = 0; rw [hub0, map_zero]
        simp [hua0, hub0, hdub0]
    -- Expand `ch.ordStackMap (Xmap α) lam` as `D.WLin` of a zero vector!
    have hsum_vec : (∑ p : SymIdx ch.n,
        if p.1.1 < p.1.2 then α p • (ubar p.1.1 * dv p.1.2 + du p.1.2 * vbar p.1.1) else 0) = 0 := by
      funext s'
      rw [Finset.sum_apply, Pi.zero_apply]
      by_cases hxs' : x s' = 0
      · apply Finset.sum_eq_zero; intro p _
        split_ifs
        · simp only [Pi.smul_apply, smul_eq_mul, hpt, hxs', map_zero, zero_mul, mul_zero]
        · rfl
      · have hΦ0 : Φbar α s' = 0 := congrFun (LinearMap.mem_ker.mp hα) s'
        have hlt_eq : ∑ p : SymIdx ch.n, (if p.1.1 < p.1.2 then α p * (ubar p.1.1 s' * ubar p.1.2 s') else 0) = 0 := by
          have h1 : x s' * ∑ p : SymIdx ch.n,
              (if p.1.1 < p.1.2 then α p * (ubar p.1.1 s' * ubar p.1.2 s') else 0) = Φbar α s' := by
            simp only [Φbar, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
              Pi.mul_apply, smul_eq_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro p _
            by_cases hlt : p.1.1 < p.1.2
            · simp [hlt]; ring
            · have heq : p.1.1 = p.1.2 := le_antisymm p.2 (not_lt.mp hlt)
              have hp_eq : p = ⟨(p.1.1, p.1.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl heq.symm)
              rw [ite_eq_right hlt, mul_zero, hp_eq, hdiag_zero α hα p.1.1, zero_mul]
          exact (mul_eq_zero.mp (h1.trans hΦ0)).resolve_left hxs'
        calc
          ∑ p : SymIdx ch.n,
              (if p.1.1 < p.1.2 then α p • (ubar p.1.1 * dv p.1.2 + du p.1.2 * vbar p.1.1) else 0) s'
              = dF (x s') * ∑ p : SymIdx ch.n,
                (if p.1.1 < p.1.2 then α p * (ubar p.1.1 s' * ubar p.1.2 s') else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro p _
            split_ifs
            · simp only [Pi.smul_apply, smul_eq_mul, hpt]; ring
            · simp
          _ = 0 := by rw [hlt_eq, mul_zero]
    -- Relate `ch.ordStackMap (Xmap α) lam c` to `D.WLin (...) c`.
    have hEq_lam : ch.ordStackMap (Xmap α) lam =
        D.WLin (∑ p : SymIdx ch.n,
          if p.1.1 < p.1.2 then α p • (ubar p.1.1 * dv p.1.2 + du p.1.2 * vbar p.1.1) else 0) := by
      rw [map_sum]
      funext c'
      simp only [Chart.ordStackMap, Xmap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
      have hlhs : (∑ i : Fin ch.n, ∑ j : Fin ch.m,
          (∑ p : SymIdx ch.n,
            if p.1.1 < p.1.2 then α p * (Cu p.1.1 i * Dv p.1.2 j + Cu p.1.2 i * Dv p.1.1 j) else 0) *
            sliceMap T (ch.aLift (ch.ordEmb lam) i) (ch.b j) c') =
          ∑ p : SymIdx ch.n,
            (if p.1.1 < p.1.2 then
              α p * ((∑ i : Fin ch.n, ∑ j : Fin ch.m, (Cu p.1.1 i * Dv p.1.2 j) •
                  sliceMap T (ch.aLift (ch.ordEmb lam) i) (ch.b j)) c' +
                (∑ i : Fin ch.n, ∑ j : Fin ch.m, (Cu p.1.2 i * Dv p.1.1 j) •
                  sliceMap T (ch.aLift (ch.ordEmb lam) i) (ch.b j)) c')
            else 0) := by
        simp_rw [Finset.sum_mul]
        have hswap : ∀ i : Fin ch.n,
            (∑ j : Fin ch.m, ∑ p : SymIdx ch.n,
              (if p.1.1 < p.1.2 then α p * (Cu p.1.1 i * Dv p.1.2 j + Cu p.1.2 i * Dv p.1.1 j) else 0) *
                sliceMap T (ch.aLift (ch.ordEmb lam) i) (ch.b j) c') =
            ∑ p : SymIdx ch.n, ∑ j : Fin ch.m,
              (if p.1.1 < p.1.2 then α p * (Cu p.1.1 i * Dv p.1.2 j + Cu p.1.2 i * Dv p.1.1 j) else 0) *
                sliceMap T (ch.aLift (ch.ordEmb lam) i) (ch.b j) c' := fun i => Finset.sum_comm
        simp_rw [hswap]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _
        by_cases hlt : p.1.1 < p.1.2
        · simp only [hlt, ↓reduceIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _; ring
        · simp [hlt]
      rw [hlhs]
      apply Finset.sum_congr rfl; intro p _
      by_cases hlt : p.1.1 < p.1.2
      · simp only [hlt, ↓reduceIte, map_smul, map_add, hW_dv p.1.1 p.1.2, hW_du p.1.2 p.1.1,
          Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      · simp [hlt]
    rw [congrFun hEq_lam c, hsum_vec, map_zero]; rfl
  -- 3. `Xmap` restricted to `ker Φbar` is injective!
  have hX_inj : ∀ α ∈ LinearMap.ker Φbar, Xmap α = 0 → α = 0 := by
    intro α hα hX0
    -- For each `i : Fin ch.n`, `∑ j, Xmap α (i, j) • vVec j = 0`.
    have hvsum : ∀ i : Fin ch.n,
        ∑ p : SymIdx ch.n,
          (if p.1.1 < p.1.2 then α p • (Cu p.1.1 i • vbar p.1.2 + Cu p.1.2 i • vbar p.1.1) else 0) = 0 := by
      intro i
      have h0 : ∑ j : Fin ch.m, Xmap α (i, j) • D.vVec ch j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [congrFun hX0 (i, j)]; simp
      refine Eq.trans ?_ h0
      symm
      simp only [Xmap, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      by_cases hlt : p.1.1 < p.1.2
      · simp only [hlt, ↓reduceIte, ← hDv p.1.1, ← hDv p.1.2, Finset.smul_sum, smul_add, smul_smul,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [← add_smul]; congr 1; ring
      · simp [hlt]
    -- Invert `Cmat` to isolate each row `r₀ : Fin ch.n`!
    obtain ⟨CinvR, hCmul⟩ := isUnit_iff_exists_inv.mp hCmat_unit
    have hdelta : ∀ r r₀ : Fin ch.n, ∑ i : Fin ch.n, Cu r i * CinvR i r₀ = if r = r₀ then 1 else 0 := fun r r₀ => by
      have h := congrFun (congrFun hCmul r) r₀
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact h
    have hoff_zero : ∀ p : SymIdx ch.n, p.1.1 < p.1.2 → α p = 0 := by
      intro p₀ hp₀
      let r₀ := p₀.1.1
      have hcomb : ∑ i : Fin ch.n, CinvR i r₀ •
          (∑ p : SymIdx ch.n,
            if p.1.1 < p.1.2 then α p • (Cu p.1.1 i • vbar p.1.2 + Cu p.1.2 i • vbar p.1.1) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hvsum i, smul_zero]
      simp_rw [Finset.smul_sum] at hcomb
      rw [Finset.sum_comm] at hcomb
      -- Rewrite as `∑ s : Fin ch.n, coeff s • vbar s = 0`.
      let coeff : Fin ch.n → F := fun s =>
        if h1 : r₀ < s then α ⟨(r₀, s), le_of_lt h1⟩
        else if h2 : s < r₀ then α ⟨(s, r₀), le_of_lt h2⟩
        else 0
      have hEq_comb : (∑ p : SymIdx ch.n, ∑ i : Fin ch.n, CinvR i r₀ •
          (if p.1.1 < p.1.2 then α p • (Cu p.1.1 i • vbar p.1.2 + Cu p.1.2 i • vbar p.1.1) else 0)) =
          ∑ s : Fin ch.n, coeff s • vbar s := by
        have hinner : ∀ p : SymIdx ch.n,
            (∑ i : Fin ch.n, CinvR i r₀ •
              (if p.1.1 < p.1.2 then α p • (Cu p.1.1 i • vbar p.1.2 + Cu p.1.2 i • vbar p.1.1) else 0)) =
            if p.1.1 < p.1.2 then
              (if p.1.1 = r₀ then α p • vbar p.1.2 else 0) +
              (if p.1.2 = r₀ then α p • vbar p.1.1 else 0)
            else 0 := by
          intro p
          by_cases hlt : p.1.1 < p.1.2
          · simp only [hlt, ↓reduceIte, smul_add, smul_smul, Finset.sum_add_distrib]
            congr 1
            · rw [← Finset.sum_smul]
              have hc : (∑ i : Fin ch.n, CinvR i r₀ * (α p * Cu p.1.1 i)) =
                  if p.1.1 = r₀ then α p else 0 := by
                calc
                  ∑ i : Fin ch.n, CinvR i r₀ * (α p * Cu p.1.1 i)
                      = α p * ∑ i : Fin ch.n, Cu p.1.1 i * CinvR i r₀ := by
                    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
                  _ = α p * (if p.1.1 = r₀ then 1 else 0) := by rw [hdelta p.1.1 r₀]
                  _ = if p.1.1 = r₀ then α p else 0 := by split_ifs <;> simp
              rw [hc]; split_ifs <;> simp
            · rw [← Finset.sum_smul]
              have hc : (∑ i : Fin ch.n, CinvR i r₀ * (α p * Cu p.1.2 i)) =
                  if p.1.2 = r₀ then α p else 0 := by
                calc
                  ∑ i : Fin ch.n, CinvR i r₀ * (α p * Cu p.1.2 i)
                      = α p * ∑ i : Fin ch.n, Cu p.1.2 i * CinvR i r₀ := by
                    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
                  _ = α p * (if p.1.2 = r₀ then 1 else 0) := by rw [hdelta p.1.2 r₀]
                  _ = if p.1.2 = r₀ then α p else 0 := by split_ifs <;> simp
              rw [hc]; split_ifs <;> simp
          · simp [hlt]
        simp_rw [hinner]
        -- Split into the two sums over `p` and evaluate each against `coeff s • vbar s`!
        have hsplit : (∑ p : SymIdx ch.n,
            if p.1.1 < p.1.2 then
              (if p.1.1 = r₀ then α p • vbar p.1.2 else 0) +
              (if p.1.2 = r₀ then α p • vbar p.1.1 else 0)
            else 0) =
            (∑ p : SymIdx ch.n, if p.1.1 < p.1.2 ∧ p.1.1 = r₀ then α p • vbar p.1.2 else 0) +
            (∑ p : SymIdx ch.n, if p.1.1 < p.1.2 ∧ p.1.2 = r₀ then α p • vbar p.1.1 else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro p _
          by_cases h1 : p.1.1 < p.1.2 <;> by_cases h2 : p.1.1 = r₀ <;> by_cases h3 : p.1.2 = r₀ <;>
            simp [h1, h2, h3]
        rw [hsplit]
        have hS1 : (∑ p : SymIdx ch.n, if p.1.1 < p.1.2 ∧ p.1.1 = r₀ then α p • vbar p.1.2 else 0) =
            ∑ s : Fin ch.n, if h1 : r₀ < s then α ⟨(r₀, s), le_of_lt h1⟩ • vbar s else 0 := by
          rw [← Finset.sum_filter]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin ch.n => r₀ < s)]
          have h0 : ∑ s ∈ Finset.univ.filter (fun s : Fin ch.n => ¬ r₀ < s),
              (if h1 : r₀ < s then α ⟨(r₀, s), le_of_lt h1⟩ • vbar s else 0) = 0 :=
            Finset.sum_eq_zero fun s hs => dite_eq_right (Finset.mem_filter.mp hs).2
          rw [h0, add_zero]
          apply Finset.sum_bij (fun p _ => p.1.2)
          · intro p hp
            have h := (Finset.mem_filter.mp hp).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2 ▸ h.1⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            exact Subtype.ext (Prod.ext (h1.2.trans h2.2.symm) heq)
          · intro s hs
            have hlt : r₀ < s := (Finset.mem_filter.mp hs).2
            exact ⟨⟨(r₀, s), le_of_lt hlt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, rfl⟩, rfl⟩
          · intro p hp
            have h := (Finset.mem_filter.mp hp).2
            have hlt : r₀ < p.1.2 := h.2 ▸ h.1
            rw [dite_eq_left hlt]
            congr 1; congr 1
            exact Subtype.ext (Prod.ext h.2 rfl)
        have hS2 : (∑ p : SymIdx ch.n, if p.1.1 < p.1.2 ∧ p.1.2 = r₀ then α p • vbar p.1.1 else 0) =
            ∑ s : Fin ch.n, if h2 : s < r₀ then α ⟨(s, r₀), le_of_lt h2⟩ • vbar s else 0 := by
          rw [← Finset.sum_filter]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin ch.n => s < r₀)]
          have h0 : ∑ s ∈ Finset.univ.filter (fun s : Fin ch.n => ¬ s < r₀),
              (if h2 : s < r₀ then α ⟨(s, r₀), le_of_lt h2⟩ • vbar s else 0) = 0 :=
            Finset.sum_eq_zero fun s hs => dite_eq_right (Finset.mem_filter.mp hs).2
          rw [h0, add_zero]
          apply Finset.sum_bij (fun p _ => p.1.1)
          · intro p hp
            have h := (Finset.mem_filter.mp hp).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2 ▸ h.1⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            exact Subtype.ext (Prod.ext heq (h1.2.trans h2.2.symm))
          · intro s hs
            have hlt : s < r₀ := (Finset.mem_filter.mp hs).2
            exact ⟨⟨(s, r₀), le_of_lt hlt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, rfl⟩, rfl⟩
          · intro p hp
            have h := (Finset.mem_filter.mp hp).2
            have hlt : p.1.1 < r₀ := h.2 ▸ h.1
            rw [dite_eq_left hlt]
            congr 1; congr 1
            exact Subtype.ext (Prod.ext rfl h.2)
        rw [hS1, hS2, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro s _
        by_cases h1 : r₀ < s
        · have h2 : ¬ s < r₀ := not_lt.mpr (le_of_lt h1)
          simp [coeff, h1, h2]
        · by_cases h2 : s < r₀
          · simp [coeff, h1, h2]
          · simp [coeff, h1, h2]
      rw [hEq_comb] at hcomb
      have hc0 := Fintype.linearIndependent_iff.mp hvbar_li coeff hcomb p₀.1.2
      have hlt : r₀ < p₀.1.2 := hp₀
      simpa [coeff, hlt] using hc0
    funext p
    by_cases hlt : p.1.1 < p.1.2
    · exact hoff_zero p hlt
    · have heq : p.1.1 = p.1.2 := le_antisymm p.2 (not_lt.mp hlt)
      have hp_eq : p = ⟨(p.1.1, p.1.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl heq.symm)
      rw [hp_eq]
      exact hdiag_zero α hα p.1.1
  -- 4. Inject `ker Φbar` into `ker ch.ordStackMap` (`dim ≤ defect`) and apply rank-nullity!
  let emb : LinearMap.ker Φbar →ₗ[F] LinearMap.ker ch.ordStackMap :=
    { toFun := fun α => ⟨Xmap α.1, hX_ker α.1 α.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add Xmap _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul Xmap _ _) }
  have hemb_inj : Function.Injective emb := by
    intro α₁ α₂ h
    apply Subtype.ext
    have hsub : Xmap (α₁.1 - α₂.1) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val h)
    exact sub_eq_zero.mp (hX_inj (α₁.1 - α₂.1) (Submodule.sub_mem _ α₁.2 α₂.2) hsub)
  have hker_le : finrank F (LinearMap.ker Φbar) ≤ ch.defect := by
    have h1 := (LinearEquiv.ofInjective emb hemb_inj).finrank_eq
    have h2 := Submodule.finrank_le (LinearMap.range emb)
    have hdef : finrank F (LinearMap.ker ch.ordStackMap) ≤ ch.defect := ch.hdefect
    exact (h1.le.trans h2).trans hdef
  have hrn := Φbar.finrank_range_add_finrank_ker
  rw [hΦ_range, Module.finrank_fintype_fun_eq_card, card_symIdx] at hrn
  omega

/-- At `defect = 0`, for any nonzero `x ∈ Zsub` and any basis `e` of `Usub`,
    the `C(n + 1, 2)` quadrics `x * (e i * e j)` (`i ≤ j`) are linearly independent! -/
theorem quadric_linearIndependent (D : MPDecomp F T) (ch : Chart F T)
    (hdef0 : ch.defect = 0) {x : D.Idx → F} (hx : x ∈ D.Zsub ch) (hx0 : x ≠ 0)
    (e : Fin ch.n → D.Idx → F) (he_span : Submodule.span F (Set.range e) = D.Usub ch) :
    LinearIndependent F (fun p : SymIdx ch.n => x * (e p.1.1 * e p.1.2)) := by
  have hdim_ge : ch.n * (ch.n + 1) / 2 ≤ finrank F (D.xU2sub ch x) := by
    have h := D.quadric_dim_ge_sub_defect ch hx hx0
    omega
  rw [D.xU2sub_eq_span_of_basis ch x e he_span] at hdim_ge
  have hcard : Fintype.card (SymIdx ch.n) = ch.n * (ch.n + 1) / 2 := card_symIdx ch.n
  have hle : finrank F (Submodule.span F (Set.range fun p : SymIdx ch.n => x * (e p.1.1 * e p.1.2))) ≤
      Fintype.card (SymIdx ch.n) := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le
  exact linearIndependent_iff_card_eq_finrank_span.mpr (by
    rw [Set.finrank]
    omega)

/-- **§3.1 Conductor Quadric Bound**:
    whenever `z = dim Zsub ≥ 1`, `C(n + 1, 2) + z - 1 ≤ dim (U^2 Z) + defect`
    (and hence `C(n + 1, 2) + z - 1 ≤ dim (U V) + defect`). -/
theorem conductor_quadric_bound (D : MPDecomp F T) (ch : Chart F T)
    (hz : 1 ≤ finrank F (D.Zsub ch)) :
    ch.n * (ch.n + 1) / 2 + finrank F (D.Zsub ch) ≤ finrank F (D.U2Zsub ch) + ch.defect + 1 := by
  set z := finrank F (D.Zsub ch)
  have hn0 : 0 < ch.n := by have := ch.hn; omega
  let L₀ : D.Idx → F := D.uVec ch ⟨0, hn0⟩
  have hL₀_mem : L₀ ∈ D.Usub ch := Submodule.subset_span ⟨⟨0, hn0⟩, rfl⟩
  have hL₀_ne : L₀ ≠ 0 := (D.uVec_linearIndependent ch).ne_zero ⟨0, hn0⟩
  let L2Z : Submodule F (D.Idx → F) := (D.Zsub ch).map (diagMul (L₀ * L₀))
  have hL2Z_le : L2Z ≤ D.U2Zsub ch := by
    rintro _ ⟨x, hx, rfl⟩
    change L₀ * L₀ * x ∈ D.U2Zsub ch
    rw [mul_assoc]
    exact D.mul_mul_mem_U2Zsub ch hL₀_mem hL₀_mem hx
  have hL2Z_dim : finrank F L2Z = z := by
    have hinj : Function.Injective ((diagMul (L₀ * L₀)).domRestrict (D.Zsub ch)) := by
      intro x₁ x₂ h
      apply Subtype.ext
      have hdiff : L₀ * (L₀ * (x₁.1 - x₂.1)) = 0 := by
        have h1 : (L₀ * L₀) * (x₁.1 - x₂.1) = 0 := by
          change diagMul (L₀ * L₀) (x₁.1 - x₂.1) = 0
          rw [map_sub]; exact sub_eq_zero.mpr h
        rwa [mul_assoc] at h1
      obtain ⟨v, hvV, hvp⟩ := (Submodule.sub_mem _ x₁.2 x₂.2).2 L₀ hL₀_mem
      have hLv0 : L₀ * v = 0 := by
        rw [← D.mul_projU_eq_mul ch hL₀_mem, hvp]; exact hdiff
      have hv0 : v = 0 := by
        by_contra hne
        exact D.mul_ne_zero_of_mem_U_V ch hL₀_mem hL₀_ne hvV hne hLv0
      have hLx0 : L₀ * (x₁.1 - x₂.1) = 0 := by rw [← hvp, hv0, map_zero]
      by_contra hne
      exact D.mul_ne_zero_of_mem_U_Z ch hL₀_mem hL₀_ne (Submodule.sub_mem _ x₁.2 x₂.2)
        (sub_ne_zero.mpr hne) hLx0
    have hrn := ((diagMul (L₀ * L₀)).domRestrict (D.Zsub ch)).finrank_range_add_finrank_ker
    have hr : LinearMap.range ((diagMul (L₀ * L₀)).domRestrict (D.Zsub ch)) = L2Z := by
      ext y; simp [L2Z, Submodule.mem_map]
    rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at hrn
    exact hrn
  obtain ⟨idxZ, hsurj⟩ := exists_surj_coords L2Z (z - 1) (by rw [hL2Z_dim]; omega)
  let evZ : D.Zsub ch →ₗ[F] (Fin (z - 1) → F) :=
    { toFun := fun x t => x.1 (idxZ t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_ne : LinearMap.ker evZ ≠ ⊥ := by
    intro hbot
    have hrn := evZ.finrank_range_add_finrank_ker
    rw [hbot, finrank_bot, add_zero] at hrn
    have hle : finrank F (LinearMap.range evZ) ≤ z - 1 := by
      have := Submodule.finrank_le (LinearMap.range evZ)
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    omega
  obtain ⟨⟨x, hxZ⟩, hx_ker, hx_ne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hx0 : x ≠ 0 := fun h => hx_ne_sub (Subtype.ext h)
  have hx_zero_idx : ∀ t : Fin (z - 1), x (idxZ t) = 0 := fun t => congrFun hx_ker t
  let evU2 : D.U2Zsub ch →ₗ[F] (Fin (z - 1) → F) :=
    { toFun := fun w t => w.1 (idxZ t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hevU2_surj : Function.Surjective evU2 := fun y => by
    obtain ⟨⟨w, hwL2Z⟩, hwy⟩ := hsurj y
    exact ⟨⟨w, hL2Z_le hwL2Z⟩, hwy⟩
  have hxU2_le : D.xU2sub ch x ≤ (LinearMap.ker evU2).map (D.U2Zsub ch).subtype := by
    rw [xU2sub, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    have hmem : x * (D.uVec ch p.1.1 * D.uVec ch p.1.2) ∈ D.U2Zsub ch := by
      have hcomm : x * (D.uVec ch p.1.1 * D.uVec ch p.1.2) =
          D.uVec ch p.1.1 * (D.uVec ch p.1.2 * x) := by funext s'; simp; ring
      rw [hcomm]
      exact D.mul_mul_mem_U2Zsub ch (Submodule.subset_span ⟨p.1.1, rfl⟩)
        (Submodule.subset_span ⟨p.1.2, rfl⟩) hxZ
    refine ⟨⟨_, hmem⟩, ?_, rfl⟩
    funext t
    change (x * (D.uVec ch p.1.1 * D.uVec ch p.1.2)) (idxZ t) = 0
    simp [hx_zero_idx t]
  have hrn := evU2.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hevU2_surj, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hker_dim : finrank F ((LinearMap.ker evU2).map (D.U2Zsub ch).subtype) =
      finrank F (LinearMap.ker evU2) :=
    (Submodule.equivMapOfInjective (D.U2Zsub ch).subtype Subtype.val_injective _).finrank_eq.symm
  have hmono := Submodule.finrank_mono hxU2_le
  rw [hker_dim] at hmono
  have hquad := D.quadric_dim_ge_sub_defect ch hxZ hx0
  omega

/-- **§3.2 Unique-Factorization Pair Intersection Bound (`defect = 0`)**:
    for linearly independent `x, y ∈ Zsub`, `dim (U x ⊓ U y) ≤ 1`. -/
theorem conductor_pair_inter_le_one (D : MPDecomp F T) (ch : Chart F T)
    (hdef0 : ch.defect = 0) {x y : D.Idx → F} (hx : x ∈ D.Zsub ch) (hy : y ∈ D.Zsub ch)
    (hxy : ∀ α β : F, α • x + β • y = 0 → α = 0 ∧ β = 0) :
    finrank F (((D.Usub ch).map (diagMul x)) ⊓ ((D.Usub ch).map (diagMul y)) :
      Submodule F (D.Idx → F)) ≤ 1 := by
  have hx0 : x ≠ 0 := fun h => by
    have := (hxy 1 0 (by simp [h])).1; exact one_ne_zero this
  have hy0 : y ≠ 0 := fun h => by
    have := (hxy 0 1 (by simp [h])).2; exact one_ne_zero this
  set I : Submodule F (D.Idx → F) := ((D.Usub ch).map (diagMul x)) ⊓ ((D.Usub ch).map (diagMul y))
  by_contra hgt
  have hge2 : 2 ≤ finrank F I := by omega
  let bI := Module.finBasis F I
  let w₁ : D.Idx → F := (bI ⟨0, by omega⟩).1
  let w₂ : D.Idx → F := (bI ⟨1, by omega⟩).1
  have hw₁_mem : w₁ ∈ I := (bI ⟨0, by omega⟩).2
  have hw₂_mem : w₂ ∈ I := (bI ⟨1, by omega⟩).2
  obtain ⟨a, haU, hax⟩ := hw₁_mem.1
  obtain ⟨b, hbU, hby⟩ := hw₁_mem.2
  obtain ⟨c, hcU, hcx⟩ := hw₂_mem.1
  obtain ⟨d, hdU, hdy⟩ := hw₂_mem.2
  -- `a, c` are linearly independent in `Usub`.
  have hac_li : LinearIndependent F ![a, c] := by
    rw [Fintype.linearIndependent_iff]
    intro coef hcoef
    have hmul : coef 0 • w₁ + coef 1 • w₂ = 0 := by
      have h0 : x * (coef 0 • a + coef 1 • c) = 0 := by
        have : coef 0 • a + coef 1 • c = 0 := by simpa [Fin.sum_univ_two] using hcoef
        rw [this, mul_zero]
      have h1 : x * (coef 0 • a + coef 1 • c) = coef 0 • w₁ + coef 1 • w₂ := by
        rw [mul_add]; congr 1
        · rw [← hax]; funext s'; simp [mul_left_comm]
        · rw [← hcx]; funext s'; simp [mul_left_comm]
      exact h1.symm.trans h0
    have hsub : coef 0 • bI ⟨0, by omega⟩ + coef 1 • bI ⟨1, by omega⟩ = 0 :=
      Subtype.ext hmul
    have hlin := bI.linearIndependent
    let coefAll : Fin (finrank F I) → F := fun r =>
      if r = ⟨0, by omega⟩ then coef 0 else if r = ⟨1, by omega⟩ then coef 1 else 0
    have hsum : ∑ r : Fin (finrank F I), coefAll r • bI r = 0 := by
      have hne01 : (⟨0, by omega⟩ : Fin (finrank F I)) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (finrank F I)))]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ r ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, coefAll r • bI r = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hr1 := (Finset.mem_erase.mp hr).1
          have hr0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [coefAll, hr0, hr1]
      rw [hrest, add_zero]
      simpa [coefAll, hne01.symm, add_assoc] using hsub
    have hall := Fintype.linearIndependent_iff.mp hlin coefAll hsum
    intro i; fin_cases i
    · simpa [coefAll] using hall ⟨0, by omega⟩
    · have hne01 : (⟨1, by omega⟩ : Fin (finrank F I)) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simpa [coefAll, hne01] using hall ⟨1, by omega⟩
  -- Pointwise: `x * (a * d + b * c) = 0`.
  have hquad0 : x * (a * d + b * c) = 0 := by
    funext s'
    simp only [Pi.mul_apply, Pi.add_apply, Pi.zero_apply]
    have h1 : x s' * a s' = y s' * b s' := (congrFun hax s').trans (congrFun hby s').symm
    have h2 : x s' * c s' = y s' * d s' := (congrFun hcx s').trans (congrFun hdy s').symm
    by_cases hys' : y s' = 0
    · rw [hys', zero_mul] at h1 h2
      calc x s' * (a s' * d s' + b s' * c s')
          = (x s' * a s') * d s' + b s' * (x s' * c s') := by ring
        _ = 0 := by rw [h1, h2]; ring
    · apply mul_left_cancel₀ hys'
      rw [mul_zero]
      calc y s' * (x s' * (a s' * d s' + b s' * c s'))
          = (x s' * a s') * (y s' * d s') + (y s' * b s') * (x s' * c s') := by ring
        _ = (y s' * b s') * (x s' * c s') + (y s' * b s') * (x s' * c s') := by rw [h1, ← h2]
        _ = 0 := char2_add_self (F := F) _
  -- Complete `(a, c)` to a basis `e : Fin ch.n → D.Idx → F` of `D.Usub ch` via a complement of `span {a, c}`!
  let v2 : Fin 2 → D.Usub ch := ![⟨a, haU⟩, ⟨c, hcU⟩]
  have hv2_li : LinearIndependent F v2 := by
    rw [Fintype.linearIndependent_iff]
    intro coef hc
    have hc' : ∑ i : Fin 2, coef i • ![a, c] i = 0 := by
      have := congrArg Subtype.val hc
      simpa [v2, Fin.sum_univ_two] using this
    exact Fintype.linearIndependent_iff.mp hac_li coef hc'
  let U2 : Submodule F (D.Usub ch) := Submodule.span F (Set.range v2)
  have hU2_dim : finrank F U2 = 2 := by
    rw [finrank_span_eq_card hv2_li, Fintype.card_fin]
  obtain ⟨W, hW_compl⟩ := Submodule.exists_isCompl U2
  let Wamb : Submodule F (D.Idx → F) := W.map (D.Usub ch).subtype
  have hW_dim : finrank F Wamb = ch.n - 2 := by
    have heq : finrank F W = finrank F Wamb :=
      (Submodule.equivMapOfInjective (D.Usub ch).subtype Subtype.val_injective W).finrank_eq
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U2 W
    rw [hW_compl.sup_eq_top, hW_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      D.finrank_Usub ch, hU2_dim] at hadd
    omega
  have hWamb_le : Wamb ≤ D.Usub ch := by rintro _ ⟨w, _, rfl⟩; exact w.2
  let bW := Module.finBasis F Wamb
  have hn2 := ch.hn
  let idx0 : Fin ch.n := ⟨0, by omega⟩
  let idx1 : Fin ch.n := ⟨1, by omega⟩
  have hidx01 : idx0 ≠ idx1 := fun h => by
    have := congrArg Fin.val h; dsimp [idx0, idx1] at this; omega
  let e : Fin ch.n → D.Idx → F := fun r =>
    if h0 : r.1 = 0 then a
    else if h1 : r.1 = 1 then c
    else (bW ⟨r.1 - 2, by omega⟩).1
  have he_0 : e idx0 = a := by simp [e, idx0]
  have he_1 : e idx1 = c := by simp [e, idx1]
  have he_mem : ∀ r : Fin ch.n, e r ∈ D.Usub ch := fun r => by
    dsimp only [e]
    split_ifs
    · exact haU
    · exact hcU
    · exact hWamb_le (bW ⟨r.1 - 2, by omega⟩).2
  have he_li : LinearIndependent F e := by
    rw [Fintype.linearIndependent_iff]
    intro coef hcoef
    let uPart : D.Idx → F := coef idx0 • a + coef idx1 • c
    let wPart : D.Idx → F := ∑ t : Fin (finrank F Wamb), coef ⟨t.1 + 2, by omega⟩ • (bW t).1
    have huPart_mem : ⟨uPart, Submodule.add_mem _ (Submodule.smul_mem _ _ haU) (Submodule.smul_mem _ _ hcU)⟩ ∈ U2 :=
      Submodule.add_mem _
        (Submodule.smul_mem _ (coef idx0) (Submodule.subset_span (s := Set.range v2) ⟨0, rfl⟩))
        (Submodule.smul_mem _ (coef idx1) (Submodule.subset_span (s := Set.range v2) ⟨1, rfl⟩))
    have hwPart_memW : wPart ∈ Wamb := Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (bW t).2
    have hsum_split : uPart + wPart = ∑ r : Fin ch.n, coef r • e r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hidx01.symm, Finset.mem_univ idx1⟩)]
      have htail : ∑ r ∈ (Finset.univ.erase idx0).erase idx1, coef r • e r = wPart := by
        apply Finset.sum_bij (fun r hr => (⟨r.1 - 2, by
          have hr1 : r ≠ idx1 := (Finset.mem_erase.mp hr).1
          have hr0 : r ≠ idx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have h0 : r.1 ≠ 0 := fun h => hr0 (Fin.ext h)
          have h1 : r.1 ≠ 1 := fun h => hr1 (Fin.ext h)
          omega⟩ : Fin (finrank F Wamb)))
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ hr₁ r₂ hr₂ heq
          have hr11 : r₁ ≠ idx1 := (Finset.mem_erase.mp hr₁).1
          have hr10 : r₁ ≠ idx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₁).2).1
          have hr21 : r₂ ≠ idx1 := (Finset.mem_erase.mp hr₂).1
          have hr20 : r₂ ≠ idx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₂).2).1
          have h10 : r₁.1 ≠ 0 := fun h => hr10 (Fin.ext h)
          have h11 : r₁.1 ≠ 1 := fun h => hr11 (Fin.ext h)
          have h20 : r₂.1 ≠ 0 := fun h => hr20 (Fin.ext h)
          have h21 : r₂.1 ≠ 1 := fun h => hr21 (Fin.ext h)
          have hv : r₁.1 - 2 = r₂.1 - 2 := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro t _
          refine ⟨⟨t.1 + 2, by omega⟩, Finset.mem_erase.mpr
            ⟨fun h => by have := congrArg Fin.val h; dsimp [idx1] at this; omega,
             Finset.mem_erase.mpr
               ⟨fun h => by have := congrArg Fin.val h; dsimp [idx0] at this; omega,
                Finset.mem_univ _⟩⟩,
            Fin.ext (by simp)⟩
        · intro r hr
          have hr1 : r ≠ idx1 := (Finset.mem_erase.mp hr).1
          have hr0 : r ≠ idx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have h0 : r.1 ≠ 0 := fun h => hr0 (Fin.ext h)
          have h1 : r.1 ≠ 1 := fun h => hr1 (Fin.ext h)
          have hr_eq : (⟨r.1 - 2 + 2, by omega⟩ : Fin ch.n) = r := Fin.ext (by dsimp; omega)
          simp only [e, h0, h1, ↓reduceDIte, hr_eq]
      rw [htail, he_0, he_1, ← add_assoc]
    have htot0 : uPart + wPart = 0 := hsum_split.trans hcoef
    obtain ⟨wSub, hwSub_mem, hwSub_eq⟩ := hwPart_memW
    have huPart0 : uPart = 0 := by
      have hu_in_W : (⟨uPart, Submodule.add_mem _ (Submodule.smul_mem _ _ haU) (Submodule.smul_mem _ _ hcU)⟩ : D.Usub ch) ∈ W := by
        have hEq : (⟨uPart, Submodule.add_mem _ (Submodule.smul_mem _ _ haU) (Submodule.smul_mem _ _ hcU)⟩ : D.Usub ch) = -wSub := by
          apply Subtype.ext
          change uPart = -(D.Usub ch).subtype wSub
          rw [hwSub_eq]
          exact eq_neg_of_add_eq_zero_left htot0
        rw [hEq]; exact Submodule.neg_mem _ hwSub_mem
      have hmem : (⟨uPart, Submodule.add_mem _ (Submodule.smul_mem _ _ haU) (Submodule.smul_mem _ _ hcU)⟩ : D.Usub ch) ∈ U2 ⊓ W :=
        ⟨huPart_mem, hu_in_W⟩
      rw [hW_compl.inf_eq_bot] at hmem
      exact congrArg Subtype.val hmem
    have hwPart0 : wPart = 0 := by rwa [huPart0, zero_add] at htot0
    have h01 := Fintype.linearIndependent_iff.mp hac_li ![coef idx0, coef idx1]
      (by simpa [Fin.sum_univ_two, uPart] using huPart0)
    have hW0 : ∀ t : Fin (finrank F Wamb), coef ⟨t.1 + 2, by omega⟩ = 0 := by
      have hwSub0 : ∑ t : Fin (finrank F Wamb), coef ⟨t.1 + 2, by omega⟩ • bW t = 0 := by
        apply Subtype.ext
        change (∑ t : Fin (finrank F Wamb), coef ⟨t.1 + 2, by omega⟩ • bW t).1 = 0
        rw [← hwPart0]
        change (∑ t : Fin (finrank F Wamb), coef ⟨t.1 + 2, by omega⟩ • bW t).1 =
          ∑ t : Fin (finrank F Wamb), coef ⟨t.1 + 2, by omega⟩ • (bW t).1
        simp
      exact Fintype.linearIndependent_iff.mp bW.linearIndependent _ hwSub0
    intro r
    by_cases h0 : r.1 = 0
    · have : r = idx0 := Fin.ext h0; rw [this]; exact h01 0
    · by_cases h1 : r.1 = 1
      · have : r = idx1 := Fin.ext h1; rw [this]; exact h01 1
      · have h := hW0 ⟨r.1 - 2, by omega⟩
        have hr_eq : (⟨r.1 - 2 + 2, by omega⟩ : Fin ch.n) = r := Fin.ext (by dsimp; omega)
        rwa [hr_eq] at h
  have he_span : Submodule.span F (Set.range e) = D.Usub ch := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact he_mem r
    · rw [finrank_span_eq_card he_li, Fintype.card_fin, D.finrank_Usub ch]
  -- Expand `b, d` in `e` and use `quadric_linearIndependent`!
  have hb_exp : b ∈ Submodule.span F (Set.range e) := by rw [he_span]; exact hbU
  have hd_exp : d ∈ Submodule.span F (Set.range e) := by rw [he_span]; exact hdU
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hb_exp
  obtain ⟨δ, hδ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hd_exp
  let qCoeff : SymIdx ch.n → F := fun p =>
    (if p.1.1 = idx0 then δ p.1.2 else 0) +
    (if p.1.1 = idx1 then β p.1.2 else if p.1.2 = idx1 then β p.1.1 else 0)
  have hsum_quad : ∑ p : SymIdx ch.n, qCoeff p • (x * (e p.1.1 * e p.1.2)) = 0 := by
    rw [← hquad0, ← he_0, ← he_1, ← hβ, ← hδ]
    have hmul_eq : x * (e idx0 * (∑ r : Fin ch.n, δ r • e r) +
        (∑ r : Fin ch.n, β r • e r) * e idx1) =
        (∑ r : Fin ch.n, δ r • (x * (e idx0 * e r))) +
        (∑ r : Fin ch.n, β r • (x * (e r * e idx1))) := by
      funext s'
      simp only [Pi.mul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> (apply Finset.sum_congr rfl; intro r _; ring)
    rw [hmul_eq]
    have hsplit : (∑ p : SymIdx ch.n, qCoeff p • (x * (e p.1.1 * e p.1.2))) =
        (∑ p : SymIdx ch.n, (if p.1.1 = idx0 then δ p.1.2 else 0) • (x * (e p.1.1 * e p.1.2))) +
        (∑ p : SymIdx ch.n,
          (if p.1.1 = idx1 then β p.1.2 else if p.1.2 = idx1 then β p.1.1 else 0) •
            (x * (e p.1.1 * e p.1.2))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p _; rw [add_smul]
    rw [hsplit]; congr 1
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : SymIdx ch.n => p.1.1 = idx0)]
      have hzero : ∑ p ∈ Finset.univ.filter (fun p : SymIdx ch.n => ¬ p.1.1 = idx0),
          (if p.1.1 = idx0 then δ p.1.2 else 0) • (x * (e p.1.1 * e p.1.2)) = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [(Finset.mem_filter.mp hp).2]
      rw [hzero, add_zero]
      apply Finset.sum_bij (fun p _ => p.1.2)
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) heq)
      · intro r _
        have hle0 : idx0 ≤ r := Nat.zero_le r.1
        exact ⟨⟨(idx0, r), hle0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        simp [h1]
    · -- Second sum: `p.1.1 = idx1` gives `r ≥ 1`, `p.1.2 = idx1` (with `p.1.1 < idx1`, i.e., `p.1.1 = idx0`) gives `r = 0`!
      let P1 : Finset (SymIdx ch.n) := Finset.univ.filter fun p => p.1.1 = idx1 ∨ p.1.2 = idx1
      have h1 : (∑ p : SymIdx ch.n,
          (if p.1.1 = idx1 then β p.1.2 else if p.1.2 = idx1 then β p.1.1 else 0) •
            (x * (e p.1.1 * e p.1.2))) =
          ∑ p ∈ P1,
            (if p.1.1 = idx1 then β p.1.2 else if p.1.2 = idx1 then β p.1.1 else 0) •
              (x * (e p.1.1 * e p.1.2)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : SymIdx ch.n => p.1.1 = idx1 ∨ p.1.2 = idx1)]
        have h0 : ∑ p ∈ Finset.univ.filter (fun p : SymIdx ch.n => ¬ (p.1.1 = idx1 ∨ p.1.2 = idx1)),
            (if p.1.1 = idx1 then β p.1.2 else if p.1.2 = idx1 then β p.1.1 else 0) •
              (x * (e p.1.1 * e p.1.2)) = 0 :=
          Finset.sum_eq_zero fun p hp => by
            push Not at hp
            have hne := (Finset.mem_filter.mp hp).2
            simp [hne.1, hne.2]
        rw [h0, add_zero]
      rw [h1]
      apply Finset.sum_bij (fun p _ => if p.1.1 = idx1 then p.1.2 else p.1.1)
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        by_cases ha : p₁.1.1 = idx1 <;> by_cases hb : p₂.1.1 = idx1
        · simp only [ha, hb, ↓reduceIte] at heq
          exact Subtype.ext (Prod.ext (ha.trans hb.symm) heq)
        · simp only [ha, hb, ↓reduceIte] at heq
          have hb2 : p₂.1.2 = idx1 := h2.resolve_left hb
          have hlt2 : p₂.1.1 < idx1 := lt_of_le_of_ne (hb2 ▸ p₂.2) hb
          have hge1 : idx1 ≤ p₁.1.2 := ha ▸ p₁.2
          exact (not_lt.mpr (heq ▸ hge1) hlt2).elim
        · simp only [ha, hb, ↓reduceIte] at heq
          have ha2 : p₁.1.2 = idx1 := h1.resolve_left ha
          have hlt1 : p₁.1.1 < idx1 := lt_of_le_of_ne (ha2 ▸ p₁.2) ha
          have hge2 : idx1 ≤ p₂.1.2 := hb ▸ p₂.2
          exact (not_lt.mpr (heq.symm ▸ hge2) hlt1).elim
        · simp only [ha, hb, ↓reduceIte] at heq
          exact Subtype.ext (Prod.ext heq ((h1.resolve_left ha).trans (h2.resolve_left hb).symm))
      · intro r _
        by_cases hr : idx1 ≤ r
        · refine ⟨⟨(idx1, r), hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, by simp⟩
        · have hle : r ≤ idx1 := le_of_not_ge hr
          have hne : r ≠ idx1 := fun h => hr (le_of_eq h.symm)
          refine ⟨⟨(r, idx1), hle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩,
            by simp [hne]⟩
      · intro p hp
        have h := (Finset.mem_filter.mp hp).2
        by_cases ha : p.1.1 = idx1
        · simp only [ha, ↓reduceIte]
          congr 1; funext s'; simp only [Pi.mul_apply]; ring
        · have hb : p.1.2 = idx1 := h.resolve_left ha
          simp only [ha, hb, ↓reduceIte]
  have hq0 := Fintype.linearIndependent_iff.mp
    (D.quadric_linearIndependent ch hdef0 hx hx0 e he_span) qCoeff hsum_quad
  -- Extract `β r = 0` for all `r ≠ idx0`!
  have hβ_zero : ∀ r : Fin ch.n, r ≠ idx0 → β r = 0 := by
    intro r hr0
    have hge1 : idx1 ≤ r := by
      have : r.1 ≠ 0 := fun h => hr0 (Fin.ext h)
      show (1 : ℕ) ≤ r.1; omega
    have h := hq0 ⟨(idx1, r), hge1⟩
    simpa [qCoeff, hidx01.symm] using h
  -- Thus `b = β idx0 • a`!
  have hb_eq : b = β idx0 • a := by
    rw [← hβ, Finset.sum_eq_single idx0, he_0]
    · intro r _ hr; rw [hβ_zero r hr, zero_smul]
    · intro hnot; exact (hnot (Finset.mem_univ idx0)).elim
  -- Hence `a * (x + β idx0 • y) = 0`, contradicting linear independence of `x, y`!
  have ha0 : a ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.mp hac_li ![1, 0] (by simp [Fin.sum_univ_two, h0]) 0
    exact one_ne_zero this
  have hkill : a * (x + β idx0 • y) = 0 := by
    have h1 : x * a = y * (β idx0 • a) := by
      rw [← hb_eq]; exact hax.trans hby.symm
    funext s'
    have hs := congrFun h1 s'
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs ⊢
    calc a s' * (x s' + β idx0 * y s') = x s' * a s' + y s' * (β idx0 * a s') := by ring
      _ = y s' * (β idx0 * a s') + y s' * (β idx0 * a s') := by rw [hs]
      _ = 0 := char2_add_self (F := F) _
  have hxy0 : x + β idx0 • y = 0 := by
    by_contra hne
    exact D.mul_ne_zero_of_mem_U_Z ch haU ha0
      (Submodule.add_mem _ hx (Submodule.smul_mem _ _ hy)) hne hkill
  have h10 := (hxy 1 (β idx0) (by simpa using hxy0)).1
  exact one_ne_zero h10

/-- **§3.2 Subspace Pair Bound (`defect = 0`)**:
    for any `Z' ≤ Zsub` with `dim Z' ≥ 2`, `dim (U Z') ≥ dim Z' + 2n - 3`. -/
theorem conductor_subspace_pair_bound (D : MPDecomp F T) (ch : Chart F T)
    (hdef0 : ch.defect = 0) (Z' : Submodule F (D.Idx → F)) (hZ' : Z' ≤ D.Zsub ch)
    (hj : 2 ≤ finrank F Z') :
    finrank F Z' + 2 * ch.n ≤
      finrank F (⨆ i : Fin ch.n, Z'.map (diagMul (D.uVec ch i)) : Submodule F (D.Idx → F)) + 3 := by
  generalize hj_eq : finrank F Z' = j at hj
  set UZ' : Submodule F (D.Idx → F) := ⨆ i : Fin ch.n, Z'.map (diagMul (D.uVec ch i))
  have hn0 : 0 < ch.n := by have := ch.hn; omega
  let L₀ : D.Idx → F := D.uVec ch ⟨0, hn0⟩
  have hL₀_mem : L₀ ∈ D.Usub ch := Submodule.subset_span ⟨⟨0, hn0⟩, rfl⟩
  have hL₀_ne : L₀ ≠ 0 := (D.uVec_linearIndependent ch).ne_zero ⟨0, hn0⟩
  let LZ' : Submodule F (D.Idx → F) := Z'.map (diagMul L₀)
  have hLZ'_le : LZ' ≤ UZ' := le_iSup (fun i : Fin ch.n => Z'.map (diagMul (D.uVec ch i))) ⟨0, hn0⟩
  have hLZ'_dim : finrank F LZ' = j := by
    have hinj : Function.Injective ((diagMul L₀).domRestrict Z') := by
      intro x₁ x₂ h
      apply Subtype.ext
      have hdiff : L₀ * (x₁.1 - x₂.1) = 0 := by
        change diagMul L₀ (x₁.1 - x₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr h
      by_contra hne
      exact D.mul_ne_zero_of_mem_U_Z ch hL₀_mem hL₀_ne (hZ' (Submodule.sub_mem _ x₁.2 x₂.2))
        (sub_ne_zero.mpr hne) hdiff
    have hrn := ((diagMul L₀).domRestrict Z').finrank_range_add_finrank_ker
    have hr : LinearMap.range ((diagMul L₀).domRestrict Z') = LZ' := by
      ext y; simp [LZ', Submodule.mem_map]
    rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, hj_eq] at hrn
    exact hrn
  obtain ⟨idx, hsurj⟩ := exists_surj_coords LZ' (j - 2) (by rw [hLZ'_dim]; omega)
  let evZ' : Z' →ₗ[F] (Fin (j - 2) → F) :=
    { toFun := fun x t => x.1 (idx t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_ge2 : 2 ≤ finrank F (LinearMap.ker evZ') := by
    have hrn := evZ'.finrank_range_add_finrank_ker
    rw [hj_eq] at hrn
    have hle : finrank F (LinearMap.range evZ') ≤ j - 2 := by
      have := Submodule.finrank_le (LinearMap.range evZ')
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    omega
  let Ksub : Submodule F (D.Idx → F) := (LinearMap.ker evZ').map Z'.subtype
  have hKsub_dim : finrank F Ksub = finrank F (LinearMap.ker evZ') :=
    (Submodule.equivMapOfInjective Z'.subtype Subtype.val_injective _).finrank_eq.symm
  let bK := Module.finBasis F Ksub
  have hKsub_ge2 : 2 ≤ finrank F Ksub := by omega
  let x : D.Idx → F := (bK ⟨0, by omega⟩).1
  let y : D.Idx → F := (bK ⟨1, by omega⟩).1
  obtain ⟨⟨x', hx'Z'⟩, hx'ker, hx'eq⟩ := (bK ⟨0, by omega⟩).2
  obtain ⟨⟨y', hy'Z'⟩, hy'ker, hy'eq⟩ := (bK ⟨1, by omega⟩).2
  have hxZ' : x ∈ Z' := by change (bK ⟨0, by omega⟩).1 ∈ Z'; rw [← hx'eq]; exact hx'Z'
  have hyZ' : y ∈ Z' := by change (bK ⟨1, by omega⟩).1 ∈ Z'; rw [← hy'eq]; exact hy'Z'
  have hx_idx : ∀ t : Fin (j - 2), x (idx t) = 0 := fun t => by
    change (bK ⟨0, by omega⟩).1 (idx t) = 0; rw [← hx'eq]; exact congrFun hx'ker t
  have hy_idx : ∀ t : Fin (j - 2), y (idx t) = 0 := fun t => by
    change (bK ⟨1, by omega⟩).1 (idx t) = 0; rw [← hy'eq]; exact congrFun hy'ker t
  have hxy_li : ∀ α β : F, α • x + β • y = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have hsub : α • bK ⟨0, by omega⟩ + β • bK ⟨1, by omega⟩ = 0 := Subtype.ext h
    let coefAll : Fin (finrank F Ksub) → F := fun r =>
      if r = ⟨0, by omega⟩ then α else if r = ⟨1, by omega⟩ then β else 0
    have hne01 : (⟨0, by omega⟩ : Fin (finrank F Ksub)) ≠ ⟨1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    have hsum : ∑ r : Fin (finrank F Ksub), coefAll r • bK r = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin _))]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ r ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, coefAll r • bK r = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hr1 := (Finset.mem_erase.mp hr).1
          have hr0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [coefAll, hr0, hr1]
      rw [hrest, add_zero]
      simpa [coefAll, hne01.symm, add_assoc] using hsub
    have hall := Fintype.linearIndependent_iff.mp bK.linearIndependent coefAll hsum
    exact ⟨by simpa [coefAll] using hall ⟨0, by omega⟩,
           by simpa [coefAll, hne01.symm] using hall ⟨1, by omega⟩⟩
  have hx0 : x ≠ 0 := fun h => one_ne_zero (hxy_li 1 0 (by simp [h])).1
  have hy0 : y ≠ 0 := fun h => one_ne_zero (hxy_li 0 1 (by simp [h])).2
  let evUZ' : UZ' →ₗ[F] (Fin (j - 2) → F) :=
    { toFun := fun w t => w.1 (idx t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hevUZ'_surj : Function.Surjective evUZ' := fun vec => by
    obtain ⟨⟨w, hw⟩, hwy⟩ := hsurj vec
    exact ⟨⟨w, hLZ'_le hw⟩, hwy⟩
  let Ux : Submodule F (D.Idx → F) := (D.Usub ch).map (diagMul x)
  let Uy : Submodule F (D.Idx → F) := (D.Usub ch).map (diagMul y)
  have hmul_in_UZ' : ∀ {u z₀ : D.Idx → F}, u ∈ D.Usub ch → z₀ ∈ Z' → u * z₀ ∈ UZ' := by
    intro u z₀ hu hz₀
    rw [Usub, Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨c, rfl⟩ := hu
    have hsplit : (∑ i : Fin ch.n, c i • D.uVec ch i) * z₀ =
        ∑ i : Fin ch.n, c i • diagMul (D.uVec ch i) z₀ := by
      funext s'; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
    rw [hsplit]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (le_iSup (fun r : Fin ch.n => Z'.map (diagMul (D.uVec ch r))) i ⟨z₀, hz₀, rfl⟩)
  have hsup_le : Ux ⊔ Uy ≤ (LinearMap.ker evUZ').map UZ'.subtype := by
    refine sup_le ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      have hmem : x * u ∈ UZ' := by rw [mul_comm]; exact hmul_in_UZ' hu hxZ'
      refine ⟨⟨_, hmem⟩, ?_, rfl⟩
      funext t; change (x * u) (idx t) = 0; simp [hx_idx t]
    · rintro _ ⟨u, hu, rfl⟩
      have hmem : y * u ∈ UZ' := by rw [mul_comm]; exact hmul_in_UZ' hu hyZ'
      refine ⟨⟨_, hmem⟩, ?_, rfl⟩
      funext t; change (y * u) (idx t) = 0; simp [hy_idx t]
  have hUx_dim : finrank F Ux = ch.n := by
    have hinj : Function.Injective ((diagMul x).domRestrict (D.Usub ch)) := by
      intro u₁ u₂ h; apply Subtype.ext
      have hdiff : (u₁.1 - u₂.1) * x = 0 := by
        have : x * (u₁.1 - u₂.1) = 0 := by
          change diagMul x (u₁.1 - u₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr h
        rwa [mul_comm] at this
      by_contra hne
      exact D.mul_ne_zero_of_mem_U_Z ch (Submodule.sub_mem _ u₁.2 u₂.2) (sub_ne_zero.mpr hne)
        (hZ' hxZ') hx0 hdiff
    have hrn := ((diagMul x).domRestrict (D.Usub ch)).finrank_range_add_finrank_ker
    have hr : LinearMap.range ((diagMul x).domRestrict (D.Usub ch)) = Ux := by
      ext w; simp [Ux, Submodule.mem_map]
    rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Usub ch] at hrn
    exact hrn
  have hUy_dim : finrank F Uy = ch.n := by
    have hinj : Function.Injective ((diagMul y).domRestrict (D.Usub ch)) := by
      intro u₁ u₂ h; apply Subtype.ext
      have hdiff : (u₁.1 - u₂.1) * y = 0 := by
        have : y * (u₁.1 - u₂.1) = 0 := by
          change diagMul y (u₁.1 - u₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr h
        rwa [mul_comm] at this
      by_contra hne
      exact D.mul_ne_zero_of_mem_U_Z ch (Submodule.sub_mem _ u₁.2 u₂.2) (sub_ne_zero.mpr hne)
        (hZ' hyZ') hy0 hdiff
    have hrn := ((diagMul y).domRestrict (D.Usub ch)).finrank_range_add_finrank_ker
    have hr : LinearMap.range ((diagMul y).domRestrict (D.Usub ch)) = Uy := by
      ext w; simp [Uy, Submodule.mem_map]
    rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Usub ch] at hrn
    exact hrn
  have hinter : finrank F (Ux ⊓ Uy : Submodule F (D.Idx → F)) ≤ 1 :=
    D.conductor_pair_inter_le_one ch hdef0 (hZ' hxZ') (hZ' hyZ') hxy_li
  have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq Ux Uy
  have hrn := evUZ'.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hevUZ'_surj, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hker_dim : finrank F ((LinearMap.ker evUZ').map UZ'.subtype) =
      finrank F (LinearMap.ker evUZ') :=
    (Submodule.equivMapOfInjective UZ'.subtype Subtype.val_injective _).finrank_eq.symm
  have hmono := Submodule.finrank_mono hsup_le
  rw [hker_dim] at hmono
  omega

/-- **§3.3 Second-Conductor Test (`k = 2`, i.e., `n = 3`, `defect = 0`)**:
    if `z ≥ 4`, then `2 * p - q ≥ 3` (stated without Nat subtraction: `q + 3 ≤ 2 * p`). -/
theorem second_conductor_test (fr : Frame D ch) (hn3 : ch.n = 3) (hdef0 : ch.defect = 0)
    (hz4 : 4 ≤ finrank F (D.Zsub ch)) :
    (finrank F (D.UVsub ch) - ch.m) + 3 ≤ 2 * finrank F (LinearMap.range (skewMap fr.Fmap)) := by
  set q := finrank F (D.UVsub ch) - ch.m
  set p := finrank F (LinearMap.range (skewMap fr.Fmap))
  set z := finrank F (D.Zsub ch)
  have hq_add := fr.finrank_sup_range_Fmap
  have hspec2 := fr.k2_specialization hn3
  have hz_eq : z = finrank F (⨅ r : Fin (ch.n - 1), LinearMap.ker (fr.Fmap r) : Submodule F fr.Jsub) :=
    finrank_Zsub_eq_ker_Fmap fr
  have hpz : p + z = ch.m := by
    have := hspec2.1; omega
  let F0 := fr.Fmap ⟨0, by omega⟩
  let F1 := fr.Fmap ⟨1, by omega⟩
  let horiz2 : (fr.Jsub × fr.Jsub) →ₗ[F] fr.Dquot :=
    { toFun := fun pair => F0 pair.1 + F1 pair.2
      map_add' := fun _ _ => by simp [map_add]; abel
      map_smul' := fun _ _ => by simp [map_smul] }
  have hhoriz_range : LinearMap.range horiz2 =
      ⨆ r : Fin (ch.n - 1), LinearMap.range (fr.Fmap r) := by
    apply le_antisymm
    · rintro _ ⟨⟨v₁, v₂⟩, rfl⟩
      exact Submodule.add_mem _
        (le_iSup (fun r => LinearMap.range (fr.Fmap r)) ⟨0, by omega⟩ ⟨v₁, rfl⟩)
        (le_iSup (fun r => LinearMap.range (fr.Fmap r)) ⟨1, by omega⟩ ⟨v₂, rfl⟩)
    · apply iSup_le; intro r
      rintro _ ⟨v, rfl⟩
      by_cases hr : r.1 = 0
      · have : r = ⟨0, by omega⟩ := Fin.ext hr
        rw [this]; exact ⟨(v, 0), by simp [horiz2, F0]⟩
      · have hr1 : r.1 = 1 := by omega
        have : r = ⟨1, by omega⟩ := Fin.ext hr1
        rw [this]; exact ⟨(0, v), by simp [horiz2, F1]⟩
  have hdimKH : q + finrank F (LinearMap.ker horiz2) = 2 * ch.m := by
    have hrn := horiz2.finrank_range_add_finrank_ker
    rw [hhoriz_range, Module.finrank_prod, fr.finrank_Jsub] at hrn
    omega
  -- Pull `ker horiz2 / (N₀ × N₀)` (dimension `2p - q`) back to `D.Zsub ch`!
  let N₀ : Submodule F fr.Jsub := ⨅ r : Fin (ch.n - 1), LinearMap.ker (fr.Fmap r)
  let Namb : Submodule F (D.Idx → F) := N₀.map fr.Jsub.subtype
  have hNamb_dim : finrank F Namb = z := by
    rw [hz_eq]
    exact (Submodule.equivMapOfInjective fr.Jsub.subtype Subtype.val_injective N₀).finrank_eq.symm
  let KHamb : Submodule F ((D.Idx → F) × (D.Idx → F)) :=
    (LinearMap.ker horiz2).map (fr.Jsub.subtype.prodMap fr.Jsub.subtype)
  have hKHamb_dim : finrank F KHamb = finrank F (LinearMap.ker horiz2) := by
    have hinj : Function.Injective (fr.Jsub.subtype.prodMap fr.Jsub.subtype) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  let N2amb : Submodule F ((D.Idx → F) × (D.Idx → F)) := Namb.prod Namb
  have hN2amb_dim : finrank F N2amb = 2 * z := by
    let e : N2amb ≃ₗ[F] (Namb × Namb) :=
      { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun y => ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_prod, hNamb_dim]; omega
  have hN2_le_KH : N2amb ≤ KHamb := by
    rintro ⟨x₁, x₂⟩ ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, rfl⟩⟩
    refine ⟨(v₁, v₂), ?_, rfl⟩
    change F0 v₁ + F1 v₂ = 0
    have h0 : F0 v₁ = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv₁ ⟨0, by omega⟩)
    have h1 : F1 v₂ = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv₂ ⟨1, by omega⟩)
    rw [h0, h1, add_zero]
  have hquot_dim : finrank F (KHamb.map N2amb.mkQ) + q = 2 * p := by
    have hadd := finrank_map_mkQ_add hN2_le_KH
    rw [hN2amb_dim, hKHamb_dim] at hadd
    omega
  -- Map `ψ : Zsub →ₗ[F] (((D.Idx → F) × (D.Idx → F)) ⧸ N2amb)`, `x ↦ [(L * (u₂ * x), L * (u₁ * x))]`.
  let u₁ : D.Idx → F := fr.uBase ⟨1, by omega⟩
  let u₂ : D.Idx → F := fr.uBase ⟨2, by omega⟩
  let ψ : D.Zsub ch →ₗ[F] (((D.Idx → F) × (D.Idx → F)) ⧸ N2amb) :=
    N2amb.mkQ ∘ₗ ((diagMul (fr.L * u₂)).prod (diagMul (fr.L * u₁))) ∘ₗ (D.Zsub ch).subtype
  have hψ_range_le : LinearMap.range ψ ≤ KHamb.map N2amb.mkQ := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨w₁, hw₁V, hw₁p⟩ := x.2.2 u₁ (fr.uBase_mem_Usub _)
    obtain ⟨w₂, hw₂V, hw₂p⟩ := x.2.2 u₂ (fr.uBase_mem_Usub _)
    have hJ₁ : fr.L * u₁ * x.1 ∈ fr.Jsub := by
      refine ⟨w₁, hw₁V, ?_⟩
      change fr.L * w₁ = fr.L * u₁ * x.1
      rw [← D.mul_projU_eq_mul ch fr.L_mem_Usub, hw₁p, mul_assoc]
    have hJ₂ : fr.L * u₂ * x.1 ∈ fr.Jsub := by
      refine ⟨w₂, hw₂V, ?_⟩
      change fr.L * w₂ = fr.L * u₂ * x.1
      rw [← D.mul_projU_eq_mul ch fr.L_mem_Usub, hw₂p, mul_assoc]
    refine ⟨(fr.L * u₂ * x.1, fr.L * u₁ * x.1),
      ⟨(⟨fr.L * u₂ * x.1, hJ₂⟩, ⟨fr.L * u₁ * x.1, hJ₁⟩), ?_, rfl⟩, rfl⟩
    change F0 ⟨fr.L * u₂ * x.1, hJ₂⟩ + F1 ⟨fr.L * u₁ * x.1, hJ₁⟩ = 0
    change fr.JinH.mkQ _ + fr.JinH.mkQ _ = 0
    rw [← map_add]
    have hmul0 : fr.SWord ⟨0, by omega⟩ * (fr.L * u₂ * x.1) = u₁ * (u₂ * x.1) := by
      have hSL := fr.SWord_mul_L ⟨0, by omega⟩
      funext s'; have := congrFun hSL s'; simp only [Pi.mul_apply] at this ⊢
      calc fr.SWord ⟨0, by omega⟩ s' * (fr.L s' * u₂ s' * x.1 s')
          = (fr.SWord ⟨0, by omega⟩ s' * fr.L s') * (u₂ s' * x.1 s') := by ring
        _ = u₁ s' * (u₂ s' * x.1 s') := by rw [this]
    have hmul1 : fr.SWord ⟨1, by omega⟩ * (fr.L * u₁ * x.1) = u₁ * (u₂ * x.1) := by
      have hSL := fr.SWord_mul_L ⟨1, by omega⟩
      funext s'; have := congrFun hSL s'; simp only [Pi.mul_apply] at this ⊢
      calc fr.SWord ⟨1, by omega⟩ s' * (fr.L s' * u₁ s' * x.1 s')
          = (fr.SWord ⟨1, by omega⟩ s' * fr.L s') * (u₁ s' * x.1 s') := by ring
        _ = u₁ s' * (u₂ s' * x.1 s') := by rw [this]; ring
    have hsum0 : (⟨diagMul (fr.SWord ⟨0, by omega⟩) (fr.L * u₂ * x.1), by
          change fr.SWord ⟨0, by omega⟩ * (fr.L * u₂ * x.1) ∈ D.Hker
          rw [hmul0]
          exact D.UVsub_le_Hker ch (D.U2Zsub_le_UVsub ch
            (D.mul_mul_mem_U2Zsub ch (fr.uBase_mem_Usub _) (fr.uBase_mem_Usub _) x.2))⟩ : D.Hker) +
        ⟨diagMul (fr.SWord ⟨1, by omega⟩) (fr.L * u₁ * x.1), by
          change fr.SWord ⟨1, by omega⟩ * (fr.L * u₁ * x.1) ∈ D.Hker
          rw [hmul1]
          exact D.UVsub_le_Hker ch (D.U2Zsub_le_UVsub ch
            (D.mul_mul_mem_U2Zsub ch (fr.uBase_mem_Usub _) (fr.uBase_mem_Usub _) x.2))⟩ = 0 := by
      apply Subtype.ext
      change fr.SWord ⟨0, by omega⟩ * (fr.L * u₂ * x.1) +
        fr.SWord ⟨1, by omega⟩ * (fr.L * u₁ * x.1) = 0
      rw [hmul0, hmul1]
      exact char2_mod_add_self (F := F) _
    rw [hsum0, map_zero]
  -- Pull `ker ψ` into `Z₂ ≤ Zsub` and show `U Z₂ ≤ L * Zsub`!
  let Z₂ : Submodule F (D.Idx → F) := (LinearMap.ker ψ).map (D.Zsub ch).subtype
  have hZ₂_le : Z₂ ≤ D.Zsub ch := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hZ₂_dim : finrank F Z₂ = finrank F (LinearMap.ker ψ) :=
    (Submodule.equivMapOfInjective (D.Zsub ch).subtype Subtype.val_injective _).finrank_eq.symm
  have hψ_rn := ψ.finrank_range_add_finrank_ker
  have hψ_le := Submodule.finrank_mono hψ_range_le
  -- Check `U Z₂ ≤ (D.Zsub ch).map (diagMul fr.L)`.
  have hUZ₂_le : (⨆ i : Fin ch.n, Z₂.map (diagMul (D.uVec ch i)) : Submodule F (D.Idx → F)) ≤
      (D.Zsub ch).map (diagMul fr.L) := by
    have hmem_LZ : ∀ {x : D.Idx → F}, x ∈ Z₂ → ∀ u ∈ D.Usub ch, u * x ∈ (D.Zsub ch).map (diagMul fr.L) := by
      intro x hxZ₂ u hu
      obtain ⟨x', hx'ker, rfl⟩ := hxZ₂
      have hpair : (fr.L * u₂ * x'.1, fr.L * u₁ * x'.1) ∈ N2amb :=
        (Submodule.Quotient.mk_eq_zero N2amb).mp (LinearMap.mem_ker.mp hx'ker)
      have hmem_of_Namb : ∀ {w : D.Idx → F}, (∀ s' : D.Idx, s' ∉ D.sU ch → w s' = 0) →
          fr.L * w ∈ Namb → w ∈ (D.Zsub ch).map (diagMul fr.L) := by
        intro w hw_supp hLw
        obtain ⟨y, hyN, hy_eq⟩ := hLw
        let z' : D.Zsub ch := (ZsubEquivKerFmap fr).symm ⟨y, hyN⟩
        refine ⟨z'.1, z'.2, ?_⟩
        have hz'L2 : fr.L * (fr.L * z'.1) = y.1 := by
          have := congrArg (fun a => a.1.1) ((ZsubEquivKerFmap fr).apply_symm_apply ⟨y, hyN⟩)
          simpa [ZsubEquivKerFmap, z'] using this
        funext s'
        by_cases hs' : s' ∈ D.sU ch
        · have hLs' := fr.L_nz s' hs'
          apply mul_left_cancel₀ hLs'
          have h1 := congrFun hz'L2 s'
          have h2 := congrFun hy_eq s'
          simpa [diagMul_apply, Pi.mul_apply, mul_assoc] using h1.trans h2
        · have hL0 : fr.L s' = 0 := D.mem_Usub_eq_zero_off_sU ch fr.L_mem_Usub hs'
          simp [diagMul_apply, hL0, hw_supp s' hs']
      have hu₁_mem : u₁ * x'.1 ∈ (D.Zsub ch).map (diagMul fr.L) :=
        hmem_of_Namb (fun s' hs' => by simp [x'.2.1 s' hs']) (by rw [← mul_assoc]; exact hpair.2)
      have hu₂_mem : u₂ * x'.1 ∈ (D.Zsub ch).map (diagMul fr.L) :=
        hmem_of_Namb (fun s' hs' => by simp [x'.2.1 s' hs']) (by rw [← mul_assoc]; exact hpair.1)
      have hL_mem : fr.L * x'.1 ∈ (D.Zsub ch).map (diagMul fr.L) := ⟨x'.1, x'.2, rfl⟩
      rw [← fr.span_uBase, Submodule.mem_span_range_iff_exists_fun] at hu
      obtain ⟨c, rfl⟩ := hu
      change (∑ t : Fin ch.n, c t • fr.uBase t) * x'.1 ∈ (D.Zsub ch).map (diagMul fr.L)
      have hsplit : (∑ t : Fin ch.n, c t • fr.uBase t) * x'.1 =
          ∑ t : Fin ch.n, c t • (fr.uBase t * x'.1) := by
        funext s'; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
      rw [hsplit]
      refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
      have ht : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 := by omega
      rcases ht with h0 | h1 | h2
      · have : t = ⟨0, by omega⟩ := Fin.ext h0; rw [this]; exact hL_mem
      · have : t = ⟨1, by omega⟩ := Fin.ext h1; rw [this]; exact hu₁_mem
      · have : t = ⟨2, by omega⟩ := Fin.ext h2; rw [this]; exact hu₂_mem
    apply iSup_le; intro i
    rintro _ ⟨x, hx, rfl⟩
    exact hmem_LZ hx (D.uVec ch i) (Submodule.subset_span ⟨i, rfl⟩)
  by_contra hlt
  have hZ₂_ge2 : 2 ≤ finrank F Z₂ := by omega
  have hpair := D.conductor_subspace_pair_bound ch hdef0 Z₂ hZ₂_le hZ₂_ge2
  have hUZ₂_le_z : finrank F (⨆ i : Fin ch.n, Z₂.map (diagMul (D.uVec ch i)) : Submodule F (D.Idx → F)) ≤ z :=
    (Submodule.finrank_mono hUZ₂_le).trans (Submodule.finrank_map_le _ _)
  omega

end Conductor

/-! ### Section 4: Rectangular Gluing (`3 ≤ n ≤ m`, `ρ = k`, `0 < w_ord`, `m - 1 - δ > w_ord`) -/

section Gluing
variable {D : MPDecomp F T} {ch : Chart F T}

omit [CharP F 2] [Algebra K F] in
private lemma hyperplane_loss {A₀ B₀ : Type*} [AddCommGroup A₀] [Module F A₀]
    [AddCommGroup B₀] [Module F B₀]
    (l u : A₀ →ₗ[F] F) (f g : A₀ →ₗ[F] B₀)
    (cleared : ∀ a, l a • f a = u a • g a)
    (bad : ∃ a, l a = 0 ∧ u a ≠ 0) :
    ∀ x, l x = 0 → g x = 0 := by
  have aux (a : A₀) (ha : l a = 0) (hn : u a ≠ 0) : g a = 0 := by
    have q := (cleared a).symm
    rw [ha, zero_smul] at q
    exact (smul_eq_zero.mp q).resolve_left hn
  obtain ⟨a, ha, hn⟩ := bad
  intro x hx
  by_cases hu : u x = 0
  · have r := aux (x + a) (by simp [hx, ha]) (by simpa [hu] using hn)
    simpa [aux a ha hn] using r
  · exact aux x hx hu

omit [CharP F 2] [Algebra K F] in
private lemma frame_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → F) →ₗ[F] (ι → F))
    (d w : ι → F) (c : F) (diag : ∀ x i, g x i = d i * x i)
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

omit [CharP F 2] [Algebra K F] in
private lemma class_derivative (c d dd h k a b da db : F) (rel : h * a + k * b = 0) :
    c * h * (d * da + dd * a) + c * k * (d * db + dd * b) = c * d * (h * da + k * db) := by
  calc
    c * h * (d * da + dd * a) + c * k * (d * db + dd * b)
        = c * d * (h * da + k * db) + c * dd * (h * a + k * b) := by ring
    _ = c * d * (h * da + k * db) := by simp [rel]

/-- Growth lemma for arbitrary nonzero `P ≤ Vsub`: `dim P + (n - 1) ≤ dim (U P)`. -/
lemma mul_subspace_growth [Infinite F] (D : MPDecomp F T) (ch : Chart F T)
    (P : Submodule F (D.Idx → F)) (hP : P ≤ D.Vsub ch) (hPne : P ≠ ⊥) :
    finrank F P + (ch.n - 1) ≤
      finrank F (⨆ i : Fin ch.n, P.map (diagMul (D.uVec ch i)) : Submodule F (D.Idx → F)) := by
  -- Pick `L ∈ Usub` nonzero on `sU` and build a `Frame` with `uBase 0 = L`.
  obtain ⟨c_L, hc_L⟩ := (D.zariskiOpen_nonzero_on_sU ch).nonempty
  have hcL_ne : c_L ≠ 0 := by
    intro h0
    have hL0 : (∑ i : Fin ch.n, c_L i • D.uVec ch i) = 0 := by simp [h0]
    have hsU_ne : (D.sU ch).Nonempty := by
      have hn0 : 0 < ch.n := by have := ch.hn; omega
      have hu0 : D.uVec ch ⟨0, hn0⟩ ≠ 0 := (D.uVec_linearIndependent ch).ne_zero ⟨0, hn0⟩
      have hex : ∃ s', D.uVec ch ⟨0, hn0⟩ s' ≠ 0 := by
        by_contra h; push Not at h; exact hu0 (funext h)
      obtain ⟨s', hs'⟩ := hex
      exact ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, hn0⟩, hs'⟩⟩
    obtain ⟨s', hs'⟩ := hsU_ne
    exact hc_L s' hs' (by rw [hL0]; rfl)
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin ch.n, c_L i ≠ 0 := by
    by_contra h; push Not at h; exact hcL_ne (funext h)
  -- Invertible basis change matrix `C` whose row `0` is `c_L`.
  have hn0 : 0 < ch.n := by have := ch.hn; omega
  let eSwap : Fin ch.n ≃ Fin ch.n := Equiv.swap ⟨0, hn0⟩ i₀
  let Cmat : Matrix (Fin ch.n) (Fin ch.n) F := fun r i =>
    if r.1 = 0 then c_L i else if i = eSwap r then 1 else 0
  have hCmat_unit : IsUnit Cmat := by
    have hmul_inj : Function.Injective Cmatᵀ.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro d hd
      have h0 : d ⟨0, hn0⟩ = 0 := by
        have h := congrFun hd i₀
        change ∑ r : Fin ch.n, Cmat r i₀ * d r = 0 at h
        rw [Finset.sum_eq_single ⟨0, hn0⟩] at h
        · simp only [Cmat, ↓reduceIte] at h
          exact (mul_eq_zero.mp h).resolve_left hi₀
        · intro r _ hr
          have hr0 : r.1 ≠ 0 := fun h' => hr (Fin.ext h')
          have hne : i₀ ≠ eSwap r := fun heq => hr (eSwap.injective (by simp [eSwap, ← heq]))
          simp [Cmat, hr0, hne]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      funext r
      by_cases hr0 : r.1 = 0
      · have : r = ⟨0, hn0⟩ := Fin.ext hr0; rw [this]; exact h0
      · have h := congrFun hd (eSwap r)
        change ∑ r' : Fin ch.n, Cmat r' (eSwap r) * d r' = 0 at h
        rw [Finset.sum_eq_single r] at h
        · simpa [Cmat, hr0] using h
        · intro r' _ hr'
          by_cases hr'0 : r'.1 = 0
          · have : r' = ⟨0, hn0⟩ := Fin.ext hr'0; rw [this, h0, mul_zero]
          · have hne : eSwap r ≠ eSwap r' := fun heq => hr' (eSwap.injective heq).symm
            simp [Cmat, hr'0, hne]
        · intro hnot; exact (hnot (Finset.mem_univ r)).elim
    have hCT_unit : IsUnit Cmatᵀ := Matrix.mulVec_injective_iff_isUnit.mp hmul_inj
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [← Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hCT_unit)
  let fr : Frame D ch :=
    { C := Cmat
      hC := hCmat_unit
      hL_nz := fun s' hs' => by
        have hrow : ∀ i : Fin ch.n, Cmat ⟨0, hn0⟩ i = c_L i := fun i => by simp [Cmat]
        simpa [hrow] using hc_L s' hs' }
  let LP : Submodule F (D.Idx → F) := P.map (diagMul fr.L)
  have hLP_dim : finrank F LP = finrank F P := by
    have hinj : Function.Injective ((diagMul fr.L).domRestrict P) := by
      intro v₁ v₂ h; apply Subtype.ext
      have hdiff : fr.L * (v₁.1 - v₂.1) = 0 := by
        change diagMul fr.L (v₁.1 - v₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr h
      by_contra hne
      have hL_ne : fr.L ≠ 0 := by
        change fr.uBase ⟨0, by have := ch.hn; omega⟩ ≠ 0
        exact fr.uBase_linearIndependent.ne_zero _
      exact D.mul_ne_zero_of_mem_U_V ch fr.L_mem_Usub hL_ne
        (hP (Submodule.sub_mem _ v₁.2 v₂.2)) (sub_ne_zero.mpr hne) hdiff
    have hrn := ((diagMul fr.L).domRestrict P).finrank_range_add_finrank_ker
    have hr : LinearMap.range ((diagMul fr.L).domRestrict P) = LP := by ext y; simp [LP, Submodule.mem_map]
    rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at hrn
    exact hrn
  have hLP_ne : LP ≠ ⊥ := by
    intro hbot
    have h0 : finrank F P = 0 := by rw [← hLP_dim, hbot, finrank_bot]
    exact hPne (Submodule.finrank_eq_zero.mp h0)
  have hmult : ∀ v ∈ LP, v ≠ 0 →
      ∀ (c₀ : F) (c : Fin (ch.n - 1) → F),
        diagMul (c₀ • (fun _ => (1 : F)) + ∑ r : Fin (ch.n - 1), c r • fr.SWord r) v = 0 →
        c₀ = 0 ∧ ∀ r : Fin (ch.n - 1), c r = 0 := by
    intro v hvLP hv0 c₀ c hkill
    obtain ⟨w, hwP, rfl⟩ := hvLP
    have hw0 : w ≠ 0 := fun h => hv0 (by rw [h, map_zero])
    have hmul_eq : diagMul (c₀ • (fun _ => (1 : F)) + ∑ r : Fin (ch.n - 1), c r • fr.SWord r)
        (diagMul fr.L w) =
        (c₀ • fr.L + ∑ r : Fin (ch.n - 1), c r • fr.uBase ⟨r.1 + 1, by omega⟩) * w := by
      funext s'
      simp only [diagMul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Pi.mul_apply, mul_one, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · apply Finset.sum_congr rfl; intro r _
        have hSL := congrFun (fr.SWord_mul_L r) s'
        simp only [Pi.mul_apply] at hSL
        calc c r * fr.SWord r s' * (fr.L s' * w s') = c r * (fr.SWord r s' * fr.L s') * w s' := by ring
          _ = c r * fr.uBase ⟨r.1 + 1, by omega⟩ s' * w s' := by rw [hSL]
    rw [hmul_eq] at hkill
    let uComb : D.Idx → F := c₀ • fr.L + ∑ r : Fin (ch.n - 1), c r • fr.uBase ⟨r.1 + 1, by omega⟩
    have huComb0 : uComb = 0 := by
      by_contra hne
      exact D.mul_ne_zero_of_mem_U_V ch
        (Submodule.add_mem _ (Submodule.smul_mem _ _ fr.L_mem_Usub)
          (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (fr.uBase_mem_Usub _)))
        hne (hP hwP) hw0 hkill
    let coef : Fin ch.n → F := fun t => if h0 : t.1 = 0 then c₀ else c ⟨t.1 - 1, by omega⟩
    have hcomb_eq : ∑ t : Fin ch.n, coef t • fr.uBase t = uComb := by
      rw [fin_sum_split_zero hn0 (fun t => coef t • fr.uBase t)]
      change coef ⟨0, hn0⟩ • fr.uBase ⟨0, hn0⟩ + _ = c₀ • fr.L + _
      simp only [coef, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, Frame.L]
    have hcoef0 := Fintype.linearIndependent_iff.mp fr.uBase_linearIndependent coef (hcomb_eq.trans huComb0)
    refine ⟨by simpa [coef] using hcoef0 ⟨0, hn0⟩, fun r => ?_⟩
    simpa [coef] using hcoef0 ⟨r.1 + 1, by omega⟩
  have hgr := growth_lemma fr.SWord hLP_ne hmult
  have hle : LP ⊔ ⨆ r : Fin (ch.n - 1), LP.map (diagMul (fr.SWord r)) ≤
      ⨆ i : Fin ch.n, P.map (diagMul (D.uVec ch i)) := by
    have hmul_in : ∀ {u w : D.Idx → F}, u ∈ D.Usub ch → w ∈ P →
        u * w ∈ (⨆ i : Fin ch.n, P.map (diagMul (D.uVec ch i)) : Submodule F (D.Idx → F)) := by
      intro u w hu hw
      rw [Usub, Submodule.mem_span_range_iff_exists_fun] at hu
      obtain ⟨c, rfl⟩ := hu
      have hsplit : (∑ i : Fin ch.n, c i • D.uVec ch i) * w =
          ∑ i : Fin ch.n, c i • diagMul (D.uVec ch i) w := by
        funext s'; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
      rw [hsplit]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (le_iSup (fun r : Fin ch.n => P.map (diagMul (D.uVec ch r))) i ⟨w, hw, rfl⟩)
    refine sup_le ?_ (iSup_le fun r => ?_)
    · rintro _ ⟨w, hwP, rfl⟩; exact hmul_in fr.L_mem_Usub hwP
    · rintro _ ⟨_, ⟨w, hwP, rfl⟩, rfl⟩
      change fr.SWord r * (fr.L * w) ∈ _
      rw [← mul_assoc, fr.SWord_mul_L]
      exact hmul_in (fr.uBase_mem_Usub _) hwP
  have hmono := Submodule.finrank_mono hle
  rw [hLP_dim] at hgr
  omega

/-- Canonical projective ratio of `(h s', k₀ s')` on active positions `act`. -/
def pencilRatio (h k₀ : D.Idx → F) (s' : D.Idx) : F × F :=
  if h s' ≠ 0 then (1, k₀ s' / h s') else (0, 1)

/-- **§4 Step 3 (Small-Pencil Directions, Hardening #3 using `w_ord`):**
    Given linearly independent `h, k₀ ∈ Usub` with `dim (h V ⊔ k₀ V) = m + 1`, on
    `act = { s' ∈ sUV | h s' ≠ 0 ∨ k₀ s' ≠ 0 }` with `ratios = act.image (pencilRatio h k₀)`:
    1. Any `m` positions in `act` with pairwise distinct ratios give a bijective evaluation on `Vsub`.
    2. Positions in `act` with the same ratio have proportional `V`-evaluations.
    3. `m + 1 ≤ ratios.card` and `m - 1 ≤ w_ord * (ratios.card - (m + 1)) + defect`. -/
theorem small_pencil_directions (D : MPDecomp F T) (ch : Chart F T)
    {h k₀ : D.Idx → F} (hh : h ∈ D.Usub ch) (hk₀ : k₀ ∈ D.Usub ch)
    (hhk_li : ∀ α β : F, α • h + β • k₀ = 0 → α = 0 ∧ β = 0)
    (hdim : finrank F ((D.Vsub ch).map (diagMul h) ⊔ (D.Vsub ch).map (diagMul k₀) :
      Submodule F (D.Idx → F)) = ch.m + 1) :
    let act : Finset D.Idx := (D.sUV ch).filter fun s' => h s' ≠ 0 ∨ k₀ s' ≠ 0
    let ratios : Finset (F × F) := act.image (pencilRatio h k₀)
    (∀ idx : Fin ch.m → D.Idx, (∀ t, idx t ∈ act) →
      Function.Injective (fun t => pencilRatio h k₀ (idx t)) →
      Function.Bijective
        ({ toFun := fun (v : D.Vsub ch) (t : Fin ch.m) => v.1 (idx t)
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : D.Vsub ch →ₗ[F] (Fin ch.m → F))) ∧
    (∀ s₁ ∈ act, ∀ s₂ ∈ act, pencilRatio h k₀ s₁ = pencilRatio h k₀ s₂ →
      ∃ c : F, c ≠ 0 ∧ ∀ v ∈ D.Vsub ch, v s₁ = c * v s₂) ∧
    (ch.m + 1 ≤ ratios.card ∧
      ch.m - 1 ≤ ch.w_ord * (ratios.card - (ch.m + 1)) + ch.defect) := by
  intro act ratios
  have hm2 := ch.hm
  have hh0 : h ≠ 0 := fun h0 => one_ne_zero (hhk_li 1 0 (by simp [h0])).1
  have hk0 : k₀ ≠ 0 := fun h0 => one_ne_zero (hhk_li 0 1 (by simp [h0])).2
  -- Relation space `Rel = ker ((a, b) ↦ h * a + k₀ * b)` inside `(Fin m → F) × (Fin m → F)`.
  let vLin : (Fin ch.m → F) →ₗ[F] (D.Idx → F) :=
    { toFun := fun c => ∑ j : Fin ch.m, c j • D.vVec ch j
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
  have hvLin_inj : Function.Injective vLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc; exact funext (Fintype.linearIndependent_iff.mp (D.vVec_linearIndependent ch) c hc)
  have hvLin_range : LinearMap.range vLin = D.Vsub ch := by
    ext v; simp [vLin, Vsub, Submodule.mem_span_range_iff_exists_fun]
  let pairMap : ((Fin ch.m → F) × (Fin ch.m → F)) →ₗ[F] (D.Idx → F) :=
    { toFun := fun p => h * vLin p.1 + k₀ * vLin p.2
      map_add' := fun p₁ p₂ => by simp [map_add, mul_add]; abel
      map_smul' := fun r p => by
        funext s'; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.add_apply, Pi.mul_apply,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hpair_range : LinearMap.range pairMap =
      (D.Vsub ch).map (diagMul h) ⊔ (D.Vsub ch).map (diagMul k₀) := by
    apply le_antisymm
    · rintro _ ⟨⟨c₁, c₂⟩, rfl⟩
      exact Submodule.add_mem_sup ⟨vLin c₁, hvLin_range ▸ ⟨c₁, rfl⟩, rfl⟩
        ⟨vLin c₂, hvLin_range ▸ ⟨c₂, rfl⟩, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        rw [← hvLin_range] at hv; obtain ⟨c₁, rfl⟩ := hv
        exact ⟨(c₁, 0), by simp [pairMap]; rfl⟩
      · rintro _ ⟨v, hv, rfl⟩
        rw [← hvLin_range] at hv; obtain ⟨c₂, rfl⟩ := hv
        exact ⟨(0, c₂), by simp [pairMap]; rfl⟩
  let Rel : Submodule F ((Fin ch.m → F) × (Fin ch.m → F)) := LinearMap.ker pairMap
  have hRel_dim : finrank F Rel = ch.m - 1 := by
    have hrn := pairMap.finrank_range_add_finrank_ker
    change finrank F (LinearMap.range pairMap) + finrank F Rel = _ at hrn
    rw [hpair_range, hdim, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    omega
  -- Key property of `Rel`: for any `(p₁, p₂) ≠ (0, 0)`, `(a, b) ↦ p₁ • a + p₂ • b` is injective on `Rel`!
  have hRel_proj_inj : ∀ (p₁ p₂ : F), (p₁ ≠ 0 ∨ p₂ ≠ 0) →
      ∀ ab ∈ Rel, p₁ • ab.1 + p₂ • ab.2 = 0 → ab = 0 := by
    intro p₁ p₂ hp ⟨a, b⟩ hab hlin
    have hrel : h * vLin a + k₀ * vLin b = 0 := LinearMap.mem_ker.mp hab
    have hvlin : p₁ • vLin a + p₂ • vLin b = 0 := by
      rw [← map_smul, ← map_smul, ← map_add, hlin, map_zero]
    rcases hp with hp₁ | hp₂
    · have ha_eq : vLin a = (p₂ / p₁) • vLin b := by
        have h1 : p₁ • vLin a = p₂ • vLin b := char2_eq_of_add_eq_zero (F := F) hvlin
        calc vLin a = p₁⁻¹ • (p₁ • vLin a) := by rw [smul_smul, inv_mul_cancel₀ hp₁, one_smul]
          _ = p₁⁻¹ • (p₂ • vLin b) := by rw [h1]
          _ = (p₂ / p₁) • vLin b := by rw [smul_smul, div_eq_inv_mul]
      have hcomb : ((p₂ / p₁) • h + k₀) * vLin b = 0 := by
        rw [← hrel, ha_eq]; funext s'; simp; ring
      have hu_ne : (p₂ / p₁) • h + k₀ ≠ 0 := fun h0 => one_ne_zero (hhk_li (p₂ / p₁) 1 (by simpa using h0)).2
      have hvb0 : vLin b = 0 := by
        by_contra hne
        exact D.mul_ne_zero_of_mem_U_V ch
          (Submodule.add_mem _ (Submodule.smul_mem _ _ hh) hk₀) hu_ne
          (hvLin_range ▸ ⟨b, rfl⟩) hne hcomb
      have hva0 : vLin a = 0 := by rw [ha_eq, hvb0, smul_zero]
      exact Prod.ext (hvLin_inj (by change vLin a = vLin 0; rw [hva0, map_zero]))
        (hvLin_inj (by change vLin b = vLin 0; rw [hvb0, map_zero]))
    · have hb_eq : vLin b = (p₁ / p₂) • vLin a := by
        have h1 : p₁ • vLin a = p₂ • vLin b := char2_eq_of_add_eq_zero (F := F) hvlin
        calc vLin b = p₂⁻¹ • (p₂ • vLin b) := by rw [smul_smul, inv_mul_cancel₀ hp₂, one_smul]
          _ = p₂⁻¹ • (p₁ • vLin a) := by rw [← h1]
          _ = (p₁ / p₂) • vLin a := by rw [smul_smul, div_eq_inv_mul]
      have hcomb : (h + (p₁ / p₂) • k₀) * vLin a = 0 := by
        rw [← hrel, hb_eq]; funext s'; simp; ring
      have hu_ne : h + (p₁ / p₂) • k₀ ≠ 0 := fun h0 => one_ne_zero (hhk_li 1 (p₁ / p₂) (by simpa using h0)).1
      have hva0 : vLin a = 0 := by
        by_contra hne
        exact D.mul_ne_zero_of_mem_U_V ch
          (Submodule.add_mem _ hh (Submodule.smul_mem _ _ hk₀)) hu_ne
          (hvLin_range ▸ ⟨a, rfl⟩) hne hcomb
      have hvb0 : vLin b = 0 := by rw [hb_eq, hva0, smul_zero]
      exact Prod.ext (hvLin_inj (by change vLin a = vLin 0; rw [hva0, map_zero]))
        (hvLin_inj (by change vLin b = vLin 0; rw [hvb0, map_zero]))
  let bR := Module.finBasis F Rel
  let A : Fin (ch.m - 1) → Fin ch.m → F := fun r => (bR ⟨r.1, by omega⟩).1.1
  let B : Fin (ch.m - 1) → Fin ch.m → F := fun r => (bR ⟨r.1, by omega⟩).1.2
  -- Ratio property on `act`: `h s' = c_s * p₁`, `k₀ s' = c_s * p₂` with `c_s ≠ 0` and `(p₁, p₂) ≠ (0, 0)`.
  have hratio_scale : ∀ s' ∈ act,
      let ρ := pencilRatio h k₀ s'
      let c := if h s' ≠ 0 then h s' else k₀ s'
      c ≠ 0 ∧ (ρ.1 ≠ 0 ∨ ρ.2 ≠ 0) ∧ h s' = c * ρ.1 ∧ k₀ s' = c * ρ.2 := by
    intro s' hs'
    have hor : h s' ≠ 0 ∨ k₀ s' ≠ 0 := (Finset.mem_filter.mp hs').2
    by_cases hh' : h s' ≠ 0
    · refine ⟨by simp [hh'], ?_, ?_, ?_⟩
      · left; simp [pencilRatio, hh']
      · simp [pencilRatio, hh']
      · rw [ite_eq_left hh']; simp only [pencilRatio, ite_eq_left hh']
        exact (mul_div_cancel₀ (k₀ s') hh').symm
    · push Not at hh'
      have hk' : k₀ s' ≠ 0 := hor.resolve_left (not_not.mpr hh')
      simp [pencilRatio, hh', hk']
  -- Evaluation of `V` at `s' ∈ act` annihilates `E_ρ = { p₁ a + p₂ b | (a, b) ∈ Rel }`.
  have hevV_ann : ∀ s' ∈ act, ∀ (ab : (Fin ch.m → F) × (Fin ch.m → F)), ab ∈ Rel →
      let ρ := pencilRatio h k₀ s'
      ∑ j : Fin ch.m, (ρ.1 * ab.1 j + ρ.2 * ab.2 j) * D.vVec ch j s' = 0 := by
    intro s' hs' ab hab
    obtain ⟨hc, _, hheq, hkeq⟩ := hratio_scale s' hs'
    generalize hc_eq : (if h s' ≠ 0 then h s' else k₀ s') = cv at hc hheq hkeq
    have hrel0 : (h * vLin ab.1 + k₀ * vLin ab.2) s' = 0 := congrFun (LinearMap.mem_ker.mp hab) s'
    simp only [Pi.add_apply, Pi.mul_apply, vLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hrel0
    rw [hheq, hkeq] at hrel0
    apply mul_left_cancel₀ hc
    rw [mul_zero, Finset.mul_sum]
    rw [← hrel0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  -- For any `ρ = (p₁, p₂) ≠ (0, 0)`, `orthE E_ρ` has dimension `1`!
  have horth_dim1 : ∀ (ρ : F × F), (ρ.1 ≠ 0 ∨ ρ.2 ≠ 0) →
      ∃ f : Fin ch.m → F, f ≠ 0 ∧
        ∀ s' ∈ act, pencilRatio h k₀ s' = ρ →
          ∃ d : F, d ≠ 0 ∧ ∀ j : Fin ch.m, D.vVec ch j s' = d * f j := by
    intro ρ hρ_ne
    let projρ : Rel →ₗ[F] (Fin ch.m → F) :=
      { toFun := fun ab => ρ.1 • ab.1.1 + ρ.2 • ab.1.2
        map_add' := fun _ _ => by simp [smul_add]; abel
        map_smul' := fun r _ => by simp [smul_add, smul_smul, mul_comm] }
    have hprojρ_inj : Function.Injective projρ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro ab hab; exact Subtype.ext (hRel_proj_inj ρ.1 ρ.2 hρ_ne ab.1 ab.2 hab)
    have hE_dim : finrank F (LinearMap.range projρ) = ch.m - 1 := by
      rw [← (LinearEquiv.ofInjective projρ hprojρ_inj).finrank_eq, hRel_dim]
    have horth_dim : finrank F (orthE (LinearMap.range projρ)) = 1 := by
      have h := finrank_add_finrank_orthE (LinearMap.range projρ)
      rw [Fintype.card_fin, hE_dim] at h
      omega
    have horth_ne : orthE (LinearMap.range projρ) ≠ ⊥ := fun hbot => by
      rw [hbot, finrank_bot] at horth_dim; omega
    obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    have hspan_f : Submodule.span F {f} = orthE (LinearMap.range projρ) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact hf_mem
      · rw [finrank_span_singleton hf_ne, horth_dim]
    refine ⟨f, hf_ne, fun s' hs' hreq => ?_⟩
    have hev_mem : (fun j : Fin ch.m => D.vVec ch j s') ∈ orthE (LinearMap.range projρ) := by
      rintro _ ⟨ab, rfl⟩
      have hann := hevV_ann s' hs' ab.1 ab.2
      rw [hreq] at hann
      simpa [dotE, projρ] using hann
    rw [← hspan_f, Submodule.mem_span_singleton] at hev_mem
    obtain ⟨d, hd_eq⟩ := hev_mem
    have hsUV : s' ∈ D.sUV ch := (Finset.mem_filter.mp hs').1
    obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hsUV).2
    have hd_ne : d ≠ 0 := fun hd0 => hj₀ (by
      have := congrFun hd_eq j₀; simp [hd0] at this; exact this.symm)
    exact ⟨d, hd_ne, fun j => by simpa [smul_eq_mul] using (congrFun hd_eq j).symm⟩
  -- Part 2: positions in `act` with the same ratio have proportional `V`-evaluations!
  have hpart2 : ∀ s₁ ∈ act, ∀ s₂ ∈ act, pencilRatio h k₀ s₁ = pencilRatio h k₀ s₂ →
      ∃ c : F, c ≠ 0 ∧ ∀ v ∈ D.Vsub ch, v s₁ = c * v s₂ := by
    intro s₁ hs₁ s₂ hs₂ hreq
    obtain ⟨f, _, hf⟩ := horth_dim1 (pencilRatio h k₀ s₁) (hratio_scale s₁ hs₁).2.1
    obtain ⟨d₁, hd₁, h1⟩ := hf s₁ hs₁ rfl
    obtain ⟨d₂, hd₂, h2⟩ := hf s₂ hs₂ hreq.symm
    refine ⟨d₁ / d₂, div_ne_zero hd₁ hd₂, fun v hv => ?_⟩
    rw [← hvLin_range] at hv; obtain ⟨α, rfl⟩ := hv
    simp only [vLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [h1 j, h2 j]; field_simp [hd₂]
  -- Part 1: any `m` positions in `act` with pairwise distinct ratios give a bijective evaluation on `Vsub`!
  have hpart1 : ∀ idx : Fin ch.m → D.Idx, (∀ t, idx t ∈ act) →
      Function.Injective (fun t => pencilRatio h k₀ (idx t)) →
      Function.Bijective
        ({ toFun := fun (v : D.Vsub ch) (t : Fin ch.m) => v.1 (idx t)
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : D.Vsub ch →ₗ[F] (Fin ch.m → F)) := by
    intro idx hidx_act hidx_inj
    let ev : D.Vsub ch →ₗ[F] (Fin ch.m → F) :=
      { toFun := fun v t => v.1 (idx t)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    -- Since `finrank Vsub = m = finrank (Fin m → F)`, injectivity implies bijectivity!
    have hinj : Function.Injective ev := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv_ker
      by_contra hv_ne
      have hv_val_ne : v.1 ≠ 0 := fun h0 => hv_ne (Subtype.ext h0)
      have hv_mem : v.1 ∈ LinearMap.range vLin := by rw [hvLin_range]; exact v.2
      obtain ⟨c, hc_eq⟩ := hv_mem
      have hv_zero : ∀ t : Fin ch.m, (∑ j : Fin ch.m, c j * D.vVec ch j (idx t)) = 0 := fun t => by
        have h0 : v.1 (idx t) = 0 := congrFun (LinearMap.mem_ker.mp hv_ker) t
        rw [← hc_eq] at h0
        simpa [vLin, Finset.sum_apply, smul_eq_mul] using h0
      -- Build the `m × m` polynomial matrix `MP(X)` with row 0 = `c`, row `r + 1 = A r + B r * X`.
      let MP : Matrix (Fin ch.m) (Fin ch.m) (Polynomial F) := fun row col =>
        if h0 : row.1 = 0 then Polynomial.C (c col)
        else Polynomial.C (A ⟨row.1 - 1, by omega⟩ col) +
          Polynomial.C (B ⟨row.1 - 1, by omega⟩ col) * Polynomial.X
      let MB : Matrix (Fin ch.m) (Fin ch.m) F := fun row col =>
        if h0 : row.1 = 0 then c col else B ⟨row.1 - 1, by omega⟩ col
      let P : Polynomial F := MP.det
      -- (a) `P ≠ 0`: pick `s_*` with `(h * v) s_* ≠ 0`, evaluate at `λ_* = k₀ s_* / h s_*`!
      have hhv_ne : h * v.1 ≠ 0 := D.mul_ne_zero_of_mem_U_V ch hh hh0 v.2 hv_val_ne
      have hex_s : ∃ s_star : D.Idx, (h * v.1) s_star ≠ 0 := by
        by_contra hall; push Not at hall; exact hhv_ne (funext hall)
      obtain ⟨s_star, hs_star⟩ := hex_s
      have hh_star : h s_star ≠ 0 := left_ne_zero_of_mul hs_star
      have hv_star : v.1 s_star ≠ 0 := right_ne_zero_of_mul hs_star
      let lam_star : F := k₀ s_star / h s_star
      have hP_eval_star : P.eval lam_star ≠ 0 := by
        change (Polynomial.evalRingHom lam_star) MP.det ≠ 0
        rw [RingHom.map_det]
        let Mstar : Matrix (Fin ch.m) (Fin ch.m) F := fun row col => (MP row col).eval lam_star
        change Mstar.det ≠ 0
        have hMstar_unit : IsUnit Mstar := by
          have hT_inj : Function.Injective Mstarᵀ.mulVecLin := by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            intro μ hμ
            -- First dot with `evV s_star` to kill rows `1..m-1` and get `μ 0 = 0`!
            have hrow_rel : ∀ r : Fin (ch.m - 1),
                ∑ col : Fin ch.m, Mstar ⟨r.1 + 1, by omega⟩ col * D.vVec ch col s_star = 0 := by
              intro r
              have hrel0 : (h * vLin (A r) + k₀ * vLin (B r)) s_star = 0 :=
                congrFun (LinearMap.mem_ker.mp (bR ⟨r.1, by omega⟩).2) s_star
              simp only [Pi.add_apply, Pi.mul_apply, vLin, LinearMap.coe_mk, AddHom.coe_mk,
                Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrel0
              apply mul_left_cancel₀ hh_star
              rw [mul_zero, Finset.mul_sum]
              rw [← hrel0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro col _
              have hMentry : Mstar ⟨r.1 + 1, by omega⟩ col = A r col + B r col * lam_star := by
                simp [Mstar, MP]
              rw [hMentry]; dsimp only [lam_star]; field_simp [hh_star]
            have hμ0 : μ ⟨0, by omega⟩ = 0 := by
              have hdot0 : ∑ col : Fin ch.m, (∑ row : Fin ch.m, μ row * Mstar row col) *
                  D.vVec ch col s_star = 0 :=
                Finset.sum_eq_zero fun col _ => by
                  have hc' := congrFun hμ col
                  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                    Matrix.transpose_apply] at hc'
                  have hc'' : (∑ row : Fin ch.m, μ row * Mstar row col) = 0 := by
                    simpa [mul_comm] using hc'
                  rw [hc'', zero_mul]
              simp_rw [Finset.sum_mul] at hdot0
              rw [Finset.sum_comm] at hdot0
              rw [fin_sum_split_zero (by omega)] at hdot0
              have htail0 : ∑ r : Fin (ch.m - 1), ∑ col : Fin ch.m,
                  μ ⟨r.1 + 1, by omega⟩ * Mstar ⟨r.1 + 1, by omega⟩ col * D.vVec ch col s_star = 0 :=
                Finset.sum_eq_zero fun r _ => by
                  calc ∑ col : Fin ch.m, μ ⟨r.1 + 1, by omega⟩ * Mstar ⟨r.1 + 1, by omega⟩ col *
                        D.vVec ch col s_star
                      = μ ⟨r.1 + 1, by omega⟩ * ∑ col : Fin ch.m,
                          Mstar ⟨r.1 + 1, by omega⟩ col * D.vVec ch col s_star := by
                        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro col _; ring
                    _ = 0 := by rw [hrow_rel r, mul_zero]
              rw [htail0, add_zero] at hdot0
              have hhead : ∑ col : Fin ch.m, μ ⟨0, by omega⟩ * Mstar ⟨0, by omega⟩ col *
                  D.vVec ch col s_star = μ ⟨0, by omega⟩ * v.1 s_star := by
                rw [← hc_eq]
                simp only [vLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
                  smul_eq_mul, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro col _
                have hM0 : Mstar ⟨0, by omega⟩ col = c col := by simp [Mstar, MP]
                rw [hM0]; ring
              rw [hhead] at hdot0
              exact (mul_eq_zero.mp hdot0).resolve_right hv_star
            -- Now the remaining `m - 1` rows come from `(1, lam_star)` on `Rel`, so are independent!
            let ab : Rel := ∑ r : Fin (ch.m - 1), μ ⟨r.1 + 1, by omega⟩ • bR ⟨r.1, by omega⟩
            have hab_proj0 : (1 : F) • ab.1.1 + lam_star • ab.1.2 = 0 := by
              funext col
              have hc' := congrFun hμ col
              simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                Matrix.transpose_apply] at hc'
              have hc'' : ∑ row : Fin ch.m, μ row * Mstar row col = 0 := by
                simpa [mul_comm] using hc'
              rw [fin_sum_split_zero (by omega), hμ0, zero_mul, zero_add] at hc''
              change (1 • ab.1.1 + lam_star • ab.1.2) col = 0
              rw [← hc'']
              have hab_val : ab.1 = ∑ r : Fin (ch.m - 1), μ ⟨r.1 + 1, by omega⟩ • (bR ⟨r.1, by omega⟩).1 := by
                simp [ab]
              rw [hab_val]
              simp only [Pi.add_apply, Pi.smul_apply, one_smul, smul_eq_mul, Prod.fst_sum,
                Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Finset.sum_apply, Finset.mul_sum,
                ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro r _
              have hMentry : Mstar ⟨r.1 + 1, by omega⟩ col = A r col + B r col * lam_star := by
                simp [Mstar, MP]
              rw [hMentry]; simp only [A, B]; ring
            have hab0 : ab = 0 := Subtype.ext (hRel_proj_inj 1 lam_star (Or.inl one_ne_zero) ab.1 ab.2 hab_proj0)
            have hμ_tail : ∀ r : Fin (ch.m - 1), μ ⟨r.1 + 1, by omega⟩ = 0 := by
              have hsum0 : ∑ r : Fin (finrank F Rel), μ ⟨r.1 + 1, by omega⟩ • bR r = 0 := by
                rw [← hab0]
                apply Finset.sum_bij (fun r _ => (⟨r.1, by omega⟩ : Fin (ch.m - 1)))
                · intro _ _; exact Finset.mem_univ _
                · intro r₁ _ r₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
                · intro r _; exact ⟨⟨r.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
                · intro r _; rfl
              intro r
              have h := Fintype.linearIndependent_iff.mp bR.linearIndependent _ hsum0 ⟨r.1, by omega⟩
              simpa using h
            funext row
            by_cases hr0 : row.1 = 0
            · have : row = ⟨0, by omega⟩ := Fin.ext hr0; rw [this]; exact hμ0
            · have h := hμ_tail ⟨row.1 - 1, by omega⟩
              have hreq : (⟨row.1 - 1 + 1, by omega⟩ : Fin ch.m) = row := Fin.ext (by dsimp; omega)
              rwa [hreq] at h
          have hT_unit : IsUnit Mstarᵀ := Matrix.mulVec_injective_iff_isUnit.mp hT_inj
          exact (Matrix.isUnit_iff_isUnit_det _).mpr (by
            rw [← Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hT_unit)
        exact ((Matrix.isUnit_iff_isUnit_det Mstar).mp hMstar_unit).ne_zero
      have hP_ne : P ≠ 0 := fun h0 => hP_eval_star (by rw [h0, Polynomial.eval_zero])
      -- (b) `P.natDegree ≤ m - 1` and `P.coeff (m - 1) = MB.det`!
      have hterm_deg_coeff : ∀ σ : Equiv.Perm (Fin ch.m),
          (∏ i : Fin ch.m, MP (σ i) i).natDegree ≤ ch.m - 1 ∧
          (∏ i : Fin ch.m, MP (σ i) i).coeff (ch.m - 1) = ∏ i : Fin ch.m, MB (σ i) i := by
        intro σ
        let i0 : Fin ch.m := σ.symm ⟨0, by omega⟩
        have hσi0 : σ i0 = ⟨0, by omega⟩ := σ.apply_symm_apply _
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
        have hhead : MP (σ i0) i0 = Polynomial.C (c i0) := by simp [MP, hσi0]
        have hheadB : MB (σ i0) i0 = c i0 := by simp [MB, hσi0]
        have hrest_deg : ∀ s : Finset (Fin ch.m), i0 ∉ s →
            (∏ i ∈ s, MP (σ i) i).natDegree ≤ s.card ∧
            (∏ i ∈ s, MP (σ i) i).coeff s.card = ∏ i ∈ s, MB (σ i) i := by
          intro s
          induction s using Finset.induction with
          | empty => intro _; simp
          | @insert a s ha ih =>
            intro hi0_not
            have hai0 : a ≠ i0 := fun h => hi0_not (h ▸ Finset.mem_insert_self a s)
            have hi0_s : i0 ∉ s := fun h => hi0_not (Finset.mem_insert_of_mem h)
            have hσa_ne : (σ a).1 ≠ 0 := fun h0 => hai0 (σ.injective (hσi0.symm ▸ Fin.ext h0))
            obtain ⟨hdeg_s, hcoeff_s⟩ := ih hi0_s
            have hfa : MP (σ a) a = Polynomial.C (A ⟨(σ a).1 - 1, by omega⟩ a) +
                Polynomial.C (B ⟨(σ a).1 - 1, by omega⟩ a) * Polynomial.X := by
              simp [MP, hσa_ne]
            have hfaB : MB (σ a) a = B ⟨(σ a).1 - 1, by omega⟩ a := by simp [MB, hσa_ne]
            have hfa_deg : (MP (σ a) a).natDegree ≤ 1 := by
              rw [hfa]
              exact (Polynomial.natDegree_add_le _ _).trans (max_le
                (by simp)
                ((Polynomial.natDegree_mul_le).trans (by simp)))
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
            refine ⟨(Polynomial.natDegree_mul_le).trans (by omega), ?_⟩
            rw [hfa, add_mul, Polynomial.coeff_add]
            have h1 : (Polynomial.C (A ⟨(σ a).1 - 1, by omega⟩ a) * ∏ i ∈ s, MP (σ i) i).coeff (s.card + 1) = 0 := by
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
            have h2 : (Polynomial.C (B ⟨(σ a).1 - 1, by omega⟩ a) * Polynomial.X *
                ∏ i ∈ s, MP (σ i) i).coeff (s.card + 1) =
                B ⟨(σ a).1 - 1, by omega⟩ a * (∏ i ∈ s, MP (σ i) i).coeff s.card := by
              rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.X_mul, Polynomial.coeff_mul_X]
            rw [h1, zero_add, h2, hcoeff_s, hfaB]
        obtain ⟨hd, hc⟩ := hrest_deg (Finset.univ.erase i0) (Finset.notMem_erase i0 _)
        have hcard_er : (Finset.univ.erase i0).card = ch.m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
        rw [hcard_er] at hd hc
        rw [hhead]
        refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans hd, ?_⟩
        rw [Polynomial.coeff_C_mul, hc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), hheadB]
      have hP_deg : P.natDegree ≤ ch.m - 1 := by
        change MP.det.natDegree ≤ ch.m - 1
        rw [Matrix.det_apply]
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro σ _
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
        · rw [h1, one_smul]; exact (hterm_deg_coeff σ).1
        · rw [h1, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
            Polynomial.natDegree_neg]
          exact (hterm_deg_coeff σ).1
      have hP_lead : P.coeff (ch.m - 1) = MB.det := by
        change (Polynomial.lcoeff F (ch.m - 1)) MP.det = MB.det
        rw [Matrix.det_apply, Matrix.det_apply, map_sum]
        apply Finset.sum_congr rfl; intro σ _
        change (Equiv.Perm.sign σ • ∏ i : Fin ch.m, MP (σ i) i).coeff (ch.m - 1) =
          Equiv.Perm.sign σ • ∏ i : Fin ch.m, MB (σ i) i
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
        · rw [h1, one_smul, one_smul]; exact (hterm_deg_coeff σ).2
        · rw [h1, Units.smul_def, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
            neg_one_zsmul, Polynomial.coeff_neg, (hterm_deg_coeff σ).2]
      -- (c) For every `t : Fin ch.m`, if `h (idx t) ≠ 0`, `k₀ (idx t) / h (idx t)` is a root of `P`;
      --     if `h (idx t) = 0`, then `MB.det = 0`, so `P.natDegree ≤ m - 2`!
      have hevV_ne : ∀ t : Fin ch.m, (fun col : Fin ch.m => D.vVec ch col (idx t)) ≠ 0 := by
        intro t h0
        have hsUV : idx t ∈ D.sUV ch := (Finset.mem_filter.mp (hidx_act t)).1
        obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hsUV).2
        exact hj₀ (congrFun h0 j₀)
      have hroot_of_h_ne : ∀ t : Fin ch.m, h (idx t) ≠ 0 →
          P.eval (k₀ (idx t) / h (idx t)) = 0 := by
        intro t hht
        let lam := k₀ (idx t) / h (idx t)
        change (Polynomial.evalRingHom lam) MP.det = 0
        rw [RingHom.map_det]
        have hmul0 : (MP.map (Polynomial.evalRingHom lam)).mulVec (fun col => D.vVec ch col (idx t)) = 0 := by
          funext row
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Polynomial.coe_evalRingHom,
            Pi.zero_apply]
          by_cases hr0 : row.1 = 0
          · simpa [MP, hr0] using hv_zero t
          · let r : Fin (ch.m - 1) := ⟨row.1 - 1, by omega⟩
            have hann := hevV_ann (idx t) (hidx_act t) (bR ⟨r.1, by omega⟩).1 (bR ⟨r.1, by omega⟩).2
            dsimp only [pencilRatio] at hann
            rw [ite_eq_left hht] at hann
            rw [← hann]
            apply Finset.sum_congr rfl; intro col _
            simp only [MP, hr0, ↓reduceDIte, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X, A, B, r, lam]
            ring
        by_contra hdet_ne
        have hu : IsUnit (MP.map (Polynomial.evalRingHom lam)) :=
          (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
        have hinj' := Matrix.mulVec_injective_iff_isUnit.mpr hu
        exact hevV_ne t (hinj' (hmul0.trans (Matrix.mulVec_zero _).symm))
      have hMB_zero_of_h0 : ∀ t : Fin ch.m, h (idx t) = 0 → MB.det = 0 := by
        intro t hht
        have hmul0 : MB.mulVec (fun col => D.vVec ch col (idx t)) = 0 := by
          funext row
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          by_cases hr0 : row.1 = 0
          · simpa [MB, hr0] using hv_zero t
          · let r : Fin (ch.m - 1) := ⟨row.1 - 1, by omega⟩
            have hann := hevV_ann (idx t) (hidx_act t) (bR ⟨r.1, by omega⟩).1 (bR ⟨r.1, by omega⟩).2
            simp only [pencilRatio, hht, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, zero_add,
              one_mul] at hann
            simpa [MB, hr0, B, r] using hann
        by_contra hdet_ne
        have hu : IsUnit MB := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
        have hinj' := Matrix.mulVec_injective_iff_isUnit.mpr hu
        exact hevV_ne t (hinj' (hmul0.trans (Matrix.mulVec_zero _).symm))
      -- (d) Count roots in `P.roots.toFinset`!
      by_cases hall_nz : ∀ t : Fin ch.m, h (idx t) ≠ 0
      · let lamSet : Finset F := Finset.univ.image (fun t : Fin ch.m => k₀ (idx t) / h (idx t))
        have hcard_lam : lamSet.card = ch.m := by
          rw [Finset.card_image_of_injective]
          · simp
          · intro t₁ t₂ heq
            apply hidx_inj
            simp only [pencilRatio]
            rw [ite_eq_left (hall_nz t₁), ite_eq_left (hall_nz t₂)]
            exact Prod.ext rfl heq
        have hsub_roots : lamSet ⊆ P.roots.toFinset := by
          intro x hx
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
          exact hroot_of_h_ne t (hall_nz t)
        have hcard_le : lamSet.card ≤ P.natDegree :=
          (Finset.card_le_card hsub_roots).trans
            ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))
        omega
      · push Not at hall_nz
        obtain ⟨t₀, ht₀⟩ := hall_nz
        have hdeg_drop : P.natDegree ≤ ch.m - 2 := by
          have hcoeff0 : P.coeff (ch.m - 1) = 0 := hP_lead.trans (hMB_zero_of_h0 t₀ ht₀)
          by_contra hgt
          have hdeg_eq : P.natDegree = ch.m - 1 := by omega
          have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
          rw [Polynomial.leadingCoeff, hdeg_eq] at hlc_ne
          exact hlc_ne hcoeff0
        have hother_nz : ∀ t : Fin ch.m, t ≠ t₀ → h (idx t) ≠ 0 := by
          intro t hne hht
          apply hne
          apply hidx_inj
          simp [pencilRatio, hht, ht₀]
        let lamSet : Finset F := (Finset.univ.erase t₀).image (fun t : Fin ch.m => k₀ (idx t) / h (idx t))
        have hcard_lam : lamSet.card = ch.m - 1 := by
          rw [Finset.card_image_of_injOn]
          · rw [Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ, Fintype.card_fin]
          · intro t₁ ht₁ t₂ ht₂ heq
            have h1 := hother_nz t₁ (Finset.mem_erase.mp ht₁).1
            have h2 := hother_nz t₂ (Finset.mem_erase.mp ht₂).1
            apply hidx_inj
            simp only [pencilRatio]
            rw [ite_eq_left h1, ite_eq_left h2]
            exact Prod.ext rfl heq
        have hsub_roots : lamSet ⊆ P.roots.toFinset := by
          intro x hx
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
          exact hroot_of_h_ne t (hother_nz t (Finset.mem_erase.mp ht).1)
        have hcard_le : lamSet.card ≤ P.natDegree :=
          (Finset.card_le_card hsub_roots).trans
            ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))
        omega
    refine ⟨hinj, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hrn := ev.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Vsub ch] at hrn
    rw [hrn, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  -- Part 3: Ratio-class space `Cls` (`dim ≤ ratios.card`), `m + 1 ≤ ratios.card`,
  --         and `m - 1 ≤ w_ord * (ratios.card - (m + 1)) + defect`!
  have hpart3 : ch.m + 1 ≤ ratios.card ∧
      ch.m - 1 ≤ ch.w_ord * (ratios.card - (ch.m + 1)) + ch.defect := by
    -- Choose `f_ρ` for each `ρ ∈ ratios` and `d_{s'}` for each `s' ∈ act`!
    have hρ_ne_all : ∀ ρ : ratios, ρ.1.1 ≠ 0 ∨ ρ.1.2 ≠ 0 := fun ρ => by
      obtain ⟨s', hs', hreq⟩ := Finset.mem_image.mp ρ.2
      rw [← hreq]; exact (hratio_scale s' hs').2.1
    choose fρ hfρ_ne hfρ_spec using fun ρ : ratios => horth_dim1 ρ.1 (hρ_ne_all ρ)
    let cScale : D.Idx → F := fun s' => if h s' ≠ 0 then h s' else k₀ s'
    let dScale : D.Idx → F := fun s' =>
      if hs' : s' ∈ act then
        Classical.choose (hfρ_spec ⟨pencilRatio h k₀ s', Finset.mem_image.mpr ⟨s', hs', rfl⟩⟩ s' hs' rfl)
      else 0
    have hdScale_spec : ∀ (s' : D.Idx) (hs' : s' ∈ act) (j : Fin ch.m),
        D.vVec ch j s' =
          dScale s' * fρ ⟨pencilRatio h k₀ s', Finset.mem_image.mpr ⟨s', hs', rfl⟩⟩ j := by
      intro s' hs' j
      simp only [dScale, hs', ↓reduceDIte]
      exact (Classical.choose_spec
        (hfρ_spec ⟨pencilRatio h k₀ s', Finset.mem_image.mpr ⟨s', hs', rfl⟩⟩ s' hs' rfl)).2 j
    let eClass : ratios → D.Idx → F := fun ρ s' =>
      if s' ∈ act ∧ pencilRatio h k₀ s' = ρ.1 then cScale s' * dScale s' else 0
    let Cls : Submodule F (D.Idx → F) := Submodule.span F (Set.range eClass)
    have hCls_dim_le : finrank F Cls ≤ ratios.card := by
      refine (finrank_span_le_card _).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    -- `h V ⊔ k₀ V ≤ Cls`!
    have hUV_le_Cls : (D.Vsub ch).map (diagMul h) ⊔ (D.Vsub ch).map (diagMul k₀) ≤ Cls := by
      have hmul_in : ∀ (u : D.Idx → F) (sel : F × F → F),
          (u = h ∧ sel = Prod.fst ∨ u = k₀ ∧ sel = Prod.snd) →
          ∀ v ∈ D.Vsub ch, u * v ∈ Cls := by
        intro u sel husel v hv
        rw [← hvLin_range] at hv; obtain ⟨α, rfl⟩ := hv
        have heq : u * vLin α = ∑ ρ : ratios, (sel ρ.1 * ∑ j : Fin ch.m, α j * fρ ρ j) • eClass ρ := by
          funext s'
          by_cases hs' : s' ∈ act
          · let ρ₀ : ratios := ⟨pencilRatio h k₀ s', Finset.mem_image.mpr ⟨s', hs', rfl⟩⟩
            rw [Finset.sum_apply, Finset.sum_eq_single ρ₀]
            · obtain ⟨_, _, hheq, hkeq⟩ := hratio_scale s' hs'
              have hu_eq : u s' = cScale s' * sel ρ₀.1 := by
                rcases husel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hheq
                · exact hkeq
              simp only [Pi.mul_apply, hu_eq, Pi.smul_apply, smul_eq_mul, eClass, hs', ρ₀,
                and_self, ↓reduceIte, vLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
              have hv_eq : ∑ j : Fin ch.m, α j * D.vVec ch j s' =
                  dScale s' * ∑ j : Fin ch.m, α j * fρ ρ₀ j := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _
                rw [hdScale_spec s' hs' j]; ring
              rw [hv_eq]; ring
            · intro ρ _ hne
              have hreq : pencilRatio h k₀ s' ≠ ρ.1 := fun heq => hne (Subtype.ext heq.symm)
              simp [eClass, hreq]
            · intro hnot; exact (hnot (Finset.mem_univ ρ₀)).elim
          · rw [Finset.sum_apply]
            have hrhs : ∑ ρ : ratios, ((sel ρ.1 * ∑ j : Fin ch.m, α j * fρ ρ j) • eClass ρ) s' = 0 :=
              Finset.sum_eq_zero fun ρ _ => by simp [eClass, hs']
            rw [hrhs]
            by_cases hsU : s' ∈ D.sU ch
            · by_cases hsUV : s' ∈ D.sUV ch
              · have hboth0 : h s' = 0 ∧ k₀ s' = 0 := by
                  have hnot := (Finset.mem_filter.not.mp hs')
                  push Not at hnot
                  exact hnot hsUV
                rcases husel with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [hboth0.1, hboth0.2]
              · have hv0 : ∀ j : Fin ch.m, D.vVec ch j s' = 0 := by
                  have hnot := (Finset.mem_filter.not.mp hsUV)
                  push Not at hnot
                  exact hnot hsU
                simp [vLin, hv0]
            · have hu0 : u s' = 0 := by
                rcases husel with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact D.mem_Usub_eq_zero_off_sU ch hh hsU
                · exact D.mem_Usub_eq_zero_off_sU ch hk₀ hsU
              simp [hu0]
        rw [heq]
        exact Submodule.sum_mem _ fun ρ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ρ, rfl⟩)
      refine sup_le ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩; exact hmul_in h Prod.fst (Or.inl ⟨rfl, rfl⟩) v hv
      · rintro _ ⟨v, hv, rfl⟩; exact hmul_in k₀ Prod.snd (Or.inr ⟨rfl, rfl⟩) v hv
    have hm1_le : ch.m + 1 ≤ ratios.card := by
      have h1 := Submodule.finrank_mono hUV_le_Cls
      rw [hdim] at h1
      exact h1.trans hCls_dim_le
    -- `finrank F (Cls.map D.WLin) ≤ ratios.card - (m + 1)`.
    have hClsW_dim : finrank F (Cls.map D.WLin) ≤ ratios.card - (ch.m + 1) := by
      have hker_le : (D.Vsub ch).map (diagMul h) ⊔ (D.Vsub ch).map (diagMul k₀) ≤
          (LinearMap.ker (D.WLin.domRestrict Cls)).map Cls.subtype := by
        intro w hw
        have hwH : w ∈ D.Hker := D.UVsub_le_Hker ch (by
          have hsub : (D.Vsub ch).map (diagMul h) ⊔ (D.Vsub ch).map (diagMul k₀) ≤ D.UVsub ch := by
            refine sup_le ?_ ?_
            · rintro _ ⟨v, hv, rfl⟩; exact D.mul_mem_UVsub ch hh hv
            · rintro _ ⟨v, hv, rfl⟩; exact D.mul_mem_UVsub ch hk₀ hv
          exact hsub hw)
        exact ⟨⟨w, hUV_le_Cls hw⟩, hwH, rfl⟩
      have hrn := (D.WLin.domRestrict Cls).finrank_range_add_finrank_ker
      have hr : LinearMap.range (D.WLin.domRestrict Cls) = Cls.map D.WLin := by
        ext y; simp [Submodule.mem_map]
      have hker_dim := (Submodule.equivMapOfInjective Cls.subtype Subtype.val_injective
        (LinearMap.ker (D.WLin.domRestrict Cls))).finrank_eq
      have hmono := Submodule.finrank_mono hker_le
      rw [hdim, ← hker_dim] at hmono
      rw [hr] at hrn
      omega
    -- Map `Rel` injectively into `Fin n × Fin m → F` and compose with `ch.ordStackMap`!
    obtain ⟨ch_c, hch_c⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hh
    obtain ⟨ck_c, hck_c⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hk₀
    let relMat : Rel →ₗ[F] (Fin ch.n × Fin ch.m → F) :=
      { toFun := fun ab ij => ch_c ij.1 * ab.1.1 ij.2 + ck_c ij.1 * ab.1.2 ij.2
        map_add' := fun _ _ => by funext ij; simp; ring
        map_smul' := fun r _ => by funext ij; simp; ring }
    have hrelMat_inj : Function.Injective relMat := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro ab hab
      have hck_li : ∀ α β : F, α • ch_c + β • ck_c = 0 → α = 0 ∧ β = 0 := by
        intro α β hlin
        apply hhk_li α β
        rw [← hch_c, ← hck_c]
        have heq : α • ∑ i : Fin ch.n, ch_c i • D.uVec ch i +
            β • ∑ i : Fin ch.n, ck_c i • D.uVec ch i =
            ∑ i : Fin ch.n, (α * ch_c i + β * ck_c i) • D.uVec ch i := by
          simp_rw [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
        rw [heq]
        apply Finset.sum_eq_zero; intro i _
        have hi := congrFun hlin i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        rw [hi, zero_smul]
      apply Subtype.ext; apply Prod.ext <;> funext j
      · exact (hck_li (ab.1.1 j) (ab.1.2 j) (funext fun i => by
          have := congrFun hab (i, j)
          simpa [relMat, mul_comm] using this)).1
      · exact (hck_li (ab.1.1 j) (ab.1.2 j) (funext fun i => by
          have := congrFun hab (i, j)
          simpa [relMat, mul_comm] using this)).2
    -- For every `ab ∈ Rel` and `lam : Fin w_ord`, `ch.ordStackMap (relMat ab) lam ∈ Cls.map D.WLin`!
    have hord_in_ClsW : ∀ (ab : Rel) (lam : Fin ch.w_ord),
        ch.ordStackMap (relMat ab) lam ∈ Cls.map D.WLin := by
      intro ab lam
      let dF := ch.deriv lam
      let dva : D.Idx → F := fun s' => dF (vLin ab.1.1 s')
      let dvb : D.Idx → F := fun s' => dF (vLin ab.1.2 s')
      -- Express `ordStackMap (relMat ab) lam = D.WLin (h * dva + k₀ * dvb)` via `hbalance` + `hordB`!
      have hW_eq : ∀ (u : D.Idx → F) (cu : Fin ch.n → F), (∑ i : Fin ch.n, cu i • D.uVec ch i = u) →
          ∀ (α : Fin ch.m → F),
            D.WLin (u * fun s' => dF (vLin α s')) =
            ∑ i : Fin ch.n, ∑ j : Fin ch.m, (cu i * α j) •
              sliceMap T (ch.aLift (ch.ordEmb lam) i) (ch.b j) := by
        intro u cu hcu α
        have hdv_split : (fun s' => dF (vLin α s')) =
            (∑ j : Fin ch.m, α j • D.betaLin (ch.bLift (ch.ordEmb lam) j)) +
            (∑ j : Fin ch.m, dF (α j) • D.vVec ch j) := by
          funext s'
          simp only [vLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Pi.add_apply, map_sum]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          have hdb : dF (D.vVec ch j s') = D.betaLin (ch.bLift (ch.ordEmb lam) j) s' := by
            change dF (evalMaskF (ch.b j) (D.p s'.1).y) = evalMaskF (ch.bLift (ch.ordEmb lam) j) (D.p s'.1).y
            rw [deriv_evalMaskF]; congr 1; funext y₀; exact (ch.hordB lam j y₀).symm
          rw [hdb]; ring
        have hu_mem : u ∈ D.Usub ch := by
          rw [← hcu]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have hUV0 : D.WLin (u * ∑ j : Fin ch.m, dF (α j) • D.vVec ch j) = 0 :=
          D.UVsub_le_Hker ch (D.mul_mem_UVsub ch hu_mem
            (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
        rw [hdv_split, mul_add, map_add, hUV0, add_zero, ← hcu]
        have hmul : (∑ i : Fin ch.n, cu i • D.uVec ch i) *
            (∑ j : Fin ch.m, α j • D.betaLin (ch.bLift (ch.ordEmb lam) j)) =
            ∑ i : Fin ch.n, ∑ j : Fin ch.m, (cu i * α j) •
              (D.uVec ch i * D.betaLin (ch.bLift (ch.ordEmb lam) j)) := by
          funext s'
          simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        rw [hmul, map_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [map_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [map_smul, uVec, ← D.sliceMap_eq, ← ch.hbalance]
      have hord_W : ch.ordStackMap (relMat ab) lam = D.WLin (h * dva + k₀ * dvb) := by
        rw [map_add, hW_eq h ch_c hch_c ab.1.1, hW_eq k₀ ck_c hck_c ab.1.2]
        funext c'
        simp only [Chart.ordStackMap, relMat, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hord_W]
      refine ⟨h * dva + k₀ * dvb, ?_, rfl⟩
      -- Show `h * dva + k₀ * dvb ∈ Cls` using `class_derivative`!
      let Aρ : ratios → F := fun ρ => ∑ j : Fin ch.m, ab.1.1 j * fρ ρ j
      let Bρ : ratios → F := fun ρ => ∑ j : Fin ch.m, ab.1.2 j * fρ ρ j
      have hEq_cls : h * dva + k₀ * dvb =
          ∑ ρ : ratios, (ρ.1.1 * dF (Aρ ρ) + ρ.1.2 * dF (Bρ ρ)) • eClass ρ := by
        funext s'
        by_cases hs' : s' ∈ act
        · let ρ₀ : ratios := ⟨pencilRatio h k₀ s', Finset.mem_image.mpr ⟨s', hs', rfl⟩⟩
          rw [Finset.sum_apply, Finset.sum_eq_single ρ₀]
          · obtain ⟨hc_ne, _, hheq, hkeq⟩ := hratio_scale s' hs'
            have hheq' : h s' = cScale s' * ρ₀.1.1 := hheq
            have hkeq' : k₀ s' = cScale s' * ρ₀.1.2 := hkeq
            have hva_s : vLin ab.1.1 s' = dScale s' * Aρ ρ₀ := by
              simp only [vLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul, Aρ, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _
              rw [hdScale_spec s' hs' j]; ring
            have hvb_s : vLin ab.1.2 s' = dScale s' * Bρ ρ₀ := by
              simp only [vLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul, Bρ, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _
              rw [hdScale_spec s' hs' j]; ring
            have hd_ne : dScale s' ≠ 0 := by
              simp only [dScale, hs', ↓reduceDIte]
              exact (Classical.choose_spec
                (hfρ_spec ⟨pencilRatio h k₀ s', Finset.mem_image.mpr ⟨s', hs', rfl⟩⟩ s' hs' rfl)).1
            have hrel_ρ : ρ₀.1.1 * Aρ ρ₀ + ρ₀.1.2 * Bρ ρ₀ = 0 := by
              have hrel0 : h s' * (dScale s' * Aρ ρ₀) + k₀ s' * (dScale s' * Bρ ρ₀) = 0 := by
                have hr : (h * vLin ab.1.1 + k₀ * vLin ab.1.2) s' = 0 :=
                  congrFun (LinearMap.mem_ker.mp ab.2) s'
                simpa [Pi.add_apply, Pi.mul_apply, hva_s, hvb_s] using hr
              have hrel1 : cScale s' * ρ₀.1.1 * (dScale s' * Aρ ρ₀) +
                  cScale s' * ρ₀.1.2 * (dScale s' * Bρ ρ₀) = 0 := by
                have := hrel0
                conv_lhs at this => rw [hheq', hkeq']
                exact this
              apply mul_left_cancel₀ (mul_ne_zero hc_ne hd_ne)
              rw [mul_zero]
              calc cScale s' * dScale s' * (ρ₀.1.1 * Aρ ρ₀ + ρ₀.1.2 * Bρ ρ₀)
                  = cScale s' * ρ₀.1.1 * (dScale s' * Aρ ρ₀) +
                    cScale s' * ρ₀.1.2 * (dScale s' * Bρ ρ₀) := by ring
                _ = 0 := hrel1
            have hdva_s : dva s' = dScale s' * dF (Aρ ρ₀) + dF (dScale s') * Aρ ρ₀ := by
              change dF (vLin ab.1.1 s') = _
              rw [hva_s, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
            have hdvb_s : dvb s' = dScale s' * dF (Bρ ρ₀) + dF (dScale s') * Bρ ρ₀ := by
              change dF (vLin ab.1.2 s') = _
              rw [hvb_s, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
            change h s' * dva s' + k₀ s' * dvb s' =
              (ρ₀.1.1 * dF (Aρ ρ₀) + ρ₀.1.2 * dF (Bρ ρ₀)) * eClass ρ₀ s'
            have heClass_s : eClass ρ₀ s' = cScale s' * dScale s' := by
              simp [eClass, hs', ρ₀]
            rw [heClass_s, hdva_s, hdvb_s]
            conv_lhs => rw [hheq', hkeq']
            calc cScale s' * ρ₀.1.1 * (dScale s' * dF (Aρ ρ₀) + dF (dScale s') * Aρ ρ₀) +
                  cScale s' * ρ₀.1.2 * (dScale s' * dF (Bρ ρ₀) + dF (dScale s') * Bρ ρ₀)
                = cScale s' * dScale s' * (ρ₀.1.1 * dF (Aρ ρ₀) + ρ₀.1.2 * dF (Bρ ρ₀)) :=
                  class_derivative (cScale s') (dScale s') (dF (dScale s')) ρ₀.1.1 ρ₀.1.2
                    (Aρ ρ₀) (Bρ ρ₀) (dF (Aρ ρ₀)) (dF (Bρ ρ₀)) hrel_ρ
              _ = (ρ₀.1.1 * dF (Aρ ρ₀) + ρ₀.1.2 * dF (Bρ ρ₀)) * (cScale s' * dScale s') := by ring
          · intro ρ _ hne
            have hreq : pencilRatio h k₀ s' ≠ ρ.1 := fun heq => hne (Subtype.ext heq.symm)
            simp [eClass, hreq]
          · intro hnot; exact (hnot (Finset.mem_univ ρ₀)).elim
        · rw [Finset.sum_apply]
          have hrhs : ∑ ρ : ratios, ((ρ.1.1 * dF (Aρ ρ) + ρ.1.2 * dF (Bρ ρ)) • eClass ρ) s' = 0 :=
            Finset.sum_eq_zero fun ρ _ => by simp [eClass, hs']
          rw [hrhs]
          by_cases hsU : s' ∈ D.sU ch
          · by_cases hsUV : s' ∈ D.sUV ch
            · have hboth0 : h s' = 0 ∧ k₀ s' = 0 := by
                have hnot := (Finset.mem_filter.not.mp hs')
                push Not at hnot
                exact hnot hsUV
              simp [hboth0.1, hboth0.2]
            · have hv0 : ∀ j : Fin ch.m, D.vVec ch j s' = 0 := by
                have hnot := (Finset.mem_filter.not.mp hsUV)
                push Not at hnot
                exact hnot hsU
              have hdva0 : dva s' = 0 := by change dF (vLin ab.1.1 s') = 0; simp [vLin, hv0]
              have hdvb0 : dvb s' = 0 := by change dF (vLin ab.1.2 s') = 0; simp [vLin, hv0]
              simp [hdva0, hdvb0]
          · have hh0' : h s' = 0 := D.mem_Usub_eq_zero_off_sU ch hh hsU
            have hk0' : k₀ s' = 0 := D.mem_Usub_eq_zero_off_sU ch hk₀ hsU
            simp [hh0', hk0']
      rw [hEq_cls]
      exact Submodule.sum_mem _ fun ρ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ρ, rfl⟩)
    -- Rank-nullity on `T_rel : Rel →ₗ[F] (Fin w_ord → Cls.map D.WLin)`!
    let Trel : Rel →ₗ[F] (Fin ch.w_ord → Cls.map D.WLin) :=
      { toFun := fun ab lam => ⟨ch.ordStackMap (relMat ab) lam, hord_in_ClsW ab lam⟩
        map_add' := fun _ _ => by funext lam; apply Subtype.ext; simp [map_add]
        map_smul' := fun _ _ => by funext lam; apply Subtype.ext; simp [map_smul] }
    have hker_le : finrank F (LinearMap.ker Trel) ≤ ch.defect := by
      let emb : LinearMap.ker Trel →ₗ[F] LinearMap.ker ch.ordStackMap :=
        { toFun := fun x => ⟨relMat x.1, by
            rw [LinearMap.mem_ker]; funext lam
            exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp x.2) lam)⟩
          map_add' := fun _ _ => Subtype.ext (map_add relMat _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul relMat _ _) }
      have hemb_inj : Function.Injective emb := fun x₁ x₂ h =>
        Subtype.ext (hrelMat_inj (congrArg Subtype.val h))
      have h1 := (LinearEquiv.ofInjective emb hemb_inj).finrank_eq
      have h2 := Submodule.finrank_le (LinearMap.range emb)
      have hdef : finrank F (LinearMap.ker ch.ordStackMap) ≤ ch.defect := ch.hdefect
      exact (h1.le.trans h2).trans hdef
    have hrn := Trel.finrank_range_add_finrank_ker
    rw [hRel_dim] at hrn
    have hrange_le : finrank F (LinearMap.range Trel) ≤ ch.w_ord * (ratios.card - (ch.m + 1)) := by
      have h1 := Submodule.finrank_le (LinearMap.range Trel)
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at h1
      exact h1.trans (Nat.mul_le_mul_left ch.w_ord hClsW_dim)
    exact ⟨hm1_le, by omega⟩
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **§4 Step 4 Cramer Perturbation Lemma**:
    When `rhoMax = m - 1` and `dim (h V ⊔ g V) = 2m - 1`, if `h * v_p = g * v_h` with `v_p, v_h ∈ Vsub`
    nonzero, then for any `k₀ ∈ Usub`, `k₀ * v_p ∈ h V ⊔ g V`. -/
lemma poly_perturbation_in_span [Infinite F] (D : MPDecomp F T) (ch : Chart F T)
    (hrho : D.rhoMax ch = ch.m - 1)
    {h k₀ g : D.Idx → F} (hh : h ∈ D.Usub ch) (hk₀ : k₀ ∈ D.Usub ch) (hg : g ∈ D.Usub ch)
    (hdim_hg : finrank F ((D.Vsub ch).map (diagMul h) ⊔ (D.Vsub ch).map (diagMul g) :
      Submodule F (D.Idx → F)) = 2 * ch.m - 1)
    {v_p v_h : D.Idx → F} (hvp_mem : v_p ∈ D.Vsub ch) (hvp_ne : v_p ≠ 0)
    (hvh_mem : v_h ∈ D.Vsub ch) (heq_rel : h * v_p = g * v_h) :
    k₀ * v_p ∈ (D.Vsub ch).map (diagMul h) ⊔ (D.Vsub ch).map (diagMul g) := by
  have hm2 := ch.hm
  have hh_ne : h ≠ 0 := by
    intro hh0
    rw [hh0] at hdim_hg
    have hbot : (D.Vsub ch).map (diagMul (0 : D.Idx → F)) = ⊥ := by
      ext y; constructor
      · rintro ⟨v, _, rfl⟩; change (0 : D.Idx → F) * v = 0; exact zero_mul v
      · intro hy; rw [Submodule.mem_bot] at hy; exact ⟨0, Submodule.zero_mem _, by rw [hy, map_zero]⟩
    rw [hbot, bot_sup_eq] at hdim_hg
    have hle : finrank F ((D.Vsub ch).map (diagMul g)) ≤ ch.m := by
      rw [← D.finrank_Vsub ch]; exact Submodule.finrank_map_le _ _
    omega
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0] at hdim_hg
    have hbot : (D.Vsub ch).map (diagMul (0 : D.Idx → F)) = ⊥ := by
      ext y; constructor
      · rintro ⟨v, _, rfl⟩; change (0 : D.Idx → F) * v = 0; exact zero_mul v
      · intro hy; rw [Submodule.mem_bot] at hy; exact ⟨0, Submodule.zero_mem _, by rw [hy, map_zero]⟩
    rw [hbot, sup_bot_eq] at hdim_hg
    have hle : finrank F ((D.Vsub ch).map (diagMul h)) ≤ ch.m := by
      rw [← D.finrank_Vsub ch]; exact Submodule.finrank_map_le _ _
    omega
  -- Build polynomial matrix `M(X) = [(h + X * k₀) * vVec, g * vVec]`.
  let M : Matrix D.Idx (Fin ch.m ⊕ Fin ch.m) (Polynomial F) := fun s' col =>
    match col with
    | Sum.inl j => (Polynomial.C (h s') + Polynomial.C (k₀ s') * Polynomial.X) *
        Polynomial.C (D.vVec ch j s')
    | Sum.inr j => Polynomial.C (g s' * D.vVec ch j s')
  let Meval : F → Matrix D.Idx (Fin ch.m ⊕ Fin ch.m) F := fun ε s' col => (M s' col).eval ε
  have hMeval_range : ∀ ε : F,
      LinearMap.range (Meval ε).mulVecLin =
        (D.Vsub ch).map (diagMul (h + ε • k₀)) ⊔ (D.Vsub ch).map (diagMul g) := by
    intro ε
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hsplit : (Meval ε).mulVec x =
          (h + ε • k₀) * (∑ j : Fin ch.m, x (Sum.inl j) • D.vVec ch j) +
          g * (∑ j : Fin ch.m, x (Sum.inr j) • D.vVec ch j) := by
        funext s'
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Meval, M, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.mul_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
        congr 1 <;> (apply Finset.sum_congr rfl; intro j _; ring)
      change (Meval ε).mulVec x ∈ _
      rw [hsplit]
      exact Submodule.add_mem_sup
        ⟨_, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), rfl⟩
        ⟨_, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        have hv' : v ∈ Submodule.span F (Set.range (D.vVec ch)) := hv
        rw [Submodule.mem_span_range_iff_exists_fun] at hv'
        obtain ⟨α, rfl⟩ := hv'
        refine ⟨Sum.elim α 0, ?_⟩
        funext s'
        change (Meval ε).mulVec (Sum.elim α 0) s' = _
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Meval, M, Sum.elim_inl,
          Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
          Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
          diagMul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      · rintro _ ⟨v, hv, rfl⟩
        have hv' : v ∈ Submodule.span F (Set.range (D.vVec ch)) := hv
        rw [Submodule.mem_span_range_iff_exists_fun] at hv'
        obtain ⟨β, rfl⟩ := hv'
        refine ⟨Sum.elim 0 β, ?_⟩
        funext s'
        change (Meval ε).mulVec (Sum.elim 0 β) s' = _
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Meval, M, Sum.elim_inl,
          Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
          Polynomial.eval_C, diagMul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
  have hMeval_rk_le : ∀ ε : F, finrank F (LinearMap.range (Meval ε).mulVecLin) ≤ 2 * ch.m - 1 := by
    intro ε
    rw [hMeval_range ε]
    have hle := (D.rhoMax_spec ch).2 (h + ε • k₀)
      (Submodule.add_mem _ hh (Submodule.smul_mem _ _ hk₀)) g hg
    omega
  have hMeval0_rk : 2 * ch.m - 1 ≤ finrank F (LinearMap.range (Meval 0).mulVecLin) := by
    rw [hMeval_range 0, zero_smul, add_zero, hdim_hg]
  obtain ⟨r, c, hdet0⟩ := (matrix_rank_ge_iff_exists_submatrix_det_ne_zero (Meval 0) (2 * ch.m - 1)).mp hMeval0_rk
  have hc_inj : Function.Injective c := by
    intro i₁ i₂ heq
    by_contra hne
    apply hdet0
    exact Matrix.det_zero_of_column_eq hne (fun j => by simp [Matrix.submatrix_apply, heq])
  -- Unique missing column `col₀` outside `Set.range c`.
  have hex_col0 : ∃ col₀ : Fin ch.m ⊕ Fin ch.m, ∀ i : Fin (2 * ch.m - 1), c i ≠ col₀ := by
    by_contra hall
    push Not at hall
    have hsurj : Function.Surjective c := fun col => hall col
    have hcard_le : Fintype.card (Fin ch.m ⊕ Fin ch.m) ≤ Fintype.card (Fin (2 * ch.m - 1)) :=
      Fintype.card_le_of_surjective c hsurj
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard_le
    omega
  obtain ⟨col₀, hcol₀⟩ := hex_col0
  have hcol_cover : ∀ col : Fin ch.m ⊕ Fin ch.m, col = col₀ ∨ ∃ i : Fin (2 * ch.m - 1), c i = col := by
    intro col
    by_cases hmem : col ∈ Finset.univ.image c
    · right; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem; exact ⟨i, hi⟩
    · left
      have hcard_im : (Finset.univ.image c).card = 2 * ch.m - 1 := by
        rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
      have hcol0_not : col₀ ∉ Finset.univ.image c := by
        intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; exact hcol₀ i hi
      by_contra hne
      have hsub : insert col (insert col₀ (Finset.univ.image c)) ⊆ Finset.univ := Finset.subset_univ _
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hne, hmem]),
        Finset.card_insert_of_notMem hcol0_not, hcard_im, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin] at hcard
      omega
  -- Define polynomial Cramer vector `w` using `B = M.submatrix r c` and `rhs i = M (r i) col₀`.
  let B : Matrix (Fin (2 * ch.m - 1)) (Fin (2 * ch.m - 1)) (Polynomial F) := M.submatrix r c
  let rhs : Fin (2 * ch.m - 1) → Polynomial F := fun i => M (r i) col₀
  have hBdet_eval : ∀ ε : F, B.det.eval ε = ((Meval ε).submatrix r c).det := fun ε => by
    change (Polynomial.evalRingHom ε) B.det = _
    rw [RingHom.map_det]
    rfl
  have hBdet_ne : B.det ≠ 0 := fun h0 => hdet0 (by rw [← hBdet_eval 0, h0, Polynomial.eval_zero])
  let w : Fin ch.m ⊕ Fin ch.m → Polynomial F := fun col =>
    if hmem : ∃ i : Fin (2 * ch.m - 1), c i = col then
      (B.adjugate.mulVec rhs) (Classical.choose hmem)
    else B.det
  have hw_c : ∀ i : Fin (2 * ch.m - 1), w (c i) = (B.adjugate.mulVec rhs) i := by
    intro i
    have hex : ∃ k : Fin (2 * ch.m - 1), c k = c i := ⟨i, rfl⟩
    simp only [w, hex, ↓reduceDIte]
    congr 1; exact hc_inj (Classical.choose_spec hex)
  have hw_col0 : w col₀ = B.det := by
    have hnot : ¬ ∃ i : Fin (2 * ch.m - 1), c i = col₀ := fun ⟨i, hi⟩ => hcol₀ i hi
    simp [w, hnot]
  -- At any `ε` with `B.det.eval ε ≠ 0`, `w_ε ∈ ker (Meval ε).mulVecLin`!
  have hMw_eval0 : ∀ (s' : D.Idx) (ε : F), B.det.eval ε ≠ 0 → (M.mulVec w s').eval ε = 0 := by
    intro s' ε hdetε
    let wε : Fin ch.m ⊕ Fin ch.m → F := fun col => (w col).eval ε
    have hMw_eq : ∀ t : D.Idx, (M.mulVec w t).eval ε = (Meval ε).mulVec wε t := fun t => by
      change (Polynomial.evalRingHom ε) (∑ col, M t col * w col) = ∑ col, (M t col).eval ε * (w col).eval ε
      rw [map_sum]
      apply Finset.sum_congr rfl; intro col _
      exact map_mul (Polynomial.evalRingHom ε) _ _
    rw [hMw_eq s']
    -- Step A: `((Meval ε).submatrix r id).mulVec wε = 0`.
    let Msub : Matrix (Fin (2 * ch.m - 1)) (Fin ch.m ⊕ Fin ch.m) F := (Meval ε).submatrix r id
    have hsub_zero : Msub.mulVec wε = 0 := by
      funext i
      change ∑ col : Fin ch.m ⊕ Fin ch.m, Meval ε (r i) col * wε col = 0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ col₀)]
      have herase : Finset.univ.erase col₀ = Finset.univ.image c := by
        ext col
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
        constructor
        · intro hne; exact (hcol_cover col).resolve_left hne
        · rintro ⟨k, rfl⟩; exact hcol₀ k
      rw [herase, Finset.sum_image (fun _ _ _ _ h => hc_inj h)]
      have hterm_c : ∑ k : Fin (2 * ch.m - 1), Meval ε (r i) (c k) * wε (c k) =
          (B.mulVec (B.adjugate.mulVec rhs) i).eval ε := by
        symm
        change (Polynomial.evalRingHom ε) (∑ k, B i k * (B.adjugate.mulVec rhs) k) =
          ∑ k, (M (r i) (c k)).eval ε * (w (c k)).eval ε
        rw [map_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [map_mul, hw_c k]; rfl
      rw [hterm_c, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, wε, hw_col0, rhs, Meval]
      have hcomm : (M (r i) col₀).eval ε * B.det.eval ε = B.det.eval ε * (M (r i) col₀).eval ε := mul_comm _ _
      rw [hcomm]
      exact char2_add_self (F := F) _
    -- Step B: `Msub.mulVecLin` is surjective onto `Fin (2m - 1) → F`, so `dim ker Msub = 1 ≤ dim ker Meval ε`,
    --         forcing `ker Msub = ker Meval ε`!
    have hMsub_surj : Function.Surjective Msub.mulVecLin := by
      have hBε_unit : IsUnit ((Meval ε).submatrix r c) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by rwa [← hBdet_eval ε]))
      obtain ⟨Binv, hBmul⟩ := isUnit_iff_exists_inv.mp hBε_unit
      intro y
      let x : Fin ch.m ⊕ Fin ch.m → F := fun col =>
        if hmem : ∃ k : Fin (2 * ch.m - 1), c k = col then
          (Binv.mulVec y) (Classical.choose hmem)
        else 0
      refine ⟨x, ?_⟩
      funext i
      change ∑ col : Fin ch.m ⊕ Fin ch.m, Meval ε (r i) col * x col = y i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ col₀)]
      have hx0 : x col₀ = 0 := by
        have hnot : ¬ ∃ k, c k = col₀ := fun ⟨k, hk⟩ => hcol₀ k hk
        simp [x, hnot]
      rw [hx0, mul_zero, zero_add]
      have herase : Finset.univ.erase col₀ = Finset.univ.image c := by
        ext col
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
        constructor
        · intro hne; exact (hcol_cover col).resolve_left hne
        · rintro ⟨k, rfl⟩; exact hcol₀ k
      rw [herase, Finset.sum_image (fun _ _ _ _ h => hc_inj h)]
      have hsum : ∑ k : Fin (2 * ch.m - 1), Meval ε (r i) (c k) * x (c k) =
          (((Meval ε).submatrix r c) * Binv).mulVec y i := by
        rw [← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        apply Finset.sum_congr rfl; intro k _
        have hex : ∃ k' : Fin (2 * ch.m - 1), c k' = c k := ⟨k, rfl⟩
        simp only [x, hex, ↓reduceDIte]
        congr 2; exact hc_inj (Classical.choose_spec hex)
      rw [hsum, hBmul, Matrix.one_mulVec]
    have hker_le : LinearMap.ker (Meval ε).mulVecLin ≤ LinearMap.ker Msub.mulVecLin := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      funext i; exact congrFun hx (r i)
    have hker_sub_dim : finrank F (LinearMap.ker Msub.mulVecLin) = 1 := by
      have hrn := Msub.mulVecLin.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hMsub_surj, finrank_top,
        Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hrn
      simp only [Fintype.card_sum, Fintype.card_fin] at hrn
      omega
    have hker_mev_ge : 1 ≤ finrank F (LinearMap.ker (Meval ε).mulVecLin) := by
      have hrn := (Meval ε).mulVecLin.finrank_range_add_finrank_ker
      have hcard_m : Fintype.card (Fin ch.m) = ch.m := Fintype.card_fin ch.m
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, hcard_m] at hrn
      have hle := hMeval_rk_le ε
      omega
    have hker_eq : LinearMap.ker (Meval ε).mulVecLin = LinearMap.ker Msub.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hker_le
        (le_antisymm (Submodule.finrank_mono hker_le) (by omega))
    have hw_in_ker : wε ∈ LinearMap.ker (Meval ε).mulVecLin := by
      rw [hker_eq]; exact hsub_zero
    exact congrFun hw_in_ker s'
  -- Hence `M.mulVec w s' = 0` in `Polynomial F` for EVERY `s' : D.Idx`!
  have hMw_zero : ∀ s' : D.Idx, M.mulVec w s' = 0 := by
    intro s'
    have hprod0 : B.det * M.mulVec w s' = 0 := by
      by_contra hne
      obtain ⟨ε, hε⟩ := poly_exists_eval_ne_zero hne
      rw [Polynomial.eval_mul] at hε
      have hdetε : B.det.eval ε ≠ 0 := left_ne_zero_of_mul hε
      exact right_ne_zero_of_mul hε (hMw_eval0 s' ε hdetε)
    exact (mul_eq_zero.mp hprod0).resolve_left hBdet_ne
  -- Extract `coeff 0` and `coeff 1`!
  let a₀ : D.Idx → F := ∑ j : Fin ch.m, (w (Sum.inl j)).coeff 0 • D.vVec ch j
  let a₁ : D.Idx → F := ∑ j : Fin ch.m, (w (Sum.inl j)).coeff 1 • D.vVec ch j
  let b₀ : D.Idx → F := ∑ j : Fin ch.m, (w (Sum.inr j)).coeff 0 • D.vVec ch j
  let b₁ : D.Idx → F := ∑ j : Fin ch.m, (w (Sum.inr j)).coeff 1 • D.vVec ch j
  have ha₀_mem : a₀ ∈ D.Vsub ch :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have ha₁_mem : a₁ ∈ D.Vsub ch :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hb₀_mem : b₀ ∈ D.Vsub ch :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hb₁_mem : b₁ ∈ D.Vsub ch :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hcoeff0 : h * a₀ + g * b₀ = 0 := by
    funext s'
    have h0 : (M.mulVec w s').coeff 0 = 0 := by rw [hMw_zero s', Polynomial.coeff_zero]
    change h s' * a₀ s' + g s' * b₀ s' = 0
    rw [← h0]
    change h s' * a₀ s' + g s' * b₀ s' = (Polynomial.lcoeff F 0) (∑ col, M s' col * w col)
    rw [map_sum, Fintype.sum_sum_type]
    simp only [a₀, b₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro j _
      change h s' * ((w (Sum.inl j)).coeff 0 * D.vVec ch j s') =
        ((Polynomial.C (h s') + Polynomial.C (k₀ s') * Polynomial.X) *
          Polynomial.C (D.vVec ch j s') * w (Sum.inl j)).coeff 0
      rw [add_mul, add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, mul_assoc, mul_assoc, Polynomial.coeff_C_mul, Polynomial.X_mul,
        Polynomial.coeff_mul_X_zero, mul_zero, add_zero]
      ring
    · apply Finset.sum_congr rfl; intro j _
      change g s' * ((w (Sum.inr j)).coeff 0 * D.vVec ch j s') =
        (Polynomial.C (g s' * D.vVec ch j s') * w (Sum.inr j)).coeff 0
      rw [Polynomial.coeff_C_mul]; ring
  have hcoeff1 : h * a₁ + k₀ * a₀ + g * b₁ = 0 := by
    funext s'
    have h1 : (M.mulVec w s').coeff 1 = 0 := by rw [hMw_zero s', Polynomial.coeff_zero]
    change h s' * a₁ s' + k₀ s' * a₀ s' + g s' * b₁ s' = 0
    rw [← h1]
    change h s' * a₁ s' + k₀ s' * a₀ s' + g s' * b₁ s' =
      (Polynomial.lcoeff F 1) (∑ col, M s' col * w col)
    rw [map_sum, Fintype.sum_sum_type]
    simp only [a₀, a₁, b₁, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      change h s' * ((w (Sum.inl j)).coeff 1 * D.vVec ch j s') +
          k₀ s' * ((w (Sum.inl j)).coeff 0 * D.vVec ch j s') =
        ((Polynomial.C (h s') + Polynomial.C (k₀ s') * Polynomial.X) *
          Polynomial.C (D.vVec ch j s') * w (Sum.inl j)).coeff 1
      rw [add_mul, add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, mul_assoc, mul_assoc, Polynomial.coeff_C_mul, Polynomial.X_mul,
        Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]
      ring
    · apply Finset.sum_congr rfl; intro j _
      change g s' * ((w (Sum.inr j)).coeff 1 * D.vVec ch j s') =
        (Polynomial.C (g s' * D.vVec ch j s') * w (Sum.inr j)).coeff 1
      rw [Polynomial.coeff_C_mul]; ring
  -- `a₀ ≠ 0`: since `(w col₀).coeff 0 = B.det.eval 0 ≠ 0`, either `a₀ ≠ 0` or `b₀ ≠ 0`, and `h * a₀ = g * b₀`!
  have ha₀_ne : a₀ ≠ 0 := by
    have hw0_ne : (w col₀).coeff 0 ≠ 0 := by
      rw [hw_col0, Polynomial.coeff_zero_eq_eval_zero, hBdet_eval 0]; exact hdet0
    intro ha₀0
    have hgb₀ : g * b₀ = 0 := by rwa [ha₀0, mul_zero, zero_add] at hcoeff0
    have hb₀0 : b₀ = 0 := by
      by_contra hne
      exact D.mul_ne_zero_of_mem_U_V ch hg hg_ne hb₀_mem hne hgb₀
    cases col₀ with
    | inl j => exact hw0_ne (Fintype.linearIndependent_iff.mp (D.vVec_linearIndependent ch) _ ha₀0 j)
    | inr j => exact hw0_ne (Fintype.linearIndependent_iff.mp (D.vVec_linearIndependent ch) _ hb₀0 j)
  -- Since `dim (h V ⊓ g V) = 1` and both `h * v_p` and `h * a₀` lie in `h V ⊓ g V`, `a₀ = c_sc • v_p` with `c_sc ≠ 0`!
  have hinf_dim : finrank F (((D.Vsub ch).map (diagMul h)) ⊓ ((D.Vsub ch).map (diagMul g)) :
      Submodule F (D.Idx → F)) = 1 := by
    have hdim_h : finrank F ((D.Vsub ch).map (diagMul h)) = ch.m := by
      have hinj : Function.Injective ((diagMul h).domRestrict (D.Vsub ch)) := fun v₁ v₂ heq => by
        apply Subtype.ext; by_contra hne
        exact D.mul_ne_zero_of_mem_U_V ch hh hh_ne (Submodule.sub_mem _ v₁.2 v₂.2)
          (sub_ne_zero.mpr hne) (by change diagMul h (v₁.1 - v₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr heq)
      have hrn := ((diagMul h).domRestrict (D.Vsub ch)).finrank_range_add_finrank_ker
      have hr : LinearMap.range ((diagMul h).domRestrict (D.Vsub ch)) = (D.Vsub ch).map (diagMul h) := by
        ext y; simp [Submodule.mem_map]
      rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Vsub ch] at hrn
      exact hrn
    have hdim_g : finrank F ((D.Vsub ch).map (diagMul g)) = ch.m := by
      have hinj : Function.Injective ((diagMul g).domRestrict (D.Vsub ch)) := fun v₁ v₂ heq => by
        apply Subtype.ext; by_contra hne
        exact D.mul_ne_zero_of_mem_U_V ch hg hg_ne (Submodule.sub_mem _ v₁.2 v₂.2)
          (sub_ne_zero.mpr hne) (by change diagMul g (v₁.1 - v₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr heq)
      have hrn := ((diagMul g).domRestrict (D.Vsub ch)).finrank_range_add_finrank_ker
      have hr : LinearMap.range ((diagMul g).domRestrict (D.Vsub ch)) = (D.Vsub ch).map (diagMul g) := by
        ext y; simp [Submodule.mem_map]
      rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Vsub ch] at hrn
      exact hrn
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
      ((D.Vsub ch).map (diagMul h)) ((D.Vsub ch).map (diagMul g))
    omega
  have hvp_in_inf : h * v_p ∈ ((D.Vsub ch).map (diagMul h)) ⊓ ((D.Vsub ch).map (diagMul g)) :=
    ⟨⟨v_p, hvp_mem, rfl⟩, ⟨v_h, hvh_mem, heq_rel.symm⟩⟩
  have hvp_mul_ne : h * v_p ≠ 0 := D.mul_ne_zero_of_mem_U_V ch hh hh_ne hvp_mem hvp_ne
  have hspan_inf : Submodule.span F {h * v_p} =
      ((D.Vsub ch).map (diagMul h)) ⊓ ((D.Vsub ch).map (diagMul g)) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact hvp_in_inf
    · rw [finrank_span_singleton hvp_mul_ne, hinf_dim]
  have ha₀_in_inf : h * a₀ ∈ ((D.Vsub ch).map (diagMul h)) ⊓ ((D.Vsub ch).map (diagMul g)) :=
    ⟨⟨a₀, ha₀_mem, rfl⟩, ⟨b₀, hb₀_mem, (char2_eq_of_add_eq_zero (F := F) hcoeff0).symm⟩⟩
  rw [← hspan_inf, Submodule.mem_span_singleton] at ha₀_in_inf
  obtain ⟨c_sc, hc_sc⟩ := ha₀_in_inf
  have hc_ne : c_sc ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at hc_sc
    exact D.mul_ne_zero_of_mem_U_V ch hh hh_ne ha₀_mem ha₀_ne hc_sc.symm
  have ha₀_eq : a₀ = c_sc • v_p := by
    by_contra hne
    have hkill : h * (a₀ - c_sc • v_p) = 0 := by
      rw [mul_sub, sub_eq_zero]
      have hsm : h * (c_sc • v_p) = c_sc • (h * v_p) := by funext s'; simp [mul_left_comm]
      rw [hsm, hc_sc]
    exact D.mul_ne_zero_of_mem_U_V ch hh hh_ne
      (Submodule.sub_mem _ ha₀_mem (Submodule.smul_mem _ _ hvp_mem)) (sub_ne_zero.mpr hne) hkill
  -- Extract `k₀ * v_p = h * (c_sc⁻¹ • a₁) + g * (c_sc⁻¹ • b₁) ∈ h V ⊔ g V`!
  have hka₀ : k₀ * a₀ = h * a₁ + g * b₁ := by
    have h1 : k₀ * a₀ + (h * a₁ + g * b₁) = 0 := by
      rw [← hcoeff1]; abel
    exact char2_eq_of_add_eq_zero (F := F) h1
  have hkvp : k₀ * v_p = h * (c_sc⁻¹ • a₁) + g * (c_sc⁻¹ • b₁) := by
    have hsm : k₀ * a₀ = c_sc • (k₀ * v_p) := by rw [ha₀_eq]; funext s'; simp [mul_left_comm]
    calc k₀ * v_p = c_sc⁻¹ • (c_sc • (k₀ * v_p)) := by rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      _ = c_sc⁻¹ • (h * a₁ + g * b₁) := by rw [← hsm, hka₀]
      _ = h * (c_sc⁻¹ • a₁) + g * (c_sc⁻¹ • b₁) := by funext s'; simp [mul_add, mul_left_comm]
  rw [hkvp]
  exact Submodule.add_mem_sup ⟨c_sc⁻¹ • a₁, Submodule.smul_mem _ _ ha₁_mem, rfl⟩
    ⟨c_sc⁻¹ • b₁, Submodule.smul_mem _ _ hb₁_mem, rfl⟩

/-- Helper for §4 Step 1a: when `rhoMax = n - 1`, any `n` out of `m` `V`-independent positions in `sU`
    give a bijective evaluation on `Usub`. -/
private lemma gluing_u_indep [Infinite F] (D : MPDecomp F T) (ch : Chart F T)
    (hrho : D.rhoMax ch = ch.n - 1)
    (pos' : Fin ch.m → D.Idx) (vDual' : Fin ch.m → D.Idx → F)
    (hpos_sU : ∀ j, pos' j ∈ D.sU ch) (hvD_mem : ∀ j, vDual' j ∈ D.Vsub ch)
    (hvD_eval : ∀ j t, vDual' j (pos' t) = if t = j then 1 else 0)
    (ι : Fin ch.n ↪ Fin ch.m) :
    Function.Bijective
      ({ toFun := fun (u : D.Usub ch) (r : Fin ch.n) => u.1 (pos' (ι r))
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : D.Usub ch →ₗ[F] (Fin ch.n → F)) := by
  obtain ⟨c_L, hc_L⟩ := (D.zariskiOpen_nonzero_on_sU ch).nonempty
  let L : D.Idx → F := ∑ i : Fin ch.n, c_L i • D.uVec ch i
  have hL_mem : L ∈ D.Usub ch :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hL_nz : ∀ s' ∈ D.sU ch, L s' ≠ 0 := hc_L
  let evU : D.Usub ch →ₗ[F] (Fin ch.n → F) :=
    { toFun := fun u r => u.1 (pos' (ι r))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective evU := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro h hh_ker
    by_contra hh_ne
    have hh_val_ne : h.1 ≠ 0 := fun h0 => hh_ne (Subtype.ext h0)
    set W : Submodule F (D.Idx → F) := (D.Vsub ch).map (diagMul h.1) ⊔ (D.Vsub ch).map (diagMul L)
    let evW : W →ₗ[F] (Fin ch.n → F) :=
      { toFun := fun w r => w.1 (pos' (ι r))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hevW_surj : Function.Surjective evW := by
      intro y
      let v : D.Idx → F := ∑ r : Fin ch.n, (y r / L (pos' (ι r))) • vDual' (ι r)
      have hv_mem : v ∈ D.Vsub ch :=
        Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hvD_mem (ι r))
      refine ⟨⟨L * v, Submodule.mem_sup_right ⟨v, hv_mem, rfl⟩⟩, ?_⟩
      funext r
      simp only [evW, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, v, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r]
      · rw [hvD_eval (ι r) (ι r), ite_eq_left rfl, mul_one]
        exact mul_div_cancel₀ (y r) (hL_nz (pos' (ι r)) (hpos_sU (ι r)))
      · intro r' _ hr'
        have hne : ι r ≠ ι r' := fun h' => hr' (ι.injective h').symm
        rw [hvD_eval (ι r') (ι r), ite_eq_right hne, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ r)).elim
    have hker_ge : ch.m ≤ finrank F (LinearMap.ker evW) := by
      let emb : D.Vsub ch →ₗ[F] LinearMap.ker evW :=
        { toFun := fun v => ⟨⟨h.1 * v.1, Submodule.mem_sup_left ⟨v.1, v.2, rfl⟩⟩, by
            rw [LinearMap.mem_ker]; funext r
            have hr0 : h.1 (pos' (ι r)) = 0 := congrFun (LinearMap.mem_ker.mp hh_ker) r
            change h.1 (pos' (ι r)) * v.1 (pos' (ι r)) = 0; rw [hr0, zero_mul]⟩
          map_add' := fun _ _ => Subtype.ext (Subtype.ext (mul_add h.1 _ _))
          map_smul' := fun c _ => Subtype.ext (Subtype.ext (by
            funext s'
            simp only [RingHom.id_apply, SetLike.val_smul, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
            ring)) }
      have hemb_inj : Function.Injective emb := fun v₁ v₂ heq => by
        apply Subtype.ext; by_contra hne
        exact D.mul_ne_zero_of_mem_U_V ch h.2 hh_val_ne (Submodule.sub_mem _ v₁.2 v₂.2)
          (sub_ne_zero.mpr hne) (by rw [mul_sub]; exact sub_eq_zero.mpr (congrArg (fun z => z.1.1) heq))
      have h1 := (LinearEquiv.ofInjective emb hemb_inj).finrank_eq
      have h2 := Submodule.finrank_le (LinearMap.range emb)
      rw [D.finrank_Vsub ch] at h1
      exact h1.le.trans h2
    have hrn := evW.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hevW_surj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    have hW_le : finrank F W ≤ ch.m + D.rhoMax ch := (D.rhoMax_spec ch).2 h.1 h.2 L hL_mem
    have hn2 := ch.hn
    omega
  refine ⟨hinj, ?_⟩
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have hrn := evU.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Usub ch] at hrn
  rw [hrn, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Helper for §4 Step 1b: when `n ≤ m` and `rhoMax = n - 1`, any nonzero `h ∈ Usub` vanishing on an
    `(n - 1)`-subset `S` satisfies `h V = U V_{Sᶜ}`. -/
private lemma gluing_hV_eq_UVSbar [Infinite F] (D : MPDecomp F T) (ch : Chart F T)
    (hnm : ch.n ≤ ch.m) (hrho : D.rhoMax ch = ch.n - 1)
    (pos' : Fin ch.m → D.Idx) (vDual' : Fin ch.m → D.Idx → F)
    (hpos_sU : ∀ j, pos' j ∈ D.sU ch) (hvD_mem : ∀ j, vDual' j ∈ D.Vsub ch)
    (hvD_eval : ∀ j t, vDual' j (pos' t) = if t = j then 1 else 0)
    (S : Finset (Fin ch.m)) (hScard : S.card = ch.n - 1)
    {h : D.Idx → F} (hh : h ∈ D.Usub ch) (hh0 : h ≠ 0)
    (hh_zero : ∀ j ∈ S, h (pos' j) = 0) :
    let VSbar : Submodule F (D.Idx → F) :=
      Submodule.span F (Set.range fun j : {j : Fin ch.m // j ∉ S} => vDual' j.1)
    (D.Vsub ch).map (diagMul h) =
      ⨆ i : Fin ch.n, VSbar.map (diagMul (D.uVec ch i)) := by
  intro VSbar
  have hn2 := ch.hn
  have hvD_li : LinearIndependent F vDual' := by
    rw [Fintype.linearIndependent_iff]; intro α hα t
    have h0 : (∑ j : Fin ch.m, α j • vDual' j) (pos' t) = 0 := by rw [hα]; rfl
    rw [Finset.sum_apply, Finset.sum_eq_single t] at h0
    · simpa [hvD_eval t t] using h0
    · intro j _ hj; simp [hvD_eval j t, Ne.symm hj]
    · intro hnot; exact (hnot (Finset.mem_univ t)).elim
  have hvD_span : Submodule.span F (Set.range vDual') = D.Vsub ch := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hvD_mem j
    · rw [finrank_span_eq_card hvD_li, Fintype.card_fin, D.finrank_Vsub ch]
  have hVSbar_le : VSbar ≤ D.Vsub ch := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hvD_mem j.1
  have hVSbar_dim : finrank F VSbar = ch.m - (ch.n - 1) := by
    have hli_sub : LinearIndependent F (fun j : {j : Fin ch.m // j ∉ S} => vDual' j.1) :=
      hvD_li.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli_sub, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
  have hgood_g : ∀ g ∈ D.Usub ch, (∀ j ∈ S, g (pos' j) ≠ 0) →
      ∀ v ∈ VSbar, g * v ∈ (D.Vsub ch).map (diagMul h) := by
    intro g hg hg_nz
    have hg0 : g ≠ 0 := by
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j₀, hj₀⟩ := hSne
      intro h0; exact hg_nz j₀ hj₀ (by rw [h0]; rfl)
    have hinf_le : ((D.Vsub ch).map (diagMul g)) ⊓ ((D.Vsub ch).map (diagMul h)) ≤
        VSbar.map (diagMul g) := by
      rintro _ ⟨⟨v, hvV, rfl⟩, ⟨w, _, hgw⟩⟩
      refine ⟨v, ?_, rfl⟩
      have hvV' : v ∈ Submodule.span F (Set.range vDual') := by rwa [hvD_span]
      rw [Submodule.mem_span_range_iff_exists_fun] at hvV'
      obtain ⟨α, rfl⟩ := hvV'
      have hα_zero : ∀ j ∈ S, α j = 0 := by
        intro j hjS
        have hpos_eq : (g * ∑ t : Fin ch.m, α t • vDual' t) (pos' j) = 0 := by
          have := congrFun hgw (pos' j)
          simp only [diagMul_apply, hh_zero j hjS, zero_mul] at this
          exact this.symm
        have hval : (∑ t : Fin ch.m, α t • vDual' t) (pos' j) = α j := by
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp [hvD_eval j j]
          · intro t _ ht; simp [hvD_eval t j, Ne.symm ht]
          · intro hnot; exact (hnot (Finset.mem_univ j)).elim
        simp only [Pi.mul_apply, hval] at hpos_eq
        exact (mul_eq_zero.mp hpos_eq).resolve_left (hg_nz j hjS)
      have hsplit : ∑ t : Fin ch.m, α t • vDual' t =
          ∑ t : {j : Fin ch.m // j ∉ S}, α t.1 • vDual' t.1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin ch.m => j ∉ S)]
        have h0 : ∑ t ∈ Finset.univ.filter (fun j : Fin ch.m => ¬ j ∉ S), α t • vDual' t = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have htS : t ∈ S := by simpa using (Finset.mem_filter.mp ht).2
            rw [hα_zero t htS, zero_smul]
        rw [h0, add_zero]
        exact Finset.sum_subtype (Finset.univ.filter fun j : Fin ch.m => j ∉ S)
          (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
          (fun j => α j • vDual' j)
      rw [hsplit]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    have hdim_g : finrank F ((D.Vsub ch).map (diagMul g)) = ch.m := by
      have hinj : Function.Injective ((diagMul g).domRestrict (D.Vsub ch)) := fun v₁ v₂ heq => by
        apply Subtype.ext; by_contra hne
        exact D.mul_ne_zero_of_mem_U_V ch hg hg0 (Submodule.sub_mem _ v₁.2 v₂.2)
          (sub_ne_zero.mpr hne) (by change diagMul g (v₁.1 - v₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr heq)
      have hrn := ((diagMul g).domRestrict (D.Vsub ch)).finrank_range_add_finrank_ker
      have hr : LinearMap.range ((diagMul g).domRestrict (D.Vsub ch)) = (D.Vsub ch).map (diagMul g) := by
        ext y; simp [Submodule.mem_map]
      rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Vsub ch] at hrn
      exact hrn
    have hdim_h : finrank F ((D.Vsub ch).map (diagMul h)) = ch.m := by
      have hinj : Function.Injective ((diagMul h).domRestrict (D.Vsub ch)) := fun v₁ v₂ heq => by
        apply Subtype.ext; by_contra hne
        exact D.mul_ne_zero_of_mem_U_V ch hh hh0 (Submodule.sub_mem _ v₁.2 v₂.2)
          (sub_ne_zero.mpr hne) (by change diagMul h (v₁.1 - v₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr heq)
      have hrn := ((diagMul h).domRestrict (D.Vsub ch)).finrank_range_add_finrank_ker
      have hr : LinearMap.range ((diagMul h).domRestrict (D.Vsub ch)) = (D.Vsub ch).map (diagMul h) := by
        ext y; simp [Submodule.mem_map]
      rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Vsub ch] at hrn
      exact hrn
    have hdim_gS : finrank F (VSbar.map (diagMul g)) = ch.m - (ch.n - 1) := by
      have hinj : Function.Injective ((diagMul g).domRestrict VSbar) := fun v₁ v₂ heq => by
        apply Subtype.ext; by_contra hne
        exact D.mul_ne_zero_of_mem_U_V ch hg hg0 (hVSbar_le (Submodule.sub_mem _ v₁.2 v₂.2))
          (sub_ne_zero.mpr hne) (by change diagMul g (v₁.1 - v₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr heq)
      have hrn := ((diagMul g).domRestrict VSbar).finrank_range_add_finrank_ker
      have hr : LinearMap.range ((diagMul g).domRestrict VSbar) = VSbar.map (diagMul g) := by
        ext y; simp [Submodule.mem_map]
      rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, hVSbar_dim] at hrn
      exact hrn
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
      ((D.Vsub ch).map (diagMul g)) ((D.Vsub ch).map (diagMul h))
    have hsup_le := (D.rhoMax_spec ch).2 g hg h hh
    have hinf_eq : ((D.Vsub ch).map (diagMul g)) ⊓ ((D.Vsub ch).map (diagMul h)) =
        VSbar.map (diagMul g) :=
      Submodule.eq_of_le_of_finrank_eq hinf_le
        (le_antisymm (Submodule.finrank_mono hinf_le) (by omega))
    intro v hv
    have hmem : g * v ∈ ((D.Vsub ch).map (diagMul g)) ⊓ ((D.Vsub ch).map (diagMul h)) := by
      rw [hinf_eq]; exact ⟨v, hv, rfl⟩
    exact hmem.2
  have hZopen : ZariskiOpen { c : Fin ch.n → F | ∀ j ∈ S, (∑ i : Fin ch.n, c i • D.uVec ch i) (pos' j) ≠ 0 } := by
    have heq : { c : Fin ch.n → F | ∀ j ∈ S, (∑ i : Fin ch.n, c i • D.uVec ch i) (pos' j) ≠ 0 } =
        ⋂ j ∈ S, { c : Fin ch.n → F | ∑ i : Fin ch.n, c i * D.uVec ch i (pos' j) ≠ 0 } := by
      ext c; simp [Finset.sum_apply, smul_eq_mul]
    rw [heq]
    apply ZariskiOpen.iInter_finset; intro j _
    obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp (hpos_sU j)).2
    exact ZariskiOpen.of_linear_ne_zero (fun h0 => hi₀ (congrFun h0 i₀))
  have hall_le : (⨆ i : Fin ch.n, VSbar.map (diagMul (D.uVec ch i)) : Submodule F (D.Idx → F)) ≤
      (D.Vsub ch).map (diagMul h) := by
    apply iSup_le; intro i
    rintro _ ⟨v, hv, rfl⟩
    have h_any : ∀ c : Fin ch.n → F,
        (∑ r : Fin ch.n, c r • D.uVec ch r) * v ∈ (D.Vsub ch).map (diagMul h) := by
      intro c
      have hc_mem : c ∈ Submodule.span F
          { c : Fin ch.n → F | ∀ j ∈ S, (∑ r : Fin ch.n, c r • D.uVec ch r) (pos' j) ≠ 0 } := by
        rw [hZopen.span_eq_top]; trivial
      induction hc_mem using Submodule.span_induction with
      | mem c' hc' =>
        exact hgood_g (∑ r : Fin ch.n, c' r • D.uVec ch r)
          (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)) hc' v hv
      | zero => simp
      | add x y _ _ hx hy =>
        have hadd : (∑ r : Fin ch.n, (x + y) r • D.uVec ch r) * v =
            (∑ r : Fin ch.n, x r • D.uVec ch r) * v + (∑ r : Fin ch.n, y r • D.uVec ch r) * v := by
          funext s'; simp [add_mul, Finset.sum_apply, Finset.sum_add_distrib]
        rw [hadd]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        have hsm : (∑ r : Fin ch.n, (a • x) r • D.uVec ch r) * v =
            a • ((∑ r : Fin ch.n, x r • D.uVec ch r) * v) := by
          funext s'; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
            Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _; ring
        rw [hsm]; exact Submodule.smul_mem _ a hx
    have hpi := h_any (Pi.single (M := fun _ => F) i (1 : F))
    have hsum_eq : (∑ r : Fin ch.n, (Pi.single (M := fun _ => F) i (1 : F) r) • D.uVec ch r) = D.uVec ch i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hr; simp [hr]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    rw [hsum_eq] at hpi
    exact hpi
  have hVSbar_ne : VSbar ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hVSbar_dim; omega
  have hgr := D.mul_subspace_growth ch VSbar hVSbar_le hVSbar_ne
  have hdim_h : finrank F ((D.Vsub ch).map (diagMul h)) = ch.m := by
    have hinj : Function.Injective ((diagMul h).domRestrict (D.Vsub ch)) := fun v₁ v₂ heq => by
      apply Subtype.ext; by_contra hne
      exact D.mul_ne_zero_of_mem_U_V ch hh hh0 (Submodule.sub_mem _ v₁.2 v₂.2)
        (sub_ne_zero.mpr hne) (by change diagMul h (v₁.1 - v₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr heq)
    have hrn := ((diagMul h).domRestrict (D.Vsub ch)).finrank_range_add_finrank_ker
    have hr : LinearMap.range ((diagMul h).domRestrict (D.Vsub ch)) = (D.Vsub ch).map (diagMul h) := by
      ext y; simp [Submodule.mem_map]
    rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Vsub ch] at hrn
    exact hrn
  exact (Submodule.eq_of_le_of_finrank_eq hall_le
    (le_antisymm (Submodule.finrank_mono hall_le) (by omega))).symm

/-- Helper for §4 Step 2: given `(pos', vDual')` and `ι : Fin n ↪ Fin m`, construct duals `hDual r`
    and bijective linear maps `P r : Usub →ₗ[F] V_I` with `hDual r * P r g = g * vDual' (ι r)`. -/
private lemma gluing_P_iso [Infinite F] (D : MPDecomp F T) (ch : Chart F T)
    (hnm : ch.n ≤ ch.m) (hrho : D.rhoMax ch = ch.n - 1)
    (pos' : Fin ch.m → D.Idx) (vDual' : Fin ch.m → D.Idx → F)
    (hpos_sU : ∀ j, pos' j ∈ D.sU ch) (hvD_mem : ∀ j, vDual' j ∈ D.Vsub ch)
    (hvD_eval : ∀ j t, vDual' j (pos' t) = if t = j then 1 else 0)
    (ι : Fin ch.n ↪ Fin ch.m) :
    let I : Finset (Fin ch.m) := Finset.univ.image ι
    let V_I : Submodule F (D.Idx → F) := Submodule.span F (Set.range fun r : Fin ch.n => vDual' (ι r))
    ∃ (hDual : Fin ch.n → D.Idx → F) (P : Fin ch.n → (D.Usub ch →ₗ[F] V_I)),
      (∀ r, hDual r ∈ D.Usub ch) ∧
      (∀ r t, hDual r (pos' (ι t)) = if t = r then 1 else 0) ∧
      (∀ r j, j ∉ I → hDual r (pos' j) ≠ 0) ∧
      (Submodule.span F (Set.range hDual) = D.Usub ch) ∧
      (∀ r, Function.Bijective (P r)) ∧
      (∀ r (g : D.Usub ch), hDual r * (P r g).1 = g.1 * vDual' (ι r)) := by
  intro I V_I
  have hvD_li : LinearIndependent F vDual' := by
    rw [Fintype.linearIndependent_iff]; intro α hα t
    have h0 : (∑ j : Fin ch.m, α j • vDual' j) (pos' t) = 0 := by rw [hα]; rfl
    rw [Finset.sum_apply, Finset.sum_eq_single t] at h0
    · simpa [hvD_eval t t] using h0
    · intro j _ hj; simp [hvD_eval j t, Ne.symm hj]
    · intro hnot; exact (hnot (Finset.mem_univ t)).elim
  have hvD_span : Submodule.span F (Set.range vDual') = D.Vsub ch := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hvD_mem j
    · rw [finrank_span_eq_card hvD_li, Fintype.card_fin, D.finrank_Vsub ch]
  have hV_I_dim : finrank F V_I = ch.n := by
    change finrank F (Submodule.span F (Set.range (vDual' ∘ ι))) = ch.n
    rw [finrank_span_eq_card (hvD_li.comp ι ι.injective), Fintype.card_fin]
  have hV_I_le : V_I ≤ D.Vsub ch := by
    rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact hvD_mem (ι r)
  have hevU_bij := gluing_u_indep D ch hrho pos' vDual' hpos_sU hvD_mem hvD_eval ι
  let evU_equiv : D.Usub ch ≃ₗ[F] (Fin ch.n → F) := LinearEquiv.ofBijective _ hevU_bij
  let hDual : Fin ch.n → D.Idx → F := fun r => (evU_equiv.symm (Pi.single (M := fun _ => F) r 1)).1
  have hhD_mem : ∀ r, hDual r ∈ D.Usub ch := fun r => (evU_equiv.symm (Pi.single (M := fun _ => F) r 1)).2
  have hhD_eval : ∀ r t, hDual r (pos' (ι t)) = if t = r then 1 else 0 := fun r t => by
    have h : evU_equiv (evU_equiv.symm (Pi.single (M := fun _ => F) r 1)) t =
        Pi.single (M := fun _ => F) r (1 : F) t :=
      congrFun (evU_equiv.apply_symm_apply (Pi.single (M := fun _ => F) r 1)) t
    change hDual r (pos' (ι t)) = Pi.single (M := fun _ => F) r (1 : F) t at h
    simpa [Pi.single_apply] using h
  have hhD_ne : ∀ r, hDual r ≠ 0 := fun r h0 => by
    have h1 := hhD_eval r r; simp [h0] at h1
  have hhD_li : LinearIndependent F hDual := by
    rw [Fintype.linearIndependent_iff]; intro α hα t
    have h0 : (∑ r : Fin ch.n, α r • hDual r) (pos' (ι t)) = 0 := by rw [hα]; rfl
    rw [Finset.sum_apply, Finset.sum_eq_single t] at h0
    · simpa [hhD_eval t t] using h0
    · intro r _ hr; simp [hhD_eval r t, Ne.symm hr]
    · intro hnot; exact (hnot (Finset.mem_univ t)).elim
  have hhD_span : Submodule.span F (Set.range hDual) = D.Usub ch := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact hhD_mem r
    · rw [finrank_span_eq_card hhD_li, Fintype.card_fin, D.finrank_Usub ch]
  have hhD_out_nz : ∀ r j, j ∉ I → hDual r (pos' j) ≠ 0 := by
    intro r j hjI hh0
    let ι' : Fin ch.n ↪ Fin ch.m :=
      ⟨fun t => if t = r then j else ι t, by
        intro t₁ t₂ heq
        by_cases h1 : t₁ = r <;> by_cases h2 : t₂ = r
        · exact h1.trans h2.symm
        · simp only [h1, h2, ↓reduceIte] at heq
          exact (hjI (heq ▸ Finset.mem_image.mpr ⟨t₂, Finset.mem_univ _, rfl⟩)).elim
        · simp only [h1, h2, ↓reduceIte] at heq
          exact (hjI (heq.symm ▸ Finset.mem_image.mpr ⟨t₁, Finset.mem_univ _, rfl⟩)).elim
        · simp only [h1, h2, ↓reduceIte] at heq; exact ι.injective heq⟩
    have hbij' := gluing_u_indep D ch hrho pos' vDual' hpos_sU hvD_mem hvD_eval ι'
    have h0 : (⟨hDual r, hhD_mem r⟩ : D.Usub ch) = 0 := hbij'.1 (by
      funext t
      change hDual r (pos' (if t = r then j else ι t)) = 0
      by_cases ht : t = r
      · rw [ite_eq_left ht]; exact hh0
      · rw [ite_eq_right ht, hhD_eval r t, ite_eq_right ht])
    exact hhD_ne r (congrArg Subtype.val h0)
  have hexP : ∀ r (g : D.Usub ch), ∃! w : V_I, hDual r * w.1 = g.1 * vDual' (ι r) := by
    intro r g
    let Sr : Finset (Fin ch.m) := I.erase (ι r)
    have hSr_card : Sr.card = ch.n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩),
        Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
    have hhD_Sr : ∀ j ∈ Sr, hDual r (pos' j) = 0 := by
      intro j hj
      obtain ⟨hne, hjI⟩ := Finset.mem_erase.mp hj
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hjI
      have htr : t ≠ r := fun h => hne (congrArg ι h)
      rw [hhD_eval r t, ite_eq_right htr]
    have hEq_UV := gluing_hV_eq_UVSbar D ch hnm hrho pos' vDual' hpos_sU hvD_mem hvD_eval Sr hSr_card
      (hhD_mem r) (hhD_ne r) hhD_Sr
    have hv_in_Sbar : vDual' (ι r) ∈
        Submodule.span F (Set.range fun j : {j : Fin ch.m // j ∉ Sr} => vDual' j.1) :=
      Submodule.subset_span ⟨⟨ι r, Finset.notMem_erase _ _⟩, rfl⟩
    have hgv_in_hV : g.1 * vDual' (ι r) ∈ (D.Vsub ch).map (diagMul (hDual r)) := by
      rw [hEq_UV]
      have hg' : g.1 ∈ Submodule.span F (Set.range (D.uVec ch)) := g.2
      rw [Submodule.mem_span_range_iff_exists_fun] at hg'
      obtain ⟨α, hα⟩ := hg'
      rw [← hα]
      have hsplit : (∑ i : Fin ch.n, α i • D.uVec ch i) * vDual' (ι r) =
          ∑ i : Fin ch.n, α i • diagMul (D.uVec ch i) (vDual' (ι r)) := by
        funext s'; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
      rw [hsplit]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (le_iSup (fun s : Fin ch.n =>
          (Submodule.span F (Set.range fun j : {j : Fin ch.m // j ∉ Sr} => vDual' j.1)).map
            (diagMul (D.uVec ch s))) i ⟨vDual' (ι r), hv_in_Sbar, rfl⟩)
    obtain ⟨v, hvV, hhv⟩ := hgv_in_hV
    have hhv' : hDual r * v = g.1 * vDual' (ι r) := hhv
    have hv_in_VI : v ∈ V_I := by
      have hvV' : v ∈ Submodule.span F (Set.range vDual') := by rwa [hvD_span]
      rw [Submodule.mem_span_range_iff_exists_fun] at hvV'
      obtain ⟨α, rfl⟩ := hvV'
      have hα_out : ∀ j : Fin ch.m, j ∉ I → α j = 0 := by
        intro j hjI
        have h1 := congrFun hhv' (pos' j)
        have hvr0 : vDual' (ι r) (pos' j) = 0 := by
          rw [hvD_eval (ι r) j, ite_eq_right (fun heq : j = ι r => hjI (heq ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))]
        have hval : (∑ t : Fin ch.m, α t • vDual' t) (pos' j) = α j := by
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp [hvD_eval j j]
          · intro t _ ht; simp [hvD_eval t j, Ne.symm ht]
          · intro hnot; exact (hnot (Finset.mem_univ j)).elim
        simp only [Pi.mul_apply, hvr0, mul_zero, hval] at h1
        exact (mul_eq_zero.mp h1).resolve_left (hhD_out_nz r j hjI)
      have hsplit : ∑ t : Fin ch.m, α t • vDual' t = ∑ s : Fin ch.n, α (ι s) • vDual' (ι s) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin ch.m => j ∈ I)]
        have h0 : ∑ t ∈ Finset.univ.filter (fun j : Fin ch.m => j ∉ I), α t • vDual' t = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [hα_out t (Finset.mem_filter.mp ht).2, zero_smul]
        rw [h0, add_zero]
        have hfilt : Finset.univ.filter (fun j : Fin ch.m => j ∈ I) = I := by ext j; simp
        rw [hfilt, Finset.sum_image (fun _ _ _ _ h => ι.injective h)]
      rw [hsplit]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    refine ⟨⟨v, hv_in_VI⟩, hhv', fun w hw => ?_⟩
    apply Subtype.ext; by_contra hne
    have hdiff : hDual r * (w.1 - v) = 0 := by
      rw [mul_sub, hw, hhv', sub_self]
    exact D.mul_ne_zero_of_mem_U_V ch (hhD_mem r) (hhD_ne r)
      (Submodule.sub_mem _ (hV_I_le w.2) (hV_I_le hv_in_VI)) (sub_ne_zero.mpr hne) hdiff
  let P : Fin ch.n → (D.Usub ch →ₗ[F] V_I) := fun r =>
    { toFun := fun g => Classical.choose (hexP r g)
      map_add' := fun g₁ g₂ => by
        have hspec := Classical.choose_spec (hexP r (g₁ + g₂))
        exact (hspec.2 (Classical.choose (hexP r g₁) + Classical.choose (hexP r g₂)) (by
          change hDual r * ((Classical.choose (hexP r g₁)).1 + (Classical.choose (hexP r g₂)).1) =
            (g₁.1 + g₂.1) * vDual' (ι r)
          rw [mul_add, add_mul, (Classical.choose_spec (hexP r g₁)).1,
            (Classical.choose_spec (hexP r g₂)).1])).symm
      map_smul' := fun c g => by
        have hspec := Classical.choose_spec (hexP r (c • g))
        exact (hspec.2 (c • Classical.choose (hexP r g)) (by
          change hDual r * (c • (Classical.choose (hexP r g)).1) = (c • g.1) * vDual' (ι r)
          have h1 : hDual r * (c • (Classical.choose (hexP r g)).1) =
              c • (hDual r * (Classical.choose (hexP r g)).1) := by
            funext s'; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
          have h2 : (c • g.1) * vDual' (ι r) = c • (g.1 * vDual' (ι r)) := by
            funext s'; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [h1, h2, (Classical.choose_spec (hexP r g)).1])).symm }
  have hP_rel : ∀ r (g : D.Usub ch), hDual r * (P r g).1 = g.1 * vDual' (ι r) := fun r g =>
    (Classical.choose_spec (hexP r g)).1
  have hP_bij : ∀ r, Function.Bijective (P r) := fun r => by
    have hinj : Function.Injective (P r) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro g hg
      by_contra hg_ne
      have h0 : g.1 * vDual' (ι r) = 0 := by
        rw [← hP_rel r g, LinearMap.mem_ker.mp hg]; exact mul_zero _
      have hv_ne : vDual' (ι r) ≠ 0 := hvD_li.ne_zero (ι r)
      exact D.mul_ne_zero_of_mem_U_V ch g.2 (fun h => hg_ne (Subtype.ext h)) (hvD_mem (ι r)) hv_ne h0
    refine ⟨hinj, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hrn := (P r).finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Usub ch] at hrn
    rw [hrn, hV_I_dim]
  exact ⟨hDual, P, hhD_mem, hhD_eval, hhD_out_nz, hhD_span, hP_bij, hP_rel⟩

/-- Helper for §4 Step 3 (`hGlue_pair`, Audit Hardening #3 `w_ord` + `frame_scalar`):
    two maps `P₁, P₂ : Usub →ₗ[F] V_I` linked to a small pencil `(h₁, h₂)` agree up to a scalar. -/
private lemma gluing_pair_scalar (D : MPDecomp F T) (ch : Chart F T)
    (hnm : ch.n ≤ ch.m)
    (pos' : Fin ch.m → D.Idx) (vDual' : Fin ch.m → D.Idx → F)
    (hpos_sU : ∀ j, pos' j ∈ D.sU ch) (hvD_mem : ∀ j, vDual' j ∈ D.Vsub ch)
    (hvD_eval : ∀ j t, vDual' j (pos' t) = if t = j then 1 else 0)
    (ι : Fin ch.n ↪ Fin ch.m)
    (hdef_ord : ch.defect + ch.w_ord < ch.m - 1)
    {h₁ h₂ : D.Idx → F} (hh₁ : h₁ ∈ D.Usub ch) (hh₂ : h₂ ∈ D.Usub ch)
    (hh_li : ∀ α β : F, α • h₁ + β • h₂ = 0 → α = 0 ∧ β = 0)
    (hdim_pen : finrank F ((D.Vsub ch).map (diagMul h₁) ⊔ (D.Vsub ch).map (diagMul h₂) :
      Submodule F (D.Idx → F)) = ch.m + 1)
    (P₁ P₂ : D.Usub ch →ₗ[F] Submodule.span F (Set.range fun r : Fin ch.n => vDual' (ι r)))
    (hP₁_bij : Function.Bijective P₁)
    (v₁ v₂ : D.Idx → F)
    (hrel₁ : ∀ g : D.Usub ch, h₁ * (P₁ g).1 = g.1 * v₁)
    (hrel₂ : ∀ g : D.Usub ch, h₂ * (P₂ g).1 = g.1 * v₂)
    (hout_nz : ∀ j : Fin ch.m, j ∉ Finset.univ.image ι → h₁ (pos' j) ≠ 0 ∨ h₂ (pos' j) ≠ 0) :
    ∃ c : F, ∀ g : D.Usub ch, P₂ g = c • P₁ g := by
  let I : Finset (Fin ch.m) := Finset.univ.image ι
  let V_I : Submodule F (D.Idx → F) := Submodule.span F (Set.range fun r : Fin ch.n => vDual' (ι r))
  have hn2 := ch.hn
  have hvD_li : LinearIndependent F vDual' := by
    rw [Fintype.linearIndependent_iff]; intro α hα t
    have h0 : (∑ j : Fin ch.m, α j • vDual' j) (pos' t) = 0 := by rw [hα]; rfl
    rw [Finset.sum_apply, Finset.sum_eq_single t] at h0
    · simpa [hvD_eval t t] using h0
    · intro j _ hj; simp [hvD_eval j t, Ne.symm hj]
    · intro hnot; exact (hnot (Finset.mem_univ t)).elim
  have hV_I_dim : finrank F V_I = ch.n := by
    change finrank F (Submodule.span F (Set.range (vDual' ∘ ι))) = ch.n
    rw [finrank_span_eq_card (hvD_li.comp ι ι.injective), Fintype.card_fin]
  have hV_I_le : V_I ≤ D.Vsub ch := by
    rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact hvD_mem (ι r)
  have hV_I_zero_out : ∀ w ∈ V_I, ∀ j : Fin ch.m, j ∉ I → w (pos' j) = 0 := by
    intro w hw j hjI
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨α, rfl⟩ := hw
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero; intro r _
    have hne : j ≠ ι r := fun h => hjI (h ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
    simp [hvD_eval (ι r) j, hne]
  set act : Finset D.Idx := (D.sUV ch).filter fun s' => h₁ s' ≠ 0 ∨ h₂ s' ≠ 0
  set ratios : Finset (F × F) := act.image (pencilRatio h₁ h₂)
  obtain ⟨hpen_bij, hpen_prop, hm1_le, hpen_cnt⟩ :=
    D.small_pencil_directions ch hh₁ hh₂ hh_li hdim_pen
  change ch.m + 1 ≤ ratios.card at hm1_le
  change ch.m - 1 ≤ ch.w_ord * (ratios.card - (ch.m + 1)) + ch.defect at hpen_cnt
  have hN_ge : ch.m + 3 ≤ ratios.card := by
    by_contra hlt
    have hsub_le : ratios.card - (ch.m + 1) ≤ 1 := by omega
    have hmul_le : ch.w_ord * (ratios.card - (ch.m + 1)) ≤ ch.w_ord := by
      simpa using Nat.mul_le_mul_left ch.w_ord hsub_le
    omega
  let outSet : Finset (Fin ch.m) := Finset.univ.filter fun j => j ∉ I
  have hout_card : outSet.card = ch.m - ch.n := by
    have hI_card : I.card = ch.n := by
      rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
    have hcompl : outSet = Finset.univ \ I := by ext j; simp [outSet]
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hI_card]
  let excl : Finset (F × F) := {(1, 0), (0, 1)} ∪ outSet.image (fun j => pencilRatio h₁ h₂ (pos' j))
  have hexcl_le : excl.card ≤ 2 + (ch.m - ch.n) := by
    calc excl.card ≤ ({(1, 0), (0, 1)} : Finset (F × F)).card +
          (outSet.image (fun j => pencilRatio h₁ h₂ (pos' j))).card := Finset.card_union_le _ _
      _ ≤ 2 + outSet.card := Nat.add_le_add Finset.card_le_two Finset.card_image_le
      _ = 2 + (ch.m - ch.n) := by rw [hout_card]
  set overlap : Finset (F × F) := ratios \ excl
  have hov_ge : ch.n + 1 ≤ overlap.card := by
    have hsdiff : ratios.card - excl.card ≤ overlap.card := Finset.le_card_sdiff excl ratios
    omega
  let ovEquiv : overlap ≃ Fin overlap.card := Finset.equivFin overlap
  let ρ_ov : Fin (ch.n + 1) → F × F := fun t => (ovEquiv.symm ⟨t.1, by omega⟩).1
  have hρ_ov_inj : Function.Injective ρ_ov := fun t₁ t₂ heq => by
    have h1 := ovEquiv.symm.injective (Subtype.ext heq)
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hρ_ov_mem : ∀ t : Fin (ch.n + 1), ρ_ov t ∈ overlap := fun t => (ovEquiv.symm ⟨t.1, by omega⟩).2
  have hex_s : ∀ t : Fin (ch.n + 1), ∃ s' ∈ act, pencilRatio h₁ h₂ s' = ρ_ov t := fun t =>
    Finset.mem_image.mp (Finset.mem_sdiff.mp (hρ_ov_mem t)).1
  choose s_ov hs_ov_act hs_ov_ratio using hex_s
  have hs_ov_both_nz : ∀ t : Fin (ch.n + 1), h₁ (s_ov t) ≠ 0 ∧ h₂ (s_ov t) ≠ 0 := by
    intro t
    have hnot_excl : ρ_ov t ∉ excl := (Finset.mem_sdiff.mp (hρ_ov_mem t)).2
    have hne01 : ρ_ov t ≠ (0, 1) := fun h => hnot_excl (Finset.mem_union_left _ (by simp [h]))
    have hne10 : ρ_ov t ≠ (1, 0) := fun h => hnot_excl (Finset.mem_union_left _ (by simp [h]))
    have hh₁_nz : h₁ (s_ov t) ≠ 0 := by
      intro h0
      apply hne01; rw [← hs_ov_ratio t]; simp [pencilRatio, h0]
    have hh₂_nz : h₂ (s_ov t) ≠ 0 := by
      intro h0
      apply hne10; rw [← hs_ov_ratio t]; simp [pencilRatio, hh₁_nz, h0]
    exact ⟨hh₁_nz, hh₂_nz⟩
  have hout_act : ∀ j ∈ outSet, pos' j ∈ act := by
    intro j hj
    have hjI : j ∉ I := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpos_sU j, ?_⟩, hout_nz j hjI⟩
    by_contra hall; push Not at hall
    have hvj : vDual' j ∈ Submodule.span F (Set.range (D.vVec ch)) := hvD_mem j
    rw [Submodule.mem_span_range_iff_exists_fun] at hvj
    obtain ⟨α, hα⟩ := hvj
    have h0 : vDual' j (pos' j) = 0 := by
      rw [← hα, Finset.sum_apply]; exact Finset.sum_eq_zero fun k _ => by simp [hall k]
    rw [hvD_eval j j, ite_eq_left rfl] at h0
    exact one_ne_zero h0
  let outEquiv : outSet ≃ Fin outSet.card := Finset.equivFin outSet
  have hev_pick_bij : ∀ pick : Fin ch.n ↪ Fin (ch.n + 1),
      Function.Bijective
        ({ toFun := fun (w : V_I) (r : Fin ch.n) => w.1 (s_ov (pick r))
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : V_I →ₗ[F] (Fin ch.n → F)) := by
    intro pick
    let allIdx : Fin ch.m → D.Idx := fun r =>
      if hr : r.1 < ch.n then s_ov (pick ⟨r.1, hr⟩)
      else pos' (outEquiv.symm ⟨r.1 - ch.n, by omega⟩).1
    have hall_act : ∀ r : Fin ch.m, allIdx r ∈ act := fun r => by
      dsimp only [allIdx]; split_ifs
      · exact hs_ov_act _
      · exact hout_act _ (outEquiv.symm _).2
    have hall_inj : Function.Injective (fun r => pencilRatio h₁ h₂ (allIdx r)) := by
      intro r₁ r₂ heq
      by_cases h1 : r₁.1 < ch.n <;> by_cases h2 : r₂.1 < ch.n
      · simp only [allIdx, h1, h2, ↓reduceDIte, hs_ov_ratio] at heq
        have hp := pick.injective (hρ_ov_inj heq)
        exact Fin.ext (by simpa using congrArg Fin.val hp)
      · simp only [allIdx, h1, h2, ↓reduceDIte, hs_ov_ratio] at heq
        exfalso
        have hnot : ρ_ov (pick ⟨r₁.1, h1⟩) ∉ excl := (Finset.mem_sdiff.mp (hρ_ov_mem _)).2
        exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(outEquiv.symm ⟨r₂.1 - ch.n, by omega⟩).1, (outEquiv.symm _).2, heq.symm⟩))
      · simp only [allIdx, h1, h2, ↓reduceDIte, hs_ov_ratio] at heq
        exfalso
        have hnot : ρ_ov (pick ⟨r₂.1, h2⟩) ∉ excl := (Finset.mem_sdiff.mp (hρ_ov_mem _)).2
        exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(outEquiv.symm ⟨r₁.1 - ch.n, by omega⟩).1, (outEquiv.symm _).2, heq⟩))
      · simp only [allIdx, h1, h2, ↓reduceDIte] at heq
        let j₁ := outEquiv.symm ⟨r₁.1 - ch.n, by omega⟩
        let j₂ := outEquiv.symm ⟨r₂.1 - ch.n, by omega⟩
        have hj_eq : j₁ = j₂ := by
          by_contra hne
          have hne_val : j₁.1 ≠ j₂.1 := fun h => hne (Subtype.ext h)
          obtain ⟨c, _, hc⟩ := hpen_prop (pos' j₁.1) (hout_act j₁.1 j₁.2)
            (pos' j₂.1) (hout_act j₂.1 j₂.2) heq
          have h10 := hc (vDual' j₁.1) (hvD_mem j₁.1)
          rw [hvD_eval j₁.1 j₁.1, ite_eq_left rfl, hvD_eval j₁.1 j₂.1, ite_eq_right hne_val.symm,
            mul_zero] at h10
          exact one_ne_zero h10
        have hv := congrArg Fin.val (outEquiv.symm.injective hj_eq)
        dsimp at hv
        exact Fin.ext (by omega)
    have hall_bij := hpen_bij allIdx hall_act hall_inj
    let evPick : V_I →ₗ[F] (Fin ch.n → F) :=
      { toFun := fun w r => w.1 (s_ov (pick r))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective evPick := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      apply Subtype.ext
      have hw0 : (⟨w.1, hV_I_le w.2⟩ : D.Vsub ch) = 0 := hall_bij.1 (by
        funext r
        change w.1 (allIdx r) = 0
        dsimp only [allIdx]
        split_ifs with hr
        · exact congrFun (LinearMap.mem_ker.mp hw) ⟨r.1, hr⟩
        · exact hV_I_zero_out w.1 w.2 _ (Finset.mem_filter.mp (outEquiv.symm _).2).2)
      exact congrArg (fun z : D.Vsub ch => z.1) hw0
    refine ⟨hinj, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hrn := evPick.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, hV_I_dim] at hrn
    rw [hrn, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let ev₀ : V_I ≃ₗ[F] (Fin ch.n → F) :=
    LinearEquiv.ofBijective _ (hev_pick_bij Fin.castSuccEmb)
  let P₁e : D.Usub ch ≃ₗ[F] V_I := LinearEquiv.ofBijective P₁ hP₁_bij
  let Tlin : (Fin ch.n → F) →ₗ[F] (Fin ch.n → F) :=
    ev₀.toLinearMap ∘ₗ P₂ ∘ₗ P₁e.symm.toLinearMap ∘ₗ ev₀.symm.toLinearMap
  have hv₁_nz : ∀ t : Fin (ch.n + 1), v₁ (s_ov t) ≠ 0 := by
    intro t hv0
    let pick : Fin ch.n ↪ Fin (ch.n + 1) :=
      ⟨fun r => if r.1 = 0 then t
        else if r.1 ≤ t.1 then ⟨r.1 - 1, by omega⟩ else ⟨r.1, by omega⟩, by
        intro r₁ r₂ heq
        by_cases h1 : r₁.1 = 0 <;> by_cases h2 : r₂.1 = 0
        · exact Fin.ext (h1.trans h2.symm)
        · simp only [h1, h2, ↓reduceIte] at heq
          split_ifs at heq with hlt <;> (have := congrArg Fin.val heq; dsimp at this; omega)
        · simp only [h1, h2, ↓reduceIte] at heq
          split_ifs at heq with hlt <;> (have := congrArg Fin.val heq; dsimp at this; omega)
        · simp only [h1, h2, ↓reduceIte] at heq
          split_ifs at heq with hlt1 hlt2 <;> (have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))⟩
    have hpick0 : pick ⟨0, by omega⟩ = t := by
      change (if (0 : ℕ) = 0 then t
        else if (0 : ℕ) ≤ t.1 then ⟨0 - 1, by omega⟩ else ⟨0, by omega⟩) = t
      simp
    obtain ⟨w, hw⟩ := (hev_pick_bij pick).2 (Pi.single ⟨0, by omega⟩ 1)
    have hw1 : w.1 (s_ov t) = 1 := by
      have h := congrFun hw ⟨0, by omega⟩; simpa [hpick0] using h
    have hrel := congrFun (hrel₁ (P₁e.symm w)) (s_ov t)
    have hP1 : P₁ (P₁e.symm w) = w := P₁e.apply_symm_apply w
    rw [hP1] at hrel
    simp only [Pi.mul_apply, hw1, mul_one, hv0, mul_zero] at hrel
    exact (hs_ov_both_nz t).1 hrel
  let d_ov : Fin (ch.n + 1) → F := fun t =>
    (h₁ (s_ov t) * v₂ (s_ov t)) / (h₂ (s_ov t) * v₁ (s_ov t))
  have hT_pt : ∀ (t : Fin (ch.n + 1)) (w : V_I),
      (P₂ (P₁e.symm w)).1 (s_ov t) = d_ov t * w.1 (s_ov t) := by
    intro t w
    have h1 := congrFun (hrel₁ (P₁e.symm w)) (s_ov t)
    have h2 := congrFun (hrel₂ (P₁e.symm w)) (s_ov t)
    have hP1 : P₁ (P₁e.symm w) = w := P₁e.apply_symm_apply w
    rw [hP1] at h1
    simp only [Pi.mul_apply] at h1 h2
    have hh₂_nz := (hs_ov_both_nz t).2
    have hv₁_t := hv₁_nz t
    dsimp only [d_ov]
    apply mul_left_cancel₀ hh₂_nz
    rw [h2]
    have hg_eq : (P₁e.symm w).1 (s_ov t) = (h₁ (s_ov t) * w.1 (s_ov t)) / v₁ (s_ov t) := by
      rw [h1, mul_div_cancel_right₀ _ hv₁_t]
    rw [hg_eq]; field_simp [hh₂_nz, hv₁_t]
  let w_coeff : Fin ch.n → F := fun r => (ev₀.symm (Pi.single r 1)).1 (s_ov (Fin.last ch.n))
  have hlast_exp : ∀ x : Fin ch.n → F,
      (ev₀.symm x).1 (s_ov (Fin.last ch.n)) = ∑ r : Fin ch.n, w_coeff r * x r := by
    intro x
    have hx_sum : x = ∑ r : Fin ch.n, x r • Pi.single r (1 : F) := by
      funext j; simp [Pi.single_apply]
    conv_lhs => rw [hx_sum]
    rw [map_sum]
    simp only [Submodule.coe_sum, Finset.sum_apply, map_smul, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, w_coeff]
    apply Finset.sum_congr rfl; intro r _; ring
  have hw_coeff_nz : ∀ r : Fin ch.n, w_coeff r ≠ 0 := by
    intro r hw0
    let pick_r : Fin ch.n ↪ Fin (ch.n + 1) :=
      ⟨fun t => if t = r then Fin.last ch.n else t.castSucc, by
        intro t₁ t₂ heq
        by_cases h1 : t₁ = r <;> by_cases h2 : t₂ = r
        · exact h1.trans h2.symm
        · simp only [h1, h2, ↓reduceIte] at heq
          have := congrArg Fin.val heq; simp at this; omega
        · simp only [h1, h2, ↓reduceIte] at heq
          have := congrArg Fin.val heq; simp at this; omega
        · simp only [h1, h2, ↓reduceIte] at heq
          exact Fin.castSucc_injective ch.n heq⟩
    have h0 : ev₀.symm (Pi.single (M := fun _ => F) r 1) = 0 := (hev_pick_bij pick_r).1 (by
      funext t
      change (ev₀.symm (Pi.single (M := fun _ => F) r 1)).1
        (s_ov (if t = r then Fin.last ch.n else t.castSucc)) = 0
      by_cases ht : t = r
      · rw [ite_eq_left ht]; exact hw0
      · rw [ite_eq_right ht]
        have h : ev₀ (ev₀.symm (Pi.single (M := fun _ => F) r 1)) t =
            Pi.single (M := fun _ => F) r (1 : F) t :=
          congrFun (ev₀.apply_symm_apply (Pi.single (M := fun _ => F) r 1)) t
        change (ev₀.symm (Pi.single (M := fun _ => F) r 1)).1 (s_ov t.castSucc) = _ at h
        rw [h, Pi.single_eq_of_ne ht])
    have h1 : (Pi.single (M := fun _ => F) r (1 : F) : Fin ch.n → F) = 0 := by
      simpa [h0] using (ev₀.apply_symm_apply (Pi.single (M := fun _ => F) r 1)).symm
    have h10 := congrFun h1 r
    simp at h10
  have hT_sc := frame_scalar Tlin (fun r => d_ov r.castSucc) w_coeff (d_ov (Fin.last ch.n))
    (fun x r => by
      change (P₂ (P₁e.symm (ev₀.symm x))).1 (s_ov r.castSucc) = d_ov r.castSucc * x r
      rw [hT_pt r.castSucc (ev₀.symm x)]
      have hx : (ev₀.symm x).1 (s_ov r.castSucc) = x r := congrFun (ev₀.apply_symm_apply x) r
      rw [hx])
    hw_coeff_nz
    (fun x => by
      rw [← hlast_exp (Tlin x), ← hlast_exp x]
      have hsymm : ev₀.symm (Tlin x) = P₂ (P₁e.symm (ev₀.symm x)) :=
        ev₀.symm_apply_apply _
      rw [hsymm]
      exact hT_pt (Fin.last ch.n) (ev₀.symm x))
  refine ⟨d_ov (Fin.last ch.n), fun g => ?_⟩
  apply ev₀.injective
  have h1 := hT_sc (ev₀ (P₁ g))
  have h2 : Tlin (ev₀ (P₁ g)) = ev₀ (P₂ g) := by
    change ev₀ (P₂ (P₁e.symm (ev₀.symm (ev₀ (P₁ g))))) = ev₀ (P₂ g)
    rw [ev₀.symm_apply_apply]
    congr 2; exact P₁e.symm_apply_apply g
  rw [h2, ← map_smul] at h1
  exact h1

/-- **§4 Rectangular Gluing (`3 ≤ n ≤ m`, `ρ = k = n - 1`)** with Audit Hardening #3 (`w_ord`):
    1. Strict rectangle (`n < m`): `dim (U V) = m + n - 1` unconditionally.
    2. Strict rectangle with `0 < w_ord ∧ defect + w_ord < m - 1`:
       `m - n + 1 ≤ dim Zsub` and `(n - 1) * (n - 2) ≤ 2 * defect`
       (impossible whenever `2 * defect < (n - 1) * (n - 2)`!).
    3. Square (`n = m`) with `0 < w_ord ∧ defect + w_ord < m - 1`:
       `1 ≤ dim Zsub` and `n * (n + 1) / 2 ≤ dim (U V) + defect`. -/
theorem rectangular_gluing [Infinite F] (D : MPDecomp F T) (ch : Chart F T)
    (hn3 : 3 ≤ ch.n) (hnm : ch.n ≤ ch.m) (hrho : D.rhoMax ch = ch.n - 1) :
    (ch.n < ch.m → finrank F (D.UVsub ch) = ch.m + ch.n - 1) ∧
    (ch.n < ch.m → 0 < ch.w_ord → ch.defect + ch.w_ord < ch.m - 1 →
      ch.m - ch.n + 1 ≤ finrank F (D.Zsub ch) ∧ (ch.n - 1) * (ch.n - 2) ≤ 2 * ch.defect) ∧
    (ch.n = ch.m → 0 < ch.w_ord → ch.defect + ch.w_ord < ch.m - 1 →
      1 ≤ finrank F (D.Zsub ch) ∧ ch.n * (ch.n + 1) / 2 ≤ finrank F (D.UVsub ch) + ch.defect) := by
  obtain ⟨c_L, hc_L⟩ := (D.zariskiOpen_nonzero_on_sU ch).nonempty
  let L : D.Idx → F := ∑ i : Fin ch.n, c_L i • D.uVec ch i
  have hL_mem : L ∈ D.Usub ch :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hL_nz : ∀ s' ∈ D.sU ch, L s' ≠ 0 := hc_L
  -- Build a fixed `V`-basis `pos, vDual` in `sU` for Parts 1, 2, 3!
  let Vp : Submodule F (D.Idx → F) := (D.Vsub ch).map (D.projU ch)
  have hVp_dim : finrank F Vp = ch.m := by
    have hinj : Function.Injective ((D.projU ch).domRestrict (D.Vsub ch)) := fun v₁ v₂ h =>
      Subtype.ext (D.projU_inj_on_Vsub ch v₁.2 v₂.2 h)
    have hrn := ((D.projU ch).domRestrict (D.Vsub ch)).finrank_range_add_finrank_ker
    have hr : LinearMap.range ((D.projU ch).domRestrict (D.Vsub ch)) = Vp := by ext y; simp [Vp, Submodule.mem_map]
    rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Vsub ch] at hrn
    exact hrn
  obtain ⟨pos, hpos_surj⟩ := exists_surj_coords Vp ch.m (by rw [hVp_dim])
  have hpos_sU : ∀ j : Fin ch.m, pos j ∈ D.sU ch := fun j => by
    by_contra hnot
    obtain ⟨⟨w, v, _, rfl⟩, hw⟩ := hpos_surj (Pi.single j 1)
    have h1 := congrFun hw j
    simp [projU, hnot] at h1
  have hex_vD : ∀ j : Fin ch.m, ∃ v ∈ D.Vsub ch, ∀ t : Fin ch.m, v (pos t) = if t = j then 1 else 0 := by
    intro j
    obtain ⟨⟨w, v, hvV, rfl⟩, hw⟩ := hpos_surj (Pi.single j 1)
    refine ⟨v, hvV, fun t => ?_⟩
    have h := congrFun hw t
    simpa [projU, hpos_sU t, Pi.single_apply] using h
  choose vDual hvD_mem hvD_eval using hex_vD
  have hvD_li : LinearIndependent F vDual := by
    rw [Fintype.linearIndependent_iff]; intro α hα t
    have h0 : (∑ j : Fin ch.m, α j • vDual j) (pos t) = 0 := by rw [hα]; rfl
    rw [Finset.sum_apply, Finset.sum_eq_single t] at h0
    · simpa [hvD_eval t t] using h0
    · intro j _ hj; simp [hvD_eval j t, Ne.symm hj]
    · intro hnot; exact (hnot (Finset.mem_univ t)).elim
  have hvD_span : Submodule.span F (Set.range vDual) = D.Vsub ch := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hvD_mem j
    · rw [finrank_span_eq_card hvD_li, Fintype.card_fin, D.finrank_Vsub ch]
  -- **Part 1 (`n < m → dim UV = m + n - 1`)**:
  have hpart1 : ch.n < ch.m → finrank F (D.UVsub ch) = ch.m + ch.n - 1 := by
    intro hlt
    let Ksub : Fin ch.m → Submodule F (D.Idx → F) := fun j =>
      ((D.Usub ch).map (diagMul (vDual j))) ⊓
        { carrier := { w | ∀ t : Fin ch.m, w (pos t) = 0 }
          add_mem' := fun ha hb t => by simp [ha t, hb t]
          zero_mem' := fun _ => rfl
          smul_mem' := fun c _ ha t => by simp [ha t] }
    have hK_dim : ∀ j : Fin ch.m, finrank F (Ksub j) = ch.n - 1 := by
      intro j
      let evj : D.Usub ch →ₗ[F] F :=
        { toFun := fun u => u.1 (pos j)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hevj_surj : Function.Surjective evj := fun a =>
        ⟨⟨(a / L (pos j)) • L, Submodule.smul_mem _ _ hL_mem⟩, by
          change (a / L (pos j)) * L (pos j) = a
          exact div_mul_cancel₀ a (hL_nz (pos j) (hpos_sU j))⟩
      have hker_dim : finrank F (LinearMap.ker evj) = ch.n - 1 := by
        have hrn := evj.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.mpr hevj_surj, finrank_top, Module.finrank_self,
          D.finrank_Usub ch] at hrn
        omega
      let emb : LinearMap.ker evj →ₗ[F] Ksub j :=
        { toFun := fun u => ⟨vDual j * u.1.1,
            ⟨⟨u.1.1, u.1.2, rfl⟩, fun t => by
              change vDual j (pos t) * u.1.1 (pos t) = 0
              by_cases ht : t = j
              · have hu0 : u.1.1 (pos j) = 0 := LinearMap.mem_ker.mp u.2
                rw [ht, hu0, mul_zero]
              · rw [hvD_eval j t, ite_eq_right ht, zero_mul]⟩⟩
          map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
          map_smul' := fun c _ => Subtype.ext (by funext s'; simp [mul_left_comm]) }
      have hemb_bij : Function.Bijective emb := by
        refine ⟨fun u₁ u₂ heq => ?_, fun w => ?_⟩
        · apply Subtype.ext; apply Subtype.ext; by_contra hne
          have hkill : (u₁.1.1 - u₂.1.1) * vDual j = 0 := by
            have h1 : vDual j * (u₁.1.1 - u₂.1.1) = 0 := by
              rw [mul_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val heq)
            rwa [mul_comm] at h1
          exact D.mul_ne_zero_of_mem_U_V ch (Submodule.sub_mem _ u₁.1.2 u₂.1.2)
            (sub_ne_zero.mpr hne) (hvD_mem j) (hvD_li.ne_zero j) hkill
        · obtain ⟨⟨u, huU, huv⟩, hw0⟩ := w.2
          have hu_j : u (pos j) = 0 := by
            have h1 := hw0 j; rw [← huv] at h1
            simpa [diagMul_apply, hvD_eval j j] using h1
          exact ⟨⟨⟨u, huU⟩, hu_j⟩, Subtype.ext huv⟩
      rw [← (LinearEquiv.ofBijective emb hemb_bij).finrank_eq, hker_dim]
    -- Any two `j₁, j₂ : Fin ch.m` have `Ksub j₁ = Ksub j₂`!
    have hK_eq : ∀ j₁ j₂ : Fin ch.m, Ksub j₁ = Ksub j₂ := by
      intro j₁ j₂
      set avail : Finset (Fin ch.m) := Finset.univ \ {j₁, j₂}
      have havail_ge : ch.n - 1 ≤ avail.card := by
        have h1 : ({j₁, j₂} : Finset (Fin ch.m)).card ≤ 2 := Finset.card_le_two
        have h2 : (Finset.univ : Finset (Fin ch.m)).card - ({j₁, j₂} : Finset (Fin ch.m)).card ≤ avail.card :=
          Finset.le_card_sdiff ({j₁, j₂} : Finset (Fin ch.m)) Finset.univ
        rw [Finset.card_univ, Fintype.card_fin] at h2
        omega
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq havail_ge
      have hj₁_not : j₁ ∉ S := fun hm => by
        have := Finset.mem_sdiff.mp (hS_sub hm); simp at this
      have hj₂_not : j₂ ∉ S := fun hm => by
        have := Finset.mem_sdiff.mp (hS_sub hm); simp at this
      -- Pick a nonzero `h ∈ Usub` vanishing on `S` (`S.card = n - 1 < n`).
      let Sfin : Fin (ch.n - 1) ≃ S := (Finset.equivFinOfCardEq hS_card).symm
      let evS : D.Usub ch →ₗ[F] (Fin (ch.n - 1) → F) :=
        { toFun := fun u t => u.1 (pos (Sfin t).1)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hker_ne : LinearMap.ker evS ≠ ⊥ := fun hbot => by
        have hrn := evS.finrank_range_add_finrank_ker
        rw [hbot, finrank_bot, add_zero, D.finrank_Usub ch] at hrn
        have hle : finrank F (LinearMap.range evS) ≤ ch.n - 1 := by
          have := Submodule.finrank_le (LinearMap.range evS)
          rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
        omega
      obtain ⟨⟨h, hhU⟩, hh_ker, hh_ne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hh0 : h ≠ 0 := fun h0 => hh_ne_sub (Subtype.ext h0)
      have hh_zero : ∀ j ∈ S, h (pos j) = 0 := fun j hj => by
        have := congrFun (LinearMap.mem_ker.mp hh_ker) (Sfin.symm ⟨j, hj⟩)
        simpa [evS] using this
      -- Also `h (pos j) ≠ 0` for all `j ∉ S` (otherwise `h` vanishes on `n` indices, contradicting `hU_indep`!).
      have hh_out_nz : ∀ j : Fin ch.m, j ∉ S → h (pos j) ≠ 0 := by
        intro j hjS hh_j
        let ι' : Fin ch.n ↪ Fin ch.m :=
          ⟨fun t => if ht : t.1 < ch.n - 1 then (Sfin ⟨t.1, ht⟩).1 else j, by
            intro t₁ t₂ heq
            by_cases h1 : t₁.1 < ch.n - 1 <;> by_cases h2 : t₂.1 < ch.n - 1
            · simp only [h1, h2, ↓reduceDIte] at heq
              have := Sfin.injective (Subtype.ext heq)
              exact Fin.ext (by simpa using congrArg Fin.val this)
            · simp only [h1, h2, ↓reduceDIte] at heq
              exact (hjS (heq ▸ (Sfin ⟨t₁.1, h1⟩).2)).elim
            · simp only [h1, h2, ↓reduceDIte] at heq
              exact (hjS (heq.symm ▸ (Sfin ⟨t₂.1, h2⟩).2)).elim
            · exact Fin.ext (by omega)⟩
        have hbij' := gluing_u_indep D ch hrho pos vDual hpos_sU hvD_mem hvD_eval ι'
        have h0 : (⟨h, hhU⟩ : D.Usub ch) = 0 := hbij'.1 (by
          funext t
          change h (pos (if ht : t.1 < ch.n - 1 then (Sfin ⟨t.1, ht⟩).1 else j)) = 0
          split_ifs with ht
          · exact hh_zero _ (Sfin ⟨t.1, ht⟩).2
          · exact hh_j)
        exact hh0 (congrArg Subtype.val h0)
      have hEq_UV := gluing_hV_eq_UVSbar D ch hnm hrho pos vDual hpos_sU hvD_mem hvD_eval S hS_card hhU hh0 hh_zero
      let ZeroAll : Submodule F (D.Idx → F) :=
        { carrier := { w | ∀ t : Fin ch.m, w (pos t) = 0 }
          add_mem' := fun ha hb t => by simp [ha t, hb t]
          zero_mem' := fun _ => rfl
          smul_mem' := fun c _ ha t => by simp [ha t] }
      let hVZ : Submodule F (D.Idx → F) := ((D.Vsub ch).map (diagMul h)) ⊓ ZeroAll
      have hhVZ_dim : finrank F hVZ = ch.n - 1 := by
        let evComp : ((D.Vsub ch).map (diagMul h)) →ₗ[F] ({j : Fin ch.m // j ∉ S} → F) :=
          { toFun := fun w j => w.1 (pos j.1)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hevC_surj : Function.Surjective evComp := fun y => by
          let v : D.Idx → F := ∑ j : {j : Fin ch.m // j ∉ S}, (y j / h (pos j.1)) • vDual j.1
          refine ⟨⟨h * v, ⟨v, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hvD_mem j.1), rfl⟩⟩, ?_⟩
          funext j
          simp only [evComp, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, v,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single j]
          · rw [hvD_eval j.1 j.1, ite_eq_left rfl, mul_one]
            exact mul_div_cancel₀ (y j) (hh_out_nz j.1 j.2)
          · intro j' _ hj'
            rw [hvD_eval j'.1 j.1, ite_eq_right (fun heq => hj' (Subtype.ext heq.symm)), mul_zero]
          · intro hnot; exact (hnot (Finset.mem_univ j)).elim
        have hker_eq : (LinearMap.ker evComp).map ((D.Vsub ch).map (diagMul h)).subtype = hVZ := by
          ext w; constructor
          · rintro ⟨⟨w', hw'h⟩, hw'ker, rfl⟩
            refine ⟨hw'h, fun t => ?_⟩
            by_cases htS : t ∈ S
            · obtain ⟨v, _, rfl⟩ := hw'h; simp [diagMul_apply, hh_zero t htS]
            · exact congrFun (LinearMap.mem_ker.mp hw'ker) ⟨t, htS⟩
          · rintro ⟨hwh, hw0⟩
            exact ⟨⟨w, hwh⟩, funext fun j => hw0 j.1, rfl⟩
        have hrn := evComp.finrank_range_add_finrank_ker
        have hdim_h : finrank F ((D.Vsub ch).map (diagMul h)) = ch.m := by
          have hinj : Function.Injective ((diagMul h).domRestrict (D.Vsub ch)) := fun v₁ v₂ heq => by
            apply Subtype.ext; by_contra hne
            exact D.mul_ne_zero_of_mem_U_V ch hhU hh0 (Submodule.sub_mem _ v₁.2 v₂.2)
              (sub_ne_zero.mpr hne) (by change diagMul h (v₁.1 - v₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr heq)
          have hrn' := ((diagMul h).domRestrict (D.Vsub ch)).finrank_range_add_finrank_ker
          have hr : LinearMap.range ((diagMul h).domRestrict (D.Vsub ch)) = (D.Vsub ch).map (diagMul h) := by
            ext y; simp [Submodule.mem_map]
          rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Vsub ch] at hrn'
          exact hrn'
        have hker_dim := (Submodule.equivMapOfInjective ((D.Vsub ch).map (diagMul h)).subtype
          Subtype.val_injective (LinearMap.ker evComp)).finrank_eq
        rw [hker_eq] at hker_dim
        rw [LinearMap.range_eq_top.mpr hevC_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
          Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS_card, hdim_h, hker_dim] at hrn
        omega
      have hK_le_hVZ : ∀ j : Fin ch.m, j ∉ S → Ksub j ≤ hVZ := by
        rintro j hjS _ ⟨⟨u, huU, rfl⟩, hw0⟩
        refine ⟨?_, hw0⟩
        rw [hEq_UV]
        have hu' : u ∈ Submodule.span F (Set.range (D.uVec ch)) := huU
        rw [Submodule.mem_span_range_iff_exists_fun] at hu'
        obtain ⟨α, rfl⟩ := hu'
        have hsplit : diagMul (vDual j) (∑ i : Fin ch.n, α i • D.uVec ch i) =
            ∑ i : Fin ch.n, α i • diagMul (D.uVec ch i) (vDual j) := by
          funext s'
          simp only [diagMul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hsplit]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (le_iSup (fun s : Fin ch.n =>
            (Submodule.span F (Set.range fun j' : {j' : Fin ch.m // j' ∉ S} => vDual j'.1)).map
              (diagMul (D.uVec ch s))) i ⟨vDual j, Submodule.subset_span ⟨⟨j, hjS⟩, rfl⟩, rfl⟩)
      have h1 : Ksub j₁ = hVZ :=
        Submodule.eq_of_le_of_finrank_eq (hK_le_hVZ j₁ hj₁_not) (by rw [hK_dim j₁, hhVZ_dim])
      have h2 : Ksub j₂ = hVZ :=
        Submodule.eq_of_le_of_finrank_eq (hK_le_hVZ j₂ hj₂_not) (by rw [hK_dim j₂, hhVZ_dim])
      exact h1.trans h2.symm
    -- `UVsub ≤ Ksub 0 ⊔ L V`!
    let j0 : Fin ch.m := ⟨0, by omega⟩
    have hUV_le : D.UVsub ch ≤ Ksub j0 ⊔ (D.Vsub ch).map (diagMul L) := by
      apply iSup_le; intro i
      rintro _ ⟨v, hvV, rfl⟩
      have hvV' : v ∈ Submodule.span F (Set.range vDual) := by rwa [hvD_span]
      rw [Submodule.mem_span_range_iff_exists_fun] at hvV'
      obtain ⟨α, rfl⟩ := hvV'
      have hsplit : diagMul (D.uVec ch i) (∑ j : Fin ch.m, α j • vDual j) =
          ∑ j : Fin ch.m, α j • (D.uVec ch i * vDual j) := by
        funext s'; simp [Finset.sum_apply, Finset.mul_sum, mul_left_comm]
      rw [hsplit]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      let c_j : F := D.uVec ch i (pos j) / L (pos j)
      have hdecomp : D.uVec ch i * vDual j =
          ((D.uVec ch i - c_j • L) * vDual j) + (L * (c_j • vDual j)) := by
        funext s'; simp [c_j]; ring
      rw [hdecomp]
      refine Submodule.add_mem_sup ?_ ⟨c_j • vDual j, Submodule.smul_mem _ _ (hvD_mem j), rfl⟩
      rw [hK_eq j0 j]
      refine ⟨⟨D.uVec ch i - c_j • L,
          Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩) (Submodule.smul_mem _ _ hL_mem),
          by funext s'; simp [diagMul_apply, mul_comm]⟩, fun t => ?_⟩
      change (D.uVec ch i (pos t) - c_j * L (pos t)) * vDual j (pos t) = 0
      by_cases ht : t = j
      · subst ht
        have hc : c_j * L (pos t) = D.uVec ch i (pos t) :=
          div_mul_cancel₀ _ (hL_nz (pos t) (hpos_sU t))
        rw [hc, sub_self, zero_mul]
      · rw [hvD_eval j t, ite_eq_right ht, mul_zero]
    have hle := (Submodule.finrank_mono hUV_le).trans (finrank_sup_le _ _)
    have hL_dim : finrank F ((D.Vsub ch).map (diagMul L)) ≤ ch.m := by
      rw [← D.finrank_Vsub ch]; exact Submodule.finrank_map_le _ _
    have hge := (D.rhoMax_bounds ch).2
    rw [hK_dim j0] at hle
    have hle_m : D.rhoMax ch ≤ finrank F (D.UVsub ch) - ch.m := hge.trans (min_le_right _ _)
    omega
  -- **Part 2 (`n < m`, `0 < w_ord`, `defect + w_ord < m - 1`)**:
  have hpart2 : ch.n < ch.m → 0 < ch.w_ord → ch.defect + ch.w_ord < ch.m - 1 →
      ch.m - ch.n + 1 ≤ finrank F (D.Zsub ch) ∧ (ch.n - 1) * (ch.n - 2) ≤ 2 * ch.defect := by
    intro hlt _ hdef_ord
    have hUV_dim : finrank F (D.UVsub ch) = ch.m + ch.n - 1 := hpart1 hlt
    -- For any `ι : Fin n ↪ Fin m`, construct `x_I ∈ Zsub` nonzero on `pos (ι r)` and zero on `pos j` (`j ∉ I`)!
    have hex_xI : ∀ ι : Fin ch.n ↪ Fin ch.m,
        ∃ x ∈ D.Zsub ch,
          (∀ r : Fin ch.n, x (pos (ι r)) ≠ 0) ∧
          (∀ j : Fin ch.m, j ∉ Finset.univ.image ι → x (pos j) = 0) := by
      intro ι
      obtain ⟨hDual, P, hhD_mem, hhD_eval, hhD_out_nz, hhD_span, hP_bij, hP_rel⟩ :=
        gluing_P_iso D ch hnm hrho pos vDual hpos_sU hvD_mem hvD_eval ι
      let I : Finset (Fin ch.m) := Finset.univ.image ι
      let V_I : Submodule F (D.Idx → F) := Submodule.span F (Set.range fun r : Fin ch.n => vDual (ι r))
      have hV_I_le : V_I ≤ D.Vsub ch := by rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact hvD_mem (ι r)
      have hV_I_zero_out : ∀ w ∈ V_I, ∀ j : Fin ch.m, j ∉ I → w (pos j) = 0 := by
        intro w hw j hjI
        rw [Submodule.mem_span_range_iff_exists_fun] at hw
        obtain ⟨α, rfl⟩ := hw
        rw [Finset.sum_apply]
        apply Finset.sum_eq_zero; intro r _
        have hne : j ≠ ι r := fun h => hjI (h ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
        simp [hvD_eval (ι r) j, hne]
      -- For every `r ≠ 0`, `dim (hDual 0 V ⊔ hDual r V) = m + 1`, so `hGlue_pair` gives `P r = c r • P 0`!
      have hex_c : ∀ r : Fin ch.n, ∃ c : F, c ≠ 0 ∧ ∀ g : D.Usub ch, P r g = c • P ⟨0, by omega⟩ g := by
        intro r
        by_cases hr0 : r = ⟨0, by omega⟩
        · subst hr0; exact ⟨1, one_ne_zero, fun g => by simp⟩
        · have hh_li : ∀ α β : F, α • hDual ⟨0, by omega⟩ + β • hDual r = 0 → α = 0 ∧ β = 0 := by
            intro α β hlin
            have h0 := congrFun hlin (pos (ι ⟨0, by omega⟩))
            have h1 := congrFun hlin (pos (ι r))
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
              hhD_eval, ite_true, ite_eq_right hr0, ite_eq_right (Ne.symm hr0),
              mul_one, mul_zero, add_zero, zero_add] at h0 h1
            exact ⟨h0, h1⟩
          -- `dim (hDual 0 V ⊔ hDual r V) = m + 1`:
          let commonS : Finset (Fin ch.n) := (Finset.univ.erase ⟨0, by omega⟩).erase r
          have hcom_card : commonS.card = ch.n - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ r⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
          let evCom : D.UVsub ch →ₗ[F] (commonS → F) :=
            { toFun := fun w s => w.1 (pos (ι s.1))
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have hevCom_surj : Function.Surjective evCom := fun y => by
            let v : D.Idx → F := ∑ s : commonS, (y s / L (pos (ι s.1))) • vDual (ι s.1)
            refine ⟨⟨L * v, D.mul_mem_UVsub ch hL_mem
              (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hvD_mem (ι s.1)))⟩, ?_⟩
            funext s
            simp only [evCom, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, v,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single s]
            · rw [hvD_eval (ι s.1) (ι s.1), ite_eq_left rfl, mul_one]
              exact mul_div_cancel₀ (y s) (hL_nz (pos (ι s.1)) (hpos_sU (ι s.1)))
            · intro s' _ hs'
              rw [hvD_eval (ι s'.1) (ι s.1),
                ite_eq_right (fun heq => hs' (Subtype.ext (ι.injective heq).symm)), mul_zero]
            · intro hnot; exact (hnot (Finset.mem_univ s)).elim
          have hpen_le : (D.Vsub ch).map (diagMul (hDual ⟨0, by omega⟩)) ⊔
              (D.Vsub ch).map (diagMul (hDual r)) ≤
              (LinearMap.ker evCom).map (D.UVsub ch).subtype := by
            refine sup_le ?_ ?_
            · rintro _ ⟨v, hv, rfl⟩
              refine ⟨⟨hDual ⟨0, by omega⟩ * v, D.mul_mem_UVsub ch (hhD_mem _) hv⟩, ?_, rfl⟩
              funext s
              have hs0 : s.1 ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp s.2).2).1
              change hDual ⟨0, by omega⟩ (pos (ι s.1)) * v (pos (ι s.1)) = 0
              rw [hhD_eval _ s.1, ite_eq_right hs0, zero_mul]
            · rintro _ ⟨v, hv, rfl⟩
              refine ⟨⟨hDual r * v, D.mul_mem_UVsub ch (hhD_mem r) hv⟩, ?_, rfl⟩
              funext s
              have hsr : s.1 ≠ r := (Finset.mem_erase.mp s.2).1
              change hDual r (pos (ι s.1)) * v (pos (ι s.1)) = 0
              rw [hhD_eval r s.1, ite_eq_right hsr, zero_mul]
          have hpen_le_m1 : finrank F ((D.Vsub ch).map (diagMul (hDual ⟨0, by omega⟩)) ⊔
              (D.Vsub ch).map (diagMul (hDual r)) : Submodule F (D.Idx → F)) ≤ ch.m + 1 := by
            have hrn := evCom.finrank_range_add_finrank_ker
            rw [LinearMap.range_eq_top.mpr hevCom_surj, finrank_top,
              Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcom_card, hUV_dim] at hrn
            have hker_dim := (Submodule.equivMapOfInjective (D.UVsub ch).subtype Subtype.val_injective
              (LinearMap.ker evCom)).finrank_eq
            have hmono := Submodule.finrank_mono hpen_le
            omega
          have hpen_ge_m1 : ch.m + 1 ≤ finrank F ((D.Vsub ch).map (diagMul (hDual ⟨0, by omega⟩)) ⊔
              (D.Vsub ch).map (diagMul (hDual r)) : Submodule F (D.Idx → F)) := by
            have hdim0 : finrank F ((D.Vsub ch).map (diagMul (hDual ⟨0, by omega⟩))) = ch.m := by
              have hh0_ne : hDual ⟨0, by omega⟩ ≠ 0 := fun h0 => by
                have := hhD_eval ⟨0, by omega⟩ ⟨0, by omega⟩; simp [h0] at this
              have hinj : Function.Injective ((diagMul (hDual ⟨0, by omega⟩)).domRestrict (D.Vsub ch)) :=
                fun v₁ v₂ heq => by
                  apply Subtype.ext; by_contra hne
                  exact D.mul_ne_zero_of_mem_U_V ch (hhD_mem _) hh0_ne (Submodule.sub_mem _ v₁.2 v₂.2)
                    (sub_ne_zero.mpr hne) (by change diagMul _ (v₁.1 - v₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr heq)
              have hrn := ((diagMul (hDual ⟨0, by omega⟩)).domRestrict (D.Vsub ch)).finrank_range_add_finrank_ker
              have hr : LinearMap.range ((diagMul (hDual ⟨0, by omega⟩)).domRestrict (D.Vsub ch)) =
                  (D.Vsub ch).map (diagMul (hDual ⟨0, by omega⟩)) := by ext y; simp [Submodule.mem_map]
              rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Vsub ch] at hrn
              exact hrn
            have hstrict : (D.Vsub ch).map (diagMul (hDual ⟨0, by omega⟩)) <
                (D.Vsub ch).map (diagMul (hDual ⟨0, by omega⟩)) ⊔ (D.Vsub ch).map (diagMul (hDual r)) := by
              refine lt_of_le_of_ne le_sup_left ?_
              intro heq
              have hmem : hDual r * vDual (ι r) ∈ (D.Vsub ch).map (diagMul (hDual ⟨0, by omega⟩)) := by
                rw [heq]; exact Submodule.mem_sup_right ⟨vDual (ι r), hvD_mem (ι r), rfl⟩
              obtain ⟨v, _, hv_eq⟩ := hmem
              have h1 := congrFun hv_eq (pos (ι r))
              simp only [diagMul_apply, Pi.mul_apply, hhD_eval, ite_true, ite_eq_right hr0,
                hvD_eval, zero_mul, mul_one] at h1
              exact zero_ne_one h1
            have hlt_dim := Submodule.finrank_lt_finrank_of_lt hstrict
            omega
          have hdim_pen : finrank F ((D.Vsub ch).map (diagMul (hDual ⟨0, by omega⟩)) ⊔
              (D.Vsub ch).map (diagMul (hDual r)) : Submodule F (D.Idx → F)) = ch.m + 1 := by omega
          obtain ⟨c, hc⟩ := gluing_pair_scalar D ch hnm pos vDual hpos_sU hvD_mem hvD_eval ι hdef_ord
            (hhD_mem ⟨0, by omega⟩) (hhD_mem r) hh_li hdim_pen
            (P ⟨0, by omega⟩) (P r) (hP_bij ⟨0, by omega⟩)
            (vDual (ι ⟨0, by omega⟩)) (vDual (ι r)) (hP_rel ⟨0, by omega⟩) (hP_rel r)
            (fun j hjI => Or.inl (hhD_out_nz ⟨0, by omega⟩ j hjI))
          have hc_ne : c ≠ 0 := by
            intro hc0
            have h0 : P r ⟨hDual r, hhD_mem r⟩ = 0 := by rw [hc, hc0, zero_smul]
            have hrel0 := hP_rel r ⟨hDual r, hhD_mem r⟩
            rw [h0] at hrel0
            have hh_ne : hDual r ≠ 0 := fun h' => by have := hhD_eval r r; simp [h'] at this
            exact D.mul_ne_zero_of_mem_U_V ch (hhD_mem r) hh_ne (hvD_mem (ι r)) (hvD_li.ne_zero (ι r))
              (by simpa using hrel0.symm)
          exact ⟨c, hc_ne, hc⟩
      choose c_glue hc_ne hc_eq using hex_c
      -- Build `x_I ∈ Zsub` with `g * x_I = projU (P 0 g)`!
      have hex_r_nz : ∀ s' ∈ D.sU ch, ∃ r : Fin ch.n, hDual r s' ≠ 0 := by
        intro s' hs'
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hs').2
        by_contra hall; push Not at hall
        have hu : D.uVec ch i ∈ Submodule.span F (Set.range hDual) := by
          rw [hhD_span]; exact Submodule.subset_span ⟨i, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hu
        obtain ⟨α, hα⟩ := hu
        exact hi (by rw [← hα, Finset.sum_apply]; exact Finset.sum_eq_zero fun r _ => by simp [hall r])
      let xI : D.Idx → F := fun s' =>
        if hs' : s' ∈ D.sU ch then
          let r := Classical.choose (hex_r_nz s' hs')
          vDual (ι r) s' / (c_glue r * hDual r s')
        else 0
      have hxI_mul : ∀ g : D.Usub ch, g.1 * xI = D.projU ch (P ⟨0, by omega⟩ g).1 := by
        intro g; funext s'
        by_cases hs' : s' ∈ D.sU ch
        · let r := Classical.choose (hex_r_nz s' hs')
          have hr_nz : hDual r s' ≠ 0 := Classical.choose_spec (hex_r_nz s' hs')
          have hrel := congrFun (hP_rel r g) s'
          rw [hc_eq r g] at hrel
          simp only [Pi.mul_apply, projU, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_left hs',
            xI, dite_eq_left hs']
          simp only [Pi.mul_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hrel
          have hcr_nz : c_glue r * hDual r s' ≠ 0 := mul_ne_zero (hc_ne r) hr_nz
          apply mul_left_cancel₀ hcr_nz
          calc (c_glue r * hDual r s') * (g.1 s' * (vDual (ι r) s' / (c_glue r * hDual r s')))
              = g.1 s' * vDual (ι r) s' := by field_simp [hc_ne r, hr_nz]
            _ = hDual r s' * (c_glue r * (P ⟨0, by omega⟩ g).1 s') := hrel.symm
            _ = (c_glue r * hDual r s') * (P ⟨0, by omega⟩ g).1 s' := by ring
        · simp [projU, hs', xI, D.mem_Usub_eq_zero_off_sU ch g.2 hs']
      have hxI_mem : xI ∈ D.Zsub ch := by
        refine ⟨fun s' hs' => by simp [xI, hs'], fun u hu => ?_⟩
        exact ⟨(P ⟨0, by omega⟩ ⟨u, hu⟩).1, hV_I_le (P ⟨0, by omega⟩ ⟨u, hu⟩).2, (hxI_mul ⟨u, hu⟩).symm⟩
      refine ⟨xI, hxI_mem, fun r => ?_, fun j hjI => ?_⟩
      · have h1 := congrFun (hxI_mul ⟨hDual r, hhD_mem r⟩) (pos (ι r))
        have hPr_eq : (P r ⟨hDual r, hhD_mem r⟩).1 = vDual (ι r) := by
          have hrel := hP_rel r ⟨hDual r, hhD_mem r⟩
          by_contra hne
          have hh_ne : hDual r ≠ 0 := fun h' => by have := hhD_eval r r; simp [h'] at this
          exact D.mul_ne_zero_of_mem_U_V ch (hhD_mem r) hh_ne
            (Submodule.sub_mem _ (hV_I_le (P r ⟨hDual r, hhD_mem r⟩).2) (hvD_mem (ι r)))
            (sub_ne_zero.mpr hne) (by rw [mul_sub, hrel, sub_self])
        have hP0_eq : c_glue r * (P ⟨0, by omega⟩ ⟨hDual r, hhD_mem r⟩).1 (pos (ι r)) = 1 := by
          have h := congrFun (congrArg Subtype.val (hc_eq r ⟨hDual r, hhD_mem r⟩)) (pos (ι r))
          rw [hPr_eq, hvD_eval (ι r) (ι r), ite_eq_left rfl] at h
          simpa using h.symm
        simp only [Pi.mul_apply, projU, LinearMap.coe_mk, AddHom.coe_mk, hpos_sU (ι r), ↓reduceIte,
          hhD_eval r r, one_mul] at h1
        rw [h1]
        intro h0; rw [h0, mul_zero] at hP0_eq; exact zero_ne_one hP0_eq
      · have h1 := congrFun (hxI_mul ⟨hDual ⟨0, by omega⟩, hhD_mem _⟩) (pos j)
        simp only [Pi.mul_apply, projU, LinearMap.coe_mk, AddHom.coe_mk, hpos_sU j, ↓reduceIte,
          hV_I_zero_out _ (P ⟨0, by omega⟩ _).2 j hjI] at h1
        exact (mul_eq_zero.mp h1).resolve_left (hhD_out_nz ⟨0, by omega⟩ j hjI)
    -- Vary the last index over `Fin (m - n + 1)` to get `m - n + 1` linearly independent elements of `Zsub`!
    let mkEmbFun : Fin (ch.m - ch.n + 1) → Fin ch.n → Fin ch.m := fun t r =>
      if hr : r.1 < ch.n - 1 then ⟨r.1, by omega⟩ else ⟨ch.n - 1 + t.1, by omega⟩
    let mkEmb : Fin (ch.m - ch.n + 1) → (Fin ch.n ↪ Fin ch.m) := fun t =>
      ⟨mkEmbFun t, by
        intro r₁ r₂ heq
        dsimp only [mkEmbFun] at heq
        by_cases h1 : r₁.1 < ch.n - 1 <;> by_cases h2 : r₂.1 < ch.n - 1
        · simp only [h1, h2, ↓reduceDIte] at heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · simp only [h1, h2, ↓reduceDIte] at heq; have := congrArg Fin.val heq; dsimp at this; omega
        · simp only [h1, h2, ↓reduceDIte] at heq; have := congrArg Fin.val heq; dsimp at this; omega
        · exact Fin.ext (by omega)⟩
    choose xFam hxFam_mem hxFam_nz hxFam_zero using fun t => hex_xI (mkEmb t)
    have hxFam_li : LinearIndependent F xFam := by
      rw [Fintype.linearIndependent_iff]; intro α hα t
      let lastPos : Fin ch.m := ⟨ch.n - 1 + t.1, by omega⟩
      have h0 : (∑ t' : Fin (ch.m - ch.n + 1), α t' • xFam t') (pos lastPos) = 0 := by rw [hα]; rfl
      rw [Finset.sum_apply, Finset.sum_eq_single t] at h0
      · simp only [Pi.smul_apply, smul_eq_mul] at h0
        have hnz : xFam t (pos lastPos) ≠ 0 := by
          have hmk : mkEmb t ⟨ch.n - 1, by omega⟩ = lastPos := by
            change mkEmbFun t ⟨ch.n - 1, by omega⟩ = lastPos
            simp [mkEmbFun, lastPos]
          rw [← hmk]
          exact hxFam_nz t ⟨ch.n - 1, by omega⟩
        exact (mul_eq_zero.mp h0).resolve_right hnz
      · intro t' _ ht'
        have hnot : lastPos ∉ Finset.univ.image (mkEmb t') := by
          intro hm; obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm
          change mkEmbFun t' r = lastPos at hr
          have hv := congrArg Fin.val hr
          dsimp only [mkEmbFun, lastPos] at hv
          split_ifs at hv
          · dsimp at hv; omega
          · dsimp at hv; exact ht' (Fin.ext (by omega))
        simp [hxFam_zero t' lastPos hnot]
      · intro hnot; exact (hnot (Finset.mem_univ t)).elim
    have hz_ge : ch.m - ch.n + 1 ≤ finrank F (D.Zsub ch) := by
      have hle : Submodule.span F (Set.range xFam) ≤ D.Zsub ch := by
        rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩; exact hxFam_mem t
      have hdim := finrank_span_eq_card hxFam_li
      rw [Fintype.card_fin] at hdim
      exact hdim.symm.le.trans (Submodule.finrank_mono hle)
    have hquad := D.conductor_quadric_bound ch (by omega)
    have hU2_le : finrank F (D.U2Zsub ch) ≤ finrank F (D.UVsub ch) :=
      Submodule.finrank_mono (D.U2Zsub_le_UVsub ch)
    have h2 : (ch.n - 1) * (ch.n - 2) ≤ 2 * ch.defect := by
      have htri : ch.n * (ch.n + 1) = 2 * (ch.n * (ch.n + 1) / 2) := by
        have heven : Even (ch.n * (ch.n + 1)) := Nat.even_mul_succ_self ch.n
        obtain ⟨q, hq⟩ := heven; omega
      have hstep : 2 * (ch.n * (ch.n + 1) / 2) + 2 * (ch.m - ch.n + 1) ≤
          2 * (ch.m + ch.n - 1) + 2 * ch.defect + 2 := by omega
      rw [← htri] at hstep
      have hexp : (ch.n - 1) * (ch.n - 2) + 4 * ch.n = ch.n * (ch.n + 1) + 2 := by
        have hn1 : 1 ≤ ch.n := by omega
        have hn2 : 2 ≤ ch.n := by omega
        zify [hn1, hn2]; ring
      omega
    exact ⟨hz_ge, h2⟩
  -- **Part 3 (`n = m`, `0 < w_ord`, `defect + w_ord < m - 1`)**:
  have hpart3 : ch.n = ch.m → 0 < ch.w_ord → ch.defect + ch.w_ord < ch.m - 1 →
      1 ≤ finrank F (D.Zsub ch) ∧ ch.n * (ch.n + 1) / 2 ≤ finrank F (D.UVsub ch) + ch.defect := by
    intro hnm_eq _ hdef_ord
    have hrho_m : D.rhoMax ch = ch.m - 1 := by omega
    let ι0 : Fin ch.n ↪ Fin ch.m := ⟨fun r => ⟨r.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hI0_univ : Finset.univ.image ι0 = Finset.univ := by
      ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨⟨j.1, by omega⟩, Fin.ext rfl⟩
    have hVI0_eq : Submodule.span F (Set.range fun r : Fin ch.n => vDual (ι0 r)) = D.Vsub ch := by
      rw [← hvD_span]; congr 1; ext v; simp only [Set.mem_range]
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨ι0 r, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨⟨j.1, by omega⟩, rfl⟩
    obtain ⟨hDual, P, hhD_mem, hhD_eval, _, _, hP_bij, hP_rel⟩ :=
      gluing_P_iso D ch hnm hrho pos vDual hpos_sU hvD_mem hvD_eval ι0
    let idx0 : Fin ch.n := ⟨0, by omega⟩
    let h := hDual idx0
    let v_h := vDual (ι0 idx0)
    let P_h := P idx0
    have hh_mem : h ∈ D.Usub ch := hhD_mem idx0
    have hh_ne : h ≠ 0 := fun h0 => by have := hhD_eval idx0 idx0; simp [h, h0] at this
    -- Key claim: at EVERY `s' ∈ sU`, `(P_h g).1 s'` is a fixed multiple of `g.1 s'`!
    have hpt_prop : ∀ s' ∈ D.sU ch, ∃ d : F, ∀ g : D.Usub ch, (P_h g).1 s' = d * g.1 s' := by
      intro s' hs'
      by_cases hhs' : h s' ≠ 0
      · refine ⟨v_h s' / h s', fun g => ?_⟩
        have hrel := congrFun (hP_rel idx0 g) s'
        simp only [Pi.mul_apply] at hrel
        apply mul_left_cancel₀ hhs'
        calc h s' * (P_h g).1 s' = g.1 s' * v_h s' := hrel
          _ = h s' * (v_h s' / h s' * g.1 s') := by field_simp [hhs']
      · push Not at hhs'
        by_contra hno
        -- Since `s' ∈ sU`, `∃ g₁ ∈ Usub, g₁ s' ≠ 0`, whence `∃ g₀ ∈ Usub, g₀ s' = 0 ∧ (P_h g₀).1 s' ≠ 0`!
        have hex_g0 : ∃ g₀ : D.Usub ch, g₀.1 s' = 0 ∧ (P_h g₀).1 s' ≠ 0 := by
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hs').2
          let g₁ : D.Usub ch := ⟨D.uVec ch i, Submodule.subset_span ⟨i, rfl⟩⟩
          let d₀ : F := (P_h g₁).1 s' / g₁.1 s'
          have hex_g2 : ∃ g₂ : D.Usub ch, (P_h g₂).1 s' ≠ d₀ * g₂.1 s' := by
            by_contra hall; push Not at hall; exact hno ⟨d₀, hall⟩
          obtain ⟨g₂, hg₂⟩ := hex_g2
          refine ⟨g₂ - (g₂.1 s' / g₁.1 s') • g₁, ?_, ?_⟩
          · change g₂.1 s' - (g₂.1 s' / g₁.1 s') * g₁.1 s' = 0
            rw [div_mul_cancel₀ _ hi, sub_self]
          · rw [map_sub, map_smul]
            change (P_h g₂).1 s' - (g₂.1 s' / g₁.1 s') * (P_h g₁).1 s' ≠ 0
            intro h0
            apply hg₂
            have h1 := sub_eq_zero.mp h0
            rw [h1]; dsimp only [d₀]; field_simp [hi]
        obtain ⟨g₀, hg₀_zero, hg₀_Pnz⟩ := hex_g0
        -- `v_h s' = 0` because `0 = h s' * (P_h L) s' = L s' * v_h s'` and `L s' ≠ 0`!
        have hvh_s' : v_h s' = 0 := by
          have hrel := congrFun (hP_rel idx0 ⟨L, hL_mem⟩) s'
          change h s' * (P_h ⟨L, hL_mem⟩).1 s' = L s' * v_h s' at hrel
          rw [hhs', zero_mul] at hrel
          exact (mul_eq_zero.mp hrel.symm).resolve_left (hL_nz s' hs')
        -- Pick `t₀ ≠ 0` with `vDual t₀ s' ≠ 0` (exists since `(P_h g₀).1 s' ≠ 0` and `vDual 0 s' = 0`)!
        have hex_t0 : ∃ t₀ : Fin ch.m, t₀ ≠ ι0 idx0 ∧ vDual t₀ s' ≠ 0 := by
          have hmemV : (P_h g₀).1 ∈ Submodule.span F (Set.range vDual) := by
            rw [hvD_span]
            have hle : Submodule.span F (Set.range fun r : Fin ch.n => vDual (ι0 r)) ≤ D.Vsub ch := by
              rw [hVI0_eq]
            exact hle (P_h g₀).2
          rw [Submodule.mem_span_range_iff_exists_fun] at hmemV
          obtain ⟨α, hα⟩ := hmemV
          by_contra hall; push Not at hall
          apply hg₀_Pnz
          rw [← hα, Finset.sum_apply]
          apply Finset.sum_eq_zero; intro j _
          by_cases hj : j = ι0 idx0
          · subst hj; change α (ι0 idx0) * v_h s' = 0; rw [hvh_s', mul_zero]
          · simp [hall j hj]
        obtain ⟨t₀, ht₀_ne0, hvt₀_nz⟩ := hex_t0
        -- Build exchanged basis `pos'`, `vDual'` with `pos' t₀ = s'` and `vDual' 0 = v_h`!
        let pos' : Fin ch.m → D.Idx := fun j => if j = t₀ then s' else pos j
        have hpos'_sU : ∀ j, pos' j ∈ D.sU ch := fun j => by
          dsimp only [pos']; split_ifs; exact hs'; exact hpos_sU j
        let vDual' : Fin ch.m → D.Idx → F := fun j =>
          if j = t₀ then (vDual t₀ s')⁻¹ • vDual t₀
          else vDual j - (vDual j s' / vDual t₀ s') • vDual t₀
        have hvD'_mem : ∀ j, vDual' j ∈ D.Vsub ch := fun j => by
          dsimp only [vDual']; split_ifs
          · exact Submodule.smul_mem _ _ (hvD_mem t₀)
          · exact Submodule.sub_mem _ (hvD_mem j) (Submodule.smul_mem _ _ (hvD_mem t₀))
        have hvD'_eval : ∀ j t, vDual' j (pos' t) = if t = j then 1 else 0 := by
          intro j t
          dsimp only [vDual', pos']
          by_cases hj : j = t₀ <;> by_cases ht : t = t₀
          · subst hj ht; simp [inv_mul_cancel₀ hvt₀_nz]
          · subst hj; simp [ht, hvD_eval j t]
          · subst ht; simp [hj, Ne.symm hj, div_mul_cancel₀ _ hvt₀_nz]
          · simp [hj, ht, hvD_eval j t, hvD_eval t₀ t]
        have hvD'_0 : vDual' (ι0 idx0) = v_h := by
          simp only [vDual', ht₀_ne0.symm, ↓reduceIte, hvh_s', zero_div, zero_smul, sub_zero, v_h]
        have hh_pos' : ∀ t : Fin ch.m, h (pos' t) = if t = ι0 idx0 then 1 else 0 := by
          intro t; dsimp only [pos']
          by_cases ht : t = t₀
          · subst ht; simp [hhs', ht₀_ne0]
          · simp only [ht, ↓reduceIte]
            have h1 := hhD_eval idx0 ⟨t.1, by omega⟩
            have heq_t : ι0 ⟨t.1, by omega⟩ = t := Fin.ext rfl
            rw [heq_t] at h1
            change hDual idx0 (pos t) = _
            rw [h1]
            by_cases ht0 : t = ι0 idx0
            · have hfin : (⟨t.1, by omega⟩ : Fin ch.n) = idx0 :=
                Fin.ext (congrArg (fun z : Fin ch.m => z.1) ht0)
              rw [ite_eq_left hfin, ite_eq_left ht0]
            · have hfin : (⟨t.1, by omega⟩ : Fin ch.n) ≠ idx0 :=
                fun h' => ht0 (Fin.ext (congrArg (fun z : Fin ch.n => z.1) h'))
              rw [ite_eq_right hfin, ite_eq_right ht0]
        -- Apply `gluing_P_iso` to `(pos', vDual', ι0)`!
        obtain ⟨hDual', P', hhD'_mem, hhD'_eval, _, _, hP'_bij, hP'_rel⟩ :=
          gluing_P_iso D ch hnm hrho pos' vDual' hpos'_sU hvD'_mem hvD'_eval ι0
        let t₀_n : Fin ch.n := ⟨t₀.1, by omega⟩
        have ht₀_n_eq : ι0 t₀_n = t₀ := Fin.ext rfl
        have ht₀_n_ne0 : t₀_n ≠ idx0 := fun h' => ht₀_ne0 (by rw [← ht₀_n_eq, h'])
        let k₀ := hDual' t₀_n
        let v_k := vDual' t₀
        let P_k := P' t₀_n
        have hk₀_mem : k₀ ∈ D.Usub ch := hhD'_mem t₀_n
        have hk₀_s' : k₀ s' = 1 := by
          have := hhD'_eval t₀_n t₀_n; simpa [k₀, pos', ht₀_n_eq] using this
        have hk₀_pos' : ∀ t : Fin ch.m, k₀ (pos' t) = if t = t₀ then 1 else 0 := by
          intro t
          have h1 := hhD'_eval t₀_n ⟨t.1, by omega⟩
          have heq_t : ι0 ⟨t.1, by omega⟩ = t := Fin.ext rfl
          rw [heq_t] at h1
          change hDual' t₀_n (pos' t) = _
          rw [h1]
          by_cases ht : t = t₀
          · have hfin : (⟨t.1, by omega⟩ : Fin ch.n) = t₀_n :=
              Fin.ext (congrArg (fun z : Fin ch.m => z.1) ht)
            rw [ite_eq_left hfin, ite_eq_left ht]
          · have hfin : (⟨t.1, by omega⟩ : Fin ch.n) ≠ t₀_n :=
              fun h' => ht (Fin.ext (congrArg (fun z : Fin ch.n => z.1) h'))
            rw [ite_eq_right hfin, ite_eq_right ht]
        have hPk_rel : ∀ g : D.Usub ch, k₀ * (P_k g).1 = g.1 * v_k := fun g => by
          simpa [k₀, v_k, P_k, ht₀_n_eq] using hP'_rel t₀_n g
        -- Build Zariski-open `O_g` where `g (pos' t) ≠ 0` (`t ≠ 0`) AND `dim (h V ⊔ g V) = 2m - 1`!
        let O_g : Set (Fin ch.n → F) :=
          { c : Fin ch.n → F |
            (∀ t : Fin ch.m, t ≠ ι0 idx0 → (∑ i : Fin ch.n, c i • D.uVec ch i) (pos' t) ≠ 0) ∧
            finrank F ((D.Vsub ch).map (diagMul h) ⊔
              (D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c i • D.uVec ch i)) :
                Submodule F (D.Idx → F)) = 2 * ch.m - 1 }
        have hO_g_open : ZariskiOpen O_g := by
          have hZ1 : ZariskiOpen { c : Fin ch.n → F |
              ∀ t ∈ Finset.univ.erase (ι0 idx0), (∑ i : Fin ch.n, c i • D.uVec ch i) (pos' t) ≠ 0 } := by
            have heq : { c : Fin ch.n → F | ∀ t ∈ Finset.univ.erase (ι0 idx0),
                (∑ i : Fin ch.n, c i • D.uVec ch i) (pos' t) ≠ 0 } =
                ⋂ t ∈ Finset.univ.erase (ι0 idx0),
                  { c : Fin ch.n → F | ∑ i : Fin ch.n, c i * D.uVec ch i (pos' t) ≠ 0 } := by
              ext c; simp [Finset.sum_apply, smul_eq_mul]
            rw [heq]
            apply ZariskiOpen.iInter_finset; intro t _
            obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp (hpos'_sU t)).2
            exact ZariskiOpen.of_linear_ne_zero (fun h0 => hi₀ (congrFun h0 i₀))
          -- Matrix `M_h(c)` for `h V ⊔ u(c) V`:
          let Mh : Matrix D.Idx (Fin ch.m ⊕ Fin ch.m) (MvPolynomial (Fin ch.n) F) := fun s'' col =>
            match col with
            | Sum.inl j => MvPolynomial.C (h s'' * D.vVec ch j s'')
            | Sum.inr j => ∑ i : Fin ch.n, MvPolynomial.C (D.uVec ch i s'' * D.vVec ch j s'') *
                MvPolynomial.X i
          have hMh_range : ∀ c : Fin ch.n → F,
              LinearMap.range (Mh.map (MvPolynomial.eval c)).mulVecLin =
                (D.Vsub ch).map (diagMul h) ⊔
                (D.Vsub ch).map (diagMul (∑ i : Fin ch.n, c i • D.uVec ch i)) := by
            intro c
            apply le_antisymm
            · rintro _ ⟨x, rfl⟩
              have hsplit : (Mh.map (MvPolynomial.eval c)).mulVec x =
                  h * (∑ j : Fin ch.m, x (Sum.inl j) • D.vVec ch j) +
                  (∑ i : Fin ch.n, c i • D.uVec ch i) * (∑ j : Fin ch.m, x (Sum.inr j) • D.vVec ch j) := by
                funext s''
                simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply]
                dsimp only [Mh]
                simp only [MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X, Pi.add_apply,
                  Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
                  Finset.sum_mul]
                congr 1
                · apply Finset.sum_congr rfl; intro j _; ring
                · apply Finset.sum_congr rfl; intro j _
                  apply Finset.sum_congr rfl; intro i _; ring
              change (Mh.map (MvPolynomial.eval c)).mulVec x ∈ _
              rw [hsplit]
              exact Submodule.add_mem_sup
                ⟨_, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), rfl⟩
                ⟨_, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), rfl⟩
            · refine sup_le ?_ ?_
              · rintro _ ⟨v, hv, rfl⟩
                have hv' : v ∈ Submodule.span F (Set.range (D.vVec ch)) := hv
                rw [Submodule.mem_span_range_iff_exists_fun] at hv'
                obtain ⟨α, rfl⟩ := hv'
                refine ⟨Sum.elim α 0, ?_⟩
                funext s''
                change (Mh.map (MvPolynomial.eval c)).mulVec (Sum.elim α 0) s'' = _
                simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
                  Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
                dsimp only [Mh]
                simp only [MvPolynomial.eval_C, diagMul_apply, Finset.sum_apply, Pi.smul_apply,
                  smul_eq_mul, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _; ring
              · rintro _ ⟨v, hv, rfl⟩
                have hv' : v ∈ Submodule.span F (Set.range (D.vVec ch)) := hv
                rw [Submodule.mem_span_range_iff_exists_fun] at hv'
                obtain ⟨β, rfl⟩ := hv'
                refine ⟨Sum.elim 0 β, ?_⟩
                funext s''
                change (Mh.map (MvPolynomial.eval c)).mulVec (Sum.elim 0 β) s'' = _
                simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
                  Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
                dsimp only [Mh]
                simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
                  diagMul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
                  Finset.sum_mul]
                apply Finset.sum_congr rfl; intro j _
                apply Finset.sum_congr rfl; intro i _; ring
          -- Witness `c_L`: `dim (h V ⊔ L V) ≥ m + (m - 1) = 2m - 1`!
          have hcL_rk : 2 * ch.m - 1 ≤ finrank F (LinearMap.range (Mh.map (MvPolynomial.eval c_L)).mulVecLin) := by
            rw [hMh_range c_L]
            let W : Submodule F (D.Idx → F) := (D.Vsub ch).map (diagMul h) ⊔ (D.Vsub ch).map (diagMul L)
            let evW : W →ₗ[F] (Finset.univ.erase (ι0 idx0) → F) :=
              { toFun := fun w t => w.1 (pos' t.1)
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            have hevW_surj : Function.Surjective evW := fun y => by
              let v : D.Idx → F := ∑ t : Finset.univ.erase (ι0 idx0),
                (y t / L (pos' t.1)) • vDual' t.1
              refine ⟨⟨L * v, Submodule.mem_sup_right
                ⟨v, Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hvD'_mem t.1), rfl⟩⟩, ?_⟩
              funext t
              simp only [evW, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, v,
                Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_eq_single t]
              · rw [hvD'_eval t.1 t.1, ite_eq_left rfl, mul_one]
                exact mul_div_cancel₀ (y t) (hL_nz (pos' t.1) (hpos'_sU t.1))
              · intro t' _ ht'
                rw [hvD'_eval t'.1 t.1, ite_eq_right (fun heq => ht' (Subtype.ext heq.symm)), mul_zero]
              · intro hnot; exact (hnot (Finset.mem_univ t)).elim
            have hker_ge : ch.m ≤ finrank F (LinearMap.ker evW) := by
              let emb : D.Vsub ch →ₗ[F] LinearMap.ker evW :=
                { toFun := fun v => ⟨⟨h * v.1, Submodule.mem_sup_left ⟨v.1, v.2, rfl⟩⟩, by
                    rw [LinearMap.mem_ker]; funext t
                    change h (pos' t.1) * v.1 (pos' t.1) = 0
                    rw [hh_pos' t.1, ite_eq_right (Finset.mem_erase.mp t.2).1, zero_mul]⟩
                  map_add' := fun _ _ => Subtype.ext (Subtype.ext (mul_add h _ _))
                  map_smul' := fun c _ => Subtype.ext (Subtype.ext (by funext s''; simp [mul_left_comm])) }
              have hemb_inj : Function.Injective emb := fun v₁ v₂ heq => by
                apply Subtype.ext; by_contra hne
                exact D.mul_ne_zero_of_mem_U_V ch hh_mem hh_ne (Submodule.sub_mem _ v₁.2 v₂.2)
                  (sub_ne_zero.mpr hne) (by rw [mul_sub]; exact sub_eq_zero.mpr (congrArg (fun z => z.1.1) heq))
              have h1 := (LinearEquiv.ofInjective emb hemb_inj).finrank_eq
              have h2 := Submodule.finrank_le (LinearMap.range emb)
              rw [D.finrank_Vsub ch] at h1
              exact h1.le.trans h2
            have hrn := evW.finrank_range_add_finrank_ker
            rw [LinearMap.range_eq_top.mpr hevW_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
              Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin] at hrn
            change 2 * ch.m - 1 ≤ finrank F W
            omega
          have hZ2 := ZariskiOpen.of_matrix_rank_ge Mh (2 * ch.m - 1) ⟨c_L, hcL_rk⟩
          apply (hZ1.inter hZ2).mono
          intro c ⟨h1, h2⟩
          refine ⟨fun t ht => h1 t (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩), ?_⟩
          change 2 * ch.m - 1 ≤ finrank F (LinearMap.range (Mh.map (MvPolynomial.eval c)).mulVecLin) at h2
          rw [hMh_range c] at h2
          have hle := (D.rhoMax_spec ch).2 h hh_mem (∑ i : Fin ch.n, c i • D.uVec ch i)
            (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
          omega
        -- On `O_g`, Cramer perturbation gives `g s' • (k₀ * P_h g) + (P_h g) s' • (g * v_k) ∈ h V`!
        let hVsub : Submodule F (D.Idx → F) := (D.Vsub ch).map (diagMul h)
        have hOg_cleared : ∀ c : Fin ch.n → F, c ∈ O_g →
            let g : D.Usub ch := ⟨∑ i : Fin ch.n, c i • D.uVec ch i,
              Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
            g.1 s' • (k₀ * (P_h g).1) + (P_h g).1 s' • (g.1 * v_k) ∈ hVsub := by
          intro c ⟨hcnz, hcdim⟩ g
          have hg_ne : g.1 ≠ 0 := fun h0 =>
            hcnz t₀ ht₀_ne0 (by change g.1 (pos' t₀) = 0; rw [h0]; rfl)
          have hPg_ne : (P_h g).1 ≠ 0 := by
            intro h0
            have hg0' : g = 0 := (hP_bij idx0).1 (by
              apply Subtype.ext; exact h0.trans (congrArg Subtype.val (map_zero P_h)).symm)
            exact hg_ne (congrArg Subtype.val hg0')
          have hPg_memV : (P_h g).1 ∈ D.Vsub ch := by rw [← hVI0_eq]; exact (P_h g).2
          have hpert := D.poly_perturbation_in_span ch hrho_m hh_mem hk₀_mem g.2 hcdim
            hPg_memV hPg_ne (hvD_mem (ι0 idx0)) (hP_rel idx0 g)
          rw [Submodule.mem_sup] at hpert
          obtain ⟨_, ⟨a₁, ha₁V, rfl⟩, _, ⟨b₁, hb₁V, rfl⟩, hpert_eq⟩ := hpert
          -- Expand `b₁` in the basis `vDual'`!
          have hvD'_li : LinearIndependent F vDual' := by
            rw [Fintype.linearIndependent_iff]; intro α hα t
            have h0 : (∑ j : Fin ch.m, α j • vDual' j) (pos' t) = 0 := by rw [hα]; rfl
            rw [Finset.sum_apply, Finset.sum_eq_single t] at h0
            · simpa [hvD'_eval t t] using h0
            · intro j _ hj; simp [hvD'_eval j t, Ne.symm hj]
            · intro hnot; exact (hnot (Finset.mem_univ t)).elim
          have hvD'_span : Submodule.span F (Set.range vDual') = D.Vsub ch := by
            apply Submodule.eq_of_le_of_finrank_eq
            · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hvD'_mem j
            · rw [finrank_span_eq_card hvD'_li, Fintype.card_fin, D.finrank_Vsub ch]
          have hb₁V' : b₁ ∈ Submodule.span F (Set.range vDual') := by rwa [hvD'_span]
          rw [Submodule.mem_span_range_iff_exists_fun] at hb₁V'
          obtain ⟨β, rfl⟩ := hb₁V'
          -- Evaluate `h * a₁ + g * b₁ = k₀ * P_h g` at `pos' t` for `t ≠ 0`!
          have hβ_eval : ∀ t : Fin ch.m, t ≠ ι0 idx0 →
              g.1 (pos' t) * β t = (if t = t₀ then (P_h g).1 s' else 0) := by
            intro t ht0
            have h1 := congrFun hpert_eq (pos' t)
            have hval : (∑ j : Fin ch.m, β j • vDual' j) (pos' t) = β t := by
              rw [Finset.sum_apply, Finset.sum_eq_single t]
              · simp [hvD'_eval t t]
              · intro j _ hj; simp [hvD'_eval j t, Ne.symm hj]
              · intro hnot; exact (hnot (Finset.mem_univ t)).elim
            simp only [Pi.add_apply, diagMul_apply, Pi.mul_apply, hh_pos' t, ite_eq_right ht0,
              zero_mul, zero_add, hval, hk₀_pos' t] at h1
            by_cases htt : t = t₀
            · subst htt; simpa [pos'] using h1
            · simpa [htt] using h1
          have hβ_zero : ∀ t : Fin ch.m, t ≠ ι0 idx0 → t ≠ t₀ → β t = 0 := fun t ht0 htt => by
            have h1 := hβ_eval t ht0; simp only [htt, ↓reduceIte] at h1
            exact (mul_eq_zero.mp h1).resolve_left (hcnz t ht0)
          have hβ_t0 : g.1 s' * β t₀ = (P_h g).1 s' := by
            have h1 := hβ_eval t₀ ht₀_ne0; simpa [pos'] using h1
          have hb₁_split : (∑ j : Fin ch.m, β j • vDual' j) =
              β (ι0 idx0) • v_h + β t₀ • v_k := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (ι0 idx0))]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ht₀_ne0, Finset.mem_univ t₀⟩)]
            have hrest : ∑ j ∈ (Finset.univ.erase (ι0 idx0)).erase t₀, β j • vDual' j = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have hjt0 := (Finset.mem_erase.mp hj).1
                have hj0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                rw [hβ_zero j hj0 hjt0, zero_smul]
            rw [hrest, add_zero, hvD'_0]
          -- Substitute back and clear `g.1 s'`!
          have hcomb_eq : g.1 s' • (k₀ * (P_h g).1) + (P_h g).1 s' • (g.1 * v_k) =
              h * (g.1 s' • a₁ + (g.1 s' * β (ι0 idx0)) • (P_h g).1) := by
            rw [← hpert_eq, hb₁_split]
            have hgv : g.1 * v_h = h * (P_h g).1 := (hP_rel idx0 g).symm
            funext s''
            have hgv_s := congrFun hgv s''
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, diagMul_apply, Pi.mul_apply,
              ← hβ_t0] at hgv_s ⊢
            have hcancel : g.1 s' * (g.1 s'' * (β t₀ * v_k s'')) + g.1 s' * β t₀ * (g.1 s'' * v_k s'') = 0 := by
              have heq : g.1 s' * β t₀ * (g.1 s'' * v_k s'') = g.1 s' * (g.1 s'' * (β t₀ * v_k s'')) := by ring
              rw [heq]; exact char2_add_self (F := F) _
            calc g.1 s' * (h s'' * a₁ s'' + g.1 s'' * (β (ι0 idx0) * v_h s'' + β t₀ * v_k s'')) +
                  g.1 s' * β t₀ * (g.1 s'' * v_k s'')
                = (g.1 s' * (g.1 s'' * (β t₀ * v_k s'')) + g.1 s' * β t₀ * (g.1 s'' * v_k s'')) +
                  h s'' * (g.1 s' * a₁ s'') + g.1 s' * β (ι0 idx0) * (g.1 s'' * v_h s'') := by ring
              _ = h s'' * (g.1 s' * a₁ s'') + g.1 s' * β (ι0 idx0) * (h s'' * (P_h g).1 s'') := by
                rw [hcancel, zero_add, hgv_s]
              _ = h s'' * (g.1 s' * a₁ s'' + g.1 s' * β (ι0 idx0) * (P_h g).1 s'') := by ring
          rw [hcomb_eq]
          exact ⟨_, Submodule.add_mem _ (Submodule.smul_mem _ _ ha₁V)
            (Submodule.smul_mem _ _ hPg_memV), rfl⟩
        -- Extend `hOg_cleared` to ALL `g ∈ Usub` via `ZariskiOpen.poly_eq_zero` + `orthE`!
        have hall_cleared : ∀ g : D.Usub ch,
            g.1 s' • (k₀ * (P_h g).1) + (P_h g).1 s' • (g.1 * v_k) ∈ hVsub := by
          -- Every `φ ∈ orthE hVsub` kills the quadratic expression on `O_g`, hence everywhere!
          have hall_orth : ∀ φ ∈ orthE hVsub, ∀ g : D.Usub ch,
              dotE (g.1 s' • (k₀ * (P_h g).1) + (P_h g).1 s' • (g.1 * v_k)) φ = 0 := by
            intro φ hφ g
            let ui : Fin ch.n → D.Usub ch := fun i => ⟨D.uVec ch i, Submodule.subset_span ⟨i, rfl⟩⟩
            let Q : MvPolynomial (Fin ch.n) F :=
              ∑ i : Fin ch.n, ∑ j : Fin ch.n,
                MvPolynomial.C (dotE ((ui i).1 s' • (k₀ * (P_h (ui j)).1) +
                  (P_h (ui i)).1 s' • ((ui j).1 * v_k)) φ) *
                (MvPolynomial.X i * MvPolynomial.X j)
            have hQ_eval : ∀ c : Fin ch.n → F,
                MvPolynomial.eval c Q =
                  dotE ((∑ i, c i • (ui i).1) s' • (k₀ * (P_h (∑ j, c j • ui j)).1) +
                    (P_h (∑ i, c i • ui i)).1 s' • ((∑ j, c j • (ui j).1) * v_k)) φ := by
              intro c
              have hPsum : ∀ d : Fin ch.n → F, (P_h (∑ i, d i • ui i)).1 = ∑ i, d i • (P_h (ui i)).1 := fun d => by
                rw [map_sum]; simp [map_smul]
              rw [hPsum c]
              simp only [Q, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
                dotE, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Finset.sum_apply,
                Finset.sum_mul, Finset.mul_sum]
              conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro s'' _
              simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
              congr 1
              · rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro i _
                apply Finset.sum_congr rfl; intro j _; ring
              · rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro i _
                apply Finset.sum_congr rfl; intro j _; ring
            have hQ0 : Q = 0 := hO_g_open.poly_eq_zero (fun c hc => by
              rw [hQ_eval c]
              have hmem := hOg_cleared c hc
              have hval : (∑ i : Fin ch.n, c i • ui i) =
                  ⟨∑ i : Fin ch.n, c i • D.uVec ch i,
                    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ := by
                apply Subtype.ext; simp [ui]
              rw [hval]
              exact hφ _ hmem)
            have hg' : g.1 ∈ Submodule.span F (Set.range (D.uVec ch)) := g.2
            rw [Submodule.mem_span_range_iff_exists_fun] at hg'
            obtain ⟨c, hc⟩ := hg'
            have hg_eq : g = ∑ i : Fin ch.n, c i • ui i := by
              apply Subtype.ext; simp [ui, hc]
            have h0 := hQ_eval c
            have hval : (∑ i : Fin ch.n, c i • (ui i).1) = g.1 := hc
            rw [hQ0, map_zero, ← hg_eq, hval] at h0
            exact h0.symm
          -- `orthE (orthE hVsub) = hVsub`!
          have hdouble : orthE (orthE hVsub) = hVsub := by
            have hle : hVsub ≤ orthE (orthE hVsub) := fun w hw φ hφ => by
              rw [dotE_comm]; exact hφ w hw
            have h1 := finrank_add_finrank_orthE hVsub
            have h2 := finrank_add_finrank_orthE (orthE hVsub)
            exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
          intro g
          rw [← hdouble]
          intro φ hφ
          rw [dotE_comm]
          exact hall_orth φ hφ g
        -- Apply `hyperplane_loss` modulo `hVsub`!
        let lMap : D.Usub ch →ₗ[F] F :=
          { toFun := fun g => g.1 s', map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        let uMap : D.Usub ch →ₗ[F] F :=
          { toFun := fun g => (P_h g).1 s'
            map_add' := fun g₁ g₂ => by simp [map_add]
            map_smul' := fun c g => by simp [map_smul] }
        let fMap : D.Usub ch →ₗ[F] ((D.Idx → F) ⧸ hVsub) :=
          { toFun := fun g => hVsub.mkQ (k₀ * (P_h g).1)
            map_add' := fun g₁ g₂ => by simp [map_add, mul_add]
            map_smul' := fun c g => by
              rw [← map_smul]; congr 1; funext s''; simp [map_smul, mul_left_comm] }
        let gMap : D.Usub ch →ₗ[F] ((D.Idx → F) ⧸ hVsub) :=
          { toFun := fun g => hVsub.mkQ (g.1 * v_k)
            map_add' := fun g₁ g₂ => by simp [add_mul, map_add]
            map_smul' := fun c g => by
              rw [← map_smul]; congr 1; funext s''; simp [mul_assoc] }
        have hloss := hyperplane_loss lMap uMap fMap gMap
          (fun g => by
            have h0 : hVsub.mkQ (g.1 s' • (k₀ * (P_h g).1) + (P_h g).1 s' • (g.1 * v_k)) = 0 :=
              (Submodule.Quotient.mk_eq_zero hVsub).mpr (hall_cleared g)
            rw [map_add, map_smul, map_smul] at h0
            exact char2_eq_of_add_eq_zero (F := F) h0)
          ⟨g₀, hg₀_zero, hg₀_Pnz⟩
        -- Deduce `finrank F (h V ⊔ k₀ V) = m + 1`!
        have hkV_eq_Uvk : (D.Vsub ch).map (diagMul k₀) =
            ⨆ i : Fin ch.n, (Submodule.span F {v_k}).map (diagMul (D.uVec ch i)) := by
          let St0 : Finset (Fin ch.m) := Finset.univ.erase t₀
          have hSt0_card : St0.card = ch.n - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ, Fintype.card_fin]
            omega
          have hk₀_ne : k₀ ≠ 0 := fun h0 => one_ne_zero (by rw [← hk₀_s', h0]; rfl)
          have hEq := gluing_hV_eq_UVSbar D ch hnm hrho pos' vDual' hpos'_sU hvD'_mem hvD'_eval St0 hSt0_card hk₀_mem hk₀_ne
            (fun j hj => by rw [hk₀_pos' j, ite_eq_right (Finset.mem_erase.mp hj).1])
          rw [hEq]
          have hspan_eq : Submodule.span F (Set.range fun j : {j : Fin ch.m // j ∉ St0} => vDual' j.1) =
              Submodule.span F {v_k} := by
            congr 1; ext v; simp only [Set.mem_range, Set.mem_singleton_iff]
            constructor
            · rintro ⟨⟨j, hj⟩, rfl⟩
              have hj_eq : j = t₀ := by simpa [St0] using hj
              subst hj_eq; rfl
            · rintro rfl; exact ⟨⟨t₀, Finset.notMem_erase t₀ _⟩, rfl⟩
          rw [hspan_eq]
        have hpen_le_line : hVsub ⊔ (D.Vsub ch).map (diagMul k₀) ≤ hVsub ⊔ Submodule.span F {k₀ * v_k} := by
          refine sup_le le_sup_left ?_
          rw [hkV_eq_Uvk]
          apply iSup_le; intro i
          rintro _ ⟨w, hw, rfl⟩
          have hw' : w ∈ Submodule.span F {v_k} := hw
          rw [Submodule.mem_span_singleton] at hw'
          obtain ⟨α, rfl⟩ := hw'
          have hsm : diagMul (D.uVec ch i) (α • v_k) = α • (D.uVec ch i * v_k) := by
            funext s''; simp [mul_left_comm]
          rw [hsm]
          apply Submodule.smul_mem
          let gi : D.Usub ch := ⟨D.uVec ch i, Submodule.subset_span ⟨i, rfl⟩⟩
          let g' : D.Usub ch := gi - (gi.1 s') • ⟨k₀, hk₀_mem⟩
          have hg'_zero : lMap g' = 0 := by
            change gi.1 s' - gi.1 s' * k₀ s' = 0; rw [hk₀_s', mul_one, sub_self]
          have hg'_in_hV : g'.1 * v_k ∈ hVsub :=
            (Submodule.Quotient.mk_eq_zero hVsub).mp (hloss g' hg'_zero)
          have hdecomp : D.uVec ch i * v_k = g'.1 * v_k + gi.1 s' • (k₀ * v_k) := by
            funext s''; change gi.1 s'' * v_k s'' = (gi.1 s'' - gi.1 s' * k₀ s'') * v_k s'' + gi.1 s' * (k₀ s'' * v_k s'')
            ring
          rw [hdecomp]
          exact Submodule.add_mem_sup hg'_in_hV (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        have hhV_dim : finrank F hVsub = ch.m := by
          have hinj : Function.Injective ((diagMul h).domRestrict (D.Vsub ch)) := fun v₁ v₂ heq => by
            apply Subtype.ext; by_contra hne
            exact D.mul_ne_zero_of_mem_U_V ch hh_mem hh_ne (Submodule.sub_mem _ v₁.2 v₂.2)
              (sub_ne_zero.mpr hne) (by change diagMul h (v₁.1 - v₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr heq)
          have hrn := ((diagMul h).domRestrict (D.Vsub ch)).finrank_range_add_finrank_ker
          have hr : LinearMap.range ((diagMul h).domRestrict (D.Vsub ch)) = hVsub := by ext y; simp [hVsub, Submodule.mem_map]
          rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Vsub ch] at hrn
          exact hrn
        have hdim_pen : finrank F (hVsub ⊔ (D.Vsub ch).map (diagMul k₀) : Submodule F (D.Idx → F)) = ch.m + 1 := by
          have hle1 : finrank F (hVsub ⊔ (D.Vsub ch).map (diagMul k₀) : Submodule F (D.Idx → F)) ≤ ch.m + 1 := by
            have h1 := Submodule.finrank_mono hpen_le_line
            have h2 := finrank_sup_le hVsub (Submodule.span F {k₀ * v_k})
            have h3 : finrank F (Submodule.span F {k₀ * v_k} : Submodule F (D.Idx → F)) ≤ 1 := by
              by_cases h0 : k₀ * v_k = 0
              · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
              · rw [finrank_span_singleton h0]
            omega
          have hstrict : hVsub < hVsub ⊔ (D.Vsub ch).map (diagMul k₀) := by
            refine lt_of_le_of_ne le_sup_left ?_
            intro heq
            have hmem : k₀ * v_k ∈ hVsub := by
              rw [heq]; exact Submodule.mem_sup_right ⟨v_k, hvD'_mem t₀, rfl⟩
            obtain ⟨v, _, hv_eq⟩ := hmem
            have h1 := congrFun hv_eq s'
            have hvk_s' : v_k s' = 1 := by have := hvD'_eval t₀ t₀; simpa [v_k, pos'] using this
            simp only [diagMul_apply, Pi.mul_apply, hhs', zero_mul, hk₀_s', hvk_s', mul_one] at h1
            exact zero_ne_one h1
          have hlt_dim := Submodule.finrank_lt_finrank_of_lt hstrict
          omega
        -- Apply `hGlue_pair` to `(h, P_h)` and `(k₀, P_k)` (`I = univ`, so `j ∉ I` is vacuous!)!
        have hhk_li : ∀ α β : F, α • h + β • k₀ = 0 → α = 0 ∧ β = 0 := by
          intro α β hlin
          have h0 := congrFun hlin (pos' (ι0 idx0))
          have h1 := congrFun hlin s'
          have hk0 : k₀ (pos' (ι0 idx0)) = 0 := by rw [hk₀_pos', ite_eq_right ht₀_ne0.symm]
          have hh0' : h (pos' (ι0 idx0)) = 1 := by rw [hh_pos', ite_eq_left rfl]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hh0', hk0, hhs',
            hk₀_s', mul_one, mul_zero, add_zero, zero_add] at h0 h1
          exact ⟨h0, h1⟩
        have hVI'_eq : Submodule.span F (Set.range fun r : Fin ch.n => vDual' (ι0 r)) =
            Submodule.span F (Set.range fun r : Fin ch.n => vDual (ι0 r)) := by
          have hvD'_li : LinearIndependent F vDual' := by
            rw [Fintype.linearIndependent_iff]; intro α hα t
            have h0 : (∑ j : Fin ch.m, α j • vDual' j) (pos' t) = 0 := by rw [hα]; rfl
            rw [Finset.sum_apply, Finset.sum_eq_single t] at h0
            · simpa [hvD'_eval t t] using h0
            · intro j _ hj; simp [hvD'_eval j t, Ne.symm hj]
            · intro hnot; exact (hnot (Finset.mem_univ t)).elim
          have h1 : Submodule.span F (Set.range fun r : Fin ch.n => vDual' (ι0 r)) = D.Vsub ch := by
            apply Submodule.eq_of_le_of_finrank_eq
            · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact hvD'_mem (ι0 r)
            · change finrank F (Submodule.span F (Set.range (vDual' ∘ ι0))) = _
              rw [finrank_span_eq_card (hvD'_li.comp ι0 ι0.injective), Fintype.card_fin, D.finrank_Vsub ch, hnm_eq]
          rw [h1, hVI0_eq]
        let P_h' : D.Usub ch →ₗ[F] Submodule.span F (Set.range fun r : Fin ch.n => vDual' (ι0 r)) :=
          { toFun := fun g => ⟨(P_h g).1, by rw [hVI'_eq]; exact (P_h g).2⟩
            map_add' := fun g₁ g₂ => Subtype.ext
              (congrArg (fun z : Submodule.span F (Set.range fun r : Fin ch.n => vDual (ι0 r)) => z.1)
                (map_add P_h g₁ g₂))
            map_smul' := fun c g => Subtype.ext
              (congrArg (fun z : Submodule.span F (Set.range fun r : Fin ch.n => vDual (ι0 r)) => z.1)
                (map_smul P_h c g)) }
        have hPh'_bij : Function.Bijective P_h' :=
          ⟨fun g₁ g₂ heq => (hP_bij idx0).1 (Subtype.ext
              (congrArg (fun z : Submodule.span F (Set.range fun r : Fin ch.n => vDual' (ι0 r)) => z.1) heq)),
           fun w => by
             obtain ⟨g, hg⟩ := (hP_bij idx0).2 ⟨w.1, by rw [← hVI'_eq]; exact w.2⟩
             exact ⟨g, Subtype.ext
               (congrArg (fun z : Submodule.span F (Set.range fun r : Fin ch.n => vDual (ι0 r)) => z.1) hg)⟩⟩
        obtain ⟨c, hc⟩ := gluing_pair_scalar D ch hnm pos' vDual' hpos'_sU hvD'_mem hvD'_eval ι0 hdef_ord
          hh_mem hk₀_mem hhk_li hdim_pen P_h' P_k hPh'_bij v_h v_k
          (fun g => hP_rel idx0 g) hPk_rel (fun j hj => (hj (hI0_univ ▸ Finset.mem_univ j)).elim)
        have hc_ne : c ≠ 0 := by
          intro hc0
          have h0 : P_k ⟨k₀, hk₀_mem⟩ = 0 := by rw [hc, hc0, zero_smul]
          have hrel := hPk_rel ⟨k₀, hk₀_mem⟩
          rw [h0] at hrel
          have hk₀_ne : k₀ ≠ 0 := fun h' => one_ne_zero (by rw [← hk₀_s', h']; rfl)
          have hvk_ne : v_k ≠ 0 := fun h' => (one_ne_zero : (1 : F) ≠ 0) (by
            have := hvD'_eval t₀ t₀; simp [v_k, pos', h'] at this)
          exact D.mul_ne_zero_of_mem_U_V ch hk₀_mem hk₀_ne (hvD'_mem t₀) hvk_ne (by simpa using hrel.symm)
        -- Evaluate `k₀ * P_k g₀ = g₀ * v_k` at `s'` → `c * (P_h g₀) s' = 0`, contradiction!
        have hrel0 := congrFun (hPk_rel g₀) s'
        rw [hc g₀] at hrel0
        simp only [Pi.mul_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, hk₀_s', one_mul,
          hg₀_zero, zero_mul] at hrel0
        exact mul_ne_zero hc_ne hg₀_Pnz hrel0
    -- Construct `x ∈ Zsub` nonzero!
    let x : D.Idx → F := fun s' => if hs' : s' ∈ D.sU ch then Classical.choose (hpt_prop s' hs') else 0
    have hx_mul : ∀ g : D.Usub ch, g.1 * x = D.projU ch (P_h g).1 := fun g => by
      funext s'
      by_cases hs' : s' ∈ D.sU ch
      · simp only [Pi.mul_apply, x, hs', ↓reduceDIte, projU, LinearMap.coe_mk, AddHom.coe_mk]
        rw [mul_comm]; exact (Classical.choose_spec (hpt_prop s' hs') g).symm
      · simp [x, hs', projU, D.mem_Usub_eq_zero_off_sU ch g.2 hs']
    have hx_mem : x ∈ D.Zsub ch := by
      refine ⟨fun s' hs' => by simp [x, hs'], fun u hu => ?_⟩
      exact ⟨(P_h ⟨u, hu⟩).1, by rw [← hVI0_eq]; exact (P_h ⟨u, hu⟩).2, (hx_mul ⟨u, hu⟩).symm⟩
    have hx_ne : x ≠ 0 := by
      intro hx0
      have h0 : D.projU ch (P_h ⟨h, hh_mem⟩).1 = 0 := by rw [← hx_mul, hx0, mul_zero]
      have hPh0 : (P_h ⟨h, hh_mem⟩).1 = 0 :=
        D.projU_inj_on_Vsub ch (by rw [← hVI0_eq]; exact (P_h ⟨h, hh_mem⟩).2) (Submodule.zero_mem _) (by simpa using h0)
      have hh0 : (⟨h, hh_mem⟩ : D.Usub ch) = 0 :=
        (hP_bij idx0).1 (Subtype.ext (hPh0.trans (congrArg Subtype.val (map_zero P_h)).symm))
      exact hh_ne (congrArg Subtype.val hh0)
    have hz1 : 1 ≤ finrank F (D.Zsub ch) := by
      have hle : Submodule.span F {x} ≤ D.Zsub ch := (Submodule.span_singleton_le_iff_mem _ _).mpr hx_mem
      have h1 : finrank F (Submodule.span F {x} : Submodule F (D.Idx → F)) = 1 := finrank_span_singleton hx_ne
      exact h1.symm.le.trans (Submodule.finrank_mono hle)
    have hquad := D.conductor_quadric_bound ch hz1
    have hU2_le : finrank F (D.U2Zsub ch) ≤ finrank F (D.UVsub ch) :=
      Submodule.finrank_mono (D.U2Zsub_le_UVsub ch)
    exact ⟨hz1, by omega⟩
  exact ⟨hpart1, hpart2, hpart3⟩

end Gluing

/-! ### Section 5: Residual Three-Map Case (`star`, `k = 3`, `defect = 0`) — Audit Hardening #1 -/

section StarThreeMaps

omit [CharP F 2] [Algebra K F] in
/-- Order-1 minor perturbation lemma over an infinite field:
    if `rk (A + ε B) ≤ rk A` for every `ε : F`, then `B (ker A) ≤ range A`. -/
private lemma perturbation_ker_le_range {V W : Type*} [Infinite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (A B : V →ₗ[F] W)
    (hmax : ∀ ε : F, finrank F (LinearMap.range (A + ε • B)) ≤ finrank F (LinearMap.range A)) :
    ∀ v ∈ LinearMap.ker A, B v ∈ LinearMap.range A := by
  intro v₀ hv₀
  by_contra hnot
  set ρ := finrank F (LinearMap.range A)
  let bR := Module.finBasis F (LinearMap.range A)
  have hex_e : ∀ i : Fin ρ, ∃ e : V, A e = (bR i).1 := fun i => (bR i).2
  choose e he using hex_e
  let w : Fin (ρ + 1) → W := Fin.cons (B v₀) (fun i => A (e i))
  have hw_li : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    have hBv_sum : c 0 • B v₀ = -∑ i : Fin ρ, c i.succ • A (e i) :=
      eq_neg_of_add_eq_zero_left hc
    have hc0 : c 0 = 0 := by
      by_contra hne
      apply hnot
      have hmem : c 0 • B v₀ ∈ LinearMap.range A := by
        rw [hBv_sum]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ ⟨e i, rfl⟩)
      have heq : B v₀ = (c 0)⁻¹ • (c 0 • B v₀) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [heq]; exact Submodule.smul_mem _ _ hmem
    have hrest : ∑ i : Fin ρ, c i.succ • bR i = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      simp only [SetLike.val_smul, ← he]
      simpa [w, hc0] using hc
    have hci := Fintype.linearIndependent_iff.mp bR.linearIndependent (fun i => c i.succ) hrest
    intro k
    refine Fin.cases hc0 (fun i => hci i) k
  -- Left inverse `L : W →ₗ[F] (Fin (ρ + 1) → F)` so `L (w c) r = δ_{r, c}`.
  let U : (Fin (ρ + 1) → F) →ₗ[F] W := Fintype.linearCombination F w
  have hU_inj : Function.Injective U := linearIndependent_iff_injective_fintypeLinearCombination.mp hw_li
  obtain ⟨L, hLU⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hU_inj)
  have hLw : ∀ r c : Fin (ρ + 1), L (w c) r = if r = c then 1 else 0 := fun r c => by
    have h1 := congrFun (congrArg (fun f : (Fin (ρ + 1) → F) →ₗ[F] (Fin (ρ + 1) → F) =>
      f (Pi.single c (1 : F))) hLU) r
    have hUej : U (Pi.single c (1 : F)) = w c := by
      simp [U, Fintype.linearCombination_apply, Pi.single_apply]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hUej, Pi.single_apply] at h1
    exact h1
  let x : Fin (ρ + 1) → V := Fin.cons v₀ e
  let P : Matrix (Fin (ρ + 1)) (Fin (ρ + 1)) (Polynomial F) := fun r c =>
    Polynomial.C (L (A (x c)) r) + Polynomial.C (L (B (x c)) r) * Polynomial.X
  let P' : Matrix (Fin (ρ + 1)) (Fin (ρ + 1)) (Polynomial F) := fun r c =>
    if c = 0 then Polynomial.C (L (B v₀) r)
    else Polynomial.C (L (A (x c)) r) + Polynomial.C (L (B (x c)) r) * Polynomial.X
  let d : Fin (ρ + 1) → Polynomial F := Fin.cons Polynomial.X (fun _ => 1)
  have hP_eq : P = P' * Matrix.diagonal d := by
    ext r c
    rw [Matrix.mul_diagonal]
    refine Fin.cases ?_ ?_ c
    · have hAv0 : A v₀ = 0 := LinearMap.mem_ker.mp hv₀
      simp [P, P', d, x, hAv0]
    · intro i; simp [P, P', d]
  -- At every `ε : F`, `(P.map (eval ε)).det = 0` because its rank is `≤ ρ < ρ + 1`.
  have hP_det_eval : ∀ ε : F, P.det.eval ε = 0 := by
    intro ε
    have hmap : P.det.eval ε = (P.map (Polynomial.eval ε)).det := by
      change (Polynomial.evalRingHom ε) P.det = _; rw [RingHom.map_det]; rfl
    rw [hmap]
    let Mε : Matrix (Fin (ρ + 1)) (Fin (ρ + 1)) F := P.map (Polynomial.eval ε)
    have hMε_fac : Mε.mulVecLin =
        L ∘ₗ (A + ε • B) ∘ₗ Fintype.linearCombination F x := by
      apply LinearMap.ext; intro c; funext r
      change ∑ j : Fin (ρ + 1), Mε r j * c j =
        L ((A + ε • B) (∑ j : Fin (ρ + 1), c j • x j)) r
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_sum, map_add, map_smul,
        Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Mε, Matrix.map_apply]
      apply Finset.sum_congr rfl; intro j _
      dsimp only [P]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hrk_le : finrank F (LinearMap.range Mε.mulVecLin) ≤ ρ := by
      rw [hMε_fac]
      have h1 : LinearMap.range (L ∘ₗ (A + ε • B) ∘ₗ Fintype.linearCombination F x) ≤
          (LinearMap.range (A + ε • B)).map L := by
        rintro _ ⟨v, rfl⟩
        exact ⟨(A + ε • B) (Fintype.linearCombination F x v), ⟨_, rfl⟩, rfl⟩
      exact ((Submodule.finrank_mono h1).trans (Submodule.finrank_map_le _ _)).trans (hmax ε)
    by_contra hdet
    have hunit : IsUnit Mε := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinj : Function.Injective Mε.mulVecLin := Matrix.mulVec_injective_iff_isUnit.mpr hunit
    have hrn := Mε.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    omega
  have hP_det0 : P.det = 0 := by
    by_contra hne
    obtain ⟨ε, hε⟩ := poly_exists_eval_ne_zero hne
    exact hε (hP_det_eval ε)
  have hP'_det0 : P'.det = 0 := by
    rw [hP_eq, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ] at hP_det0
    simp only [d, Fin.cons_zero, Fin.cons_succ, Finset.prod_const_one, mul_one] at hP_det0
    exact (mul_eq_zero.mp hP_det0).resolve_right Polynomial.X_ne_zero
  -- Evaluate `P'.det` at `0`: `P'.map (eval 0) = 1`, whose determinant is `1 ≠ 0`!
  have hP'0 : P'.map (Polynomial.eval 0) = 1 := by
    ext r c
    rw [Matrix.map_apply, Matrix.one_apply]
    refine Fin.cases ?_ ?_ c
    · simpa [P', w] using hLw r 0
    · intro j; simpa [P', x, w] using hLw r j.succ
  have hdet1 : (P'.det).eval 0 = 1 := by
    have hmap : (P'.det).eval 0 = (P'.map (Polynomial.eval 0)).det := by
      change (Polynomial.evalRingHom 0) P'.det = _; rw [RingHom.map_det]; rfl
    rw [hmap, hP'0, Matrix.det_one]
  rw [hP'_det0, Polynomial.eval_zero] at hdet1
  exact zero_ne_one hdet1

/-- Audit Hardening #1: intrinsic subspace `M(L, u₁) = { v ∈ V | U v ⊆ L V + u₁ V }`
    depending ONLY on `(L, u₁)`. -/
def Msub (D : MPDecomp F T) (ch : Chart F T) (L u₁ : D.Idx → F) : Submodule F (D.Idx → F) where
  carrier := { v ∈ D.Vsub ch | ∀ u ∈ D.Usub ch,
    u * v ∈ (D.Vsub ch).map (diagMul L) ⊔ (D.Vsub ch).map (diagMul u₁) }
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => by rw [mul_zero]; exact Submodule.zero_mem _⟩
  add_mem' := fun {v₁ v₂} h1 h2 => ⟨Submodule.add_mem _ h1.1 h2.1, fun u hu => by
    rw [mul_add]; exact Submodule.add_mem _ (h1.2 u hu) (h2.2 u hu)⟩
  smul_mem' := fun c {v} hv => ⟨Submodule.smul_mem _ c hv.1, fun u hu => by
    have h : u * (c • v) = c • (u * v) := by funext s'; simp [mul_left_comm]
    rw [h]; exact Submodule.smul_mem _ c (hv.2 u hu)⟩

/-- Vertical rank `τ(L, u₁) = m - dim M(L, u₁)` depending ONLY on `(L, u₁)`. -/
def tauOf (D : MPDecomp F T) (ch : Chart F T) (L u₁ : D.Idx → F) : ℕ :=
  ch.m - finrank F (D.Msub ch L u₁)

/-- Polynomial block matrix whose rank at `(c_L, c₁)` equals
    `n * dim(u(c_L) V ⊔ u(c₁) V) + tauOf (u(c_L), u(c₁))`. -/
private def starTauBlockMat (D : MPDecomp F T) (ch : Chart F T) :
    Matrix (Fin ch.n × D.Idx) (Fin ch.m ⊕ (Fin ch.n × (Fin ch.m ⊕ Fin ch.m)))
      (MvPolynomial (Fin ch.n ⊕ Fin ch.n) F) :=
  fun row col =>
    match col with
    | Sum.inl j => MvPolynomial.C (D.uVec ch row.1 row.2 * D.vVec ch j row.2)
    | Sum.inr (i', Sum.inl j) =>
      if i' = row.1 then
        ∑ r : Fin ch.n, MvPolynomial.C (D.uVec ch r row.2 * D.vVec ch j row.2) *
          MvPolynomial.X (Sum.inl r)
      else 0
    | Sum.inr (i', Sum.inr j) =>
      if i' = row.1 then
        ∑ r : Fin ch.n, MvPolynomial.C (D.uVec ch r row.2 * D.vVec ch j row.2) *
          MvPolynomial.X (Sum.inr r)
      else 0

/-- Exact rank formula for `starTauBlockMat` at any `(c_L, c₁)`. -/
private lemma starTauBlockMat_rank_eq (D : MPDecomp F T) (ch : Chart F T)
    (cL c1 : Fin ch.n → F) :
    let L := ∑ i : Fin ch.n, cL i • D.uVec ch i
    let u₁ := ∑ i : Fin ch.n, c1 i • D.uVec ch i
    finrank F (LinearMap.range
        ((starTauBlockMat D ch).map (MvPolynomial.eval (Sum.elim cL c1))).mulVecLin) =
      ch.n * finrank F ((D.Vsub ch).map (diagMul L) ⊔ (D.Vsub ch).map (diagMul u₁) :
        Submodule F (D.Idx → F)) + D.tauOf ch L u₁ := by
  intro L u₁
  let Meval := (starTauBlockMat D ch).map (MvPolynomial.eval (Sum.elim cL c1))
  let P : Submodule F (D.Idx → F) := (D.Vsub ch).map (diagMul L) ⊔ (D.Vsub ch).map (diagMul u₁)
  -- Identify `(Fin n × D.Idx → F)` with `(Fin n → D.Idx → F)` via `Equiv.curry`.
  let curryEquiv : (Fin ch.n × D.Idx → F) ≃ₗ[F] (Fin ch.n → D.Idx → F) :=
    { toFun := fun f i s' => f (i, s')
      invFun := fun g p => g p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Pblk : Submodule F (Fin ch.n → D.Idx → F) := Submodule.pi Set.univ fun _ : Fin ch.n => P
  let Φ : D.Vsub ch →ₗ[F] (Fin ch.n → D.Idx → F) :=
    { toFun := fun v i => D.uVec ch i * v.1
      map_add' := fun v₁ v₂ => by funext i; exact mul_add _ _ _
      map_smul' := fun c v => by funext i s'; simp [mul_left_comm] }
  -- Show `(range Meval.mulVecLin).map curryEquiv = range Φ ⊔ Pblk`!
  have hImg_eq : (LinearMap.range Meval.mulVecLin).map curryEquiv.toLinearMap =
      LinearMap.range Φ ⊔ Pblk := by
    have hMeval_apply : ∀ (x : Fin ch.m ⊕ (Fin ch.n × (Fin ch.m ⊕ Fin ch.m)) → F)
        (i : Fin ch.n) (s' : D.Idx),
        Meval.mulVec x (i, s') =
          D.uVec ch i s' * (∑ j : Fin ch.m, x (Sum.inl j) • D.vVec ch j) s' +
          (L * (∑ j : Fin ch.m, x (Sum.inr (i, Sum.inl j)) • D.vVec ch j) +
           u₁ * (∑ j : Fin ch.m, x (Sum.inr (i, Sum.inr j)) • D.vVec ch j)) s' := by
      intro x i s'
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Meval,
        Matrix.map_apply]
      congr 1
      · simp only [starTauBlockMat, MvPolynomial.eval_C, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      · rw [Finset.sum_eq_single i]
        · simp only [starTauBlockMat, ↓reduceIte, map_sum, map_mul,
            MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
            Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum, Finset.sum_mul, L, u₁]
          congr 1
          · apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro r _; ring
          · apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro r _; ring
        · intro i' _ hi'
          simp only [starTauBlockMat, ite_eq_right hi', map_zero, zero_mul,
            Finset.sum_const_zero, add_zero]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      let v0 : D.Vsub ch := ⟨∑ j : Fin ch.m, x (Sum.inl j) • D.vVec ch j,
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
      let p : Fin ch.n → D.Idx → F := fun i =>
        L * (∑ j : Fin ch.m, x (Sum.inr (i, Sum.inl j)) • D.vVec ch j) +
        u₁ * (∑ j : Fin ch.m, x (Sum.inr (i, Sum.inr j)) • D.vVec ch j)
      have hp_mem : p ∈ Pblk := fun i _ => Submodule.add_mem_sup
        ⟨_, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), rfl⟩
        ⟨_, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), rfl⟩
      have heq : curryEquiv (Meval.mulVec x) = Φ v0 + p := by
        funext i s'; exact hMeval_apply x i s'
      change curryEquiv (Meval.mulVec x) ∈ _
      rw [heq]
      exact Submodule.add_mem_sup ⟨v0, rfl⟩ hp_mem
    · refine sup_le ?_ ?_
      · rintro _ ⟨v, rfl⟩
        have hv' : v.1 ∈ Submodule.span F (Set.range (D.vVec ch)) := v.2
        rw [Submodule.mem_span_range_iff_exists_fun] at hv'
        obtain ⟨α, hα⟩ := hv'
        refine ⟨Meval.mulVec (Sum.elim α 0), ⟨Sum.elim α 0, rfl⟩, ?_⟩
        funext i s'
        change Meval.mulVec (Sum.elim α 0) (i, s') = D.uVec ch i s' * v.1 s'
        rw [hMeval_apply]
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
          mul_zero, add_zero, hα]
      · intro p hp
        have hex_i : ∀ i : Fin ch.n, ∃ (a b : Fin ch.m → F),
            p i = L * (∑ j : Fin ch.m, a j • D.vVec ch j) +
                  u₁ * (∑ j : Fin ch.m, b j • D.vVec ch j) := by
          intro i
          have hpi : p i ∈ P := hp i (Set.mem_univ i)
          rw [Submodule.mem_sup] at hpi
          obtain ⟨_, ⟨va, hva, rfl⟩, _, ⟨vb, hvb, rfl⟩, heq⟩ := hpi
          have hva' : va ∈ Submodule.span F (Set.range (D.vVec ch)) := hva
          have hvb' : vb ∈ Submodule.span F (Set.range (D.vVec ch)) := hvb
          rw [Submodule.mem_span_range_iff_exists_fun] at hva' hvb'
          obtain ⟨a, rfl⟩ := hva'
          obtain ⟨b, rfl⟩ := hvb'
          exact ⟨a, b, heq.symm⟩
        choose a b hab using hex_i
        let x : Fin ch.m ⊕ (Fin ch.n × (Fin ch.m ⊕ Fin ch.m)) → F :=
          Sum.elim 0 (fun q => Sum.elim (a q.1) (b q.1) q.2)
        refine ⟨Meval.mulVec x, ⟨x, rfl⟩, ?_⟩
        funext i s'
        change Meval.mulVec x (i, s') = p i s'
        rw [hMeval_apply]
        simp [x, hab i]
  have hdim_eq : finrank F (LinearMap.range Meval.mulVecLin) =
      finrank F (LinearMap.range Φ ⊔ Pblk : Submodule F (Fin ch.n → D.Idx → F)) := by
    rw [← hImg_eq]
    exact (Submodule.equivMapOfInjective curryEquiv.toLinearMap curryEquiv.injective _).finrank_eq
  rw [hdim_eq]
  -- Project `range Φ ⊔ Pblk` modulo `Pblk`!
  have hadd := finrank_map_mkQ_add (le_sup_right : Pblk ≤ LinearMap.range Φ ⊔ Pblk)
  have hPblk_dim : finrank F Pblk = ch.n * finrank F P := by
    let eP : Pblk ≃ₗ[F] (Fin ch.n → P) :=
      { toFun := fun f i => ⟨f.1 i, f.2 i (Set.mem_univ i)⟩
        invFun := fun g => ⟨fun i => (g i).1, fun i _ => (g i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [eP.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hquot_range : (LinearMap.range Φ ⊔ Pblk).map Pblk.mkQ = LinearMap.range (Pblk.mkQ ∘ₗ Φ) := by
    apply le_antisymm
    · rintro _ ⟨w, hw, rfl⟩
      have hw' : w ∈ LinearMap.range Φ ⊔ Pblk := hw
      rw [Submodule.mem_sup] at hw'
      obtain ⟨_, ⟨v, rfl⟩, q, hq, rfl⟩ := hw'
      refine ⟨v, ?_⟩
      change Pblk.mkQ (Φ v) = Pblk.mkQ (Φ v + q)
      rw [map_add, show Pblk.mkQ q = 0 from (Submodule.Quotient.mk_eq_zero Pblk).mpr hq, add_zero]
    · rintro _ ⟨v, rfl⟩
      exact ⟨Φ v, Submodule.mem_sup_left ⟨v, rfl⟩, rfl⟩
  have hker_eq : (LinearMap.ker (Pblk.mkQ ∘ₗ Φ)).map (D.Vsub ch).subtype = D.Msub ch L u₁ := by
    ext v; constructor
    · rintro ⟨⟨v', hv'V⟩, hv'ker, rfl⟩
      refine ⟨hv'V, fun u hu => ?_⟩
      rw [Usub, Submodule.mem_span_range_iff_exists_fun] at hu
      obtain ⟨α, rfl⟩ := hu
      have hsplit : (∑ i : Fin ch.n, α i • D.uVec ch i) * v' =
          ∑ i : Fin ch.n, α i • (D.uVec ch i * v') := by
        funext s'; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
      change (∑ i : Fin ch.n, α i • D.uVec ch i) * v' ∈ P
      rw [hsplit]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        ((Submodule.Quotient.mk_eq_zero Pblk).mp (LinearMap.mem_ker.mp hv'ker) i (Set.mem_univ i))
    · rintro ⟨hvV, hvu⟩
      refine ⟨⟨v, hvV⟩, ?_, rfl⟩
      change (⟨v, hvV⟩ : D.Vsub ch) ∈ LinearMap.ker (Pblk.mkQ ∘ₗ Φ)
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      intro i _
      exact hvu (D.uVec ch i) (Submodule.subset_span ⟨i, rfl⟩)
  have hker_dim : finrank F (LinearMap.ker (Pblk.mkQ ∘ₗ Φ)) = finrank F (D.Msub ch L u₁) := by
    have heq := (Submodule.equivMapOfInjective (D.Vsub ch).subtype Subtype.val_injective
      (LinearMap.ker (Pblk.mkQ ∘ₗ Φ))).finrank_eq
    rwa [hker_eq] at heq
  have hrn := (Pblk.mkQ ∘ₗ Φ).finrank_range_add_finrank_ker
  rw [← hquot_range, hker_dim, D.finrank_Vsub ch] at hrn
  rw [hPblk_dim] at hadd
  change finrank F (LinearMap.range Φ ⊔ Pblk : Submodule F (Fin ch.n → D.Idx → F)) =
    ch.n * finrank F P + (ch.m - finrank F (D.Msub ch L u₁))
  omega

/-- Audit Hardening #1: lexicographic maximizer `tauMax` on `zariskiOpen_rhoMax` and its
    Zariski-open locus `O_lex`. -/
private lemma star_exists_tauMax_zariskiOpen [Infinite F] (D : MPDecomp F T) (ch : Chart F T) :
    ∃ tauMax : ℕ,
      (∀ cc : Fin ch.n ⊕ Fin ch.n → F,
        let L := ∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i
        let u₁ := ∑ i : Fin ch.n, cc (Sum.inr i) • D.uVec ch i
        (∀ s' ∈ D.sU ch, L s' ≠ 0) →
        finrank F ((D.Vsub ch).map (diagMul L) ⊔ (D.Vsub ch).map (diagMul u₁) :
          Submodule F (D.Idx → F)) = ch.m + D.rhoMax ch →
        D.tauOf ch L u₁ ≤ tauMax) ∧
      ZariskiOpen { cc : Fin ch.n ⊕ Fin ch.n → F |
        let L := ∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i
        let u₁ := ∑ i : Fin ch.n, cc (Sum.inr i) • D.uVec ch i
        (∀ s' ∈ D.sU ch, L s' ≠ 0) ∧
        finrank F ((D.Vsub ch).map (diagMul L) ⊔ (D.Vsub ch).map (diagMul u₁) :
          Submodule F (D.Idx → F)) = ch.m + D.rhoMax ch ∧
        D.tauOf ch L u₁ = tauMax } := by
  let Orho := { cc : Fin ch.n ⊕ Fin ch.n → F |
    (∀ s' ∈ D.sU ch, (∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i) s' ≠ 0) ∧
    finrank F ((D.Vsub ch).map (diagMul (∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i)) ⊔
      (D.Vsub ch).map (diagMul (∑ i : Fin ch.n, cc (Sum.inr i) • D.uVec ch i)) :
        Submodule F (D.Idx → F)) = ch.m + D.rhoMax ch }
  have hOrho : ZariskiOpen Orho := D.zariskiOpen_rhoMax ch
  let S : Finset ℕ := (Finset.range (ch.m + 1)).filter fun t =>
    ∃ cc ∈ Orho, t ≤ D.tauOf ch
      (∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i)
      (∑ i : Fin ch.n, cc (Sum.inr i) • D.uVec ch i)
  have h0_mem : 0 ∈ S := by
    obtain ⟨cc₀, hcc₀⟩ := hOrho.nonempty
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), cc₀, hcc₀, Nat.zero_le _⟩
  have hSne : S.Nonempty := ⟨0, h0_mem⟩
  let tauMax := S.max' hSne
  obtain ⟨cc₀, hcc₀_in, hcc₀_ge⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hle_max : ∀ cc : Fin ch.n ⊕ Fin ch.n → F,
      (∀ s' ∈ D.sU ch, (∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i) s' ≠ 0) →
      finrank F ((D.Vsub ch).map (diagMul (∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i)) ⊔
        (D.Vsub ch).map (diagMul (∑ i : Fin ch.n, cc (Sum.inr i) • D.uVec ch i)) :
          Submodule F (D.Idx → F)) = ch.m + D.rhoMax ch →
      D.tauOf ch (∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i)
        (∑ i : Fin ch.n, cc (Sum.inr i) • D.uVec ch i) ≤ tauMax := by
    intro cc hL hdim
    apply Finset.le_max' S _
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, cc, ⟨hL, hdim⟩, le_rfl⟩
    change ch.m - finrank F _ < ch.m + 1; omega
  have hcc0_eq : cc₀ = Sum.elim (fun i => cc₀ (Sum.inl i)) (fun i => cc₀ (Sum.inr i)) := by
    funext x; cases x <;> rfl
  have hOtau := ZariskiOpen.of_matrix_rank_ge (starTauBlockMat D ch)
    (ch.n * (ch.m + D.rhoMax ch) + tauMax)
    ⟨cc₀, by
      rw [hcc0_eq, starTauBlockMat_rank_eq D ch]
      rw [hcc₀_in.2]; omega⟩
  refine ⟨tauMax, hle_max, ?_⟩
  apply (hOrho.inter hOtau).mono
  intro cc ⟨h1, h2⟩
  have hcc_eq : cc = Sum.elim (fun i => cc (Sum.inl i)) (fun i => cc (Sum.inr i)) := by
    funext x; cases x <;> rfl
  change ch.n * (ch.m + D.rhoMax ch) + tauMax ≤ finrank F (LinearMap.range
    ((starTauBlockMat D ch).map (MvPolynomial.eval cc)).mulVecLin) at h2
  rw [hcc_eq, starTauBlockMat_rank_eq D ch] at h2
  have hdim := h1.2
  rw [hdim] at h2
  have hle := hle_max cc h1.1 h1.2
  exact ⟨h1.1, h1.2, by omega⟩

/-- §5 Generic quadric open set 1: `m + min 3 z ≤ finrank (u₁² Z ⊔ L V)` is Zariski-open for `n = 4`. -/
private lemma star_O_sq1_open [Infinite F] (D : MPDecomp F T) (ch : Chart F T) (hn4 : ch.n = 4) :
    ZariskiOpen { cc : Fin ch.n ⊕ Fin ch.n → F |
      let L := ∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i
      let u₁ := ∑ i : Fin ch.n, cc (Sum.inr i) • D.uVec ch i
      ch.m + min 3 (finrank F (D.Zsub ch)) ≤
        finrank F ((D.Zsub ch).map (diagMul (u₁ * u₁)) ⊔ (D.Vsub ch).map (diagMul L) :
          Submodule F (D.Idx → F)) } := by
  set z := finrank F (D.Zsub ch)
  let bZ := Module.finBasis F (D.Zsub ch)
  let Msq : Matrix D.Idx (Fin z ⊕ Fin ch.m) (MvPolynomial (Fin ch.n ⊕ Fin ch.n) F) :=
    fun s' col =>
      match col with
      | Sum.inl a =>
        (∑ r : Fin ch.n, MvPolynomial.C (D.uVec ch r s') * MvPolynomial.X (Sum.inr r)) *
        (∑ r : Fin ch.n, MvPolynomial.C (D.uVec ch r s') * MvPolynomial.X (Sum.inr r)) *
        MvPolynomial.C ((bZ a).1 s')
      | Sum.inr j =>
        (∑ r : Fin ch.n, MvPolynomial.C (D.uVec ch r s') * MvPolynomial.X (Sum.inl r)) *
        MvPolynomial.C (D.vVec ch j s')
  have hMsq_range : ∀ cc : Fin ch.n ⊕ Fin ch.n → F,
      let L := ∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i
      let u₁ := ∑ i : Fin ch.n, cc (Sum.inr i) • D.uVec ch i
      LinearMap.range (Msq.map (MvPolynomial.eval cc)).mulVecLin =
        (D.Zsub ch).map (diagMul (u₁ * u₁)) ⊔ (D.Vsub ch).map (diagMul L) := by
    intro cc L u₁
    have hent : ∀ (s' : D.Idx) (col : Fin z ⊕ Fin ch.m),
        (Msq.map (MvPolynomial.eval cc)) s' col =
        match col with
        | Sum.inl a => (u₁ * u₁) s' * (bZ a).1 s'
        | Sum.inr j => L s' * D.vVec ch j s' := by
      intro s' col
      cases col with
      | inl a =>
        rw [Matrix.map_apply]; dsimp only [Msq]
        simp only [map_mul, map_sum, MvPolynomial.eval_C,
          MvPolynomial.eval_X, Pi.mul_apply, u₁, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        congr 1; congr 1 <;> (apply Finset.sum_congr rfl; intro r _; ring)
      | inr j =>
        rw [Matrix.map_apply]; dsimp only [Msq]
        simp only [map_mul, map_sum, MvPolynomial.eval_C,
          MvPolynomial.eval_X, L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        congr 1; apply Finset.sum_congr rfl; intro r _; ring
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hsplit : (Msq.map (MvPolynomial.eval cc)).mulVec x =
          (u₁ * u₁) * (∑ a : Fin z, x (Sum.inl a) • (bZ a).1) +
          L * (∑ j : Fin ch.m, x (Sum.inr j) • D.vVec ch j) := by
        funext s'
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hent, Pi.add_apply,
          Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        congr 1 <;> (apply Finset.sum_congr rfl; intro _ _; ring)
      change (Msq.map (MvPolynomial.eval cc)).mulVec x ∈ _
      rw [hsplit]
      exact Submodule.add_mem_sup
        ⟨_, Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (bZ a).2, rfl⟩
        ⟨_, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨x, hxZ, rfl⟩
        let d := bZ.repr ⟨x, hxZ⟩
        have hx_eq : x = ∑ a : Fin z, d a • (bZ a).1 := by
          have := congrArg Subtype.val (bZ.sum_repr ⟨x, hxZ⟩).symm
          simp only [Submodule.coe_sum, SetLike.val_smul] at this
          exact this
        refine ⟨Sum.elim d 0, ?_⟩
        funext s'
        change (Msq.map (MvPolynomial.eval cc)).mulVec (Sum.elim d 0) s' = (u₁ * u₁) s' * x s'
        rw [hx_eq]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hent, Sum.elim_inl,
          Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; ring
      · rintro _ ⟨v, hvV, rfl⟩
        have hv' : v ∈ Submodule.span F (Set.range (D.vVec ch)) := hvV
        rw [Submodule.mem_span_range_iff_exists_fun] at hv'
        obtain ⟨α, rfl⟩ := hv'
        refine ⟨Sum.elim 0 α, ?_⟩
        funext s'
        change (Msq.map (MvPolynomial.eval cc)).mulVec (Sum.elim 0 α) s' = _
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hent, Sum.elim_inl,
          Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
          diagMul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
  -- Witness `(cL0, c10)`: kill `r_z = min 3 z` coords of `Zsub` with `L0 ≠ 0`, keep `u10 ≠ 0` on `sU`!
  let rz := min 3 z
  obtain ⟨idx, hsurj⟩ := exists_surj_coords (D.Zsub ch) rz (min_le_right 3 z)
  have hidx_sU : ∀ t : Fin rz, idx t ∈ D.sU ch := fun t => by
    by_contra hnot
    obtain ⟨⟨x, hxZ⟩, hxt⟩ := hsurj (Pi.single t 1)
    have h1 : x (idx t) = 1 := by simpa [Pi.single_eq_same] using congrFun hxt t
    rw [hxZ.1 (idx t) hnot] at h1
    exact zero_ne_one h1
  let evU : (Fin ch.n → F) →ₗ[F] (Fin rz → F) :=
    { toFun := fun c t => (∑ i : Fin ch.n, c i • D.uVec ch i) (idx t)
      map_add' := fun _ _ => by funext t; simp [Finset.sum_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        funext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply,
          Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring }
  have hker_ne : LinearMap.ker evU ≠ ⊥ := fun hbot => by
    have hrn := evU.finrank_range_add_finrank_ker
    rw [hbot, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    have hle : finrank F (LinearMap.range evU) ≤ rz := by
      have := Submodule.finrank_le (LinearMap.range evU)
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    omega
  obtain ⟨cL0, hcL0_ker, hcL0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let L0 := ∑ i : Fin ch.n, cL0 i • D.uVec ch i
  have hL0_mem : L0 ∈ D.Usub ch :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hL0_ne : L0 ≠ 0 := fun h0 =>
    hcL0_ne (funext (Fintype.linearIndependent_iff.mp (D.uVec_linearIndependent ch) cL0 h0))
  obtain ⟨c10, hc10_nz⟩ := (D.zariskiOpen_nonzero_on_sU ch).nonempty
  let u10 := ∑ i : Fin ch.n, c10 i • D.uVec ch i
  have hwit : ch.m + rz ≤ finrank F (LinearMap.range (Msq.map (MvPolynomial.eval (Sum.elim cL0 c10))).mulVecLin) := by
    rw [hMsq_range (Sum.elim cL0 c10)]
    let W : Submodule F (D.Idx → F) := (D.Zsub ch).map (diagMul (u10 * u10)) ⊔ (D.Vsub ch).map (diagMul L0)
    let evW : W →ₗ[F] (Fin rz → F) :=
      { toFun := fun w t => w.1 (idx t)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hevW_surj : Function.Surjective evW := fun y => by
      obtain ⟨⟨x, hxZ⟩, hxy⟩ := hsurj (fun t => y t / (u10 (idx t) * u10 (idx t)))
      refine ⟨⟨(u10 * u10) * x, Submodule.mem_sup_left ⟨x, hxZ, rfl⟩⟩, ?_⟩
      funext t
      have hnz : u10 (idx t) * u10 (idx t) ≠ 0 :=
        mul_ne_zero (hc10_nz (idx t) (hidx_sU t)) (hc10_nz (idx t) (hidx_sU t))
      have hxt : x (idx t) = y t / (u10 (idx t) * u10 (idx t)) := congrFun hxy t
      change (u10 (idx t) * u10 (idx t)) * x (idx t) = y t
      rw [hxt, mul_div_cancel₀ _ hnz]
    have hkerW_ge : ch.m ≤ finrank F (LinearMap.ker evW) := by
      let emb : D.Vsub ch →ₗ[F] LinearMap.ker evW :=
        { toFun := fun v => ⟨⟨L0 * v.1, Submodule.mem_sup_right ⟨v.1, v.2, rfl⟩⟩, by
            rw [LinearMap.mem_ker]; funext t
            have h0 : L0 (idx t) = 0 := congrFun hcL0_ker t
            change L0 (idx t) * v.1 (idx t) = 0; rw [h0, zero_mul]⟩
          map_add' := fun _ _ => Subtype.ext (Subtype.ext (mul_add L0 _ _))
          map_smul' := fun c _ => Subtype.ext (Subtype.ext (by
            funext s'; simp only [RingHom.id_apply, SetLike.val_smul, Pi.mul_apply, Pi.smul_apply,
              smul_eq_mul]; ring)) }
      have hemb_inj : Function.Injective emb := fun v₁ v₂ heq => by
        apply Subtype.ext; by_contra hne
        exact D.mul_ne_zero_of_mem_U_V ch hL0_mem hL0_ne (Submodule.sub_mem _ v₁.2 v₂.2)
          (sub_ne_zero.mpr hne) (by rw [mul_sub]; exact sub_eq_zero.mpr (congrArg (fun z => z.1.1) heq))
      have h1 := (LinearEquiv.ofInjective emb hemb_inj).finrank_eq
      have h2 := Submodule.finrank_le (LinearMap.range emb)
      rw [D.finrank_Vsub ch] at h1
      exact h1.le.trans h2
    have hrn := evW.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hevW_surj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    change ch.m + rz ≤ finrank F W
    omega
  apply (ZariskiOpen.of_matrix_rank_ge Msq (ch.m + rz) ⟨Sum.elim cL0 c10, hwit⟩).mono
  intro cc hcc
  change ch.m + rz ≤ finrank F (LinearMap.range (Msq.map (MvPolynomial.eval cc)).mulVecLin) at hcc
  rwa [hMsq_range cc] at hcc

/-- §5 Generic quadric open set 2 (when `0 < z`): `m + 3 ≤ finrank (U²Z ⊔ L V)` is Zariski-open
    in `cL : Fin n → F` for `n = 4`. -/
private lemma star_O_sq2_open [Infinite F] (D : MPDecomp F T) (ch : Chart F T)
    (hn4 : ch.n = 4) (hz : 0 < finrank F (D.Zsub ch)) :
    ZariskiOpen { cL : Fin ch.n → F |
      let L := ∑ i : Fin ch.n, cL i • D.uVec ch i
      ch.m + 3 ≤ finrank F (D.U2Zsub ch ⊔ (D.Vsub ch).map (diagMul L) : Submodule F (D.Idx → F)) } := by
  set u2d := finrank F (D.U2Zsub ch)
  let bU2 := Module.finBasis F (D.U2Zsub ch)
  let Msq : Matrix D.Idx (Fin u2d ⊕ Fin ch.m) (MvPolynomial (Fin ch.n) F) :=
    fun s' col =>
      match col with
      | Sum.inl a => MvPolynomial.C ((bU2 a).1 s')
      | Sum.inr j =>
        (∑ r : Fin ch.n, MvPolynomial.C (D.uVec ch r s') * MvPolynomial.X r) *
        MvPolynomial.C (D.vVec ch j s')
  have hMsq_range : ∀ cL : Fin ch.n → F,
      let L := ∑ i : Fin ch.n, cL i • D.uVec ch i
      LinearMap.range (Msq.map (MvPolynomial.eval cL)).mulVecLin =
        D.U2Zsub ch ⊔ (D.Vsub ch).map (diagMul L) := by
    intro cL L
    have hent : ∀ (s' : D.Idx) (col : Fin u2d ⊕ Fin ch.m),
        (Msq.map (MvPolynomial.eval cL)) s' col =
        match col with
        | Sum.inl a => (bU2 a).1 s'
        | Sum.inr j => L s' * D.vVec ch j s' := by
      intro s' col
      cases col with
      | inl a => rw [Matrix.map_apply]; dsimp only [Msq]; exact MvPolynomial.eval_C _
      | inr j =>
        rw [Matrix.map_apply]; dsimp only [Msq]
        simp only [map_mul, map_sum, MvPolynomial.eval_C,
          MvPolynomial.eval_X, L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        congr 1; apply Finset.sum_congr rfl; intro r _; ring
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hsplit : (Msq.map (MvPolynomial.eval cL)).mulVec x =
          (∑ a : Fin u2d, x (Sum.inl a) • (bU2 a).1) +
          L * (∑ j : Fin ch.m, x (Sum.inr j) • D.vVec ch j) := by
        funext s'
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hent, Pi.add_apply,
          Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        congr 1 <;> (apply Finset.sum_congr rfl; intro _ _; ring)
      change (Msq.map (MvPolynomial.eval cL)).mulVec x ∈ _
      rw [hsplit]
      exact Submodule.add_mem_sup
        (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (bU2 a).2)
        ⟨_, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), rfl⟩
    · refine sup_le ?_ ?_
      · intro w hw
        let d := bU2.repr ⟨w, hw⟩
        have hw_eq : w = ∑ a : Fin u2d, d a • (bU2 a).1 := by
          have := congrArg Subtype.val (bU2.sum_repr ⟨w, hw⟩).symm
          simp only [Submodule.coe_sum, SetLike.val_smul] at this
          exact this
        refine ⟨Sum.elim d 0, ?_⟩
        funext s'
        change (Msq.map (MvPolynomial.eval cL)).mulVec (Sum.elim d 0) s' = w s'
        rw [hw_eq]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hent, Sum.elim_inl,
          Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl; intro a _; ring
      · rintro _ ⟨v, hvV, rfl⟩
        have hv' : v ∈ Submodule.span F (Set.range (D.vVec ch)) := hvV
        rw [Submodule.mem_span_range_iff_exists_fun] at hv'
        obtain ⟨α, rfl⟩ := hv'
        refine ⟨Sum.elim 0 α, ?_⟩
        funext s'
        change (Msq.map (MvPolynomial.eval cL)).mulVec (Sum.elim 0 α) s' = _
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hent, Sum.elim_inl,
          Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
          diagMul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
  -- Witness `cL0`: pick `0 ≠ x ∈ Zsub`, pick 3 surjective coords of `x U`, kill them with `L0 ≠ 0`,
  -- and use the 3 squares `x * u_r² ∈ U2Zsub`!
  have hZne : D.Zsub ch ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hz; omega
  obtain ⟨x, hxZ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZne
  let xU : Submodule F (D.Idx → F) := (D.Usub ch).map (diagMul x)
  have hxU_dim : finrank F xU = ch.n := by
    have hinj : Function.Injective ((diagMul x).domRestrict (D.Usub ch)) := fun u₁ u₂ h => by
      apply Subtype.ext; by_contra hne
      have hdiff : (u₁.1 - u₂.1) * x = 0 := by
        have : x * (u₁.1 - u₂.1) = 0 := by
          change diagMul x (u₁.1 - u₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr h
        rwa [mul_comm] at this
      exact D.mul_ne_zero_of_mem_U_Z ch (Submodule.sub_mem _ u₁.2 u₂.2) (sub_ne_zero.mpr hne)
        hxZ hx0 hdiff
    have hrn := ((diagMul x).domRestrict (D.Usub ch)).finrank_range_add_finrank_ker
    have hr : LinearMap.range ((diagMul x).domRestrict (D.Usub ch)) = xU := by
      ext y; simp [xU, Submodule.mem_map]
    rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Usub ch] at hrn
    exact hrn
  obtain ⟨idx, hsurj⟩ := exists_surj_coords xU 3 (by rw [hxU_dim]; omega)
  have hex_ur : ∀ r : Fin 3, ∃ u ∈ D.Usub ch, ∀ t : Fin 3, (x * u) (idx t) = if t = r then 1 else 0 := by
    intro r
    obtain ⟨⟨w, u, hu, rfl⟩, hwt⟩ := hsurj (Pi.single r 1)
    exact ⟨u, hu, fun t => by simpa [Pi.single_apply] using congrFun hwt t⟩
  choose ur hur_mem hur_eval using hex_ur
  have hx_idx_nz : ∀ r : Fin 3, x (idx r) ≠ 0 := fun r h0 => by
    have h1 := hur_eval r r; simp [h0] at h1
  have hur_diag_nz : ∀ r : Fin 3, ur r (idx r) ≠ 0 := fun r h0 => by
    have h1 := hur_eval r r; simp [h0] at h1
  have hur_off_zero : ∀ r t : Fin 3, t ≠ r → ur r (idx t) = 0 := fun r t htr => by
    have h0 := hur_eval r t; simp only [Pi.mul_apply, ite_eq_right htr] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hx_idx_nz t)
  let evU : (Fin ch.n → F) →ₗ[F] (Fin 3 → F) :=
    { toFun := fun c t => (∑ i : Fin ch.n, c i • D.uVec ch i) (idx t)
      map_add' := fun _ _ => by funext t; simp [Finset.sum_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        funext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply,
          Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring }
  have hker_ne : LinearMap.ker evU ≠ ⊥ := fun hbot => by
    have hrn := evU.finrank_range_add_finrank_ker
    rw [hbot, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    have hle : finrank F (LinearMap.range evU) ≤ 3 := by
      have := Submodule.finrank_le (LinearMap.range evU)
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    omega
  obtain ⟨cL0, hcL0_ker, hcL0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let L0 := ∑ i : Fin ch.n, cL0 i • D.uVec ch i
  have hL0_mem : L0 ∈ D.Usub ch :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hL0_ne : L0 ≠ 0 := fun h0 =>
    hcL0_ne (funext (Fintype.linearIndependent_iff.mp (D.uVec_linearIndependent ch) cL0 h0))
  have hwit : ch.m + 3 ≤ finrank F (LinearMap.range (Msq.map (MvPolynomial.eval cL0)).mulVecLin) := by
    rw [hMsq_range cL0]
    let W : Submodule F (D.Idx → F) := D.U2Zsub ch ⊔ (D.Vsub ch).map (diagMul L0)
    let evW : W →ₗ[F] (Fin 3 → F) :=
      { toFun := fun w t => w.1 (idx t)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hevW_surj : Function.Surjective evW := fun y => by
      let w : D.Idx → F := ∑ r : Fin 3, (y r / ur r (idx r)) • (ur r * (ur r * x))
      have hw_mem : w ∈ D.U2Zsub ch := Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ _ (D.mul_mul_mem_U2Zsub ch (hur_mem r) (hur_mem r) hxZ)
      refine ⟨⟨w, Submodule.mem_sup_left hw_mem⟩, ?_⟩
      funext t
      simp only [evW, LinearMap.coe_mk, AddHom.coe_mk, w, Finset.sum_apply, Pi.smul_apply,
        Pi.mul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single t]
      · have h1 := hur_eval t t; simp only [Pi.mul_apply, ↓reduceIte] at h1
        calc y t / ur t (idx t) * (ur t (idx t) * (ur t (idx t) * x (idx t)))
            = (y t / ur t (idx t) * ur t (idx t)) * (x (idx t) * ur t (idx t)) := by ring
          _ = y t := by rw [div_mul_cancel₀ _ (hur_diag_nz t), h1, mul_one]
      · intro r _ hr
        rw [hur_off_zero r t (Ne.symm hr), zero_mul, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ t)).elim
    have hkerW_ge : ch.m ≤ finrank F (LinearMap.ker evW) := by
      let emb : D.Vsub ch →ₗ[F] LinearMap.ker evW :=
        { toFun := fun v => ⟨⟨L0 * v.1, Submodule.mem_sup_right ⟨v.1, v.2, rfl⟩⟩, by
            rw [LinearMap.mem_ker]; funext t
            have h0 : L0 (idx t) = 0 := congrFun hcL0_ker t
            change L0 (idx t) * v.1 (idx t) = 0; rw [h0, zero_mul]⟩
          map_add' := fun _ _ => Subtype.ext (Subtype.ext (mul_add L0 _ _))
          map_smul' := fun c _ => Subtype.ext (Subtype.ext (by
            funext s'; simp only [RingHom.id_apply, SetLike.val_smul, Pi.mul_apply, Pi.smul_apply,
              smul_eq_mul]; ring)) }
      have hemb_inj : Function.Injective emb := fun v₁ v₂ heq => by
        apply Subtype.ext; by_contra hne
        exact D.mul_ne_zero_of_mem_U_V ch hL0_mem hL0_ne (Submodule.sub_mem _ v₁.2 v₂.2)
          (sub_ne_zero.mpr hne) (by rw [mul_sub]; exact sub_eq_zero.mpr (congrArg (fun z => z.1.1) heq))
      have h1 := (LinearEquiv.ofInjective emb hemb_inj).finrank_eq
      have h2 := Submodule.finrank_le (LinearMap.range emb)
      rw [D.finrank_Vsub ch] at h1
      exact h1.le.trans h2
    have hrn := evW.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hevW_surj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    change ch.m + 3 ≤ finrank F W
    omega
  apply (ZariskiOpen.of_matrix_rank_ge Msq (ch.m + 3) ⟨cL0, hwit⟩).mono
  intro cL hcL
  change ch.m + 3 ≤ finrank F (LinearMap.range (Msq.map (MvPolynomial.eval cL)).mulVecLin) at hcL
  rwa [hMsq_range cL] at hcL

/-- The first displacement rank is the increment of the two-row span. -/
lemma Frame.pivot_rank {D : MPDecomp F T} {ch : Chart F T} (fr : Frame D ch)
    (r₀ : Fin (ch.n - 1))
    (hrho_r : finrank F ((D.Vsub ch).map (diagMul fr.L) ⊔
      (D.Vsub ch).map (diagMul (fr.uBase ⟨r₀.1 + 1, by omega⟩)) : Submodule F (D.Idx → F)) =
      ch.m + D.rhoMax ch) :
    finrank F (LinearMap.range (fr.Fmap r₀)) = D.rhoMax ch := by
  let I := LinearMap.range (fr.Fmap r₀)
  let u_r := fr.uBase ⟨r₀.1 + 1, by omega⟩
  let ρ := D.rhoMax ch
  let Psub : Submodule F (D.Idx → F) := fr.Jsub ⊔ (D.Vsub ch).map (diagMul u_r)
  have hP_le_H : Psub ≤ D.Hker := sup_le fr.Jsub_le_Hker (by
    rintro _ ⟨v, hv, rfl⟩; exact D.UVsub_le_Hker ch (D.mul_mem_UVsub ch (fr.uBase_mem_Usub _) hv))
  let PinH : Submodule F D.Hker := Psub.comap D.Hker.subtype
  have hJinH_le : fr.JinH ≤ PinH := fun x hx => Submodule.mem_sup_left hx
  have hI_eq : I = PinH.map fr.JinH.mkQ := by
    apply le_antisymm
    · rintro _ ⟨⟨_, v, hvV, rfl⟩, rfl⟩
      have hmul : fr.SWord r₀ * (fr.L * v) = u_r * v := by rw [← mul_assoc, fr.SWord_mul_L]
      refine ⟨⟨fr.SWord r₀ * (fr.L * v), hP_le_H (by rw [hmul]; exact Submodule.mem_sup_right ⟨v, hvV, rfl⟩)⟩,
        by change fr.SWord r₀ * (fr.L * v) ∈ Psub; rw [hmul]; exact Submodule.mem_sup_right ⟨v, hvV, rfl⟩, rfl⟩
    · rintro _ ⟨⟨w, hwH⟩, hwP, rfl⟩
      have hwP' : w ∈ Psub := hwP
      rw [Submodule.mem_sup] at hwP'
      obtain ⟨a, haJ, _, ⟨v, hvV, rfl⟩, rfl⟩ := hwP'
      have hmul : fr.SWord r₀ * (fr.L * v) = u_r * v := by rw [← mul_assoc, fr.SWord_mul_L]
      refine ⟨⟨fr.L * v, ⟨v, hvV, rfl⟩⟩, ?_⟩
      change fr.JinH.mkQ ⟨fr.SWord r₀ * (fr.L * v), _⟩ = fr.JinH.mkQ ⟨a + diagMul u_r v, hwH⟩
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change fr.SWord r₀ * (fr.L * v) - (a + u_r * v) ∈ fr.Jsub
      rw [hmul]
      have hsub : u_r * v - (a + u_r * v) = -a := by abel
      rw [hsub]; exact Submodule.neg_mem _ haJ
  have hPinH_dim : finrank F PinH = finrank F Psub := by
    have hmap : PinH.map D.Hker.subtype = Psub :=
      Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hP_le_H)
    exact (Submodule.equivMapOfInjective D.Hker.subtype Subtype.val_injective PinH).finrank_eq.trans
      (by rw [hmap])
  have hJinH_dim : finrank F fr.JinH = ch.m := by
    have hmap : fr.JinH.map D.Hker.subtype = fr.Jsub :=
      Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact fr.Jsub_le_Hker)
    exact (Submodule.equivMapOfInjective D.Hker.subtype Subtype.val_injective fr.JinH).finrank_eq.trans
      (by rw [hmap, fr.finrank_Jsub])
  have hP_eq : finrank F Psub = ch.m + ρ := hrho_r
  have hadd : finrank F I + ch.m = ch.m + ρ := by
    have h := finrank_map_mkQ_add hJinH_le
    rw [← hI_eq, hPinH_dim, hJinH_dim, hP_eq] at h
    exact h
  change finrank F I = ρ
  omega

/-- Per-pivot analysis for §5 (`n = 4, defect = 0`): given ANY pivot `r₀ : Fin (ch.n - 1)` in a
    `Frame` achieving maximal pair rank `ρ = D.rhoMax ch` and vertical rank `τ = tauOf L u_{r₀+1}`:
    1. `τ ≤ ρ` and `q - ρ ≤ 2 * τ` (`a := 2 * τ - (q - ρ) ≥ 0`)
    2. `finrank (M_J.map (Fmap r₀)) = ρ - τ` and `((u_{r₀+1}² Z ⊔ L V) / L V)` lies inside `M_J.map (Fmap r₀)`
    3. `finrank (D.UZsub ch) ≤ ch.m - τ + 2 * (2 * τ - (q - ρ))`
    4. If `2 * τ = q - ρ` (`a = 0`), then `((U2Zsub).comap Hker.subtype).map JinH.mkQ ≤ range (Fmap r₀)`.
    5. `finrank (ker G₁ ⊓ ker G₂) = ch.m - τ` (for the other two maps `r₁, r₂`). -/
private lemma star_pivot_analysis [Infinite F] (D : MPDecomp F T) (ch : Chart F T)
    (hn4 : ch.n = 4) (fr : Frame D ch) (r₀ : Fin (ch.n - 1))
    (hrho_r : finrank F ((D.Vsub ch).map (diagMul fr.L) ⊔
      (D.Vsub ch).map (diagMul (fr.uBase ⟨r₀.1 + 1, by omega⟩)) : Submodule F (D.Idx → F)) =
      ch.m + D.rhoMax ch) :
    let q := finrank F (D.UVsub ch) - ch.m
    let ρ := D.rhoMax ch
    let u_r := fr.uBase ⟨r₀.1 + 1, by omega⟩
    let τ := D.tauOf ch fr.L u_r
    let I := LinearMap.range (fr.Fmap r₀)
    let r₁ : Fin (ch.n - 1) := ⟨(r₀.1 + 1) % 3, by omega⟩
    let r₂ : Fin (ch.n - 1) := ⟨(r₀.1 + 2) % 3, by omega⟩
    let G₁ := I.mkQ.comp (fr.Fmap r₁)
    let G₂ := I.mkQ.comp (fr.Fmap r₂)
    finrank F I = ρ ∧
    finrank F (LinearMap.ker G₁ ⊓ LinearMap.ker G₂ : Submodule F fr.Jsub) = ch.m - τ ∧
    τ ≤ ρ ∧
    q - ρ ≤ 2 * τ ∧
    finrank F ((D.Zsub ch).map (diagMul (u_r * u_r)) ⊔ fr.Jsub : Submodule F (D.Idx → F)) - ch.m ≤
      ρ - τ ∧
    finrank F (D.UZsub ch) ≤ ch.m - τ + 2 * (2 * τ - (q - ρ)) ∧
    (2 * τ = q - ρ →
      ((D.U2Zsub ch).comap D.Hker.subtype).map fr.JinH.mkQ ≤ I) := by
  intro q ρ u_r τ I r₁ r₂ G₁ G₂
  have hne01 : r₀ ≠ r₁ := fun h => by have := congrArg Fin.val h; dsimp [r₁] at this; omega
  have hne02 : r₀ ≠ r₂ := fun h => by have := congrArg Fin.val h; dsimp [r₂] at this; omega
  have hne12 : r₁ ≠ r₂ := fun h => by have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega
  have hcover : ∀ r : Fin (ch.n - 1), r = r₀ ∨ r = r₁ ∨ r = r₂ := fun r => by
    by_cases h0 : r.1 = r₀.1
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : r.1 = (r₀.1 + 1) % 3
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext (by dsimp [r₂]; omega)))
  have hdim_I : finrank F I = ρ := fr.pivot_rank r₀ hrho_r
  -- Perturbation maximality: for any `r`, `Fmap r (ker (Fmap r₀)) ≤ I`!
  have hker_le_M : LinearMap.ker (fr.Fmap r₀) ≤ LinearMap.ker G₁ ⊓ LinearMap.ker G₂ := by
    have hstep : ∀ s : Fin (ch.n - 1), ∀ v ∈ LinearMap.ker (fr.Fmap r₀), fr.Fmap s v ∈ I := by
      intro s
      apply perturbation_ker_le_range (fr.Fmap r₀) (fr.Fmap s)
      intro ε
      rw [hdim_I]
      let uε : D.Idx → F := u_r + ε • fr.uBase ⟨s.1 + 1, by omega⟩
      have huε_mem : uε ∈ D.Usub ch :=
        Submodule.add_mem _ (fr.uBase_mem_Usub _) (Submodule.smul_mem _ _ (fr.uBase_mem_Usub _))
      let Pε : Submodule F (D.Idx → F) := fr.Jsub ⊔ (D.Vsub ch).map (diagMul uε)
      have hPε_le_H : Pε ≤ D.Hker := sup_le fr.Jsub_le_Hker (by
        rintro _ ⟨v, hv, rfl⟩; exact D.UVsub_le_Hker ch (D.mul_mem_UVsub ch huε_mem hv))
      let PεinH : Submodule F D.Hker := Pε.comap D.Hker.subtype
      have hle_Pε : LinearMap.range (fr.Fmap r₀ + ε • fr.Fmap s) ≤ PεinH.map fr.JinH.mkQ := by
        rintro _ ⟨⟨_, v, hvV, rfl⟩, rfl⟩
        have hmul : fr.SWord r₀ * (fr.L * v) + ε • (fr.SWord s * (fr.L * v)) = uε * v := by
          rw [← mul_assoc, fr.SWord_mul_L, ← mul_assoc, fr.SWord_mul_L]
          funext t; simp [uε, u_r, add_mul, mul_assoc]
        refine ⟨⟨uε * v, hPε_le_H (Submodule.mem_sup_right ⟨v, hvV, rfl⟩)⟩,
          Submodule.mem_sup_right ⟨v, hvV, rfl⟩, ?_⟩
        change fr.JinH.mkQ ⟨uε * v, _⟩ =
          fr.JinH.mkQ ⟨fr.SWord r₀ * (fr.L * v), _⟩ + ε • fr.JinH.mkQ ⟨fr.SWord s * (fr.L * v), _⟩
        rw [← map_smul, ← map_add]
        congr 1; apply Subtype.ext; exact hmul.symm
      have hJinH_le_Pε : fr.JinH ≤ PεinH := fun x hx => Submodule.mem_sup_left hx
      have hadd := finrank_map_mkQ_add hJinH_le_Pε
      have hPεinH_dim : finrank F PεinH = finrank F Pε := by
        have hmap : PεinH.map D.Hker.subtype = Pε :=
          Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hPε_le_H)
        exact (Submodule.equivMapOfInjective D.Hker.subtype Subtype.val_injective PεinH).finrank_eq.trans
          (by rw [hmap])
      have hJinH_dim : finrank F fr.JinH = ch.m := by
        have hmap : fr.JinH.map D.Hker.subtype = fr.Jsub :=
          Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact fr.Jsub_le_Hker)
        exact (Submodule.equivMapOfInjective D.Hker.subtype Subtype.val_injective fr.JinH).finrank_eq.trans
          (by rw [hmap, fr.finrank_Jsub])
      have hPε_le : finrank F Pε ≤ ch.m + ρ := (D.rhoMax_spec ch).2 fr.L fr.L_mem_Usub uε huε_mem
      have hmono : finrank F (LinearMap.range (fr.Fmap r₀ + ε • fr.Fmap s)) ≤
          finrank F (PεinH.map fr.JinH.mkQ) := Submodule.finrank_mono hle_Pε
      have hadd' : finrank F (PεinH.map fr.JinH.mkQ) + ch.m = finrank F Pε := by
        have h := finrank_map_mkQ_add hJinH_le_Pε
        rw [hPεinH_dim, hJinH_dim] at h
        exact h
      omega
    intro v hv
    exact ⟨(Submodule.Quotient.mk_eq_zero I).mpr (hstep r₁ v hv),
           (Submodule.Quotient.mk_eq_zero I).mpr (hstep r₂ v hv)⟩
  -- Identify `MJ := ker G₁ ⊓ ker G₂` with `diagMul L (Msub L u_r)`!
  let MJ : Submodule F fr.Jsub := LinearMap.ker G₁ ⊓ LinearMap.ker G₂
  have hMJ_equiv : ∀ (w : D.Idx → F) (hwV : w ∈ D.Vsub ch),
      (⟨fr.L * w, ⟨w, hwV, rfl⟩⟩ : fr.Jsub) ∈ MJ ↔ w ∈ D.Msub ch fr.L u_r := by
    intro w hwV
    have hmem_I_iff : ∀ r : Fin (ch.n - 1),
        fr.Fmap r ⟨fr.L * w, ⟨w, hwV, rfl⟩⟩ ∈ I ↔
          fr.uBase ⟨r.1 + 1, by omega⟩ * w ∈
            (D.Vsub ch).map (diagMul fr.L) ⊔ (D.Vsub ch).map (diagMul u_r) := by
      intro r; constructor
      · rintro ⟨⟨_, v, hvV, rfl⟩, heq⟩
        have hdiff := (Submodule.Quotient.mk_eq_zero fr.JinH).mp (sub_eq_zero.mpr heq)
        obtain ⟨v', hv'V, hv'eq⟩ := hdiff
        have hmul0 : fr.SWord r₀ * (fr.L * v) = u_r * v := by rw [← mul_assoc, fr.SWord_mul_L]
        have hmulr : fr.SWord r * (fr.L * w) = fr.uBase ⟨r.1 + 1, by omega⟩ * w := by
          rw [← mul_assoc, fr.SWord_mul_L]
        have hv'eq' : fr.L * v' = fr.SWord r₀ * (fr.L * v) - fr.SWord r * (fr.L * w) := hv'eq
        have hsub : u_r * v - fr.uBase ⟨r.1 + 1, by omega⟩ * w = fr.L * v' := by
          rw [hmul0, hmulr] at hv'eq'; exact hv'eq'.symm
        have heq_w : fr.uBase ⟨r.1 + 1, by omega⟩ * w = fr.L * (-v') + u_r * v := by
          rw [mul_neg, ← hsub]; abel
        rw [heq_w]
        exact Submodule.add_mem_sup ⟨-v', Submodule.neg_mem _ hv'V, rfl⟩ ⟨v, hvV, rfl⟩
      · intro hmem
        rw [Submodule.mem_sup] at hmem
        obtain ⟨_, ⟨v', hv'V, rfl⟩, _, ⟨v, hvV, rfl⟩, heq⟩ := hmem
        refine ⟨⟨fr.L * v, ⟨v, hvV, rfl⟩⟩, ?_⟩
        change fr.JinH.mkQ ⟨fr.SWord r₀ * (fr.L * v), _⟩ = fr.JinH.mkQ ⟨fr.SWord r * (fr.L * w), _⟩
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change fr.SWord r₀ * (fr.L * v) - fr.SWord r * (fr.L * w) ∈ fr.Jsub
        rw [← mul_assoc, fr.SWord_mul_L, ← mul_assoc, fr.SWord_mul_L]
        have hsub : u_r * v - fr.uBase ⟨r.1 + 1, by omega⟩ * w = fr.L * (-v') := by
          rw [← heq, mul_neg]; change u_r * v - (fr.L * v' + u_r * v) = -(fr.L * v'); abel
        rw [hsub]
        exact ⟨-v', Submodule.neg_mem _ hv'V, rfl⟩
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨hwV, fun u hu => ?_⟩
      rw [← fr.span_uBase, Submodule.mem_span_range_iff_exists_fun] at hu
      obtain ⟨c, rfl⟩ := hu
      have hsplit : (∑ t : Fin ch.n, c t • fr.uBase t) * w =
          ∑ t : Fin ch.n, c t • (fr.uBase t * w) := by
        funext s'; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
      rw [hsplit]
      refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
      by_cases ht0 : t.1 = 0
      · have : t = ⟨0, by omega⟩ := Fin.ext ht0
        rw [this]; exact Submodule.mem_sup_left ⟨w, hwV, rfl⟩
      · let r : Fin (ch.n - 1) := ⟨t.1 - 1, by omega⟩
        rcases hcover r with hr | hr | hr
        · have ht_eq : t = ⟨r₀.1 + 1, by omega⟩ :=
            Fin.ext (by have := congrArg Fin.val hr; dsimp [r] at this ⊢; omega)
          rw [ht_eq]; exact Submodule.mem_sup_right ⟨w, hwV, rfl⟩
        · have ht_eq : t = ⟨r₁.1 + 1, by omega⟩ :=
            Fin.ext (by have := congrArg Fin.val hr; dsimp [r] at this ⊢; omega)
          rw [ht_eq]; exact (hmem_I_iff r₁).mp ((Submodule.Quotient.mk_eq_zero I).mp h1)
        · have ht_eq : t = ⟨r₂.1 + 1, by omega⟩ :=
            Fin.ext (by have := congrArg Fin.val hr; dsimp [r] at this ⊢; omega)
          rw [ht_eq]; exact (hmem_I_iff r₂).mp ((Submodule.Quotient.mk_eq_zero I).mp h2)
    · intro hM
      exact ⟨(Submodule.Quotient.mk_eq_zero I).mpr ((hmem_I_iff r₁).mpr (hM.2 _ (fr.uBase_mem_Usub _))),
             (Submodule.Quotient.mk_eq_zero I).mpr ((hmem_I_iff r₂).mpr (hM.2 _ (fr.uBase_mem_Usub _)))⟩
  have hMJ_dim : finrank F MJ = ch.m - τ := by
    have hL_ne : fr.L ≠ 0 := by
      change fr.uBase ⟨0, by omega⟩ ≠ 0; exact fr.uBase_linearIndependent.ne_zero ⟨0, by omega⟩
    let iso : D.Msub ch fr.L u_r →ₗ[F] MJ :=
      { toFun := fun v => ⟨⟨fr.L * v.1, ⟨v.1, v.2.1, rfl⟩⟩, (hMJ_equiv v.1 v.2.1).mpr v.2⟩
        map_add' := fun _ _ => Subtype.ext (Subtype.ext (mul_add fr.L _ _))
        map_smul' := fun c _ => Subtype.ext (Subtype.ext (by
          funext s'; simp only [RingHom.id_apply, SetLike.val_smul, Pi.mul_apply, Pi.smul_apply,
            smul_eq_mul]; ring)) }
    have hiso_bij : Function.Bijective iso := by
      refine ⟨fun v₁ v₂ heq => ?_, fun w => ?_⟩
      · apply Subtype.ext; by_contra hne
        exact D.mul_ne_zero_of_mem_U_V ch fr.L_mem_Usub hL_ne
          (Submodule.sub_mem _ v₁.2.1 v₂.2.1) (sub_ne_zero.mpr hne)
          (by rw [mul_sub]; exact sub_eq_zero.mpr (congrArg (fun z => z.1.1) heq))
      · obtain ⟨v, hvV, hv_eq⟩ := w.1.2
        have hw_eq : (⟨fr.L * v, ⟨v, hvV, rfl⟩⟩ : fr.Jsub) = w.1 := Subtype.ext hv_eq
        have hvM : v ∈ D.Msub ch fr.L u_r := (hMJ_equiv v hvV).mp (hw_eq ▸ w.2)
        exact ⟨⟨v, hvM⟩, Subtype.ext hw_eq⟩
    have hle_m : finrank F (D.Msub ch fr.L u_r) ≤ ch.m := by
      rw [← D.finrank_Vsub ch]
      exact Submodule.finrank_mono (fun v hv => hv.1)
    rw [← (LinearEquiv.ofBijective iso hiso_bij).finrank_eq]
    change finrank F (D.Msub ch fr.L u_r) = ch.m - (ch.m - finrank F (D.Msub ch fr.L u_r))
    omega
  -- `dim (MJ.map (Fmap r₀)) = ρ - τ` and `τ ≤ ρ`!
  have hFMJ_dim : finrank F (MJ.map (fr.Fmap r₀)) + (ch.m - ρ) = ch.m - τ ∧ τ ≤ ρ := by
    have hrn0 : ρ + finrank F (LinearMap.ker (fr.Fmap r₀)) = ch.m := by
      have h := (fr.Fmap r₀).finrank_range_add_finrank_ker
      rw [hdim_I, fr.finrank_Jsub] at h
      exact h
    have hrnM : finrank F (MJ.map (fr.Fmap r₀)) + finrank F (LinearMap.ker (fr.Fmap r₀)) = ch.m - τ := by
      have h := finrank_map_add_finrank_inf_ker (fr.Fmap r₀) MJ
      rw [inf_eq_right.mpr hker_le_M, hMJ_dim] at h
      exact h
    have hker_le : finrank F (LinearMap.ker (fr.Fmap r₀)) ≤ ch.m - τ := by
      rw [← hMJ_dim]; exact Submodule.finrank_mono hker_le_M
    have htau_le_m : τ ≤ ch.m := by change ch.m - finrank F _ ≤ ch.m; omega
    exact ⟨by omega, by omega⟩
  -- Horizontal map `Hbar : (Jsub ⧸ MJ) × (Jsub ⧸ MJ) →ₗ[F] (Dquot ⧸ I)` has range dim `q - ρ` and ker dim `a = 2τ - (q - ρ)`!
  let G₁bar : (fr.Jsub ⧸ MJ) →ₗ[F] (fr.Dquot ⧸ I) :=
    MJ.liftQ G₁ (fun v hv => hv.1)
  let G₂bar : (fr.Jsub ⧸ MJ) →ₗ[F] (fr.Dquot ⧸ I) :=
    MJ.liftQ G₂ (fun v hv => hv.2)
  let Hbar : ((fr.Jsub ⧸ MJ) × (fr.Jsub ⧸ MJ)) →ₗ[F] (fr.Dquot ⧸ I) :=
    { toFun := fun p => G₁bar p.1 + G₂bar p.2
      map_add' := fun _ _ => by simp [map_add]; abel
      map_smul' := fun _ _ => by simp [map_smul] }
  have hHbar_range : LinearMap.range Hbar =
      (⨆ r : Fin (ch.n - 1), LinearMap.range (fr.Fmap r) : Submodule F fr.Dquot).map I.mkQ := by
    apply le_antisymm
    · rintro _ ⟨⟨x₁, x₂⟩, rfl⟩
      obtain ⟨v₁, rfl⟩ := Submodule.Quotient.mk_surjective MJ x₁
      obtain ⟨v₂, rfl⟩ := Submodule.Quotient.mk_surjective MJ x₂
      change I.mkQ (fr.Fmap r₁ v₁) + I.mkQ (fr.Fmap r₂ v₂) ∈ _
      rw [← map_add]
      exact ⟨fr.Fmap r₁ v₁ + fr.Fmap r₂ v₂,
        Submodule.add_mem _ (le_iSup (fun r => LinearMap.range (fr.Fmap r)) r₁ ⟨v₁, rfl⟩)
          (le_iSup (fun r => LinearMap.range (fr.Fmap r)) r₂ ⟨v₂, rfl⟩), rfl⟩
    · rw [Submodule.map_le_iff_le_comap]
      apply iSup_le; intro r
      rintro _ ⟨v, rfl⟩
      change I.mkQ (fr.Fmap r v) ∈ LinearMap.range Hbar
      rcases hcover r with rfl | rfl | rfl
      · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero I).mpr ⟨v, rfl⟩]; exact Submodule.zero_mem _
      · exact ⟨(MJ.mkQ v, 0), by simp [Hbar, G₁bar, G₂bar, G₁]⟩
      · exact ⟨(0, MJ.mkQ v), by simp [Hbar, G₁bar, G₂bar, G₂]⟩
  have hq_add := fr.finrank_sup_range_Fmap
  have hHbar_rk : finrank F (LinearMap.range Hbar) = q - ρ := by
    have hI_le : I ≤ ⨆ r : Fin (ch.n - 1), LinearMap.range (fr.Fmap r) :=
      le_iSup (fun r => LinearMap.range (fr.Fmap r)) r₀
    have hadd := finrank_map_mkQ_add hI_le
    rw [← hHbar_range, hdim_I] at hadd
    omega
  have hquotMJ_dim : finrank F (fr.Jsub ⧸ MJ) = τ := by
    have h := Submodule.finrank_quotient_add_finrank MJ
    rw [hMJ_dim, fr.finrank_Jsub] at h
    have hle : finrank F (D.Msub ch fr.L u_r) ≤ ch.m := by
      rw [← D.finrank_Vsub ch]; exact Submodule.finrank_mono (fun v hv => hv.1)
    change finrank F (fr.Jsub ⧸ MJ) + (ch.m - (ch.m - finrank F (D.Msub ch fr.L u_r))) = ch.m at h
    change finrank F (fr.Jsub ⧸ MJ) = ch.m - finrank F (D.Msub ch fr.L u_r)
    omega
  have hHbar_rn := Hbar.finrank_range_add_finrank_ker
  rw [hHbar_rk, Module.finrank_prod, hquotMJ_dim] at hHbar_rn
  have hqrho_le_2tau : q - ρ ≤ 2 * τ := by omega
  have hkerH_dim : finrank F (LinearMap.ker Hbar) = 2 * τ - (q - ρ) := by omega
  -- `u_r² Z ⊔ L V` modulo `L V` lies in `MJ.map (Fmap r₀)`!
  have hsq1_le : finrank F ((D.Zsub ch).map (diagMul (u_r * u_r)) ⊔ fr.Jsub : Submodule F (D.Idx → F)) -
      ch.m ≤ ρ - τ := by
    let Wsq : Submodule F (D.Idx → F) := (D.Zsub ch).map (diagMul (u_r * u_r)) ⊔ fr.Jsub
    have hWsq_le_H : Wsq ≤ D.Hker := sup_le (by
      rintro _ ⟨x, hxZ, rfl⟩
      have hcomm : (u_r * u_r) * x = u_r * (u_r * x) := mul_assoc _ _ _
      change (u_r * u_r) * x ∈ D.Hker; rw [hcomm]
      exact D.UVsub_le_Hker ch (D.U2Zsub_le_UVsub ch (D.mul_mul_mem_U2Zsub ch
        (fr.uBase_mem_Usub _) (fr.uBase_mem_Usub _) hxZ))) fr.Jsub_le_Hker
    let WsqinH : Submodule F D.Hker := Wsq.comap D.Hker.subtype
    have hle_FMJ : WsqinH.map fr.JinH.mkQ ≤ MJ.map (fr.Fmap r₀) := by
      rintro _ ⟨⟨w, hwH⟩, hwW, rfl⟩
      have hwW' : w ∈ Wsq := hwW
      rw [Submodule.mem_sup] at hwW'
      obtain ⟨_, ⟨x, hxZ, rfl⟩, a, haJ, rfl⟩ := hwW'
      obtain ⟨v, hvV, hvp⟩ := hxZ.2 u_r (fr.uBase_mem_Usub _)
      have hv_in_M : v ∈ D.Msub ch fr.L u_r := by
        refine ⟨hvV, fun u hu => ?_⟩
        obtain ⟨vu, hvuV, hvup⟩ := hxZ.2 u hu
        have heq : u * v = u_r * vu := by
          calc u * v = u * D.projU ch v := (D.mul_projU_eq_mul ch hu v).symm
            _ = u * (u_r * x) := by rw [hvp]
            _ = u_r * (u * x) := by funext s'; simp [mul_left_comm]
            _ = u_r * D.projU ch vu := by rw [hvup]
            _ = u_r * vu := D.mul_projU_eq_mul ch (fr.uBase_mem_Usub _) vu
        rw [heq]; exact Submodule.mem_sup_right ⟨vu, hvuV, rfl⟩
      refine ⟨⟨fr.L * v, ⟨v, hvV, rfl⟩⟩, (hMJ_equiv v hvV).mpr hv_in_M, ?_⟩
      change fr.JinH.mkQ ⟨fr.SWord r₀ * (fr.L * v), _⟩ = fr.JinH.mkQ ⟨(u_r * u_r) * x + a, hwH⟩
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change fr.SWord r₀ * (fr.L * v) - ((u_r * u_r) * x + a) ∈ fr.Jsub
      have hmul : fr.SWord r₀ * (fr.L * v) = (u_r * u_r) * x := by
        rw [← mul_assoc, fr.SWord_mul_L, ← D.mul_projU_eq_mul ch (fr.uBase_mem_Usub _) v, hvp,
          mul_assoc]
      rw [hmul]
      have hsub : u_r * u_r * x - (u_r * u_r * x + a) = -a := by abel
      rw [hsub]; exact Submodule.neg_mem _ haJ
    have hJinH_le_Wsq : fr.JinH ≤ WsqinH := fun x hx => Submodule.mem_sup_right hx
    have hadd := finrank_map_mkQ_add hJinH_le_Wsq
    have hW_dim : finrank F WsqinH = finrank F Wsq := by
      have hmap : WsqinH.map D.Hker.subtype = Wsq :=
        Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hWsq_le_H)
      exact (Submodule.equivMapOfInjective D.Hker.subtype Subtype.val_injective WsqinH).finrank_eq.trans
        (by rw [hmap])
    have hJinH_dim : finrank F fr.JinH = ch.m := by
      have hmap : fr.JinH.map D.Hker.subtype = fr.Jsub :=
        Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact fr.Jsub_le_Hker)
      exact (Submodule.equivMapOfInjective D.Hker.subtype Subtype.val_injective fr.JinH).finrank_eq.trans
        (by rw [hmap, fr.finrank_Jsub])
    have hmono : finrank F (WsqinH.map fr.JinH.mkQ) ≤ finrank F (MJ.map (fr.Fmap r₀)) :=
      Submodule.finrank_mono hle_FMJ
    have hrho_le_m : ρ ≤ ch.m := (D.rhoMax_bounds ch).2.trans (min_le_left _ _)
    have hadd' : finrank F (WsqinH.map fr.JinH.mkQ) + ch.m = finrank F Wsq := by
      have h := finrank_map_mkQ_add hJinH_le_Wsq
      rw [hW_dim, hJinH_dim] at h
      exact h
    have hFMJ_eq : finrank F (MJ.map (fr.Fmap r₀)) + (ch.m - ρ) = ch.m - τ := hFMJ_dim.1
    change finrank F Wsq - ch.m ≤ ρ - τ
    omega
  -- Project `L * UZsub ≤ Jsub` into `Jsub ⧸ MJ`: image lands in `S_a = (ker Hbar).map fst ⊔ (ker Hbar).map snd`!
  let LUZ : Submodule F fr.Jsub :=
    ((D.UZsub ch).map (diagMul fr.L)).comap fr.Jsub.subtype
  have hLUZ_le_J : (D.UZsub ch).map (diagMul fr.L) ≤ fr.Jsub := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨v, hvV, hvp⟩ := D.UZsub_le_Vproj ch hw
    refine ⟨v, hvV, ?_⟩
    change fr.L * v = fr.L * w
    rw [← hvp, D.mul_projU_eq_mul ch fr.L_mem_Usub]
  have hLUZ_dim : finrank F LUZ = finrank F (D.UZsub ch) := by
    have hmap : LUZ.map fr.Jsub.subtype = (D.UZsub ch).map (diagMul fr.L) :=
      Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hLUZ_le_J)
    have h1 := (Submodule.equivMapOfInjective fr.Jsub.subtype Subtype.val_injective LUZ).finrank_eq
    rw [hmap] at h1
    have hinj : Function.Injective ((diagMul fr.L).domRestrict (D.UZsub ch)) := by
      intro w₁ w₂ heq
      apply Subtype.ext; funext s'
      by_cases hs' : s' ∈ D.sU ch
      · apply mul_left_cancel₀ (fr.L_nz s' hs')
        exact congrFun heq s'
      · obtain ⟨v₁, _, hv₁⟩ := D.UZsub_le_Vproj ch w₁.2
        obtain ⟨v₂, _, hv₂⟩ := D.UZsub_le_Vproj ch w₂.2
        have h10 : w₁.1 s' = 0 := by rw [← hv₁]; simp [projU, hs']
        have h20 : w₂.1 s' = 0 := by rw [← hv₂]; simp [projU, hs']
        rw [h10, h20]
    have hrn := ((diagMul fr.L).domRestrict (D.UZsub ch)).finrank_range_add_finrank_ker
    have hr : LinearMap.range ((diagMul fr.L).domRestrict (D.UZsub ch)) = (D.UZsub ch).map (diagMul fr.L) := by
      ext y; simp [Submodule.mem_map]
    rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at hrn
    rw [h1, hrn]
  let Sa : Submodule F (fr.Jsub ⧸ MJ) :=
    (LinearMap.ker Hbar).map (LinearMap.fst F _ _) ⊔ (LinearMap.ker Hbar).map (LinearMap.snd F _ _)
  have hSa_le : finrank F Sa ≤ 2 * (2 * τ - (q - ρ)) := by
    have h1 : finrank F Sa ≤ finrank F ((LinearMap.ker Hbar).map (LinearMap.fst F _ _)) +
        finrank F ((LinearMap.ker Hbar).map (LinearMap.snd F _ _)) :=
      finrank_sup_le _ _
    have h2 := Submodule.finrank_map_le (LinearMap.fst F _ _) (LinearMap.ker Hbar)
    have h3 := Submodule.finrank_map_le (LinearMap.snd F _ _) (LinearMap.ker Hbar)
    omega
  have hLUZ_map_le : LUZ.map MJ.mkQ ≤ Sa := by
    rintro _ ⟨w, hwLUZ, rfl⟩
    obtain ⟨z₀, hz₀, hw_eq⟩ := hwLUZ
    -- Expand `z₀ ∈ UZsub` along the basis `fr.uBase` of `Usub`!
    have hUZ_eq : D.UZsub ch = ⨆ t : Fin ch.n, (D.Zsub ch).map (diagMul (fr.uBase t)) := by
      apply le_antisymm
      · apply iSup_le; intro i
        rintro _ ⟨x, hxZ, rfl⟩
        have hu_mem : D.uVec ch i ∈ Submodule.span F (Set.range fr.uBase) := by
          rw [fr.span_uBase]; exact Submodule.subset_span ⟨i, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hu_mem
        obtain ⟨α, hα⟩ := hu_mem
        have hmul : diagMul (D.uVec ch i) x = ∑ t : Fin ch.n, α t • diagMul (fr.uBase t) x := by
          rw [← hα]; funext s'; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
        rw [hmul]
        exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
          (le_iSup (fun s => (D.Zsub ch).map (diagMul (fr.uBase s))) t ⟨x, hxZ, rfl⟩)
      · apply iSup_le; intro t
        rintro _ ⟨x, hxZ, rfl⟩
        exact D.mul_mem_UZsub ch (fr.uBase_mem_Usub t) hxZ
    rw [hUZ_eq] at hz₀
    have hstep_gen : ∀ y ∈ (⨆ t : Fin ch.n, (D.Zsub ch).map (diagMul (fr.uBase t)) : Submodule F (D.Idx → F)),
        ∀ hmem : fr.L * y ∈ fr.Jsub, MJ.mkQ ⟨fr.L * y, hmem⟩ ∈ Sa := by
      intro y hy
      induction hy using Submodule.iSup_induction' with
      | mem t y' hy' =>
        obtain ⟨x, hxZ, rfl⟩ := hy'
        intro hmem
        by_cases ht0 : t.1 = 0
        · have ht_eq : t = ⟨0, by omega⟩ := Fin.ext ht0
          have hmemM : (⟨fr.L * (fr.uBase t * x), hmem⟩ : fr.Jsub) ∈ MJ := by
            apply hker_le_M
            have hker := (ZsubEquivKerFmap fr ⟨x, hxZ⟩).2
            have h0 := (Submodule.mem_iInf _).mp hker r₀
            convert h0 using 1
            apply Subtype.ext; change fr.L * (fr.uBase t * x) = fr.L * (fr.L * x)
            rw [ht_eq]; rfl
          change MJ.mkQ ⟨fr.L * (fr.uBase t * x), hmem⟩ ∈ Sa
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero MJ).mpr hmemM]
          exact Submodule.zero_mem _
        · let r : Fin (ch.n - 1) := ⟨t.1 - 1, by omega⟩
          have htr : t = ⟨r.1 + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
          rcases hcover r with hr | hr | hr
          · -- `u_r * x`: already in `MJ`!
            have ht_eq : t = ⟨r₀.1 + 1, by omega⟩ := htr.trans (Fin.ext (by dsimp; rw [hr]))
            obtain ⟨v, hvV, hvp⟩ := hxZ.2 u_r (fr.uBase_mem_Usub _)
            have hv_in_M : v ∈ D.Msub ch fr.L u_r := by
              refine ⟨hvV, fun u hu => ?_⟩
              obtain ⟨vu, hvuV, hvup⟩ := hxZ.2 u hu
              have heq : u * v = u_r * vu := by
                calc u * v = u * D.projU ch v := (D.mul_projU_eq_mul ch hu v).symm
                  _ = u * (u_r * x) := by rw [hvp]
                  _ = u_r * (u * x) := by funext s'; simp [mul_left_comm]
                  _ = u_r * D.projU ch vu := by rw [hvup]
                  _ = u_r * vu := D.mul_projU_eq_mul ch (fr.uBase_mem_Usub _) vu
              rw [heq]; exact Submodule.mem_sup_right ⟨vu, hvuV, rfl⟩
            have heq_w : (⟨fr.L * (fr.uBase t * x), hmem⟩ : fr.Jsub) = ⟨fr.L * v, ⟨v, hvV, rfl⟩⟩ := by
              apply Subtype.ext
              change fr.L * (fr.uBase t * x) = fr.L * v
              rw [ht_eq, ← hvp, D.mul_projU_eq_mul ch fr.L_mem_Usub]
            have hmemM : (⟨fr.L * (fr.uBase t * x), hmem⟩ : fr.Jsub) ∈ MJ := by
              rw [heq_w]; exact (hMJ_equiv v hvV).mpr hv_in_M
            change MJ.mkQ ⟨fr.L * (fr.uBase t * x), hmem⟩ ∈ Sa
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero MJ).mpr hmemM]
            exact Submodule.zero_mem _
          · -- `r = r₁` (i.e. `u_{r₁+1} * x`): pair `(L*(u_{r₂+1}*x), L*(u_{r₁+1}*x)) ∈ ker Hbar`!
            have ht_eq : t = ⟨r₁.1 + 1, by omega⟩ := htr.trans (Fin.ext (by dsimp; rw [hr]))
            have hmem1 : fr.L * (fr.uBase ⟨r₁.1 + 1, by omega⟩ * x) ∈ fr.Jsub := by
              rw [← ht_eq]; exact hmem
            have hmem2 : fr.L * (fr.uBase ⟨r₂.1 + 1, by omega⟩ * x) ∈ fr.Jsub :=
              hLUZ_le_J ⟨_, D.mul_mem_UZsub ch (fr.uBase_mem_Usub _) hxZ, rfl⟩
            let w₁ : fr.Jsub := ⟨fr.L * (fr.uBase ⟨r₁.1 + 1, by omega⟩ * x), hmem1⟩
            let w₂ : fr.Jsub := ⟨fr.L * (fr.uBase ⟨r₂.1 + 1, by omega⟩ * x), hmem2⟩
            have hpair_ker : (MJ.mkQ w₂, MJ.mkQ w₁) ∈ LinearMap.ker Hbar := by
              rw [LinearMap.mem_ker]
              change I.mkQ (fr.Fmap r₁ w₂) + I.mkQ (fr.Fmap r₂ w₁) = 0
              rw [← map_add]
              have hFsum : fr.Fmap r₁ w₂ + fr.Fmap r₂ w₁ = 0 := by
                have h1H : fr.SWord r₁ * w₂.1 ∈ D.Hker := by
                  change fr.SWord r₁ * (fr.L * (fr.uBase ⟨r₂.1 + 1, by omega⟩ * x)) ∈ D.Hker
                  rw [← mul_assoc, fr.SWord_mul_L]
                  exact D.UVsub_le_Hker ch (D.U2Zsub_le_UVsub ch (D.mul_mul_mem_U2Zsub ch
                    (fr.uBase_mem_Usub _) (fr.uBase_mem_Usub _) hxZ))
                have h2H : fr.SWord r₂ * w₁.1 ∈ D.Hker := by
                  change fr.SWord r₂ * (fr.L * (fr.uBase ⟨r₁.1 + 1, by omega⟩ * x)) ∈ D.Hker
                  rw [← mul_assoc, fr.SWord_mul_L]
                  exact D.UVsub_le_Hker ch (D.U2Zsub_le_UVsub ch (D.mul_mul_mem_U2Zsub ch
                    (fr.uBase_mem_Usub _) (fr.uBase_mem_Usub _) hxZ))
                change fr.JinH.mkQ ⟨fr.SWord r₁ * w₂.1, h1H⟩ + fr.JinH.mkQ ⟨fr.SWord r₂ * w₁.1, h2H⟩ = 0
                rw [← map_add]
                have hsum0 : (⟨fr.SWord r₁ * w₂.1, h1H⟩ : D.Hker) + ⟨fr.SWord r₂ * w₁.1, h2H⟩ = 0 := by
                  apply Subtype.ext
                  change fr.SWord r₁ * (fr.L * (fr.uBase ⟨r₂.1 + 1, by omega⟩ * x)) +
                    fr.SWord r₂ * (fr.L * (fr.uBase ⟨r₁.1 + 1, by omega⟩ * x)) = 0
                  have hL1 : fr.SWord r₁ * (fr.L * (fr.uBase ⟨r₂.1 + 1, by omega⟩ * x)) =
                      fr.uBase ⟨r₁.1 + 1, by omega⟩ * (fr.uBase ⟨r₂.1 + 1, by omega⟩ * x) := by
                    rw [← mul_assoc, fr.SWord_mul_L]
                  have hL2 : fr.SWord r₂ * (fr.L * (fr.uBase ⟨r₁.1 + 1, by omega⟩ * x)) =
                      fr.uBase ⟨r₂.1 + 1, by omega⟩ * (fr.uBase ⟨r₁.1 + 1, by omega⟩ * x) := by
                    rw [← mul_assoc, fr.SWord_mul_L]
                  rw [hL1, hL2]
                  have hcomm : fr.uBase ⟨r₂.1 + 1, by omega⟩ * (fr.uBase ⟨r₁.1 + 1, by omega⟩ * x) =
                      fr.uBase ⟨r₁.1 + 1, by omega⟩ * (fr.uBase ⟨r₂.1 + 1, by omega⟩ * x) := by
                    funext s'; simp only [Pi.mul_apply]; ring
                  rw [hcomm]; exact char2_mod_add_self (F := F) _
                rw [hsum0, map_zero]
              rw [hFsum, map_zero]
            have heq_t : (⟨fr.L * (fr.uBase t * x), hmem⟩ : fr.Jsub) = w₁ := by
              apply Subtype.ext; simp [w₁, ht_eq]
            change MJ.mkQ ⟨fr.L * (fr.uBase t * x), hmem⟩ ∈ Sa
            rw [heq_t]
            exact Submodule.mem_sup_right ⟨(MJ.mkQ w₂, MJ.mkQ w₁), hpair_ker, rfl⟩
          · -- `r = r₂` (i.e. `u_{r₂+1} * x`): same pair `(L*(u_{r₂+1}*x), L*(u_{r₁+1}*x)) ∈ ker Hbar`!
            have ht_eq : t = ⟨r₂.1 + 1, by omega⟩ := htr.trans (Fin.ext (by dsimp; rw [hr]))
            have hmem1 : fr.L * (fr.uBase ⟨r₁.1 + 1, by omega⟩ * x) ∈ fr.Jsub :=
              hLUZ_le_J ⟨_, D.mul_mem_UZsub ch (fr.uBase_mem_Usub _) hxZ, rfl⟩
            have hmem2 : fr.L * (fr.uBase ⟨r₂.1 + 1, by omega⟩ * x) ∈ fr.Jsub := by
              rw [← ht_eq]; exact hmem
            let w₁ : fr.Jsub := ⟨fr.L * (fr.uBase ⟨r₁.1 + 1, by omega⟩ * x), hmem1⟩
            let w₂ : fr.Jsub := ⟨fr.L * (fr.uBase ⟨r₂.1 + 1, by omega⟩ * x), hmem2⟩
            have hpair_ker : (MJ.mkQ w₂, MJ.mkQ w₁) ∈ LinearMap.ker Hbar := by
              rw [LinearMap.mem_ker]
              change I.mkQ (fr.Fmap r₁ w₂) + I.mkQ (fr.Fmap r₂ w₁) = 0
              rw [← map_add]
              have hFsum : fr.Fmap r₁ w₂ + fr.Fmap r₂ w₁ = 0 := by
                have h1H : fr.SWord r₁ * w₂.1 ∈ D.Hker := by
                  change fr.SWord r₁ * (fr.L * (fr.uBase ⟨r₂.1 + 1, by omega⟩ * x)) ∈ D.Hker
                  rw [← mul_assoc, fr.SWord_mul_L]
                  exact D.UVsub_le_Hker ch (D.U2Zsub_le_UVsub ch (D.mul_mul_mem_U2Zsub ch
                    (fr.uBase_mem_Usub _) (fr.uBase_mem_Usub _) hxZ))
                have h2H : fr.SWord r₂ * w₁.1 ∈ D.Hker := by
                  change fr.SWord r₂ * (fr.L * (fr.uBase ⟨r₁.1 + 1, by omega⟩ * x)) ∈ D.Hker
                  rw [← mul_assoc, fr.SWord_mul_L]
                  exact D.UVsub_le_Hker ch (D.U2Zsub_le_UVsub ch (D.mul_mul_mem_U2Zsub ch
                    (fr.uBase_mem_Usub _) (fr.uBase_mem_Usub _) hxZ))
                change fr.JinH.mkQ ⟨fr.SWord r₁ * w₂.1, h1H⟩ + fr.JinH.mkQ ⟨fr.SWord r₂ * w₁.1, h2H⟩ = 0
                rw [← map_add]
                have hsum0 : (⟨fr.SWord r₁ * w₂.1, h1H⟩ : D.Hker) + ⟨fr.SWord r₂ * w₁.1, h2H⟩ = 0 := by
                  apply Subtype.ext
                  change fr.SWord r₁ * (fr.L * (fr.uBase ⟨r₂.1 + 1, by omega⟩ * x)) +
                    fr.SWord r₂ * (fr.L * (fr.uBase ⟨r₁.1 + 1, by omega⟩ * x)) = 0
                  have hL1 : fr.SWord r₁ * (fr.L * (fr.uBase ⟨r₂.1 + 1, by omega⟩ * x)) =
                      fr.uBase ⟨r₁.1 + 1, by omega⟩ * (fr.uBase ⟨r₂.1 + 1, by omega⟩ * x) := by
                    rw [← mul_assoc, fr.SWord_mul_L]
                  have hL2 : fr.SWord r₂ * (fr.L * (fr.uBase ⟨r₁.1 + 1, by omega⟩ * x)) =
                      fr.uBase ⟨r₂.1 + 1, by omega⟩ * (fr.uBase ⟨r₁.1 + 1, by omega⟩ * x) := by
                    rw [← mul_assoc, fr.SWord_mul_L]
                  rw [hL1, hL2]
                  have hcomm : fr.uBase ⟨r₂.1 + 1, by omega⟩ * (fr.uBase ⟨r₁.1 + 1, by omega⟩ * x) =
                      fr.uBase ⟨r₁.1 + 1, by omega⟩ * (fr.uBase ⟨r₂.1 + 1, by omega⟩ * x) := by
                    funext s'; simp only [Pi.mul_apply]; ring
                  rw [hcomm]; exact char2_mod_add_self (F := F) _
                rw [hsum0, map_zero]
              rw [hFsum, map_zero]
            have heq_t : (⟨fr.L * (fr.uBase t * x), hmem⟩ : fr.Jsub) = w₂ := by
              apply Subtype.ext; simp [w₂, ht_eq]
            change MJ.mkQ ⟨fr.L * (fr.uBase t * x), hmem⟩ ∈ Sa
            rw [heq_t]
            exact Submodule.mem_sup_left ⟨(MJ.mkQ w₂, MJ.mkQ w₁), hpair_ker, rfl⟩
      | zero =>
        intro hmem
        have h0 : (⟨fr.L * 0, hmem⟩ : fr.Jsub) = 0 := Subtype.ext (mul_zero _)
        rw [h0, map_zero]; exact Submodule.zero_mem _
      | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
        intro hmem
        have hm1 : fr.L * x₁ ∈ fr.Jsub := hLUZ_le_J ⟨x₁, hUZ_eq.symm ▸ hx₁, rfl⟩
        have hm2 : fr.L * x₂ ∈ fr.Jsub := hLUZ_le_J ⟨x₂, hUZ_eq.symm ▸ hx₂, rfl⟩
        have hadd : (⟨fr.L * (x₁ + x₂), hmem⟩ : fr.Jsub) = ⟨fr.L * x₁, hm1⟩ + ⟨fr.L * x₂, hm2⟩ :=
          Subtype.ext (mul_add _ _ _)
        rw [hadd, map_add]
        exact Submodule.add_mem _ (ih₁ hm1) (ih₂ hm2)
    have hw_eq' : fr.L * z₀ = w.1 := hw_eq
    have heq_w : w = ⟨fr.L * z₀, by rw [hw_eq']; exact w.2⟩ := Subtype.ext hw_eq'.symm
    rw [heq_w]
    exact hstep_gen z₀ hz₀ _
  have hUZ_bound : finrank F (D.UZsub ch) ≤ ch.m - τ + 2 * (2 * τ - (q - ρ)) := by
    have hrn : finrank F (LUZ.map MJ.mkQ) +
        finrank F (LUZ ⊓ LinearMap.ker MJ.mkQ : Submodule F fr.Jsub) = finrank F LUZ :=
      finrank_map_add_finrank_inf_ker MJ.mkQ LUZ
    rw [Submodule.ker_mkQ, hLUZ_dim] at hrn
    have h1 := (Submodule.finrank_mono hLUZ_map_le).trans hSa_le
    have h2 : finrank F (LUZ ⊓ MJ : Submodule F fr.Jsub) ≤ ch.m - τ := by
      rw [← hMJ_dim]; exact Submodule.finrank_mono inf_le_right
    omega
  -- Case `a = 0`: `Sa = ⊥`, so `LUZ ≤ MJ`, whence `U2Zsub mod L V ≤ I`!
  have ha0_imp : 2 * τ = q - ρ →
      ((D.U2Zsub ch).comap D.Hker.subtype).map fr.JinH.mkQ ≤ I := by
    intro ha0
    have hSa_bot : Sa = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hLUZ_le_MJ : LUZ ≤ MJ := fun w hw => by
      have h0 : MJ.mkQ w ∈ Sa := hLUZ_map_le ⟨w, hw, rfl⟩
      rw [hSa_bot] at h0
      exact (Submodule.Quotient.mk_eq_zero MJ).mp h0
    rintro _ ⟨⟨y, hyH⟩, hyU2, rfl⟩
    -- Prove `fr.JinH.mkQ ⟨y, hyH⟩ ∈ I` by `iSup_induction'` on `y ∈ U2Zsub`!
    have hgen : ∀ y ∈ D.U2Zsub ch, ∀ hyH : y ∈ D.Hker, fr.JinH.mkQ ⟨y, hyH⟩ ∈ I := by
      intro y hy
      induction hy using Submodule.iSup_induction' with
      | mem i w hw =>
        obtain ⟨z₀, hz₀, rfl⟩ := hw
        intro hyH
        obtain ⟨v, hvV, hvp⟩ := D.UZsub_le_Vproj ch hz₀
        have hv_in_J : fr.L * v ∈ fr.Jsub := ⟨v, hvV, rfl⟩
        have hv_in_LUZ : (⟨fr.L * v, hv_in_J⟩ : fr.Jsub) ∈ LUZ := by
          refine ⟨z₀, hz₀, ?_⟩
          change fr.L * z₀ = fr.L * v
          rw [← hvp, D.mul_projU_eq_mul ch fr.L_mem_Usub]
        have hv_in_M : v ∈ D.Msub ch fr.L u_r := (hMJ_equiv v hvV).mp (hLUZ_le_MJ hv_in_LUZ)
        have hmem_sup : D.uVec ch i * z₀ ∈ (D.Vsub ch).map (diagMul fr.L) ⊔ (D.Vsub ch).map (diagMul u_r) := by
          have heq : D.uVec ch i * z₀ = D.uVec ch i * v := by
            rw [← hvp, D.mul_projU_eq_mul ch (Submodule.subset_span ⟨i, rfl⟩)]
          rw [heq]; exact hv_in_M.2 (D.uVec ch i) (Submodule.subset_span ⟨i, rfl⟩)
        rw [Submodule.mem_sup] at hmem_sup
        obtain ⟨_, ⟨v₁, hv₁V, rfl⟩, _, ⟨v₂, hv₂V, rfl⟩, heq⟩ := hmem_sup
        refine ⟨⟨fr.L * v₂, ⟨v₂, hv₂V, rfl⟩⟩, ?_⟩
        change fr.JinH.mkQ ⟨fr.SWord r₀ * (fr.L * v₂), _⟩ = fr.JinH.mkQ ⟨diagMul (D.uVec ch i) z₀, hyH⟩
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change fr.SWord r₀ * (fr.L * v₂) - D.uVec ch i * z₀ ∈ fr.Jsub
        have heq' : fr.L * v₁ + u_r * v₂ = D.uVec ch i * z₀ := heq
        rw [← mul_assoc, fr.SWord_mul_L, ← heq']
        have hsub : u_r * v₂ - (fr.L * v₁ + u_r * v₂) = fr.L * (-v₁) := by
          rw [mul_neg]; abel
        rw [hsub]; exact ⟨-v₁, Submodule.neg_mem _ hv₁V, rfl⟩
      | zero =>
        intro hyH
        have h0 : (⟨0, hyH⟩ : D.Hker) = 0 := Subtype.ext rfl
        rw [h0, map_zero]; exact Submodule.zero_mem _
      | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
        intro hyH
        have h1H : x₁ ∈ D.Hker := D.UVsub_le_Hker ch (D.U2Zsub_le_UVsub ch hx₁)
        have h2H : x₂ ∈ D.Hker := D.UVsub_le_Hker ch (D.U2Zsub_le_UVsub ch hx₂)
        have hadd : (⟨x₁ + x₂, hyH⟩ : D.Hker) = ⟨x₁, h1H⟩ + ⟨x₂, h2H⟩ := Subtype.ext rfl
        rw [hadd, map_add]
        exact Submodule.add_mem _ (ih₁ h1H) (ih₂ h2H)
    exact hgen y hyU2 hyH
  exact ⟨hdim_I, hMJ_dim, hFMJ_dim.2, hqrho_le_2tau, hsq1_le, hUZ_bound, ha0_imp⟩

/-- Helper for §5: choose a generic `Frame` whose three pivots all belong to the Zariski-open
    lexicographic `(ρ, τ)`-maximizing fiber over fixed `L` (Audit Hardening #1). -/
private lemma star_pick_frame [Infinite F] (D : MPDecomp F T) (ch : Chart F T) (hn4 : ch.n = 4) :
    ∃ (fr : Frame D ch) (tauMax : ℕ),
      (∀ r : Fin (ch.n - 1),
        finrank F ((D.Vsub ch).map (diagMul fr.L) ⊔
          (D.Vsub ch).map (diagMul (fr.uBase ⟨r.1 + 1, by omega⟩)) : Submodule F (D.Idx → F)) =
          ch.m + D.rhoMax ch ∧
        D.tauOf ch fr.L (fr.uBase ⟨r.1 + 1, by omega⟩) = tauMax ∧
        ch.m + min 3 (finrank F (D.Zsub ch)) ≤
          finrank F ((D.Zsub ch).map (diagMul (fr.uBase ⟨r.1 + 1, by omega⟩ *
            fr.uBase ⟨r.1 + 1, by omega⟩)) ⊔ fr.Jsub : Submodule F (D.Idx → F))) ∧
      (0 < finrank F (D.Zsub ch) →
        ch.m + 3 ≤ finrank F (D.U2Zsub ch ⊔ fr.Jsub : Submodule F (D.Idx → F))) := by
  set ρ := D.rhoMax ch
  set z := finrank F (D.Zsub ch)
  obtain ⟨tauMax, _, hOlex⟩ := star_exists_tauMax_zariskiOpen D ch
  have hOsq1 := star_O_sq1_open D ch hn4
  have hOpair : ZariskiOpen { cc : Fin ch.n ⊕ Fin ch.n → F |
      let L := ∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i
      let u₁ := ∑ i : Fin ch.n, cc (Sum.inr i) • D.uVec ch i
      (∀ s' ∈ D.sU ch, L s' ≠ 0) ∧
      finrank F ((D.Vsub ch).map (diagMul L) ⊔ (D.Vsub ch).map (diagMul u₁) :
        Submodule F (D.Idx → F)) = ch.m + ρ ∧
      D.tauOf ch L u₁ = tauMax ∧
      ch.m + min 3 z ≤ finrank F ((D.Zsub ch).map (diagMul (u₁ * u₁)) ⊔ (D.Vsub ch).map (diagMul L) :
        Submodule F (D.Idx → F)) } := by
    apply (hOlex.inter hOsq1).mono
    intro cc ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  have hOfiber := hOpair.fiber
  have hOsq2 : ZariskiOpen { cL : Fin ch.n → F |
      0 < z → ch.m + 3 ≤ finrank F (D.U2Zsub ch ⊔
        (D.Vsub ch).map (diagMul (∑ i : Fin ch.n, cL i • D.uVec ch i)) : Submodule F (D.Idx → F)) } := by
    by_cases hz0 : 0 < z
    · exact (star_O_sq2_open D ch hn4 hz0).mono (fun _ hc _ => hc)
    · exact ZariskiOpen.univ.mono (fun _ _ h => (hz0 h).elim)
  obtain ⟨cL, ⟨hOpiv, hL_nz⟩, hL_sq2⟩ :=
    ((hOfiber.inter (D.zariskiOpen_nonzero_on_sU ch)).inter hOsq2).nonempty
  have hcL_ne : cL ≠ 0 := by
    intro h0
    have hu0_ne : D.uVec ch ⟨0, by omega⟩ ≠ 0 := (D.uVec_linearIndependent ch).ne_zero ⟨0, by omega⟩
    have hex : ∃ s' : D.Idx, D.uVec ch ⟨0, by omega⟩ s' ≠ 0 := by
      by_contra hall; push Not at hall; exact hu0_ne (funext hall)
    obtain ⟨s', hs'⟩ := hex
    have hs'U : s' ∈ D.sU ch := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, by omega⟩, hs'⟩
    exact hL_nz s' hs'U (by simp [h0])
  let Opiv := { c1 : Fin ch.n → F | Sum.elim cL c1 ∈ { cc : Fin ch.n ⊕ Fin ch.n → F |
      let L := ∑ i : Fin ch.n, cc (Sum.inl i) • D.uVec ch i
      let u₁ := ∑ i : Fin ch.n, cc (Sum.inr i) • D.uVec ch i
      (∀ s' ∈ D.sU ch, L s' ≠ 0) ∧
      finrank F ((D.Vsub ch).map (diagMul L) ⊔ (D.Vsub ch).map (diagMul u₁) :
        Submodule F (D.Idx → F)) = ch.m + ρ ∧
      D.tauOf ch L u₁ = tauMax ∧
      ch.m + min 3 z ≤ finrank F ((D.Zsub ch).map (diagMul (u₁ * u₁)) ⊔ (D.Vsub ch).map (diagMul L) :
        Submodule F (D.Idx → F)) } }
  have hOpiv_span : Submodule.span F Opiv = ⊤ := hOpiv.span_eq_top
  have hex_not_mem : ∀ S : Submodule F (Fin ch.n → F), finrank F S < ch.n → ∃ c ∈ Opiv, c ∉ S := by
    intro S hlt
    by_contra hall; push Not at hall
    have htop : (⊤ : Submodule F (Fin ch.n → F)) ≤ S := by
      rw [← hOpiv_span, Submodule.span_le]; exact hall
    have h1 := Submodule.finrank_mono htop
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    omega
  have hdim0 : finrank F (Submodule.span F ({cL} : Set (Fin ch.n → F))) < ch.n := by
    rw [finrank_span_singleton hcL_ne]; omega
  obtain ⟨c1, hc1_piv, hc1_not⟩ := hex_not_mem _ hdim0
  have hdim1 : finrank F (Submodule.span F ({cL, c1} : Set (Fin ch.n → F))) < ch.n := by
    have hle : finrank F (Submodule.span F ({cL, c1} : Set (Fin ch.n → F))) ≤ 2 := by
      refine (finrank_span_le_card _).trans ?_
      have hcard : ({cL, c1} : Set (Fin ch.n → F)).toFinset.card ≤ 2 := by
        simpa [Set.toFinset_insert] using Finset.card_le_two (a := cL) (b := c1)
      exact hcard
    omega
  obtain ⟨c2, hc2_piv, hc2_not⟩ := hex_not_mem _ hdim1
  have hdim2 : finrank F (Submodule.span F ({cL, c1, c2} : Set (Fin ch.n → F))) < ch.n := by
    have hle : finrank F (Submodule.span F ({cL, c1, c2} : Set (Fin ch.n → F))) ≤ 3 := by
      refine (finrank_span_le_card _).trans ?_
      have h1 : ({cL, c1, c2} : Set (Fin ch.n → F)).toFinset = {cL, c1, c2} := by ext x; simp
      rw [h1]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    omega
  obtain ⟨c3, hc3_piv, hc3_not⟩ := hex_not_mem _ hdim2
  let rows : Fin ch.n → Fin ch.n → F := fun r =>
    if r.1 = 0 then cL else if r.1 = 1 then c1 else if r.1 = 2 then c2 else c3
  have hrows_li : LinearIndependent F rows := by
    rw [Fintype.linearIndependent_iff]; intro α hα
    let i0 : Fin ch.n := ⟨0, by omega⟩
    let i1 : Fin ch.n := ⟨1, by omega⟩
    let i2 : Fin ch.n := ⟨2, by omega⟩
    let i3 : Fin ch.n := ⟨3, by omega⟩
    have hsum : α i0 • cL + α i1 • c1 + α i2 • c2 + α i3 • c3 = 0 := by
      rw [← hα]
      have h4 : ∑ r : Fin ch.n, α r • rows r =
          α i0 • rows i0 + α i1 • rows i1 + α i2 • rows i2 + α i3 • rows i3 := by
        have hne01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
        have hne02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
        have hne03 : i0 ≠ i3 := fun h => by have := congrArg Fin.val h; dsimp [i0, i3] at this; omega
        have hne12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
        have hne13 : i1 ≠ i3 := fun h => by have := congrArg Fin.val h; dsimp [i1, i3] at this; omega
        have hne23 : i2 ≠ i3 := fun h => by have := congrArg Fin.val h; dsimp [i2, i3] at this; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_erase.mpr ⟨hne02.symm, Finset.mem_univ i2⟩⟩)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne23.symm, Finset.mem_erase.mpr ⟨hne13.symm, Finset.mem_erase.mpr ⟨hne03.symm, Finset.mem_univ i3⟩⟩⟩)]
        have hemp : (((Finset.univ.erase i0).erase i1).erase i2).erase i3 = ∅ := by
          ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false]
          rintro ⟨h3, h2, h1, h0⟩
          have hr0 : r.1 ≠ 0 := fun h => h0 (Fin.ext h)
          have hr1 : r.1 ≠ 1 := fun h => h1 (Fin.ext h)
          have hr2 : r.1 ≠ 2 := fun h => h2 (Fin.ext h)
          have hr3 : r.1 ≠ 3 := fun h => h3 (Fin.ext h)
          omega
        rw [hemp, Finset.sum_empty, add_zero]; abel
      rw [h4]; simp [rows, i0, i1, i2, i3]
    have hα3 : α i3 = 0 := by
      by_contra hne
      apply hc3_not
      have hmem : α i3 • c3 ∈ Submodule.span F ({cL, c1, c2} : Set (Fin ch.n → F)) := by
        have heq : α i3 • c3 = -(α i0 • cL + α i1 • c1 + α i2 • c2) := eq_neg_of_add_eq_zero_right hsum
        rw [heq]; refine Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      have heq : c3 = (α i3)⁻¹ • (α i3 • c3) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [heq]; exact Submodule.smul_mem _ _ hmem
    rw [hα3, zero_smul, add_zero] at hsum
    have hα2 : α i2 = 0 := by
      by_contra hne
      apply hc2_not
      have hmem : α i2 • c2 ∈ Submodule.span F ({cL, c1} : Set (Fin ch.n → F)) := by
        have heq : α i2 • c2 = -(α i0 • cL + α i1 • c1) := eq_neg_of_add_eq_zero_right hsum
        rw [heq]; refine Submodule.neg_mem _ (Submodule.add_mem _ ?_ ?_)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      have heq : c2 = (α i2)⁻¹ • (α i2 • c2) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [heq]; exact Submodule.smul_mem _ _ hmem
    rw [hα2, zero_smul, add_zero] at hsum
    have hα1 : α i1 = 0 := by
      by_contra hne
      apply hc1_not
      have hmem : α i1 • c1 ∈ Submodule.span F ({cL} : Set (Fin ch.n → F)) := by
        have heq : α i1 • c1 = -(α i0 • cL) := eq_neg_of_add_eq_zero_right hsum
        rw [heq]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      have heq : c1 = (α i1)⁻¹ • (α i1 • c1) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [heq]; exact Submodule.smul_mem _ _ hmem
    rw [hα1, zero_smul, add_zero] at hsum
    have hα0 : α i0 = 0 := (smul_eq_zero.mp hsum).resolve_right hcL_ne
    intro r
    have hcases : r = i0 ∨ r = i1 ∨ r = i2 ∨ r = i3 := by
      by_cases h0 : r.1 = 0; · exact Or.inl (Fin.ext h0)
      by_cases h1 : r.1 = 1; · exact Or.inr (Or.inl (Fin.ext h1))
      by_cases h2 : r.1 = 2; · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
      exact Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp [i3]; omega))))
    rcases hcases with rfl | rfl | rfl | rfl <;> assumption
  let Cmat : Matrix (Fin ch.n) (Fin ch.n) F := fun r i => rows r i
  have hCmat_unit : IsUnit Cmat := by
    have hCT_inj : Function.Injective Cmatᵀ.mulVec := by
      change Function.Injective Cmatᵀ.mulVecLin
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro d hd
      have hlin : ∑ r : Fin ch.n, d r • rows r = 0 := by
        funext i
        have h := congrFun hd i
        change ∑ r : Fin ch.n, Cmat r i * d r = 0 at h
        simpa [Cmat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h
      exact funext (Fintype.linearIndependent_iff.mp hrows_li d hlin)
    have hCT_unit : IsUnit Cmatᵀ := Matrix.mulVec_injective_iff_isUnit.mp hCT_inj
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [← Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hCT_unit)
  let fr : Frame D ch := ⟨Cmat, hCmat_unit, by simpa [Cmat, rows] using hL_nz⟩
  have hfr_L : fr.L = ∑ i : Fin ch.n, cL i • D.uVec ch i := by simp [Frame.L, Frame.uBase, fr, Cmat, rows]
  refine ⟨fr, tauMax, fun r => ?_, fun hz => ?_⟩
  · have hr_cases : r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2 := by omega
    rcases hr_cases with h0 | h1 | h2
    · have hu : fr.uBase ⟨r.1 + 1, by omega⟩ = ∑ i : Fin ch.n, c1 i • D.uVec ch i := by
        simp [Frame.uBase, fr, Cmat, rows, h0]
      change _ ∧ _ ∧ ch.m + min 3 z ≤ finrank F ((D.Zsub ch).map (diagMul (fr.uBase ⟨r.1 + 1, by omega⟩ *
        fr.uBase ⟨r.1 + 1, by omega⟩)) ⊔ (D.Vsub ch).map (diagMul fr.L) : Submodule F (D.Idx → F))
      rw [hfr_L, hu]; exact ⟨hc1_piv.2.1, hc1_piv.2.2.1, hc1_piv.2.2.2⟩
    · have hu : fr.uBase ⟨r.1 + 1, by omega⟩ = ∑ i : Fin ch.n, c2 i • D.uVec ch i := by
        simp [Frame.uBase, fr, Cmat, rows, h1]
      change _ ∧ _ ∧ ch.m + min 3 z ≤ finrank F ((D.Zsub ch).map (diagMul (fr.uBase ⟨r.1 + 1, by omega⟩ *
        fr.uBase ⟨r.1 + 1, by omega⟩)) ⊔ (D.Vsub ch).map (diagMul fr.L) : Submodule F (D.Idx → F))
      rw [hfr_L, hu]; exact ⟨hc2_piv.2.1, hc2_piv.2.2.1, hc2_piv.2.2.2⟩
    · have hu : fr.uBase ⟨r.1 + 1, by omega⟩ = ∑ i : Fin ch.n, c3 i • D.uVec ch i := by
        simp [Frame.uBase, fr, Cmat, rows, h2]
      change _ ∧ _ ∧ ch.m + min 3 z ≤ finrank F ((D.Zsub ch).map (diagMul (fr.uBase ⟨r.1 + 1, by omega⟩ *
        fr.uBase ⟨r.1 + 1, by omega⟩)) ⊔ (D.Vsub ch).map (diagMul fr.L) : Submodule F (D.Idx → F))
      rw [hfr_L, hu]; exact ⟨hc3_piv.2.1, hc3_piv.2.2.1, hc3_piv.2.2.2⟩
  · change ch.m + 3 ≤ finrank F (D.U2Zsub ch ⊔ (D.Vsub ch).map (diagMul fr.L) : Submodule F (D.Idx → F))
    rw [hfr_L]; exact hL_sq2 hz

/-- §5 Helper: extract `σ` with `2ρ + τ + σ ≤ p` and `m - ρ - z ≤ 2σ` for `n = 4`. -/
private lemma star_skew_extract (D : MPDecomp F T) (ch : Chart F T)
    (hn4 : ch.n = 4) (fr : Frame D ch) (ρ tauMax : ℕ)
    (htau_le_m : tauMax ≤ ch.m)
    (hdim0 : finrank F (LinearMap.range (fr.Fmap ⟨0, by omega⟩)) = ρ)
    (hM0 : finrank F (LinearMap.ker ((LinearMap.range (fr.Fmap ⟨0, by omega⟩)).mkQ.comp
        (fr.Fmap ⟨1, by omega⟩)) ⊓
      LinearMap.ker ((LinearMap.range (fr.Fmap ⟨0, by omega⟩)).mkQ.comp
        (fr.Fmap ⟨2, by omega⟩)) : Submodule F fr.Jsub) = ch.m - tauMax) :
    ∃ σ : ℕ,
      2 * ρ + tauMax + σ ≤ finrank F (LinearMap.range (skewMap fr.Fmap)) ∧
      ch.m - ρ - finrank F (D.Zsub ch) ≤ 2 * σ := by
  have hkn : ch.n - 1 = 3 := by omega
  let e3 : Fin 3 ≃ Fin (ch.n - 1) := finCongr hkn.symm
  let F3 : Fin 3 → fr.Jsub →ₗ[F] fr.Dquot := fun i => fr.Fmap (e3 i)
  have hF3_skew_dim : finrank F (LinearMap.range (skewMap F3)) =
      finrank F (LinearMap.range (skewMap fr.Fmap)) := by
    let iso : (Fin 3 → fr.Dquot) ≃ₗ[F] (Fin (ch.n - 1) → fr.Dquot) :=
      LinearEquiv.funCongrLeft F fr.Dquot e3.symm
    have hmap : (LinearMap.range (skewMap F3)).map iso.toLinearMap =
        LinearMap.range (skewMap fr.Fmap) := by
      have he3_lt : ∀ {a b : Fin 3}, a < b ↔ e3 a < e3 b := fun {a b} => Iff.rfl
      let eAlt : AltIdx 3 ≃ AltIdx (ch.n - 1) :=
        { toFun := fun p => ⟨(e3 p.1.1, e3 p.1.2), he3_lt.mp p.2⟩
          invFun := fun q => ⟨(e3.symm q.1.1, e3.symm q.1.2), by
            rw [he3_lt]; simpa using q.2⟩
          left_inv := fun p => by apply Subtype.ext; ext <;> simp
          right_inv := fun q => by apply Subtype.ext; ext <;> simp }
      have hcomm : ∀ v : AltIdx 3 → fr.Jsub,
          iso (skewMap F3 v) = skewMap fr.Fmap (v ∘ eAlt.symm) := by
        intro v; funext r
        change skewMap F3 v (e3.symm r) = skewMap fr.Fmap (v ∘ eAlt.symm) r
        simp only [skewMap, LinearMap.coe_mk, AddHom.coe_mk]
        apply Finset.sum_bij (fun p _ => eAlt p)
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact eAlt.injective h
        · intro q _; exact ⟨eAlt.symm q, Finset.mem_univ _, eAlt.apply_symm_apply q⟩
        · intro p _
          have h1 : (p.1.1 = e3.symm r) ↔ ((eAlt p).1.1 = r) := by
            constructor
            · intro h; change e3 p.1.1 = r; rw [h, e3.apply_symm_apply]
            · intro h; change e3 p.1.1 = r at h; rw [← h, e3.symm_apply_apply]
          have h2 : (p.1.2 = e3.symm r) ↔ ((eAlt p).1.2 = r) := by
            constructor
            · intro h; change e3 p.1.2 = r; rw [h, e3.apply_symm_apply]
            · intro h; change e3 p.1.2 = r at h; rw [← h, e3.symm_apply_apply]
          by_cases ha : p.1.1 = e3.symm r
          · rw [ite_eq_left ha, ite_eq_left (h1.mp ha)]
            simp [F3, eAlt]
          · by_cases hb : p.1.2 = e3.symm r
            · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_right (mt h1.mpr ha), ite_eq_left (h2.mp hb)]
              simp [F3, eAlt]
            · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right (mt h1.mpr ha),
                ite_eq_right (mt h2.mpr hb)]
      apply le_antisymm
      · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v ∘ eAlt.symm, (hcomm v).symm⟩
      · rintro _ ⟨w, rfl⟩
        refine ⟨skewMap F3 (w ∘ eAlt), ⟨w ∘ eAlt, rfl⟩, ?_⟩
        change iso (skewMap F3 (w ∘ eAlt)) = skewMap fr.Fmap w
        rw [hcomm]; rfl
    rw [← hmap]
    exact (Submodule.equivMapOfInjective iso.toLinearMap iso.injective _).finrank_eq
  let I0 := LinearMap.range (F3 0)
  let σ := finrank F (⨆ j : Fin 2, (LinearMap.ker (F3 0)).map (F3 j.succ) : Submodule F fr.Dquot)
  have hpiv := skewMap_pivot_bound F3
  have hgen := skewMap_general_bounds F3
  let Fbar : Fin 2 → fr.Jsub →ₗ[F] (fr.Dquot ⧸ I0) := fun j => I0.mkQ.comp (F3 j.succ)
  have hFbar_rk : finrank F (LinearMap.range (skewMap Fbar)) = tauMax := by
    let p01 : AltIdx 2 := ⟨(0, 1), by decide⟩
    have halt_eq : ∀ p : AltIdx 2, p = p01 := fun p => by
      apply Subtype.ext; ext
      · have h := p.2; omega
      · have h := p.2; omega
    let ev1 : (AltIdx 2 → fr.Jsub) ≃ₗ[F] fr.Jsub :=
      { toFun := fun v => v p01
        invFun := fun x _ => x
        left_inv := fun v => funext fun p => by rw [halt_eq p]
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker_eq : (LinearMap.ker (skewMap Fbar)).map ev1.toLinearMap =
        LinearMap.ker (Fbar 0) ⊓ LinearMap.ker (Fbar 1) := by
      ext x; constructor
      · rintro ⟨v, hvker, rfl⟩
        have h0 := congrFun (LinearMap.mem_ker.mp hvker) 0
        have h1 := congrFun (LinearMap.mem_ker.mp hvker) 1
        have hsum : ∀ r : Fin 2, skewMap Fbar v r =
            if r = 0 then Fbar 1 (v p01) else Fbar 0 (v p01) := fun r => by
          change ∑ p : AltIdx 2, _ = _
          rw [Finset.sum_eq_single p01]
          · fin_cases r <;> simp [p01]
          · intro p _ hp; exact (hp (halt_eq p)).elim
          · intro hnot; exact (hnot (Finset.mem_univ p01)).elim
        rw [hsum 0] at h0; rw [hsum 1] at h1
        exact ⟨by change Fbar 0 (v p01) = 0; simpa using h1,
               by change Fbar 1 (v p01) = 0; simpa using h0⟩
      · rintro ⟨hx0, hx1⟩
        refine ⟨fun _ => x, ?_, rfl⟩
        change (fun _ => x) ∈ LinearMap.ker (skewMap Fbar)
        rw [LinearMap.mem_ker]; funext r
        change ∑ p : AltIdx 2, _ = 0
        rw [Finset.sum_eq_single p01]
        · fin_cases r
          · simpa [p01] using hx1
          · simpa [p01] using hx0
        · intro p _ hp; exact (hp (halt_eq p)).elim
        · intro hnot; exact (hnot (Finset.mem_univ p01)).elim
    have hker_dim : finrank F (LinearMap.ker (skewMap Fbar)) = ch.m - tauMax := by
      have heq := (Submodule.equivMapOfInjective ev1.toLinearMap ev1.injective
        (LinearMap.ker (skewMap Fbar))).finrank_eq
      rw [hker_eq] at heq
      have hsub_eq : (LinearMap.ker (Fbar 0) ⊓ LinearMap.ker (Fbar 1) : Submodule F fr.Jsub) =
          LinearMap.ker ((LinearMap.range (fr.Fmap ⟨0, by omega⟩)).mkQ.comp
            (fr.Fmap ⟨1, by omega⟩)) ⊓
          LinearMap.ker ((LinearMap.range (fr.Fmap ⟨0, by omega⟩)).mkQ.comp
            (fr.Fmap ⟨2, by omega⟩)) := by
        have he0 : e3 0 = ⟨0, by omega⟩ := Fin.ext rfl
        have he1 : e3 (0 : Fin 2).succ = ⟨1, by omega⟩ := Fin.ext rfl
        have he2 : e3 (1 : Fin 2).succ = ⟨2, by omega⟩ := Fin.ext rfl
        have hI0_eq : I0 = LinearMap.range (fr.Fmap ⟨0, by omega⟩) := by
          dsimp only [I0, F3]; rw [he0]
        ext v
        simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.comp_apply, Fbar, F3,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rw [hI0_eq, he1, he2]
      rw [hsub_eq] at heq
      exact heq.trans hM0
    have hrn := (skewMap Fbar).finrank_range_add_finrank_ker
    rw [hker_dim, Module.finrank_pi_fintype] at hrn
    have hsum_card : ∑ _ : AltIdx 2, finrank F fr.Jsub = ch.m := by
      rw [Finset.sum_eq_single p01, fr.finrank_Jsub]
      · intro p _ hp; exact (hp (halt_eq p)).elim
      · intro hnot; exact (hnot (Finset.mem_univ p01)).elim
    rw [hsum_card] at hrn
    omega
  have hz_eq_F3 : finrank F (⨅ i : Fin 3, LinearMap.ker (F3 i) : Submodule F fr.Jsub) =
      finrank F (D.Zsub ch) := by
    rw [D.finrank_Zsub_eq_ker_Fmap fr]
    have hsub_eq : (⨅ i : Fin 3, LinearMap.ker (F3 i) : Submodule F fr.Jsub) =
        ⨅ r : Fin (ch.n - 1), LinearMap.ker (fr.Fmap r) := by
      ext v
      simp only [Submodule.mem_iInf, F3]
      constructor
      · intro h r; have := h (e3.symm r); simpa using this
      · intro h i; exact h (e3 i)
    rw [hsub_eq]
  have hI0_dim : finrank F I0 = ρ := hdim0
  refine ⟨σ, ?_, ?_⟩
  · rw [← hF3_skew_dim]
    have hpiv' : 2 * finrank F I0 + σ + finrank F (LinearMap.range (skewMap Fbar)) ≤
        finrank F (LinearMap.range (skewMap F3)) := hpiv
    rw [hI0_dim, hFbar_rk] at hpiv'
    omega
  · have hgen2 := hgen.2.2
    rw [fr.finrank_Jsub, hI0_dim, hz_eq_F3] at hgen2
    change ch.m ≤ ρ + finrank F (D.Zsub ch) + (1 + 1) * σ at hgen2
    omega

/-- **§5 Residual Three-Map Case (`star`, `k = 3`, `defect = 0`)** with Audit Hardening #1:
    there exists a generic `Frame` (with all three pivots `u₁, u₂, u₃` lexicographically maximizing
    `(ρ, τ)` for fixed `L`) and natural numbers `τ, σ` satisfying ALL `star` inequalities. -/
theorem star_three_maps [Infinite F] (D : MPDecomp F T) (ch : Chart F T)
    (hn4 : ch.n = 4) (hdef0 : ch.defect = 0) :
    let q := finrank F (D.UVsub ch) - ch.m
    let ρ := D.rhoMax ch
    let z := finrank F (D.Zsub ch)
    ∃ (fr : Frame D ch) (τ σ : ℕ),
      let p := finrank F (LinearMap.range (skewMap fr.Fmap))
      finrank F (LinearMap.range (fr.Fmap ⟨0, by omega⟩)) = ρ ∧
      τ ≤ ρ ∧
      q - ρ ≤ 2 * τ ∧
      min 3 z ≤ ρ - τ ∧
      2 * ρ + τ + σ ≤ p ∧
      ch.m - ρ - z ≤ 2 * σ ∧
      (0 < z → (if z = 1 then 3 else 5) + z + τ ≤ ch.m + 2 * (2 * τ - (q - ρ))) ∧
      (0 < z → 2 * τ = q - ρ →
        max 3 (10 + z - 1 - ch.m) ≤ ρ ∧
        q + 2 * max 3 (10 + z - 1 - ch.m) ≤ 3 * ρ) := by
  intro q ρ z
  obtain ⟨fr, tauMax, hfr_piv, hL_sq2⟩ := star_pick_frame D ch hn4
  let r0 : Fin (ch.n - 1) := ⟨0, by omega⟩
  let r1 : Fin (ch.n - 1) := ⟨1, by omega⟩
  let r2 : Fin (ch.n - 1) := ⟨2, by omega⟩
  obtain ⟨hdim0, hM0, htau_le_rho0, hqrho_le0, hsq1_le0, hUZ_le0, ha0_0⟩ :=
    star_pivot_analysis D ch hn4 fr r0 (hfr_piv r0).1
  have hp1 := star_pivot_analysis D ch hn4 fr r1 (hfr_piv r1).1
  have hdim1 := hp1.1
  have ha0_1 := hp1.2.2.2.2.2.2
  clear hp1
  have hp2 := star_pivot_analysis D ch hn4 fr r2 (hfr_piv r2).1
  have hdim2 := hp2.1
  have ha0_2 := hp2.2.2.2.2.2.2
  clear hp2
  have htau0 : D.tauOf ch fr.L (fr.uBase ⟨r0.1 + 1, by omega⟩) = tauMax := (hfr_piv r0).2.1
  have htau1 : D.tauOf ch fr.L (fr.uBase ⟨r1.1 + 1, by omega⟩) = tauMax := (hfr_piv r1).2.1
  have htau2 : D.tauOf ch fr.L (fr.uBase ⟨r2.1 + 1, by omega⟩) = tauMax := (hfr_piv r2).2.1
  have htau_le_m : tauMax ≤ ch.m := by
    rw [← htau0]; change ch.m - finrank F _ ≤ ch.m; omega
  have hM0' : finrank F (LinearMap.ker ((LinearMap.range (fr.Fmap ⟨0, by omega⟩)).mkQ.comp
      (fr.Fmap ⟨1, by omega⟩)) ⊓
    LinearMap.ker ((LinearMap.range (fr.Fmap ⟨0, by omega⟩)).mkQ.comp
      (fr.Fmap ⟨2, by omega⟩)) : Submodule F fr.Jsub) = ch.m - tauMax := by
    have hsub_eq : (LinearMap.ker ((LinearMap.range (fr.Fmap r0)).mkQ.comp
        (fr.Fmap ⟨(r0.1 + 1) % 3, by omega⟩)) ⊓
      LinearMap.ker ((LinearMap.range (fr.Fmap r0)).mkQ.comp
        (fr.Fmap ⟨(r0.1 + 2) % 3, by omega⟩)) : Submodule F fr.Jsub) =
      LinearMap.ker ((LinearMap.range (fr.Fmap ⟨0, by omega⟩)).mkQ.comp
        (fr.Fmap ⟨1, by omega⟩)) ⊓
      LinearMap.ker ((LinearMap.range (fr.Fmap ⟨0, by omega⟩)).mkQ.comp
        (fr.Fmap ⟨2, by omega⟩)) := by
      have hr0_eq : r0 = ⟨0, by omega⟩ := Fin.ext rfl
      have hr1_eq : (⟨(r0.1 + 1) % 3, by omega⟩ : Fin (ch.n - 1)) = ⟨1, by omega⟩ := Fin.ext rfl
      have hr2_eq : (⟨(r0.1 + 2) % 3, by omega⟩ : Fin (ch.n - 1)) = ⟨2, by omega⟩ := Fin.ext rfl
      ext v
      simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.comp_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rw [hr1_eq, hr2_eq, hr0_eq]
    rw [htau0, hsub_eq] at hM0
    exact hM0
  have hdim0' : finrank F (LinearMap.range (fr.Fmap ⟨0, by omega⟩)) = ρ := hdim0
  obtain ⟨σ, hpiv_final, hsig_final⟩ := star_skew_extract D ch hn4 fr ρ tauMax htau_le_m hdim0' hM0'
  have hsq1_r0 : ch.m + min 3 z ≤ finrank F ((D.Zsub ch).map (diagMul (fr.uBase ⟨r0.1 + 1, by omega⟩ *
      fr.uBase ⟨r0.1 + 1, by omega⟩)) ⊔ fr.Jsub : Submodule F (D.Idx → F)) := (hfr_piv r0).2.2
  have hsq1_final : min 3 z ≤ ρ - tauMax := by
    have h1 : min 3 z ≤ finrank F ((D.Zsub ch).map (diagMul (fr.uBase ⟨r0.1 + 1, by omega⟩ *
        fr.uBase ⟨r0.1 + 1, by omega⟩)) ⊔ fr.Jsub : Submodule F (D.Idx → F)) - ch.m := by
      have := Nat.sub_le_sub_right hsq1_r0 ch.m
      rwa [Nat.add_sub_cancel_left] at this
    exact h1.trans (htau0 ▸ hsq1_le0)
  have hUZ_final : 0 < z → (if z = 1 then 3 else 5) + z + tauMax ≤
      ch.m + 2 * (2 * tauMax - (q - ρ)) := by
    intro hz_pos
    have hUZ_le0' : finrank F (D.UZsub ch) ≤ ch.m - tauMax + 2 * (2 * tauMax - (q - ρ)) := by
      rwa [htau0] at hUZ_le0
    clear ha0_0 ha0_1 ha0_2 hM0 hM0' hfr_piv hL_sq2 htau1 htau2 hdim1 hdim2 hdim0' hpiv_final hsig_final hsq1_r0 hsq1_le0 hsq1_final
    by_cases hz1 : z = 1
    · rw [ite_eq_left hz1]
      have hZne : D.Zsub ch ≠ ⊥ := fun hbot => by
        change 0 < finrank F (D.Zsub ch) at hz_pos
        rw [hbot, finrank_bot] at hz_pos; omega
      obtain ⟨x, hxZ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZne
      let xU : Submodule F (D.Idx → F) := (D.Usub ch).map (diagMul x)
      have hxU_le : xU ≤ D.UZsub ch := by
        rintro _ ⟨u, hu, rfl⟩; change x * u ∈ D.UZsub ch; rw [mul_comm]; exact D.mul_mem_UZsub ch hu hxZ
      have hxU_dim : finrank F xU = ch.n := by
        have hinj : Function.Injective ((diagMul x).domRestrict (D.Usub ch)) := fun u₁ u₂ h => by
          apply Subtype.ext; by_contra hne
          have hdiff : (u₁.1 - u₂.1) * x = 0 := by
            have : x * (u₁.1 - u₂.1) = 0 := by
              change diagMul x (u₁.1 - u₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr h
            rwa [mul_comm] at this
          exact D.mul_ne_zero_of_mem_U_Z ch (Submodule.sub_mem _ u₁.2 u₂.2) (sub_ne_zero.mpr hne)
            hxZ hx0 hdiff
        have hrn := ((diagMul x).domRestrict (D.Usub ch)).finrank_range_add_finrank_ker
        have hr : LinearMap.range ((diagMul x).domRestrict (D.Usub ch)) = xU := by
          ext y; simp [xU, Submodule.mem_map]
        rw [hr, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, D.finrank_Usub ch] at hrn
        exact hrn
      have h4_le : 4 ≤ finrank F (D.UZsub ch) := by
        have := Submodule.finrank_mono hxU_le; rw [hxU_dim, hn4] at this; exact this
      omega
    · rw [ite_eq_right hz1]
      have hz2 : 2 ≤ z := by omega
      have hpair := D.conductor_subspace_pair_bound ch hdef0 (D.Zsub ch) le_rfl hz2
      change z + 2 * ch.n ≤ finrank F (D.UZsub ch) + 3 at hpair
      omega
  refine ⟨fr, tauMax, σ, hdim0, htau0 ▸ htau_le_rho0, htau0 ▸ hqrho_le0, hsq1_final, hpiv_final,
    hsig_final, hUZ_final, ?_⟩
  · -- Audit Hardening #1: `a = 0` holds at ALL THREE pivots `r0, r1, r2` for the SAME `fr.L`!
    intro hz_pos ha0
    let WL : Submodule F fr.Dquot := ((D.U2Zsub ch).comap D.Hker.subtype).map fr.JinH.mkQ
    have hWL_le0 : WL ≤ LinearMap.range (fr.Fmap r0) := ha0_0 (htau0.symm ▸ ha0)
    have hWL_le1 : WL ≤ LinearMap.range (fr.Fmap r1) := ha0_1 (htau1.symm ▸ ha0)
    have hWL_le2 : WL ≤ LinearMap.range (fr.Fmap r2) := ha0_2 (htau2.symm ▸ ha0)
    have hWL_ge : max 3 (10 + z - 1 - ch.m) ≤ finrank F WL := by
      let U2L : Submodule F (D.Idx → F) := D.U2Zsub ch ⊔ fr.Jsub
      have hU2L_le_H : U2L ≤ D.Hker := sup_le (D.U2Zsub_le_UVsub ch |>.trans (D.UVsub_le_Hker ch)) fr.Jsub_le_Hker
      let U2LinH : Submodule F D.Hker := U2L.comap D.Hker.subtype
      have hWL_eq : WL = U2LinH.map fr.JinH.mkQ := by
        apply le_antisymm
        · rintro _ ⟨⟨y, hyH⟩, hyU2, rfl⟩
          exact ⟨⟨y, hyH⟩, Submodule.mem_sup_left hyU2, rfl⟩
        · rintro _ ⟨⟨y, hyH⟩, hyU2L, rfl⟩
          have hyU2L' : y ∈ U2L := hyU2L
          rw [Submodule.mem_sup] at hyU2L'
          obtain ⟨u, huU2, j, hjJ, rfl⟩ := hyU2L'
          have huH : u ∈ D.Hker := D.UVsub_le_Hker ch (D.U2Zsub_le_UVsub ch huU2)
          refine ⟨⟨u, huH⟩, huU2, ?_⟩
          rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          change u - (u + j) ∈ fr.Jsub
          have hsub : u - (u + j) = -j := by abel
          rw [hsub]; exact Submodule.neg_mem _ hjJ
      have hJinH_le_U2L : fr.JinH ≤ U2LinH := fun x hx => Submodule.mem_sup_right hx
      have hU2L_dim : finrank F U2LinH = finrank F U2L := by
        have hmap : U2LinH.map D.Hker.subtype = U2L :=
          Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hU2L_le_H)
        exact (Submodule.equivMapOfInjective D.Hker.subtype Subtype.val_injective U2LinH).finrank_eq.trans
          (by rw [hmap])
      have hJinH_dim : finrank F fr.JinH = ch.m := by
        have hmap : fr.JinH.map D.Hker.subtype = fr.Jsub :=
          Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact fr.Jsub_le_Hker)
        exact (Submodule.equivMapOfInjective D.Hker.subtype Subtype.val_injective fr.JinH).finrank_eq.trans
          (by rw [hmap, fr.finrank_Jsub])
      have hadd : finrank F WL + ch.m = finrank F U2L := by
        have h := finrank_map_mkQ_add hJinH_le_U2L
        rw [← hWL_eq, hU2L_dim, hJinH_dim] at h
        exact h
      have h3 : ch.m + 3 ≤ finrank F U2L := hL_sq2 hz_pos
      have hquad : 10 + z ≤ finrank F (D.U2Zsub ch) + 1 := by
        have h := D.conductor_quadric_bound ch hz_pos
        rw [hn4, hdef0] at h
        change 4 * (4 + 1) / 2 + z ≤ finrank F (D.U2Zsub ch) + 0 + 1 at h
        omega
      have hmono : finrank F (D.U2Zsub ch) ≤ finrank F U2L := Submodule.finrank_mono le_sup_left
      exact max_le (by omega) (by omega)
    have hsup_eq : LinearMap.range (fr.Fmap r0) ⊔ LinearMap.range (fr.Fmap r1) ⊔
        LinearMap.range (fr.Fmap r2) =
        ⨆ r : Fin (ch.n - 1), LinearMap.range (fr.Fmap r) := by
      apply le_antisymm
      · refine sup_le (sup_le (le_iSup (fun r => LinearMap.range (fr.Fmap r)) r0)
          (le_iSup (fun r => LinearMap.range (fr.Fmap r)) r1))
          (le_iSup (fun r => LinearMap.range (fr.Fmap r)) r2)
      · apply iSup_le; intro r
        have hcases : r = r0 ∨ r = r1 ∨ r = r2 := by
          by_cases h0 : r.1 = 0; · exact Or.inl (Fin.ext h0)
          by_cases h1 : r.1 = 1; · exact Or.inr (Or.inl (Fin.ext h1))
          exact Or.inr (Or.inr (Fin.ext (by dsimp [r2]; omega)))
        rcases hcases with rfl | rfl | rfl
        · exact le_sup_left.trans le_sup_left
        · exact le_sup_right.trans le_sup_left
        · exact le_sup_right
    have hq_add := fr.finrank_sup_range_Fmap
    rw [← hsup_eq] at hq_add
    have hg1 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (fr.Fmap r0)) (LinearMap.range (fr.Fmap r1))
    have hg2 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (fr.Fmap r0) ⊔ LinearMap.range (fr.Fmap r1)) (LinearMap.range (fr.Fmap r2))
    have hi1 : finrank F WL ≤ finrank F (LinearMap.range (fr.Fmap r0) ⊓ LinearMap.range (fr.Fmap r1) :
        Submodule F fr.Dquot) := Submodule.finrank_mono (le_inf hWL_le0 hWL_le1)
    have hi2 : finrank F WL ≤ finrank F ((LinearMap.range (fr.Fmap r0) ⊔ LinearMap.range (fr.Fmap r1)) ⊓
        LinearMap.range (fr.Fmap r2) : Submodule F fr.Dquot) :=
      Submodule.finrank_mono (le_inf (hWL_le0.trans le_sup_left) hWL_le2)
    have hWL_le_rho : finrank F WL ≤ ρ := by
      change finrank F WL ≤ D.rhoMax ch
      rw [← hdim0]; exact Submodule.finrank_mono hWL_le0
    refine ⟨hWL_ge.trans hWL_le_rho, by omega⟩

end StarThreeMaps

/-! ### Section 6: Output Transfer, Rank Floor (Hardening #2), Binary Restrictions & Width Check -/

section OutputTransferExtension

/-- Output-test code `N = im(γ) ≤ F^s`. -/
def Nsub (D : MPDecomp F T) : Submodule F (D.Idx → F) := LinearMap.range D.gammaLin

/-- Conductor of `N` by `U`: `D_N = (N : U) = { x ∈ F^s | U x ⊆ N }`. -/
def DNsub (D : MPDecomp F T) (ch : Chart F T) : Submodule F (D.Idx → F) where
  carrier := { x | ∀ u ∈ D.Usub ch, u * x ∈ D.Nsub }
  zero_mem' u _ := by rw [mul_zero]; exact Submodule.zero_mem _
  add_mem' {x y} hx hy u hu := by rw [mul_add]; exact Submodule.add_mem _ (hx u hu) (hy u hu)
  smul_mem' c x hx u hu := by
    have h : u * (c • x) = c • (u * x) := by
      funext s'; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h]; exact Submodule.smul_mem _ c (hx u hu)

/-- Product space `E_N = U D_N ≤ N`. -/
def ENsub (D : MPDecomp F T) (ch : Chart F T) : Submodule F (D.Idx → F) :=
  ⨆ i : Fin ch.n, (D.DNsub ch).map (diagMul (D.uVec ch i))

lemma mem_DNsub_iff (D : MPDecomp F T) (ch : Chart F T) {x : D.Idx → F} :
    x ∈ D.DNsub ch ↔ ∀ u ∈ D.Usub ch, u * x ∈ D.Nsub := Iff.rfl

lemma mul_mem_ENsub (D : MPDecomp F T) (ch : Chart F T)
    {u x : D.Idx → F} (hu : u ∈ D.Usub ch) (hx : x ∈ D.DNsub ch) :
    u * x ∈ D.ENsub ch := by
  rw [Usub, Submodule.mem_span_range_iff_exists_fun] at hu
  obtain ⟨c, rfl⟩ := hu
  have hsplit : (∑ i : Fin ch.n, c i • D.uVec ch i) * x =
      ∑ i : Fin ch.n, c i • diagMul (D.uVec ch i) x := by
    funext s'; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
  rw [hsplit]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (le_iSup (fun j => (D.DNsub ch).map (diagMul (D.uVec ch j))) i ⟨x, hx, rfl⟩)

lemma ENsub_le_Nsub (D : MPDecomp F T) (ch : Chart F T) : D.ENsub ch ≤ D.Nsub := by
  apply iSup_le; intro i
  rintro _ ⟨x, hx, rfl⟩
  exact hx (D.uVec ch i) (Submodule.subset_span ⟨i, rfl⟩)

omit [Algebra K F] in
lemma orthE_Nsub_eq_Hker (D : MPDecomp F T) : orthE D.Nsub = D.Hker := by
  ext v
  simp only [mem_orthE, Nsub, LinearMap.mem_range, Hker, LinearMap.mem_ker]
  constructor
  · intro hv
    apply eq_zero_of_forall_dotE_eq_zero
    intro h
    rw [← D.dotE_gammaLin]
    exact hv (D.gammaLin h) ⟨h, rfl⟩
  · rintro hv _ ⟨h, rfl⟩
    rw [D.dotE_gammaLin, hv, dotE_zero_right]

omit [Algebra K F] in
lemma Nsub_eq_orthE_Hker (D : MPDecomp F T) : D.Nsub = orthE D.Hker := by
  rw [← D.orthE_Nsub_eq_Hker, orthE_orthE]

omit [Algebra K F] in
lemma gammaLin_injective_of_conciseC (D : MPDecomp F T) (hC : ConciseC T) :
    Function.Injective D.gammaLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro h hh
  let MT : Matrix (A × B) C K := fun p c => T p.1 p.2 c
  have hkerK : LinearMap.ker MT.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    apply hC c
    intro a b
    have h0 : MT.mulVec c (a, b) = 0 := congrFun (LinearMap.mem_ker.mp hc) (a, b)
    simpa [MT, Matrix.mulVec, dotProduct, mul_comm] using h0
  have hkerF : LinearMap.ker (MT.map (f2Hom F)).mulVecLin = ⊥ := by
    have hdim := (ker_map_binary F MT).2
    rw [hkerK, finrank_bot] at hdim
    exact Submodule.finrank_eq_zero.mp hdim
  have hh_ker : h ∈ LinearMap.ker (MT.map (f2Hom F)).mulVecLin := by
    rw [LinearMap.mem_ker]
    funext ⟨a, b⟩
    have hdot := D.dotE_gammaLin h (D.alphaLin (Pi.single a 1) * D.betaLin (Pi.single b 1))
    rw [LinearMap.mem_ker.mp hh, dotE_zero_left, ← D.sliceMap_eq] at hdot
    have hsm : sliceMap T (Pi.single a (1 : F)) (Pi.single b (1 : F)) =
        fun c => f2Hom F (T a b c) := by
      funext c
      simp [sliceMap, Pi.single_apply]
    rw [hsm] at hdot
    change ∑ c : C, f2Hom F (T a b c) * h c = 0
    simpa [dotE, mul_comm] using hdot.symm
  rw [hkerF] at hh_ker
  exact hh_ker

omit [Algebra K F] in
lemma finrank_Nsub (D : MPDecomp F T) (hC : ConciseC T) :
    finrank F D.Nsub = Fintype.card C := by
  have hrn := D.gammaLin.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr (D.gammaLin_injective_of_conciseC hC), finrank_bot, add_zero,
    Module.finrank_fintype_fun_eq_card F] at hrn
  exact hrn

lemma sU_eq_univ_of_cover (D : MPDecomp F T) (ch : Chart F T)
    (ha_cover : ∀ x : Vec A, (∀ i : Fin ch.n, evalMaskF (ch.a i) x = 0) → x = 0) :
    D.sU ch = Finset.univ := by
  ext s'
  simp only [sU, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  by_contra h
  push Not at h
  exact (D.nz s'.1 s'.2).1 (ha_cover (D.p s'.1).x h)

/-- §6 Output-transfer package: binary compression `Hbin`, surjective coordinate map `Xmap`
    vanishing on `ch.b`, and `ν > 0` transfer families `qTrans, Xtrans` jointly injective with
    the original slices. -/
structure TransferData (F : Type) [Field F] [CharP F 2] [Algebra K F]
    {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (ch : Chart F T) where
  hConcC : ConciseC T
  hd_eq : ch.d = Fintype.card C
  ha_cover : ∀ x : Vec A, (∀ i : Fin ch.n, evalMaskF (ch.a i) x = 0) → x = 0
  width : ℕ
  hwidth : ch.m + width = Fintype.card B
  Hbin : Vec C →ₗ[K] Matrix (Fin ch.n) (Fin width) K
  Xmap : (B → F) →ₗ[F] (Fin width → F)
  hX_surj : Function.Surjective Xmap
  hX_zero_b : ∀ j : Fin ch.m, Xmap (ch.b j) = 0
  hH_orig : ∀ (c : C → F) (i : Fin ch.n) (y : B → F),
    dotE (sliceAdj T (ch.a i) c) y =
    ∑ r : Fin width, (∑ k : C, c k * f2Hom F (Hbin (Pi.single k 1) i r)) * Xmap y r
  ν : ℕ
  hν : 0 < ν
  qTrans : Fin ν → Fin ch.n → A → F
  Xtrans : Fin ν → (B → F) →ₗ[F] (Fin width → F)
  hH_trans : ∀ (lam : Fin ν) (c : C → F) (i : Fin ch.n) (y : B → F),
    dotE (sliceAdj T (qTrans lam i) c) y =
    ∑ r : Fin width, (∑ k : C, c k * f2Hom F (Hbin (Pi.single k 1) i r)) * Xtrans lam y r
  hjoint_inj : ∀ (c0 : C → F) (cl : Fin ν → C → F),
    (∀ (i : Fin ch.n) (y : B → F),
      dotE (sliceAdj T (ch.a i) c0) y +
      ∑ lam : Fin ν, dotE (sliceAdj T (qTrans lam i) (cl lam)) y = 0) →
    c0 = 0 ∧ ∀ lam : Fin ν, cl lam = 0

namespace TransferData

/-- Base-changed compression map `H(c) : Matrix (Fin ch.n) (Fin tr.width) F`. -/
def Hmat {ch : Chart F T} (tr : TransferData F T ch) :
    (C → F) →ₗ[F] Matrix (Fin ch.n) (Fin tr.width) F where
  toFun c i r := ∑ k : C, c k * f2Hom F (tr.Hbin (Pi.single k 1) i r)
  map_add' c₁ c₂ := by
    ext i r
    change ∑ k : C, (c₁ k + c₂ k) * f2Hom F (tr.Hbin (Pi.single k 1) i r) =
      (∑ k : C, c₁ k * f2Hom F (tr.Hbin (Pi.single k 1) i r)) +
      ∑ k : C, c₂ k * f2Hom F (tr.Hbin (Pi.single k 1) i r)
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' s c := by
    ext i r
    change ∑ k : C, (s * c k) * f2Hom F (tr.Hbin (Pi.single k 1) i r) =
      s * ∑ k : C, c k * f2Hom F (tr.Hbin (Pi.single k 1) i r)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring

lemma Hmat_liftVec {ch : Chart F T} (tr : TransferData F T ch) (c : Vec C) :
    tr.Hmat (liftVec F c) = (tr.Hbin c).map (f2Hom F) := by
  ext i r
  have hc : c = ∑ k : C, c k • Pi.single k (1 : K) := by
    funext k'; simp [Pi.single_apply]
  change ∑ k : C, f2Hom F (c k) * f2Hom F (tr.Hbin (Pi.single k 1) i r) =
    f2Hom F (tr.Hbin c i r)
  conv_rhs => rw [hc, map_sum]
  simp only [Matrix.sum_apply, map_sum, map_smul, Matrix.smul_apply, smul_eq_mul, map_mul]

lemma Hmat_injective {ch : Chart F T} (tr : TransferData F T ch) :
    Function.Injective tr.Hmat := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  have h0 : ∀ (i : Fin ch.n) (y : B → F),
      dotE (sliceAdj T (ch.a i) c) y +
      ∑ lam : Fin tr.ν, dotE (sliceAdj T (tr.qTrans lam i) 0) y = 0 := by
    intro i y
    have hH0 : tr.Hmat c = 0 := LinearMap.mem_ker.mp hc
    have horig : dotE (sliceAdj T (ch.a i) c) y = 0 := by
      rw [tr.hH_orig]
      apply Finset.sum_eq_zero; intro r _
      have hr : tr.Hmat c i r = 0 := congrFun (congrFun hH0 i) r
      change tr.Hmat c i r * tr.Xmap y r = 0
      rw [hr, zero_mul]
    simp [horig, dotE_zero_left]
  exact (tr.hjoint_inj c 0 h0).1

/-- Row reciprocity on `D_N`: if `γ(c_i) = u_i * x` and `γ(c_j) = u_j * x` (`x ∈ D_N`), then
    `H(c_i)_{j, r} = H(c_j)_{i, r}`. -/
lemma Hmat_reciprocity {D : MPDecomp F T} {ch : Chart F T}
    (tr : TransferData F T ch) {x : D.Idx → F} {i j : Fin ch.n} {ci cj : C → F}
    (hci : D.gammaLin ci = D.uVec ch i * x) (hcj : D.gammaLin cj = D.uVec ch j * x) :
    ∀ r : Fin tr.width, tr.Hmat ci j r = tr.Hmat cj i r := by
  intro r
  obtain ⟨y, hy⟩ := tr.hX_surj (Pi.single r (1 : F))
  have h1 : dotE (sliceAdj T (ch.a j) ci) y = tr.Hmat ci j r := by
    rw [tr.hH_orig]
    change ∑ r' : Fin tr.width, tr.Hmat ci j r' * tr.Xmap y r' = _
    rw [hy]
    simp [Pi.single_apply]
  have h2 : dotE (sliceAdj T (ch.a i) cj) y = tr.Hmat cj i r := by
    rw [tr.hH_orig]
    change ∑ r' : Fin tr.width, tr.Hmat cj i r' * tr.Xmap y r' = _
    rw [hy]
    simp [Pi.single_apply]
  rw [← h1, ← h2]
  rw [← dotE_sliceMap, D.sliceMap_eq, ← D.dotE_gammaLin, hci]
  rw [← dotE_sliceMap, D.sliceMap_eq, ← D.dotE_gammaLin, hcj]
  simp only [dotE, Pi.mul_apply, uVec]
  apply Finset.sum_congr rfl; intro s' _; ring

end TransferData

/-- **§6 Transfer Budget Theorem**: for any `TransferData` and any `Frame`,
    1. `d + p ≤ f + (n - 1) * h_quot`,
    2. `f ≤ e ≤ d`,
    3. `d + ν * e ≤ dim(UV) + n * (b - m)`. -/
theorem transfer_budget (D : MPDecomp F T) (ch : Chart F T)
    (tr : TransferData F T ch) (fr : Frame D ch) :
    let f := finrank F (D.DNsub ch)
    let e := finrank F (D.ENsub ch)
    let p := finrank F (LinearMap.range (skewMap fr.Fmap))
    ch.d + p ≤ f + (ch.n - 1) * finrank F fr.Dquot ∧
    f ≤ e ∧ e ≤ ch.d ∧
    ch.d + tr.ν * e ≤ finrank F (D.UVsub ch) + ch.n * tr.width := by
  intro f e p
  have hsU_univ : D.sU ch = Finset.univ := D.sU_eq_univ_of_cover ch tr.ha_cover
  have hL_nz : ∀ s' : D.Idx, fr.L s' ≠ 0 := fun s' => fr.L_nz s' (by rw [hsU_univ]; exact Finset.mem_univ _)
  have hdiagL_inj : Function.Injective (diagMul fr.L) := fun x₁ x₂ heq => by
    funext s'; exact mul_left_cancel₀ (hL_nz s') (congrFun heq s')
  -- Part 1 & 2: identify `L * D_N` with `γ(orthE (range fr.skewAnnMap))`!
  let LDN : Submodule F (D.Idx → F) := (D.DNsub ch).map (diagMul fr.L)
  have hLDN_dim : finrank F LDN = f :=
    (Submodule.equivMapOfInjective (diagMul fr.L) hdiagL_inj (D.DNsub ch)).finrank_eq.symm
  have hLDN_le_EN : LDN ≤ D.ENsub ch := by
    rintro _ ⟨x, hx, rfl⟩; exact D.mul_mem_ENsub ch fr.L_mem_Usub hx
  have hf_le_e : f ≤ e := by rw [← hLDN_dim]; exact Submodule.finrank_mono hLDN_le_EN
  have he_le_d : e ≤ ch.d := by
    rw [tr.hd_eq, ← D.finrank_Nsub tr.hConcC]
    exact Submodule.finrank_mono (D.ENsub_le_Nsub ch)
  have hLDN_eq_orth : LDN = (orthE (LinearMap.range fr.skewAnnMap)).map D.gammaLin := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hLxN : fr.L * x ∈ D.Nsub := hx fr.L fr.L_mem_Usub
      obtain ⟨c, hc⟩ := hLxN
      refine ⟨c, ?_, hc⟩
      change c ∈ orthE (LinearMap.range fr.skewAnnMap)
      rw [mem_orthE]
      rintro _ ⟨xs, rfl⟩
      have hxs : ∃ ys : Fin (ch.n - 1) → D.Hker, ∀ r, xs r = fr.JinH.mkQ (ys r) := by
        choose ys hys using fun r => Submodule.Quotient.mk_surjective fr.JinH (xs r)
        exact ⟨ys, fun r => (hys r).symm⟩
      obtain ⟨ys, hys⟩ := hxs
      have hfun : xs = fun r => fr.JinH.mkQ (ys r) := funext hys
      rw [hfun, fr.skewAnnMap_apply_mkQ, dotE_comm]
      have hsum : dotE c (∑ r : Fin (ch.n - 1), D.WLin (fr.SWord r * (ys r).1)) =
          ∑ r : Fin (ch.n - 1), dotE c (D.WLin (fr.SWord r * (ys r).1)) := by
        simp only [dotE, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hsum]
      apply Finset.sum_eq_zero; intro r _
      rw [← D.dotE_gammaLin, hc]
      have hcomm : dotE (fr.L * x) (fr.SWord r * (ys r).1) =
          dotE (fr.uBase ⟨r.1 + 1, by omega⟩ * x) (ys r).1 := by
        have hSL : fr.SWord r * (fr.L * x) = fr.uBase ⟨r.1 + 1, by omega⟩ * x := by
          rw [← mul_assoc, fr.SWord_mul_L]
        rw [← hSL]
        simp only [dotE, Pi.mul_apply]; apply Finset.sum_congr rfl; intro s' _; ring
      rw [hcomm]
      have huxN : fr.uBase ⟨r.1 + 1, by omega⟩ * x ∈ D.Nsub := hx _ (fr.uBase_mem_Usub _)
      rw [D.Nsub_eq_orthE_Hker] at huxN
      rw [dotE_comm]
      exact huxN (ys r).1 (ys r).2
    · rintro _ ⟨c, hc, rfl⟩
      let x : D.Idx → F := fun s' => (fr.L s')⁻¹ * D.gammaLin c s'
      have hLx : fr.L * x = D.gammaLin c := by
        funext s'; simp [x, ← mul_assoc, mul_inv_cancel₀ (hL_nz s')]
      refine ⟨x, ?_, hLx⟩
      intro u hu
      rw [← fr.span_uBase, Submodule.mem_span_range_iff_exists_fun] at hu
      obtain ⟨α, rfl⟩ := hu
      have hsplit : (∑ t : Fin ch.n, α t • fr.uBase t) * x =
          ∑ t : Fin ch.n, α t • (fr.uBase t * x) := by
        funext s'; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
      rw [hsplit]
      refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
      by_cases ht0 : t.1 = 0
      · have : t = ⟨0, by omega⟩ := Fin.ext ht0
        rw [this]; change fr.L * x ∈ D.Nsub; rw [hLx]; exact ⟨c, rfl⟩
      · let r : Fin (ch.n - 1) := ⟨t.1 - 1, by omega⟩
        have ht_eq : t = ⟨r.1 + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        rw [ht_eq, D.Nsub_eq_orthE_Hker, mem_orthE]
        intro v hvH
        have hSL : fr.uBase ⟨r.1 + 1, by omega⟩ * x = fr.SWord r * D.gammaLin c := by
          rw [← hLx, ← mul_assoc, fr.SWord_mul_L]
        rw [hSL]
        have hswap : dotE v (fr.SWord r * D.gammaLin c) = dotE (D.gammaLin c) (fr.SWord r * v) := by
          simp only [dotE, Pi.mul_apply]; apply Finset.sum_congr rfl; intro s' _; ring
        rw [hswap, D.dotE_gammaLin, dotE_comm]
        let ys : Fin (ch.n - 1) → D.Hker := fun r' => if r' = r then ⟨v, hvH⟩ else 0
        have heval : fr.skewAnnMap (fun r' => fr.JinH.mkQ (ys r')) = D.WLin (fr.SWord r * v) := by
          rw [fr.skewAnnMap_apply_mkQ, Finset.sum_eq_single r]
          · simp [ys]
          · intro r' _ hr'; simp [ys, hr']
          · intro hnot; exact (hnot (Finset.mem_univ r)).elim
        rw [← heval]
        exact hc _ ⟨_, rfl⟩
  have hLDN_orth_dim : finrank F LDN = Fintype.card C - finrank F (LinearMap.range fr.skewAnnMap) := by
    rw [hLDN_eq_orth,
      (Submodule.equivMapOfInjective D.gammaLin (D.gammaLin_injective_of_conciseC tr.hConcC) _).finrank_eq.symm]
    have h := finrank_add_finrank_orthE (LinearMap.range fr.skewAnnMap)
    omega
  have hskew_rk_le : finrank F (LinearMap.range fr.skewAnnMap) + p ≤
      (ch.n - 1) * finrank F fr.Dquot := fr.finrank_range_skewAnnMap
  have hf_lower : ch.d + p ≤ f + (ch.n - 1) * finrank F fr.Dquot := by
    have h1 := tr.hd_eq
    omega
  -- Part 3: `d + ν * e ≤ finrank (UVsub) + n * width` via `PiMap`!
  let PiMap : (D.Idx → F) →ₗ[F] (Fin ch.n → B → F) :=
    { toFun := fun x i b => ∑ s' : D.Idx, f2Hom F ((D.p s'.1).y b) * D.uVec ch i s' * x s'
      map_add' := fun x₁ x₂ => by funext i b; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        funext i b
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s' _; ring }
  have hPi_dot : ∀ (x : D.Idx → F) (i : Fin ch.n) (y : B → F),
      dotE (PiMap x i) y = dotE x (D.uVec ch i * D.betaLin y) := by
    intro x i y
    simp only [dotE, PiMap, betaLin, evalMaskF, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s' _
    apply Finset.sum_congr rfl; intro b _; ring
  -- Upper bound `finrank (range PiMap) ≤ finrank (UVsub) + n * width`!
  have hPi_rk_le : finrank F (LinearMap.range PiMap) ≤ finrank F (D.UVsub ch) + ch.n * tr.width := by
    let UB : Submodule F (D.Idx → F) :=
      ⨆ i : Fin ch.n, (LinearMap.range D.betaLin).map (diagMul (D.uVec ch i))
    have horth_le_ker : orthE UB ≤ LinearMap.ker PiMap := by
      intro x hx
      rw [LinearMap.mem_ker]; funext i
      apply eq_zero_of_forall_dotE_eq_zero; intro y
      rw [dotE_comm, hPi_dot, dotE_comm]
      exact hx (D.uVec ch i * D.betaLin y)
        (le_iSup (fun j => (LinearMap.range D.betaLin).map (diagMul (D.uVec ch j))) i
          ⟨D.betaLin y, ⟨y, rfl⟩, rfl⟩)
    have hPi_le_UB : finrank F (LinearMap.range PiMap) ≤ finrank F UB := by
      have hrn := PiMap.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card F] at hrn
      have horth := finrank_add_finrank_orthE UB
      have hmono := Submodule.finrank_mono horth_le_ker
      omega
    let Bspan : Submodule F (B → F) := Submodule.span F (Set.range ch.b)
    obtain ⟨Bcomp, hBcomp⟩ := Submodule.exists_isCompl Bspan
    have hBspan_dim : finrank F Bspan = ch.m := by
      rw [finrank_span_eq_card ch.hb_li, Fintype.card_fin]
    have hBcomp_dim : finrank F Bcomp = tr.width := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hBcomp
      rw [Module.finrank_fintype_fun_eq_card F, hBspan_dim] at h1
      have := tr.hwidth; omega
    let UBcomp : Submodule F (D.Idx → F) :=
      ⨆ i : Fin ch.n, (Bcomp.map D.betaLin).map (diagMul (D.uVec ch i))
    have hUB_le : UB ≤ D.UVsub ch ⊔ UBcomp := by
      apply iSup_le; intro i
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      have hy : y ∈ Bspan ⊔ Bcomp := by rw [hBcomp.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hy
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
      rw [map_add, map_add]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [Submodule.mem_span_range_iff_exists_fun] at hy₁
        obtain ⟨α, rfl⟩ := hy₁
        have hv : D.betaLin (∑ j : Fin ch.m, α j • ch.b j) ∈ D.Vsub ch := by
          rw [map_sum]
          exact Submodule.sum_mem _ fun j _ => by
            rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        exact D.mul_mem_UVsub ch (Submodule.subset_span ⟨i, rfl⟩) hv
      · exact le_iSup (fun k => (Bcomp.map D.betaLin).map (diagMul (D.uVec ch k))) i
          ⟨D.betaLin y₂, ⟨y₂, hy₂, rfl⟩, rfl⟩
    have hUBcomp_le : finrank F UBcomp ≤ ch.n * tr.width := by
      calc finrank F UBcomp
          ≤ ∑ i : Fin ch.n, finrank F ((Bcomp.map D.betaLin).map (diagMul (D.uVec ch i))) :=
            finrank_iSup_le_sum _
        _ ≤ ∑ _ : Fin ch.n, tr.width := Finset.sum_le_sum fun i _ => by
            calc finrank F ((Bcomp.map D.betaLin).map (diagMul (D.uVec ch i)))
                ≤ finrank F (Bcomp.map D.betaLin) := Submodule.finrank_map_le _ _
              _ ≤ finrank F Bcomp := Submodule.finrank_map_le _ _
              _ = tr.width := hBcomp_dim
        _ = ch.n * tr.width := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc finrank F (LinearMap.range PiMap)
        ≤ finrank F UB := hPi_le_UB
      _ ≤ finrank F (D.UVsub ch ⊔ UBcomp : Submodule F (D.Idx → F)) := Submodule.finrank_mono hUB_le
      _ ≤ finrank F (D.UVsub ch) + finrank F UBcomp := finrank_sup_le _ _
      _ ≤ finrank F (D.UVsub ch) + ch.n * tr.width := Nat.add_le_add_left hUBcomp_le _
  -- Lower bound `d + ν * e ≤ finrank (range PiMap)` via `jointSliceMap`!
  let jointSliceMap : ((C → F) × (Fin tr.ν → C → F)) →ₗ[F] (Fin ch.n → B → F) :=
    { toFun := fun p i =>
        sliceAdj T (ch.a i) p.1 + ∑ lam : Fin tr.ν, sliceAdj T (tr.qTrans lam i) (p.2 lam)
      map_add' := fun p₁ p₂ => by
        funext i
        change sliceAdj T (ch.a i) (p₁.1 + p₂.1) +
            ∑ lam : Fin tr.ν, sliceAdj T (tr.qTrans lam i) (p₁.2 lam + p₂.2 lam) =
          (sliceAdj T (ch.a i) p₁.1 + ∑ lam : Fin tr.ν, sliceAdj T (tr.qTrans lam i) (p₁.2 lam)) +
          (sliceAdj T (ch.a i) p₂.1 + ∑ lam : Fin tr.ν, sliceAdj T (tr.qTrans lam i) (p₂.2 lam))
        simp only [map_add, Finset.sum_add_distrib]
        abel
      map_smul' := fun r p => by
        funext i
        change sliceAdj T (ch.a i) (r • p.1) +
            ∑ lam : Fin tr.ν, sliceAdj T (tr.qTrans lam i) (r • p.2 lam) =
          r • (sliceAdj T (ch.a i) p.1 + ∑ lam : Fin tr.ν, sliceAdj T (tr.qTrans lam i) (p.2 lam))
        simp only [map_smul, smul_add, Finset.smul_sum] }
  have hjoint_inj : Function.Injective jointSliceMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨c0, cl⟩ hker
    have h0 : ∀ (i : Fin ch.n) (y : B → F),
        dotE (sliceAdj T (ch.a i) c0) y +
        ∑ lam : Fin tr.ν, dotE (sliceAdj T (tr.qTrans lam i) (cl lam)) y = 0 := by
      intro i y
      have hi := congrFun (LinearMap.mem_ker.mp hker) i
      have hdot : dotE (jointSliceMap (c0, cl) i) y = dotE (0 : B → F) y :=
        congrArg (fun v => dotE v y) hi
      rw [dotE_zero_left] at hdot
      rw [← hdot]
      change dotE (sliceAdj T (ch.a i) c0) y + _ =
        dotE (sliceAdj T (ch.a i) c0 + ∑ lam : Fin tr.ν, sliceAdj T (tr.qTrans lam i) (cl lam)) y
      rw [dotE_add_left]
      congr 1
      simp only [dotE, Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    obtain ⟨hc0, hcl⟩ := tr.hjoint_inj c0 cl h0
    exact Prod.ext hc0 (funext hcl)
  have hPi_gamma : ∀ c : C → F, PiMap (D.gammaLin c) = fun i => sliceAdj T (ch.a i) c := by
    intro c; funext i
    rw [D.sliceAdj_eq (ch.a i) c]; rfl
  let Epre : Submodule F (C → F) := (D.ENsub ch).comap D.gammaLin
  have hEpre_dim : finrank F Epre = e := by
    have hmap : Epre.map D.gammaLin = D.ENsub ch :=
      Submodule.map_comap_eq_of_le (D.ENsub_le_Nsub ch)
    exact (Submodule.equivMapOfInjective D.gammaLin (D.gammaLin_injective_of_conciseC tr.hConcC)
      Epre).finrank_eq.trans (by rw [hmap])
  have htr_in_Pi : ∀ (lam : Fin tr.ν) (c : C → F), c ∈ Epre →
      (fun i => sliceAdj T (tr.qTrans lam i) c) ∈ LinearMap.range PiMap := by
    intro lam c hc
    have hgc : D.gammaLin c ∈ D.ENsub ch := hc
    have hgen : ∀ y ∈ D.ENsub ch, ∀ c' : C → F, D.gammaLin c' = y →
        (fun i => sliceAdj T (tr.qTrans lam i) c') ∈ LinearMap.range PiMap := by
      intro y hy
      induction hy using Submodule.iSup_induction' with
      | mem j y' hy' =>
        obtain ⟨x, hxDN, rfl⟩ := hy'
        intro cj hcj
        refine ⟨D.alphaLin (tr.qTrans lam j) * x, ?_⟩
        funext i
        rw [← sub_eq_zero]
        apply eq_zero_of_forall_dotE_eq_zero; intro y_b
        have hsub : PiMap (D.alphaLin (tr.qTrans lam j) * x) i - sliceAdj T (tr.qTrans lam i) cj =
            PiMap (D.alphaLin (tr.qTrans lam j) * x) i + sliceAdj T (tr.qTrans lam i) cj :=
          funext fun b => char2_sub_eq_add _ _
        rw [dotE_comm, hsub, dotE_add_left]
        obtain ⟨ci, hci⟩ := hxDN (D.uVec ch i) (Submodule.subset_span ⟨i, rfl⟩)
        have heq_dot : dotE (PiMap (D.alphaLin (tr.qTrans lam j) * x) i) y_b =
            dotE (sliceAdj T (tr.qTrans lam i) cj) y_b := by
          calc dotE (PiMap (D.alphaLin (tr.qTrans lam j) * x) i) y_b
              = dotE (D.alphaLin (tr.qTrans lam j) * x) (D.uVec ch i * D.betaLin y_b) := hPi_dot _ _ _
            _ = dotE (D.uVec ch i * x) (D.alphaLin (tr.qTrans lam j) * D.betaLin y_b) := by
                simp only [dotE, Pi.mul_apply]; apply Finset.sum_congr rfl; intro s' _; ring
            _ = dotE (D.gammaLin ci) (D.alphaLin (tr.qTrans lam j) * D.betaLin y_b) := by rw [hci]
            _ = dotE (sliceAdj T (tr.qTrans lam j) ci) y_b := by
                rw [D.dotE_gammaLin, ← D.sliceMap_eq, dotE_sliceMap]
            _ = ∑ r : Fin tr.width, tr.Hmat ci j r * tr.Xtrans lam y_b r := tr.hH_trans lam ci j y_b
            _ = ∑ r : Fin tr.width, tr.Hmat cj i r * tr.Xtrans lam y_b r := by
                apply Finset.sum_congr rfl; intro r _
                rw [tr.Hmat_reciprocity hci hcj r]
            _ = dotE (sliceAdj T (tr.qTrans lam i) cj) y_b := (tr.hH_trans lam cj i y_b).symm
        rw [heq_dot]; exact char2_add_self _
      | zero =>
        intro c' hc'
        have h0 : c' = 0 := D.gammaLin_injective_of_conciseC tr.hConcC (hc'.trans (map_zero _).symm)
        subst h0
        refine ⟨0, ?_⟩; funext i b; simp [PiMap]
      | add y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
        intro c' hc'
        obtain ⟨c₁, hc₁⟩ := D.ENsub_le_Nsub ch hy₁
        obtain ⟨c₂, hc₂⟩ := D.ENsub_le_Nsub ch hy₂
        have hc_eq : c' = c₁ + c₂ := D.gammaLin_injective_of_conciseC tr.hConcC (by
          rw [map_add, hc₁, hc₂, hc'])
        subst hc_eq
        obtain ⟨v₁, hv₁⟩ := ih₁ c₁ hc₁
        obtain ⟨v₂, hv₂⟩ := ih₂ c₂ hc₂
        refine ⟨v₁ + v₂, ?_⟩
        rw [map_add, hv₁, hv₂]
        funext i; simp [map_add]
    exact hgen (D.gammaLin c) hgc c rfl
  let domSub : Submodule F ((C → F) × (Fin tr.ν → C → F)) :=
    Submodule.prod (⊤ : Submodule F (C → F)) (Submodule.pi Set.univ fun _ : Fin tr.ν => Epre)
  have hmap_le : domSub.map jointSliceMap ≤ LinearMap.range PiMap := by
    rintro _ ⟨⟨c0, cl⟩, hmem, rfl⟩
    have h0 : (fun i => sliceAdj T (ch.a i) c0) ∈ LinearMap.range PiMap := ⟨D.gammaLin c0, hPi_gamma c0⟩
    have h1 : (fun i => ∑ lam : Fin tr.ν, sliceAdj T (tr.qTrans lam i) (cl lam)) ∈ LinearMap.range PiMap := by
      have hsum : (fun i => ∑ lam : Fin tr.ν, sliceAdj T (tr.qTrans lam i) (cl lam)) =
          ∑ lam : Fin tr.ν, (fun i => sliceAdj T (tr.qTrans lam i) (cl lam)) := by
        funext i; simp [Finset.sum_apply]
      rw [hsum]
      exact Submodule.sum_mem _ fun lam _ => htr_in_Pi lam (cl lam) (hmem.2 lam trivial)
    exact Submodule.add_mem _ h0 h1
  have hdom_dim : finrank F domSub = ch.d + tr.ν * e := by
    let eDom : domSub ≃ₗ[F] ((C → F) × (Fin tr.ν → Epre)) :=
      { toFun := fun p => (p.1.1, fun lam => ⟨p.1.2 lam, p.2.2 lam trivial⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun q => ⟨(q.1, fun lam => (q.2 lam).1), ⟨trivial, fun lam _ => (q.2 lam).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [eDom.finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card F, ← tr.hd_eq,
      Module.finrank_pi_fintype F, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hEpre_dim]
  have himg_dim : finrank F (domSub.map jointSliceMap) = finrank F domSub :=
    (Submodule.equivMapOfInjective jointSliceMap hjoint_inj domSub).finrank_eq.symm
  have hbudget : ch.d + tr.ν * e ≤ finrank F (D.UVsub ch) + ch.n * tr.width := by
    calc ch.d + tr.ν * e = finrank F (domSub.map jointSliceMap) := by rw [himg_dim, hdom_dim]
      _ ≤ finrank F (LinearMap.range PiMap) := Submodule.finrank_mono hmap_le
      _ ≤ finrank F (D.UVsub ch) + ch.n * tr.width := hPi_rk_le
  exact ⟨hf_lower, hf_le_e, he_le_d, hbudget⟩

/-- Each row group has positive output dimension and every nonzero
binary combination of its layers attains this full dimension. -/
def RowGroups (T : TensorF2 A B C) {n L_monos : ℕ}
    (aCoef : Fin L_monos → Fin n → Vec A) : Prop :=
  ∀ i : Fin n,
    let S_i : Submodule K (Vec C) :=
      Submodule.span K (Set.range fun p : Fin L_monos × B =>
        fun c => ∑ a : A, aCoef p.1 i a * T a p.2 c)
    0 < finrank K S_i ∧
    ∀ x : Fin L_monos → K, x ≠ 0 →
      finrank K (Submodule.span K (Set.range fun b : B =>
        fun c => ∑ l : Fin L_monos, x l * ∑ a : A, aCoef l i a * T a b c)) =
      finrank K S_i

omit [Field F] [CharP F 2] [Algebra K F] in
/-- **§6 Audit Hardening #2 (Rank Floor `r₀ = L_monos`)**: given `L_monos` monomial coefficient
    layers spanning `Vec A` where every row group `i : Fin n` has **strictly positive** joint
    output dimension `0 < finrank K S_i` and every nonzero binary combination across layers hits
    the full `S_i`, EVERY nonzero binary output test `h : Vec C` has `L_monos ≤ finrank K (outRowSpan T h)`. -/
theorem rankFloor_of_rowGroups {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (hConcC : ConciseC T)
    (n L_monos : ℕ) (aCoef : Fin L_monos → Fin n → Vec A)
    (hspanA : Submodule.span K (Set.range fun p : Fin L_monos × Fin n => aCoef p.1 p.2) = ⊤)
    (hgroup : RowGroups T aCoef) :
    ∀ h : Vec C, h ≠ 0 → L_monos ≤ finrank K (outRowSpan T h) := by
  intro h hh
  have hex : ∃ (l₀ : Fin L_monos) (i₀ : Fin n) (b₀ : B),
      ∑ a : A, aCoef l₀ i₀ a * outMat T h a b₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hh
    apply hConcC
    intro a b
    have ha_mem : (Pi.single a (1 : K) : Vec A) ∈
        Submodule.span K (Set.range fun p : Fin L_monos × Fin n => aCoef p.1 p.2) := by
      rw [hspanA]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at ha_mem
    obtain ⟨α, hα⟩ := ha_mem
    have hcalc : outMat T h a b = ∑ p : Fin L_monos × Fin n, α p * ∑ a' : A, aCoef p.1 p.2 a' * outMat T h a' b := by
      have hsingle : ∀ a' : A, (∑ p : Fin L_monos × Fin n, α p * aCoef p.1 p.2 a') =
          if a' = a then 1 else 0 := fun a' => by
        have := congrFun hα a'
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] using this
      calc outMat T h a b
          = ∑ a' : A, (if a' = a then (1 : K) else 0) * outMat T h a' b := by simp
        _ = ∑ a' : A, (∑ p : Fin L_monos × Fin n, α p * aCoef p.1 p.2 a') * outMat T h a' b := by
            simp_rw [hsingle]
        _ = ∑ p : Fin L_monos × Fin n, α p * ∑ a' : A, aCoef p.1 p.2 a' * outMat T h a' b := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro a' _; ring
    change outMat T h a b = 0
    rw [hcalc]
    apply Finset.sum_eq_zero; intro p _
    rw [hall p.1 p.2 b, mul_zero]
  obtain ⟨l₀, i₀, b₀, hne⟩ := hex
  let rows : Fin L_monos → Vec B := fun l b => ∑ a : A, aCoef l i₀ a * outMat T h a b
  have hrows_mem : ∀ l : Fin L_monos, rows l ∈ outRowSpan T h := fun l => by
    have heq : rows l = ∑ a : A, aCoef l i₀ a • (fun b => outMat T h a b) := by
      funext b; simp [rows, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hrows_li : LinearIndependent K rows := by
    rw [Fintype.linearIndependent_iff]
    intro x hx
    by_contra hx0
    have hx_ne : x ≠ 0 := fun h0 => hx0 (fun l => congrFun h0 l)
    let S_i := Submodule.span K (Set.range fun p : Fin L_monos × B =>
      fun c => ∑ a : A, aCoef p.1 i₀ a * T a p.2 c)
    let S_x := Submodule.span K (Set.range fun b : B =>
      fun c => ∑ l : Fin L_monos, x l * ∑ a : A, aCoef l i₀ a * T a b c)
    have hSx_le : S_x ≤ S_i := by
      rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩
      have hvec : (fun c => ∑ l : Fin L_monos, x l * ∑ a : A, aCoef l i₀ a * T a b c) =
          ∑ l : Fin L_monos, x l • (fun c => ∑ a : A, aCoef l i₀ a * T a b c) := by
        funext c; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change (fun c => ∑ l : Fin L_monos, x l * ∑ a : A, aCoef l i₀ a * T a b c) ∈ S_i
      rw [hvec]
      exact Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, b), rfl⟩)
    have hSx_eq : S_x = S_i :=
      Submodule.eq_of_le_of_finrank_eq hSx_le ((hgroup i₀).2 x hx_ne)
    have hh_orth : ∀ v ∈ S_x, dotE (E := K) h v = 0 := by
      intro v hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨β, rfl⟩ := hv
      have hsum : dotE (E := K) h (∑ b : B, β b • fun c => ∑ l : Fin L_monos, x l * ∑ a : A, aCoef l i₀ a * T a b c) =
          ∑ b : B, β b * (∑ l : Fin L_monos, x l * rows l b) := by
        simp only [dotE, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rows, outMat,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro c _; ring
      rw [hsum]
      apply Finset.sum_eq_zero; intro b _
      have hb0 := congrFun hx b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hb0
      rw [hb0, mul_zero]
    have hgen_mem : (fun c => ∑ a : A, aCoef l₀ i₀ a * T a b₀ c) ∈ S_x := by
      rw [hSx_eq]; exact Submodule.subset_span ⟨(l₀, b₀), rfl⟩
    have h0 := hh_orth _ hgen_mem
    have h0' : ∑ a : A, aCoef l₀ i₀ a * outMat T h a b₀ = 0 := by
      rw [← h0]
      simp only [dotE, outMat, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro a _; ring
    exact hne h0'
  have hle : Submodule.span K (Set.range rows) ≤ outRowSpan T h := by
    rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩; exact hrows_mem l
  have hcard : finrank K (Submodule.span K (Set.range rows)) = L_monos := by
    rw [finrank_span_eq_card hrows_li, Fintype.card_fin]
  rw [← hcard]
  exact Submodule.finrank_mono hle

/-- Binary `j`-plane first-label subspace `G_P = { x : Vec A | (a_i(x))_i ∈ P_F }`. -/
def planeSubspace (ch : Chart F T) (P : Submodule K (Fin ch.n → K)) :
    Submodule K (Vec A) where
  carrier := { x | ∀ w ∈ orthE (E := K) P, ∑ i : Fin ch.n, f2Hom F (w i) * evalMaskF (ch.a i) x = 0 }
  zero_mem' w _ := by simp [evalMaskF]
  add_mem' {x y} hx hy w hw := by
    have hadd : ∀ i, evalMaskF (ch.a i) (x + y) = evalMaskF (ch.a i) x + evalMaskF (ch.a i) y :=
      fun i => by simp only [evalMaskF, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    simp_rw [hadd, mul_add, Finset.sum_add_distrib, hx w hw, hy w hw, add_zero]
  smul_mem' c x hx w hw := by
    have hsm : ∀ i, evalMaskF (ch.a i) (c • x) = f2Hom F c * evalMaskF (ch.a i) x := fun i => by
      simp only [evalMaskF, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _; ring
    simp_rw [hsm, ← mul_assoc, mul_comm (f2Hom F (w _)) (f2Hom F c), mul_assoc, ← Finset.mul_sum,
      hx w hw, mul_zero]

omit [Algebra K F] in
lemma liftSpan_finrank {ι : Type} [Fintype ι] (P : Submodule K (ι → K)) :
    finrank F (Submodule.span F (liftVec F '' (P : Set (ι → K)))) = finrank K P := by
  let b := Module.finBasis K P
  have hli : LinearIndependent F (fun i => liftVec F (b i).1) :=
    linearIndependent_liftVec F (by
      rw [Fintype.linearIndependent_iff]; intro c hc
      exact Fintype.linearIndependent_iff.mp b.linearIndependent c
        (Subtype.ext (by simpa [Submodule.coe_sum, SetLike.val_smul] using hc)))
  have hsp : Submodule.span F (liftVec F '' (P : Set (ι → K))) =
      Submodule.span F (Set.range fun i => liftVec F (b i).1) := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨v, hv, rfl⟩
      have hv_eq : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i).1 := by
        have h1 : (⟨v, hv⟩ : P) = ∑ i, b.repr ⟨v, hv⟩ i • b i := (b.sum_repr ⟨v, hv⟩).symm
        have h2 := congrArg Subtype.val h1
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h2
      rw [hv_eq]
      have hl : liftVec F (∑ i, b.repr ⟨v, hv⟩ i • (b i).1) =
          ∑ i, f2Hom F (b.repr ⟨v, hv⟩ i) • liftVec F (b i).1 := by
        funext j; simp [liftVec, Finset.sum_apply, map_sum, map_mul]
      rw [hl]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨(b i).1, (b i).2, rfl⟩
  rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]

lemma mem_planeSubspace_iff (ch : Chart F T) (P : Submodule K (Fin ch.n → K)) (x : Vec A) :
    x ∈ planeSubspace ch P ↔
      (fun i => evalMaskF (ch.a i) x) ∈ Submodule.span F (liftVec F '' (P : Set (Fin ch.n → K))) := by
  let PF : Submodule F (Fin ch.n → F) := Submodule.span F (liftVec F '' (P : Set (Fin ch.n → K)))
  let PorthF : Submodule F (Fin ch.n → F) :=
    Submodule.span F (liftVec F '' (orthE (E := K) P : Set (Fin ch.n → K)))
  have hle : PorthF ≤ orthE PF := by
    rw [Submodule.span_le]; rintro _ ⟨w, hw, rfl⟩
    change liftVec F w ∈ orthE PF
    rw [mem_orthE]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, hp, rfl⟩ := hy
      rw [dotE_liftVec]
      have hcomm : dot p w = dotE (E := K) p w := rfl
      rw [hcomm, hw p hp, f2Hom_zero]
    | zero => exact dotE_zero_left _
    | add _ _ _ _ ih1 ih2 => rw [dotE_add_left, ih1, ih2, add_zero]
    | smul c _ _ ih => rw [dotE_smul_left, ih, mul_zero]
  have heq : PorthF = orthE PF := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have h1 : finrank F PF = finrank K P := liftSpan_finrank (F := F) P
    have h2 : finrank F PorthF = finrank K (orthE (E := K) P) :=
      liftSpan_finrank (F := F) (orthE (E := K) P)
    have h3 := finrank_add_finrank_orthE P
    have h4 := finrank_add_finrank_orthE PF
    omega
  constructor
  · intro hx
    change (fun i => evalMaskF (ch.a i) x) ∈ PF
    rw [← orthE_orthE PF, ← heq, mem_orthE]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, hw, rfl⟩ := hz
      exact hx w hw
    | zero => exact dotE_zero_left _
    | add _ _ _ _ ih1 ih2 => rw [dotE_add_left, ih1, ih2, add_zero]
    | smul c _ _ ih => rw [dotE_smul_left, ih, mul_zero]
  · intro hx w hw
    have hw_mem : liftVec F w ∈ orthE PF := by
      rw [← heq]; exact Submodule.subset_span ⟨w, hw, rfl⟩
    change dotE (liftVec F w) (fun i => evalMaskF (ch.a i) x) = 0
    rw [dotE_comm]
    exact hw_mem _ hx

/-- Coupled substitution + rank-floor lower bound on any binary subspace `P ≤ (Fin n → K)`. -/
lemma binary_plane_coupled_bounds (D : MPDecomp F T) (ch : Chart F T)
    (hConcC : ConciseC T) (r₀ : ℕ) (hfloor : ∀ h : Vec C, h ≠ 0 → r₀ ≤ finrank K (outRowSpan T h))
    (P : Submodule K (Fin ch.n → K)) (L_G : ℕ)
    (hL : ∀ m, Fits (restrictA T (planeSubspace ch P)) m → L_G ≤ m) :
    let G := planeSubspace ch P
    let S_G := D.s.filter fun i => (D.p i).x ∈ G
    let W_G := supportedTests D.s D.p S_G
    S_G.card + L_G + finrank K (Hsub T G) ≤ D.s.card + finrank K W_G ∧
    (0 < finrank K W_G → r₀ + finrank K W_G - 1 ≤ S_G.card) := by
  intro G S_G W_G
  have hcoup := coupled_substitution_bounds hConcC D.s D.p D.eq G L_G hL
  refine ⟨hcoup.2.2, fun hWpos => ?_⟩
  set δ := finrank K W_G
  have hle_card : δ ≤ S_G.card := hcoup.2.1.trans' (le_max_left _ _)
  obtain ⟨Tsub, hTsub_sub, hTsub_card⟩ := Finset.exists_subset_card_eq (show δ - 1 ≤ S_G.card by omega)
  let ev : W_G →ₗ[K] (↥Tsub → K) :=
    { toFun := fun h i => dot h.1 (D.p i.1).z
      map_add' := fun h₁ h₂ => by funext i; simp [dot, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r h => by
        funext i; simp only [Pi.smul_apply, SetLike.val_smul, smul_eq_mul, RingHom.id_apply, dot,
          Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring }
  have hker_ne : LinearMap.ker ev ≠ ⊥ := fun hbot => by
    have hrn := ev.finrank_range_add_finrank_ker
    rw [hbot, finrank_bot, add_zero] at hrn
    have hle : finrank K (LinearMap.range ev) ≤ δ - 1 := by
      have := Submodule.finrank_le (LinearMap.range ev)
      rwa [Module.finrank_fintype_fun_eq_card K, Fintype.card_coe, hTsub_card] at this
    change finrank K (LinearMap.range ev) = δ at hrn
    omega
  obtain ⟨⟨h, hhW⟩, hhker, hh_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hh0 : h ≠ 0 := fun h0 => hh_ne (Subtype.ext h0)
  let Srem := S_G \ Tsub
  have hSrem_sub : Srem ⊆ D.s := (Finset.sdiff_subset).trans (Finset.filter_subset _ _)
  have hh_supp : Submodule.span K {h} ≤ supportedTests D.s D.p Srem := by
    rw [Submodule.span_singleton_le_iff_mem]
    intro i hi
    rw [Finset.mem_sdiff] at hi
    by_cases hiG : i ∈ S_G
    · have hiT : i ∈ Tsub := by
        by_contra hnot
        exact hi.2 (Finset.mem_sdiff.mpr ⟨hiG, hnot⟩)
      exact congrFun (LinearMap.mem_ker.mp hhker) ⟨i, hiT⟩
    · exact hhW i (Finset.mem_sdiff.mpr ⟨hi.1, hiG⟩)
  have hlow := support_lower_bound hConcC D.s D.p D.eq Srem hSrem_sub (Submodule.span K {h}) hh_supp
  have hrow_le : outRowSpan T h ≤ jointB T (Submodule.span K {h}) :=
    le_iSup₂ (f := fun (v : Vec C) (_ : v ∈ Submodule.span K {h}) => outRowSpan T v)
      h (Submodule.subset_span rfl)
  have h1 : r₀ ≤ Srem.card :=
    (hfloor h hh0).trans ((Submodule.finrank_mono hrow_le).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hlow)))
  have hcard_rem : Srem.card + Tsub.card = S_G.card := by
    rw [Finset.card_sdiff_of_subset hTsub_sub]
    have := Finset.card_le_card hTsub_sub; omega
  omega

/-- **§6 Binary-Span Descent Lemma**: for ANY `0 ≠ x ∈ D_N`, the `F`-span `P_x` of first
    evaluation tuples `(u_i(s'))_i` over `s' ∈ supp(x)` is binary-defined (`P_x = span_F P_bin`),
    has `finrank F ((Usub).map (diagMul x)) = finrank K P_bin`, every `s' ∈ supp(x)` satisfies
    `(p s').x ∈ planeSubspace ch P_bin`, and `0 < finrank K (supportedTests D.s D.p S_{G_{P_bin}})`. -/
lemma binary_span_descent (D : MPDecomp F T) (ch : Chart F T)
    (tr : TransferData F T ch) {x : D.Idx → F} (hx : x ∈ D.DNsub ch) (hx0 : x ≠ 0) :
    ∃ P_bin : Submodule K (Fin ch.n → K),
      Submodule.span F ((fun s' : D.Idx => fun i : Fin ch.n => D.uVec ch i s') ''
        { s' : D.Idx | x s' ≠ 0 }) =
        Submodule.span F (liftVec F '' (P_bin : Set (Fin ch.n → K))) ∧
      finrank K P_bin = finrank F ((D.Usub ch).map (diagMul x)) ∧
      (∀ s' : D.Idx, x s' ≠ 0 → (D.p s'.1).x ∈ planeSubspace ch P_bin) ∧
      0 < finrank K (supportedTests D.s D.p (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P_bin)) := by
  let Ix : Finset D.Idx := Finset.univ.filter fun s' => x s' ≠ 0
  let Px : Submodule F (Fin ch.n → F) :=
    Submodule.span F ((fun s' : D.Idx => fun i : Fin ch.n => D.uVec ch i s') '' { s' : D.Idx | x s' ≠ 0 })
  -- Step 1: `finrank F ((Usub).map (diagMul x)) = finrank F Px`.
  have hdim_Ux : finrank F ((D.Usub ch).map (diagMul x)) = finrank F Px := by
    let φ : (Fin ch.n → F) →ₗ[F] (D.Idx → F) :=
      { toFun := fun α => (∑ i : Fin ch.n, α i • D.uVec ch i) * x
        map_add' := fun α β => by
          funext s'; simp [Finset.sum_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r α => by
          funext s'; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.mul_apply,
            Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _; ring }
    have hrange : LinearMap.range φ = (D.Usub ch).map (diagMul x) := by
      ext y; constructor
      · rintro ⟨α, rfl⟩
        exact ⟨∑ i, α i • D.uVec ch i, Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
          by change x * _ = _; rw [mul_comm]; rfl⟩
      · rintro ⟨u, hu, rfl⟩
        have hu' : u ∈ Submodule.span F (Set.range (D.uVec ch)) := hu
        rw [Submodule.mem_span_range_iff_exists_fun] at hu'
        obtain ⟨α, rfl⟩ := hu'
        exact ⟨α, by change _ * x = x * _; rw [mul_comm]⟩
    have hker : LinearMap.ker φ = orthE Px := by
      ext α; simp only [LinearMap.mem_ker, mem_orthE]
      constructor
      · intro hα v hv
        induction hv using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨s', hs', rfl⟩ := hw
          have hs0 := congrFun hα s'
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs0
          have hsum0 := (mul_eq_zero.mp hs0).resolve_right hs'
          simpa [dotE, mul_comm] using hsum0
        | zero => exact dotE_zero_left _
        | add _ _ _ _ ih1 ih2 => rw [dotE_add_left, ih1, ih2, add_zero]
        | smul c _ _ ih => rw [dotE_smul_left, ih, mul_zero]
      · intro hα
        funext s'
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        by_cases hs' : x s' = 0
        · rw [hs', mul_zero]
        · have hdot := hα (fun i => D.uVec ch i s') (Submodule.subset_span ⟨s', hs', rfl⟩)
          have hsum0 : ∑ i : Fin ch.n, α i * D.uVec ch i s' = 0 := by
            simpa [dotE, mul_comm] using hdot
          rw [hsum0, zero_mul]
    have hrn := φ.finrank_range_add_finrank_ker
    rw [hrange, hker, Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at hrn
    have horth := finrank_add_finrank_orthE Px
    rw [Fintype.card_fin] at horth
    omega
  -- Step 2: Binary-defined test space `WxK := supportedTests D.s D.p Sx` and `WxF`.
  let Sx : Finset ℕ := Ix.image Subtype.val
  let WxK : Submodule K (Vec C) := supportedTests D.s D.p Sx
  let WxF : Submodule F (C → F) :=
    { carrier := { c | ∀ s' : D.Idx, x s' = 0 → D.gammaLin c s' = 0 }
      zero_mem' := fun _ _ => by simp
      add_mem' := fun {c₁ c₂} h1 h2 s' hs' => by simp [map_add, h1 s' hs', h2 s' hs']
      smul_mem' := fun r c hc s' hs' => by simp [map_smul, hc s' hs'] }
  have hWxF_eq : WxF = Submodule.span F (liftVec F '' (WxK : Set (Vec C))) := by
    let IxC := { s' : D.Idx // x s' = 0 }
    let M : Matrix IxC C K := fun s' c => (D.p s'.1.1).z c
    have hkerK : LinearMap.ker M.mulVecLin = WxK := by
      ext h; simp only [LinearMap.mem_ker, WxK, supportedTests, Submodule.mem_mk]
      constructor
      · intro hh i hi
        rw [Finset.mem_sdiff] at hi
        have hx0 : x ⟨i, hi.1⟩ = 0 := by
          by_contra hne
          exact hi.2 (Finset.mem_image.mpr ⟨⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
        have h0 : M.mulVec h ⟨⟨i, hi.1⟩, hx0⟩ = 0 := congrFun hh ⟨⟨i, hi.1⟩, hx0⟩
        simpa [M, Matrix.mulVec, dotProduct, dot, mul_comm] using h0
      · intro hh
        funext ⟨s', hs'⟩
        have hnot : s'.1 ∉ Sx := by
          intro hmem; rw [Finset.mem_image] at hmem
          obtain ⟨t, ht, hteq⟩ := hmem
          have ht_eq : t = s' := Subtype.ext hteq
          rw [ht_eq] at ht; exact (Finset.mem_filter.mp ht).2 hs'
        have h0 := hh s'.1 (Finset.mem_sdiff.mpr ⟨s'.2, hnot⟩)
        change M.mulVec h ⟨s', hs'⟩ = 0
        simpa [M, Matrix.mulVec, dotProduct, dot, mul_comm] using h0
    have hkerF : LinearMap.ker (M.map (f2Hom F)).mulVecLin = WxF := by
      ext c; simp only [LinearMap.mem_ker, WxF, Submodule.mem_mk]
      constructor
      · intro hc s' hs'
        have h0 : (M.map (f2Hom F)).mulVec c ⟨s', hs'⟩ = 0 := congrFun hc ⟨s', hs'⟩
        simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, gammaLin, LinearMap.coe_mk,
          AddHom.coe_mk, mul_comm] using h0
      · intro hc
        funext ⟨s', hs'⟩
        have h0 := hc s' hs'
        change (M.map (f2Hom F)).mulVec c ⟨s', hs'⟩ = 0
        simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, gammaLin, LinearMap.coe_mk,
          AddHom.coe_mk, mul_comm] using h0
    rw [← hkerF, ← hkerK]
    exact (ker_map_binary F M).1
  -- Step 3: Joint column span of `Hmat(WxF)` equals `Px`!
  let colH : Submodule F (Fin ch.n → F) :=
    Submodule.span F { v : Fin ch.n → F | ∃ c ∈ WxF, ∃ r : Fin tr.width, v = fun i => tr.Hmat c i r }
  have hcolH_le_Px : colH ≤ Px := by
    rw [Submodule.span_le]
    rintro _ ⟨c, hcW, r, rfl⟩
    obtain ⟨y, hy⟩ := tr.hX_surj (Pi.single r (1 : F))
    have hcol_eq : (fun i => tr.Hmat c i r) =
        ∑ s' ∈ Ix, (D.gammaLin c s' * D.betaLin y s') • (fun i => D.uVec ch i s') := by
      funext i
      have h1 : tr.Hmat c i r = dotE (sliceAdj T (ch.a i) c) y := by
        rw [tr.hH_orig]
        change tr.Hmat c i r = ∑ r' : Fin tr.width, tr.Hmat c i r' * tr.Xmap y r'
        rw [hy]; simp [Pi.single_apply]
      rw [h1, ← dotE_sliceMap, D.sliceMap_eq, ← D.dotE_gammaLin]
      simp only [dotE, Pi.mul_apply, uVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ Ix)]
      · apply Finset.sum_congr rfl; intro s' _; ring
      · intro s' _ hnot
        have hs0 : x s' = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [hcW s' hs0]
    change (fun i => tr.Hmat c i r) ∈ Px
    rw [hcol_eq]
    exact Submodule.sum_mem _ fun s' hs' =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s', (Finset.mem_filter.mp hs').2, rfl⟩)
  have hPx_le_colH : Px ≤ colH := by
    rw [← orthE_orthE Px, ← orthE_orthE colH]
    intro w hw
    rw [mem_orthE]
    intro v hv
    -- `v ∈ orthE colH`: show `∑ i, v i * D.uVec ch i * x = 0`, hence `v ∈ orthE Px`!
    let u_v : D.Idx → F := ∑ i : Fin ch.n, v i • D.uVec ch i
    have hu_v_mem : u_v ∈ D.Usub ch :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨cv, hcv⟩ := hx u_v hu_v_mem
    have hcv_H0 : tr.Hmat cv = 0 := by
      ext j r
      obtain ⟨cj, hcj⟩ := hx (D.uVec ch j) (Submodule.subset_span ⟨j, rfl⟩)
      have hcj_W : cj ∈ WxF := fun s' hs' => by
        rw [hcj]; simp [Pi.mul_apply, hs']
      have hv_orth : ∑ i : Fin ch.n, tr.Hmat cj i r * v i = 0 :=
        hv (fun i => tr.Hmat cj i r) (Submodule.subset_span ⟨cj, hcj_W, r, rfl⟩)
      have hrec : tr.Hmat cv j r = ∑ i : Fin ch.n, v i * tr.Hmat cj i r := by
        obtain ⟨y, hy⟩ := tr.hX_surj (Pi.single r (1 : F))
        have hL : tr.Hmat cv j r = dotE (sliceAdj T (ch.a j) cv) y := by
          rw [tr.hH_orig]; change _ = ∑ r', tr.Hmat cv j r' * tr.Xmap y r'; rw [hy]; simp [Pi.single_apply]
        have hR : ∀ i, tr.Hmat cj i r = dotE (sliceAdj T (ch.a i) cj) y := fun i => by
          rw [tr.hH_orig]; change _ = ∑ r', tr.Hmat cj i r' * tr.Xmap y r'; rw [hy]; simp [Pi.single_apply]
        rw [hL]
        simp_rw [hR, ← dotE_sliceMap, D.sliceMap_eq, ← D.dotE_gammaLin, hcv, hcj]
        simp only [u_v, uVec, dotE, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro s' _; ring
      rw [hrec]
      simpa [mul_comm] using hv_orth
    have hcv0 : cv = 0 := tr.Hmat_injective (hcv_H0.trans (map_zero _).symm)
    have huvx0 : u_v * x = 0 := by rw [← hcv, hcv0, map_zero]
    have hv_orth_Px : v ∈ orthE Px := by
      rw [mem_orthE]
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z' hz' =>
        obtain ⟨s', hs', rfl⟩ := hz'
        have hs0 := congrFun huvx0 s'
        simp only [u_v, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hs0
        have h0 := (mul_eq_zero.mp hs0).resolve_right hs'
        simpa [dotE, mul_comm] using h0
      | zero => exact dotE_zero_left _
      | add _ _ _ _ ih1 ih2 => rw [dotE_add_left, ih1, ih2, add_zero]
      | smul c _ _ ih => rw [dotE_smul_left, ih, mul_zero]
    exact hw v hv_orth_Px
  have hPx_eq_colH : Px = colH := le_antisymm hPx_le_colH hcolH_le_Px
  -- Step 4: Binary basis `P_bin` of `colH`!
  let P_bin : Submodule K (Fin ch.n → K) :=
    Submodule.span K { v : Fin ch.n → K | ∃ c ∈ WxK, ∃ r : Fin tr.width, v = fun i => tr.Hbin c i r }
  have hcolH_bin : colH = Submodule.span F (liftVec F '' (P_bin : Set (Fin ch.n → K))) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨c, hcW, r, rfl⟩
      rw [hWxF_eq] at hcW
      have hgen : ∀ c' ∈ Submodule.span F (liftVec F '' (WxK : Set (Vec C))),
          (fun i => tr.Hmat c' i r) ∈ Submodule.span F (liftVec F '' (P_bin : Set (Fin ch.n → K))) := by
        intro c' hc'
        induction hc' using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨cK, hcK, rfl⟩ := hy
          have hlift : (fun i => tr.Hmat (liftVec F cK) i r) = liftVec F (fun i => tr.Hbin cK i r) := by
            funext i; rw [tr.Hmat_liftVec]; rfl
          rw [hlift]
          exact Submodule.subset_span ⟨fun i => tr.Hbin cK i r, Submodule.subset_span ⟨cK, hcK, r, rfl⟩, rfl⟩
        | zero =>
          have h0 : (fun i => tr.Hmat 0 i r) = 0 := by funext i; simp
          rw [h0]; exact Submodule.zero_mem _
        | add y₁ y₂ _ _ ih1 ih2 =>
          have : (fun i => tr.Hmat (y₁ + y₂) i r) = (fun i => tr.Hmat y₁ i r) + (fun i => tr.Hmat y₂ i r) := by
            funext i; simp [map_add]
          rw [this]; exact Submodule.add_mem _ ih1 ih2
        | smul s y _ ih =>
          have : (fun i => tr.Hmat (s • y) i r) = s • (fun i => tr.Hmat y i r) := by
            funext i; simp [map_smul]
          rw [this]; exact Submodule.smul_mem _ s ih
      exact hgen c hcW
    · rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      induction hv using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨cK, hcK, r, rfl⟩ := hz
        have hlift : liftVec F (fun i => tr.Hbin cK i r) = fun i => tr.Hmat (liftVec F cK) i r := by
          funext i; rw [tr.Hmat_liftVec]; rfl
        rw [hlift]
        refine Submodule.subset_span ⟨liftVec F cK, ?_, r, rfl⟩
        rw [hWxF_eq]; exact Submodule.subset_span ⟨cK, hcK, rfl⟩
      | zero => rw [liftVec_zero]; exact Submodule.zero_mem _
      | add y₁ y₂ _ _ ih1 ih2 => rw [liftVec_add]; exact Submodule.add_mem _ ih1 ih2
      | smul s y _ ih => rw [liftVec_smul]; exact Submodule.smul_mem _ _ ih
  -- Step 5: Assemble all 4 conclusions!
  have hPx_bin : Px = Submodule.span F (liftVec F '' (P_bin : Set (Fin ch.n → K))) :=
    hPx_eq_colH.trans hcolH_bin
  have hdim_Pbin : finrank K P_bin = finrank F ((D.Usub ch).map (diagMul x)) := by
    rw [hdim_Ux, hPx_bin, liftSpan_finrank]
  have hmem_plane : ∀ s' : D.Idx, x s' ≠ 0 → (D.p s'.1).x ∈ planeSubspace ch P_bin := by
    intro s' hs'
    rw [mem_planeSubspace_iff, ← hPx_bin]
    exact Submodule.subset_span ⟨s', hs', rfl⟩
  have hWxK_pos : 0 < finrank K (supportedTests D.s D.p
      (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P_bin)) := by
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : D.Idx, x s₀ ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (funext h)
    have hu_nz : ∃ i₀ : Fin ch.n, D.uVec ch i₀ s₀ ≠ 0 := by
      by_contra h; push Not at h
      exact (D.nz s₀.1 s₀.2).1 (tr.ha_cover (D.p s₀.1).x h)
    obtain ⟨i₀, hi₀⟩ := hu_nz
    obtain ⟨c₀, hc₀⟩ := hx (D.uVec ch i₀) (Submodule.subset_span ⟨i₀, rfl⟩)
    have hc₀_W : c₀ ∈ WxF := fun s' hs' => by rw [hc₀]; simp [Pi.mul_apply, hs']
    have hc₀_ne : c₀ ≠ 0 := fun h0 => by
      have h1 := congrFun hc₀ s₀
      rw [h0, map_zero] at h1
      exact mul_ne_zero hi₀ hs₀ h1.symm
    have hWxK_ne : WxK ≠ ⊥ := fun hbot => by
      rw [hbot] at hWxF_eq
      have hWxF_bot : WxF = ⊥ := by
        rw [hWxF_eq, Submodule.eq_bot_iff]
        intro v hv
        induction hv using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨w, hw, rfl⟩ := hy
          rw [SetLike.mem_coe, Submodule.mem_bot] at hw
          rw [hw, liftVec_zero]
        | zero => rfl
        | add _ _ _ _ ih1 ih2 => rw [ih1, ih2, add_zero]
        | smul _ _ _ ih => rw [ih, smul_zero]
      rw [hWxF_bot] at hc₀_W
      exact hc₀_ne hc₀_W
    have hWxK_le : WxK ≤ supportedTests D.s D.p
        (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P_bin) := by
      intro h hh i hi
      rw [Finset.mem_sdiff] at hi
      apply hh i
      refine Finset.mem_sdiff.mpr ⟨hi.1, fun hiSx => hi.2 ?_⟩
      rw [Finset.mem_image] at hiSx
      obtain ⟨s', hs', rfl⟩ := hiSx
      exact Finset.mem_filter.mpr ⟨s'.2, hmem_plane s' (Finset.mem_filter.mp hs').2⟩
    have hpos_WxK : 0 < finrank K WxK := by
      by_contra h0
      exact hWxK_ne (Submodule.finrank_eq_zero.mp (by omega))
    exact hpos_WxK.trans_le (Submodule.finrank_mono hWxK_le)
  exact ⟨P_bin, hPx_bin, hdim_Pbin, hmem_plane, hWxK_pos⟩

/-- **§6 Binary `j`-Plane Growth Bound**: if every binary `j`-plane `P ≤ (Fin n → K)` (`j < n`)
    has `r + 1 < L_P + s_P + r₀` (contradicting any nonzero supported test on `G_P`), then
    `0 < f → f + j ≤ e`. -/
theorem binary_plane_growth (D : MPDecomp F T) (ch : Chart F T)
    (tr : TransferData F T ch) (fr : Frame D ch)
    (j r₀ : ℕ) (hj : j < ch.n)
    (hfloor : ∀ h : Vec C, h ≠ 0 → r₀ ≤ finrank K (outRowSpan T h))
    (hplanes : ∀ P : Submodule K (Fin ch.n → K), finrank K P = j →
      ∃ L_P : ℕ,
        (∀ m, Fits (restrictA T (planeSubspace ch P)) m → L_P ≤ m) ∧
        D.s.card + 1 < L_P + finrank K (Hsub T (planeSubspace ch P)) + r₀)
    (hf_pos : 0 < finrank F (D.DNsub ch)) :
    finrank F (D.DNsub ch) + j ≤ finrank F (D.ENsub ch) := by
  have hsU_univ : D.sU ch = Finset.univ := D.sU_eq_univ_of_cover ch tr.ha_cover
  have hL_nz : ∀ s' : D.Idx, fr.L s' ≠ 0 := fun s' => fr.L_nz s' (by rw [hsU_univ]; exact Finset.mem_univ _)
  -- Step 1: Every `0 ≠ x ∈ D_N` satisfies `j + 1 ≤ finrank ((Usub).map (diagMul x))`.
  have hUx_ge : ∀ x ∈ D.DNsub ch, x ≠ 0 → j + 1 ≤ finrank F ((D.Usub ch).map (diagMul x)) := by
    intro x hx hx0
    obtain ⟨P_bin, _, hdim_Pbin, _, hWpos⟩ := D.binary_span_descent ch tr hx hx0
    by_contra hlt
    have hle_j : finrank K P_bin ≤ j := by omega
    obtain ⟨Q, hPQ⟩ := Submodule.exists_isCompl P_bin
    have hQ_dim : finrank K Q = ch.n - finrank K P_bin := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hPQ
      rw [Module.finrank_fintype_fun_eq_card K, Fintype.card_fin] at h1
      omega
    have hk_le : j - finrank K P_bin ≤ finrank K Q := by omega
    let bQ := Module.finBasis K Q
    let emb : Fin (j - finrank K P_bin) ↪ Fin (finrank K Q) :=
      ⟨fun t => ⟨t.1, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let Qsub : Submodule K (Fin ch.n → K) :=
      Submodule.span K (Set.range fun t : Fin (j - finrank K P_bin) => (bQ (emb t)).1)
    have hQsub_li : LinearIndependent K (fun t : Fin (j - finrank K P_bin) => (bQ (emb t)).1) := by
      have h1 : LinearIndependent K (fun t => bQ (emb t)) := bQ.linearIndependent.comp emb emb.injective
      rw [Fintype.linearIndependent_iff] at h1 ⊢
      intro c hc
      exact h1 c (Subtype.ext (by simpa [Submodule.coe_sum, SetLike.val_smul] using hc))
    have hQsub_le_Q : Qsub ≤ Q := by
      rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩; exact (bQ (emb t)).2
    let P' : Submodule K (Fin ch.n → K) := P_bin ⊔ Qsub
    have hP'_dim : finrank K P' = j := by
      have hinf : (P_bin ⊓ Qsub : Submodule K (Fin ch.n → K)) = ⊥ :=
        (Submodule.eq_bot_iff _).mpr fun v hv =>
          Submodule.disjoint_def.mp hPQ.disjoint v hv.1 (hQsub_le_Q hv.2)
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq P_bin Qsub
      rw [hinf, finrank_bot, add_zero, finrank_span_eq_card hQsub_li, Fintype.card_fin] at hadd
      change finrank K P' = finrank K P_bin + (j - finrank K P_bin) at hadd
      omega
    obtain ⟨L_P', hL_P', hstrict⟩ := hplanes P' hP'_dim
    have hG_mono : planeSubspace ch P_bin ≤ planeSubspace ch P' := fun v hv => by
      rw [mem_planeSubspace_iff] at hv ⊢
      exact Submodule.span_mono (Set.image_mono (le_sup_left : P_bin ≤ P')) hv
    have hW_mono : supportedTests D.s D.p (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P_bin) ≤
        supportedTests D.s D.p (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P') := by
      intro h hh i hi
      rw [Finset.mem_sdiff] at hi
      apply hh i
      exact Finset.mem_sdiff.mpr ⟨hi.1, fun h1 => hi.2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp h1).1, hG_mono (Finset.mem_filter.mp h1).2⟩)⟩
    have hW'_pos : 0 < finrank K (supportedTests D.s D.p
        (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P')) :=
      hWpos.trans_le (Submodule.finrank_mono hW_mono)
    have hcoup := D.binary_plane_coupled_bounds ch tr.hConcC r₀ hfloor P' L_P' hL_P'
    have h1 := hcoup.1
    have h2 := hcoup.2 hW'_pos
    omega
  -- Step 2: Support-shortening of `LDN = L * D_N ≤ E_N` on `f - 1` positions!
  set f := finrank F (D.DNsub ch)
  have hdiagL_inj : Function.Injective (diagMul fr.L) := fun x₁ x₂ heq => by
    funext s'; exact mul_left_cancel₀ (hL_nz s') (congrFun heq s')
  let LDN : Submodule F (D.Idx → F) := (D.DNsub ch).map (diagMul fr.L)
  have hLDN_dim : finrank F LDN = f :=
    (Submodule.equivMapOfInjective (diagMul fr.L) hdiagL_inj (D.DNsub ch)).finrank_eq.symm
  have hLDN_le_EN : LDN ≤ D.ENsub ch := by
    rintro _ ⟨x, hx, rfl⟩; exact D.mul_mem_ENsub ch fr.L_mem_Usub hx
  obtain ⟨pos, hsurj⟩ := exists_surj_coords LDN (f - 1) (by omega)
  let evLDN : LDN →ₗ[F] (Fin (f - 1) → F) :=
    { toFun := fun v k => v.1 (pos k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_ne : LinearMap.ker evLDN ≠ ⊥ := fun hbot => by
    have hrn := evLDN.finrank_range_add_finrank_ker
    rw [hbot, finrank_bot, add_zero, hLDN_dim] at hrn
    have hle : finrank F (LinearMap.range evLDN) ≤ f - 1 := by
      have := Submodule.finrank_le (LinearMap.range evLDN)
      rwa [Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at this
    omega
  obtain ⟨⟨_, x, hxDN, rfl⟩, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hx0 : x ≠ 0 := fun h0 => hx_ne (Subtype.ext (by simp [h0]))
  have hx_vanish : ∀ k : Fin (f - 1), x (pos k) = 0 := fun k => by
    have h0 := congrFun (LinearMap.mem_ker.mp hx_ker) k
    exact (mul_eq_zero.mp h0).resolve_left (hL_nz (pos k))
  let evEN : D.ENsub ch →ₗ[F] (Fin (f - 1) → F) :=
    { toFun := fun v k => v.1 (pos k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hevEN_surj : Function.Surjective evEN := fun y => by
    obtain ⟨⟨v, hvLDN⟩, hv_eq⟩ := hsurj y
    exact ⟨⟨v, hLDN_le_EN hvLDN⟩, hv_eq⟩
  have hUx_le_EN : (D.Usub ch).map (diagMul x) ≤ D.ENsub ch := by
    rintro _ ⟨u, hu, rfl⟩; change x * u ∈ D.ENsub ch; rw [mul_comm]; exact D.mul_mem_ENsub ch hu hxDN
  have hUx_le_ker : ((D.Usub ch).map (diagMul x)).comap (D.ENsub ch).subtype ≤ LinearMap.ker evEN := by
    rintro ⟨v, hvEN⟩ ⟨u, hu, hvu⟩
    rw [LinearMap.mem_ker]; funext k
    have hvu' : x * u = v := hvu
    change v (pos k) = 0
    rw [← hvu']; simp [Pi.mul_apply, hx_vanish k]
  have hUx_comap_dim : finrank F (((D.Usub ch).map (diagMul x)).comap (D.ENsub ch).subtype) =
      finrank F ((D.Usub ch).map (diagMul x)) := by
    have hmap := Submodule.map_comap_eq_of_le
      (show (D.Usub ch).map (diagMul x) ≤ LinearMap.range (D.ENsub ch).subtype by
        rw [Submodule.range_subtype]; exact hUx_le_EN)
    exact (Submodule.equivMapOfInjective (D.ENsub ch).subtype Subtype.val_injective _).finrank_eq.trans
      (by rw [hmap])
  have hrn := evEN.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hevEN_surj, finrank_top,
    Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at hrn
  have hker_ge : j + 1 ≤ finrank F (LinearMap.ker evEN) := by
    have h1 := hUx_ge x hxDN hx0
    have h2 := Submodule.finrank_mono hUx_le_ker
    rw [hUx_comap_dim] at h2
    omega
  omega

/-- Multi-word value slice for `k` diagonal words `S : Fin k → ι → F`. -/
def jointSliceFin {ι : Type} (V : Submodule F (ι → F)) {k : ℕ}
    (S : Fin k → ι → F) (val : Fin k → F) : Submodule F (ι → F) where
  carrier := { v ∈ V | ∀ i : ι, (fun r => S r i) ≠ val → v i = 0 }
  zero_mem' := ⟨V.zero_mem, fun _ _ => rfl⟩
  add_mem' {u v} hu hv := ⟨V.add_mem hu.1 hv.1, fun i hi => by simp [hu.2 i hi, hv.2 i hi]⟩
  smul_mem' c v hv := ⟨V.smul_mem c hv.1, fun i hi => by simp [hv.2 i hi]⟩

omit [CharP F 2] [Algebra K F] in
lemma mem_jointSliceFin {ι : Type} {V : Submodule F (ι → F)} {k : ℕ}
    {S : Fin k → ι → F} {val : Fin k → F} {v : ι → F} :
    v ∈ jointSliceFin V S val ↔ v ∈ V ∧ ∀ i : ι, (fun r => S r i) ≠ val → v i = 0 := Iff.rfl

omit [CharP F 2] [Algebra K F] in
/-- **`k`-Word Finite Support Lemma**: if `V ≤ (ι → F)` is stable under pointwise multiplication
    by `S r` for all `r : Fin k`, then `V` splits as a direct sum over joint value tuples of `S`. -/
theorem finite_support_fin {ι : Type} [Fintype ι] :
    ∀ (k : ℕ) (V : Submodule F (ι → F)) (S : Fin k → ι → F),
      (∀ r : Fin k, ∀ v ∈ V, S r * v ∈ V) →
      V = ⨆ val ∈ (Finset.univ.image fun i : ι => fun r : Fin k => S r i),
        jointSliceFin V S val ∧
      finrank F V = ∑ val ∈ (Finset.univ.image fun i : ι => fun r : Fin k => S r i),
        finrank F (jointSliceFin V S val)
  | 0, V, S, _ => by
    by_cases hne : Nonempty ι
    · obtain ⟨i0⟩ := hne
      have himg : (Finset.univ.image fun i : ι => fun r : Fin 0 => S r i) = {Fin.elim0} := by
        ext val; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; funext r; exact r.elim0
        · rintro rfl; exact ⟨i0, funext fun r => r.elim0⟩
      have hslice : jointSliceFin V S Fin.elim0 = V := by
        ext v; rw [mem_jointSliceFin]
        exact ⟨fun h => h.1, fun hv => ⟨hv, fun i hi => (hi (funext fun r => r.elim0)).elim⟩⟩
      rw [himg, Finset.sum_singleton, hslice]
      refine ⟨?_, rfl⟩
      apply le_antisymm
      · intro v hv; exact le_iSup₂ (f := fun val (_ : val ∈ ({Fin.elim0} : Finset (Fin 0 → F))) =>
          jointSliceFin V S val) Fin.elim0 (Finset.mem_singleton_self _) (by rwa [hslice])
      · exact iSup₂_le fun val hval => by rw [Finset.mem_singleton.mp hval, hslice]
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      have hVbot : V = ⊥ := (Submodule.eq_bot_iff _).mpr fun v _ => funext fun i => IsEmpty.elim' this i
      rw [hVbot]
      have himg : (Finset.univ.image fun i : ι => fun r : Fin 0 => S r i) = ∅ := by
        ext val; simp
      rw [himg]; simp
  | k + 1, V, S, hstab => by
    let Sinit : Fin k → ι → F := fun r => S r.castSucc
    let Slast : ι → F := S (Fin.last k)
    have hIH := finite_support_fin k V Sinit (fun r => hstab r.castSucc)
    let valsInit := Finset.univ.image (fun i : ι => fun r : Fin k => Sinit r i)
    let valsLast := Finset.univ.image Slast
    let valsAll := Finset.univ.image (fun i : ι => fun r : Fin (k + 1) => S r i)
    have hsplit_slice : ∀ val : Fin k → F, ∀ a : F,
        valueSlice (jointSliceFin V Sinit val) Slast a =
          jointSliceFin V S (Fin.snoc (α := fun _ => F) val a) := by
      intro val a
      ext v
      rw [mem_valueSlice, mem_jointSliceFin, mem_jointSliceFin]
      constructor
      · rintro ⟨⟨hvV, hinit⟩, hlast⟩
        refine ⟨hvV, fun i hi => ?_⟩
        by_cases h1 : (fun r : Fin k => Sinit r i) = val
        · apply hlast i
          intro ha; apply hi; funext r
          refine Fin.lastCases ?_ ?_ r
          · simp [Fin.snoc_last, Slast] at ha ⊢; exact ha
          · intro r'; simp only [Fin.snoc_castSucc]; exact congrFun h1 r'
        · exact hinit i h1
      · rintro ⟨hvV, hall⟩
        refine ⟨⟨hvV, fun i hi => hall i (fun h => hi (funext fun r => by
            have := congrFun h r.castSucc; simpa [Sinit, Fin.snoc_castSucc] using this))⟩,
          fun i hi => hall i (fun h => hi (by
            have := congrFun h (Fin.last k); simpa [Slast, Fin.snoc_last] using this))⟩
    have hbot_of_not_mem : ∀ val : Fin (k + 1) → F, val ∉ valsAll → jointSliceFin V S val = ⊥ := by
      intro val hnot
      exact (Submodule.eq_bot_iff _).mpr fun v hv => funext fun i =>
        hv.2 i fun heq => hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
    have hlast_stab : ∀ val : Fin k → F, ∀ v ∈ jointSliceFin V Sinit val,
        Slast * v ∈ jointSliceFin V Sinit val := fun val v hv =>
      ⟨hstab (Fin.last k) v hv.1, fun i hi => by simp [hv.2 i hi]⟩
    have hsup : V = ⨆ val ∈ valsAll, jointSliceFin V S val := by
      apply le_antisymm
      · conv_lhs => rw [hIH.1]
        apply iSup₂_le; intro val hval
        rw [(finite_support_one (jointSliceFin V Sinit val) Slast (hlast_stab val)).2.1]
        apply iSup₂_le; intro a ha
        rw [hsplit_slice val a]
        by_cases hmem : Fin.snoc (α := fun _ => F) val a ∈ valsAll
        · exact le_iSup₂ (f := fun w (_ : w ∈ valsAll) => jointSliceFin V S w)
            (Fin.snoc (α := fun _ => F) val a) hmem
        · rw [hbot_of_not_mem _ hmem]; exact bot_le
      · exact iSup₂_le fun _ _ v hv => hv.1
    have hdim : finrank F V = ∑ val ∈ valsAll, finrank F (jointSliceFin V S val) := by
      rw [hIH.2]
      have hstep : ∀ val ∈ valsInit, finrank F (jointSliceFin V Sinit val) =
          ∑ a ∈ valsLast, finrank F (jointSliceFin V S (Fin.snoc (α := fun _ => F) val a)) := fun val _ => by
        rw [(finite_support_one (jointSliceFin V Sinit val) Slast (hlast_stab val)).2.2]
        apply Finset.sum_congr rfl; intro a _; rw [hsplit_slice val a]
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_product']
      let prodSet := valsInit ×ˢ valsLast
      let mkSnoc : (Fin k → F) × F → Fin (k + 1) → F := fun p => Fin.snoc (α := fun _ => F) p.1 p.2
      have hsub : valsAll ⊆ prodSet.image mkSnoc := by
        intro val hval
        rw [Finset.mem_image] at hval ⊢
        obtain ⟨i, _, rfl⟩ := hval
        refine ⟨(fun r => Sinit r i, Slast i),
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
            Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, ?_⟩
        funext r; refine Fin.lastCases ?_ ?_ r <;> simp [mkSnoc, Sinit, Slast]
      have hinj_snoc : ∀ p₁ ∈ prodSet, ∀ p₂ ∈ prodSet, mkSnoc p₁ = mkSnoc p₂ → p₁ = p₂ := by
        intro p₁ _ p₂ _ h
        ext r
        · have := congrFun h r.castSucc; simpa [mkSnoc, Fin.snoc_castSucc] using this
        · have := congrFun h (Fin.last k); simpa [mkSnoc, Fin.snoc_last] using this
      rw [← Finset.sum_image (f := fun val => finrank F (jointSliceFin V S val)) hinj_snoc]
      symm
      apply Finset.sum_subset hsub
      intro val _ hnot
      rw [hbot_of_not_mem val hnot, finrank_bot]
    exact ⟨hsup, hdim⟩

/-- **§6 Binary Point Splitting at Equality (`f = e`)**: when `finrank D_N = finrank E_N`,
    `E_N` equals the span of `γ(W_{G_P})` over 1-dimensional binary subspaces `P ≤ (Fin n → K)`,
    and `finrank E_N ≤ ∑_{dim P = 1} finrank K (W_{G_P})`. (Reused in §6 Point Capacity AND §7!) -/
theorem point_splitting_binary (D : MPDecomp F T) (ch : Chart F T)
    (tr : TransferData F T ch) (fr : Frame D ch)
    (heq : finrank F (D.DNsub ch) = finrank F (D.ENsub ch)) :
    let pts1 := Finset.univ.filter fun P : Submodule K (Fin ch.n → K) => finrank K P = 1
    (D.ENsub ch = ⨆ P ∈ pts1,
      (Submodule.span F (liftVec F '' (supportedTests D.s D.p
        (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P) : Set (Vec C)))).map D.gammaLin) ∧
    finrank F (D.ENsub ch) ≤ ∑ P ∈ pts1,
      finrank K (supportedTests D.s D.p (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P)) := by
  intro pts1
  have hsU_univ : D.sU ch = Finset.univ := D.sU_eq_univ_of_cover ch tr.ha_cover
  have hL_nz : ∀ s' : D.Idx, fr.L s' ≠ 0 := fun s' => fr.L_nz s' (by rw [hsU_univ]; exact Finset.mem_univ _)
  have hdiagL_inj : Function.Injective (diagMul fr.L) := fun x₁ x₂ h => by
    funext s'; exact mul_left_cancel₀ (hL_nz s') (congrFun h s')
  let LDN : Submodule F (D.Idx → F) := (D.DNsub ch).map (diagMul fr.L)
  have hLDN_le_EN : LDN ≤ D.ENsub ch := by
    rintro _ ⟨x, hx, rfl⟩; exact D.mul_mem_ENsub ch fr.L_mem_Usub hx
  have hLDN_eq_EN : LDN = D.ENsub ch := by
    apply Submodule.eq_of_le_of_finrank_eq hLDN_le_EN
    rw [(Submodule.equivMapOfInjective (diagMul fr.L) hdiagL_inj (D.DNsub ch)).finrank_eq.symm, heq]
  -- Stability of `ENsub = LDN` under every `fr.SWord r`!
  have hstab : ∀ r : Fin (ch.n - 1), ∀ v ∈ D.ENsub ch, fr.SWord r * v ∈ D.ENsub ch := by
    intro r v hv
    rw [← hLDN_eq_EN] at hv
    obtain ⟨x, hxDN, rfl⟩ := hv
    have hmul : fr.SWord r * (fr.L * x) = fr.uBase ⟨r.1 + 1, by omega⟩ * x := by
      rw [← mul_assoc, fr.SWord_mul_L]
    change fr.SWord r * (fr.L * x) ∈ D.ENsub ch
    rw [hmul]
    exact D.mul_mem_ENsub ch (fr.uBase_mem_Usub _) hxDN
  have hfs := finite_support_fin (ch.n - 1) (D.ENsub ch) fr.SWord hstab
  let vals := Finset.univ.image (fun s' : D.Idx => fun r : Fin (ch.n - 1) => fr.SWord r s')
  -- First, for EVERY 1-dim binary point `P ∈ pts1`, every `c ∈ W_{G_P}` has `γ(liftVec F c) ∈ E_N`!
  have hW_le_EN : ∀ P ∈ pts1,
      (Submodule.span F (liftVec F '' (supportedTests D.s D.p
        (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P) : Set (Vec C)))).map D.gammaLin ≤
        D.ENsub ch := by
    intro P hP
    have hP1 : finrank K P = 1 := (Finset.mem_filter.mp hP).2
    have hPne : P ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hP1; omega
    obtain ⟨p0, hp0P, hp0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPne
    have hP_eq : P = Submodule.span K {p0} := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hp0P)
      rw [finrank_span_singleton hp0_ne, hP1]
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin ch.n, p0 i0 ≠ 0 := by
      by_contra h; push Not at h; exact hp0_ne (funext h)
    have hp0_one : p0 i0 = 1 := f2_eq_one_of_ne_zero hi0
    rintro _ ⟨c, hc, rfl⟩
    have hc_supp : ∀ s' : D.Idx, (D.p s'.1).x ∉ planeSubspace ch P → D.gammaLin c s' = 0 := by
      induction hc using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨cK, hcK, rfl⟩ := hy
        intro s' hs'
        have h0 := hcK s'.1 (Finset.mem_sdiff.mpr ⟨s'.2, fun hm => hs' (Finset.mem_filter.mp hm).2⟩)
        change ∑ k : C, f2Hom F (cK k) * f2Hom F ((D.p s'.1).z k) = 0
        have : (∑ k : C, f2Hom F (cK k) * f2Hom F ((D.p s'.1).z k)) = f2Hom F (dot cK (D.p s'.1).z) := by
          simp [dot, map_sum, map_mul]
        rw [this, h0, f2Hom_zero]
      | zero => intro _ _; simp
      | add _ _ _ _ ih1 ih2 => intro s' hs'; simp [map_add, ih1 s' hs', ih2 s' hs']
      | smul r _ _ ih => intro s' hs'; simp [map_smul, ih s' hs']
    -- On `s'` with `(p s').x ∈ planeSubspace ch P`, `(uVec · s') = uVec i0 s' • liftVec F p0`!
    have hprop : ∀ s' : D.Idx, (D.p s'.1).x ∈ planeSubspace ch P →
        D.uVec ch i0 s' ≠ 0 ∧ ∀ i : Fin ch.n, D.uVec ch i s' = f2Hom F (p0 i) * D.uVec ch i0 s' := by
      intro s' hs'
      rw [mem_planeSubspace_iff, hP_eq] at hs'
      have hsp : Submodule.span F (liftVec F '' (Submodule.span K {p0} : Set (Fin ch.n → K))) ≤
          Submodule.span F {liftVec F p0} := by
        rw [Submodule.span_le]; rintro _ ⟨v, hv, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hv
        obtain ⟨a, rfl⟩ := hv
        rw [liftVec_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hmem := hsp hs'
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨lam, hlam⟩ := hmem
      have hlam_eq : lam = D.uVec ch i0 s' := by
        have := congrFun hlam i0
        change lam * f2Hom F (p0 i0) = D.uVec ch i0 s' at this
        simpa [hp0_one, f2Hom_one] using this
      have hall : ∀ i : Fin ch.n, D.uVec ch i s' = f2Hom F (p0 i) * D.uVec ch i0 s' := fun i => by
        have := congrFun hlam i
        change lam * f2Hom F (p0 i) = D.uVec ch i s' at this
        rw [hlam_eq] at this
        rw [← this, mul_comm]
      refine ⟨fun h0 => ?_, hall⟩
      have hzero : ∀ i : Fin ch.n, evalMaskF (ch.a i) (D.p s'.1).x = 0 := fun i => by
        change D.uVec ch i s' = 0; rw [hall i, h0, mul_zero]
      exact (D.nz s'.1 s'.2).1 (tr.ha_cover (D.p s'.1).x hzero)
    let x : D.Idx → F := fun s' =>
      if (D.p s'.1).x ∈ planeSubspace ch P then (D.uVec ch i0 s')⁻¹ * D.gammaLin c s' else 0
    have hx_DN : x ∈ D.DNsub ch := by
      intro u hu
      rw [Usub, Submodule.mem_span_range_iff_exists_fun] at hu
      obtain ⟨α, rfl⟩ := hu
      have hmul : (∑ i : Fin ch.n, α i • D.uVec ch i) * x =
          (∑ i : Fin ch.n, α i * f2Hom F (p0 i)) • D.gammaLin c := by
        funext s'
        simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, x]
        by_cases hs' : (D.p s'.1).x ∈ planeSubspace ch P
        · rw [ite_eq_left hs']
          obtain ⟨hnz, hall⟩ := hprop s' hs'
          have h1 : (∑ i : Fin ch.n, α i * D.uVec ch i s') =
              (∑ i : Fin ch.n, α i * f2Hom F (p0 i)) * D.uVec ch i0 s' := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [hall i]; ring
          rw [h1, mul_assoc, ← mul_assoc (D.uVec ch i0 s'), mul_inv_cancel₀ hnz, one_mul]
        · rw [ite_eq_right hs', mul_zero, hc_supp s' hs', mul_zero]
      rw [hmul]
      exact Submodule.smul_mem _ _ ⟨c, rfl⟩
    have hgc_eq : D.gammaLin c = D.uVec ch i0 * x := by
      funext s'
      simp only [Pi.mul_apply, x]
      by_cases hs' : (D.p s'.1).x ∈ planeSubspace ch P
      · rw [ite_eq_left hs', ← mul_assoc, mul_inv_cancel₀ (hprop s' hs').1, one_mul]
      · rw [ite_eq_right hs', mul_zero, hc_supp s' hs']
    rw [hgc_eq]
    exact D.mul_mem_ENsub ch (Submodule.subset_span ⟨i0, rfl⟩) hx_DN
  -- Second, for every `val ∈ vals` with nonzero slice, find its UNIQUE binary point `P_val ∈ pts1`!
  have hval_point : ∀ val ∈ vals, jointSliceFin (D.ENsub ch) fr.SWord val ≠ ⊥ →
      ∃ P ∈ pts1,
        (∀ s' : D.Idx, (fun r => fr.SWord r s') = val → (D.p s'.1).x ∈ planeSubspace ch P) ∧
        (∀ s' : D.Idx, (fun r => fr.SWord r s') = val →
          Submodule.span F {fun i : Fin ch.n => D.uVec ch i s'} =
            Submodule.span F (liftVec F '' (P : Set (Fin ch.n → K)))) ∧
        jointSliceFin (D.ENsub ch) fr.SWord val ≤
          (Submodule.span F (liftVec F '' (supportedTests D.s D.p
            (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P) : Set (Vec C)))).map D.gammaLin := by
    intro val hval hne
    obtain ⟨v, hv_sl, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hvLDN : v ∈ LDN := hLDN_eq_EN.symm ▸ hv_sl.1
    obtain ⟨x, hxDN, rfl⟩ := hvLDN
    have hx0 : x ≠ 0 := fun h0 => hv0 (by simp [h0])
    obtain ⟨P_bin, hPx_bin, hdim_Pbin, _, _⟩ := D.binary_span_descent ch tr hxDN hx0
    -- All `s'` with `SWord · s' = val` have the SAME projective direction in `F^n`!
    obtain ⟨s0, hs0_val⟩ : ∃ s0 : D.Idx, (fun r => fr.SWord r s0) = val := by
      obtain ⟨s0, _, hs0⟩ := Finset.mem_image.mp hval; exact ⟨s0, hs0⟩
    have hdir_eq : ∀ s' : D.Idx, (fun r => fr.SWord r s') = val →
        (fun i : Fin ch.n => D.uVec ch i s') =
        (fr.L s' / fr.L s0) • (fun i : Fin ch.n => D.uVec ch i s0) := by
      intro s' hs'
      -- Expand `uVec i` in the basis `fr.uBase` of `Usub`!
      funext i
      have hu_mem : D.uVec ch i ∈ Submodule.span F (Set.range fr.uBase) := by
        rw [fr.span_uBase]; exact Submodule.subset_span ⟨i, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hu_mem
      obtain ⟨α, hα⟩ := hu_mem
      have heval : ∀ t : D.Idx, D.uVec ch i t =
          fr.L t * (α ⟨0, by have := ch.hn; omega⟩ +
            ∑ r : Fin (ch.n - 1), α ⟨r.1 + 1, by omega⟩ * fr.SWord r t) := fun t => by
        rw [← hα]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add]
        have hsplit : ∑ k : Fin ch.n, α k * fr.uBase k t =
            α ⟨0, by have := ch.hn; omega⟩ * fr.uBase ⟨0, by have := ch.hn; omega⟩ t +
            ∑ r : Fin (ch.n - 1), α ⟨r.1 + 1, by omega⟩ * fr.uBase ⟨r.1 + 1, by omega⟩ t := by
          exact fin_sum_split_zero (by have := ch.hn; omega) (fun k => α k * fr.uBase k t)
        rw [hsplit]
        congr 1
        · change α ⟨0, _⟩ * fr.L t = fr.L t * α ⟨0, _⟩; ring
        · apply Finset.sum_congr rfl; intro r _
          have hSL : fr.SWord r t * fr.L t = fr.uBase ⟨r.1 + 1, by omega⟩ t :=
            congrFun (fr.SWord_mul_L r) t
          rw [← hSL]; ring
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [heval s', heval s0]
      have hSW_eq : ∀ r : Fin (ch.n - 1), fr.SWord r s' = fr.SWord r s0 := fun r => by
        rw [congrFun hs' r, congrFun hs0_val r]
      simp_rw [hSW_eq]
      field_simp [hL_nz s0]
    have hdir0_ne : (fun i : Fin ch.n => D.uVec ch i s0) ≠ 0 := fun h0 =>
      (D.nz s0.1 s0.2).1 (tr.ha_cover (D.p s0.1).x fun i => congrFun h0 i)
    -- Show `Px = span F {uVec · s0}`, so `finrank K P_bin = 1`!
    have hPx_line : Submodule.span F ((fun s' : D.Idx => fun i : Fin ch.n => D.uVec ch i s') ''
        { s' : D.Idx | x s' ≠ 0 }) = Submodule.span F {fun i : Fin ch.n => D.uVec ch i s0} := by
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨s', hs', rfl⟩
        have hs'_val : (fun r => fr.SWord r s') = val := by
          by_contra hne_v
          have h0 := hv_sl.2 s' hne_v
          exact mul_ne_zero (hL_nz s') hs' h0
        dsimp only
        rw [hdir_eq s' hs'_val]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        obtain ⟨s1, hs1⟩ : ∃ s1 : D.Idx, x s1 ≠ 0 := by
          by_contra h; push Not at h; exact hx0 (funext h)
        have hs1_val : (fun r => fr.SWord r s1) = val := by
          by_contra hne_v
          exact mul_ne_zero (hL_nz s1) hs1 (hv_sl.2 s1 hne_v)
        have hinv : (fun i : Fin ch.n => D.uVec ch i s0) =
            (fr.L s0 / fr.L s1) • (fun i : Fin ch.n => D.uVec ch i s1) := by
          rw [hdir_eq s1 hs1_val, smul_smul]
          have h1 : fr.L s0 / fr.L s1 * (fr.L s1 / fr.L s0) = 1 := by
            field_simp [hL_nz s0, hL_nz s1]
          rw [h1, one_smul]
        rw [hinv]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s1, hs1, rfl⟩)
    have hPbin_dim1 : finrank K P_bin = 1 := by
      rw [← liftSpan_finrank (F := F) P_bin, ← hPx_bin, hPx_line, finrank_span_singleton hdir0_ne]
    refine ⟨P_bin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPbin_dim1⟩, ?_, ?_, ?_⟩
    · intro s' hs'
      rw [mem_planeSubspace_iff, ← hPx_bin, hPx_line]
      change (fun i : Fin ch.n => D.uVec ch i s') ∈ _
      rw [hdir_eq s' hs']
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · intro s' hs'
      rw [← hPx_bin, hPx_line]
      apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem, hdir_eq s' hs']
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        have hinv : (fun i : Fin ch.n => D.uVec ch i s0) =
            (fr.L s0 / fr.L s') • (fun i : Fin ch.n => D.uVec ch i s') := by
          rw [hdir_eq s' hs', smul_smul]
          have h1 : fr.L s0 / fr.L s' * (fr.L s' / fr.L s0) = 1 := by
            field_simp [hL_nz s0, hL_nz s']
          rw [h1, one_smul]
        rw [hinv]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · intro w hw
      have hwN : w ∈ D.Nsub := D.ENsub_le_Nsub ch hw.1
      obtain ⟨c, hc⟩ := hwN
      refine ⟨c, ?_, hc⟩
      let SGP := D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P_bin
      let Iout := { s' : D.Idx // s'.1 ∉ SGP }
      let M : Matrix Iout C K := fun s' k => (D.p s'.1.1).z k
      have hkerK : LinearMap.ker M.mulVecLin = supportedTests D.s D.p SGP := by
        ext h; simp only [LinearMap.mem_ker, supportedTests, Submodule.mem_mk]
        constructor
        · intro hh i hi
          rw [Finset.mem_sdiff] at hi
          have h0 : M.mulVec h ⟨⟨i, hi.1⟩, hi.2⟩ = 0 := congrFun hh ⟨⟨i, hi.1⟩, hi.2⟩
          simpa [M, Matrix.mulVec, dotProduct, dot, mul_comm] using h0
        · intro hh
          funext ⟨s', hs'⟩
          have h0 := hh s'.1 (Finset.mem_sdiff.mpr ⟨s'.2, hs'⟩)
          change M.mulVec h ⟨s', hs'⟩ = 0
          simpa [M, Matrix.mulVec, dotProduct, dot, mul_comm] using h0
      rw [← hkerK, ← (ker_map_binary F M).1]
      change c ∈ LinearMap.ker (M.map (f2Hom F)).mulVecLin
      rw [LinearMap.mem_ker]
      funext ⟨s', hs'⟩
      have hnot_val : (fun r => fr.SWord r s') ≠ val := fun hEq => by
        apply hs'
        refine Finset.mem_filter.mpr ⟨s'.2, ?_⟩
        rw [mem_planeSubspace_iff, ← hPx_bin, hPx_line]
        change (fun i : Fin ch.n => D.uVec ch i s') ∈ _
        rw [hdir_eq s' hEq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have h0 : D.gammaLin c s' = 0 := by rw [hc]; exact hw.2 s' hnot_val
      change (M.map (f2Hom F)).mulVec c ⟨s', hs'⟩ = 0
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, gammaLin, LinearMap.coe_mk,
          AddHom.coe_mk, mul_comm] using h0
  -- Part 1: `ENsub = ⨆ P ∈ pts1, ...`
  have hEN_eq : D.ENsub ch = ⨆ P ∈ pts1,
      (Submodule.span F (liftVec F '' (supportedTests D.s D.p
        (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P) : Set (Vec C)))).map D.gammaLin := by
    apply le_antisymm
    · conv_lhs => rw [hfs.1]
      apply iSup₂_le; intro val hval
      by_cases hbot : jointSliceFin (D.ENsub ch) fr.SWord val = ⊥
      · rw [hbot]; exact bot_le
      · obtain ⟨P, hP, _, _, hle⟩ := hval_point val hval hbot
        exact hle.trans (le_iSup₂ (f := fun Q (_ : Q ∈ pts1) =>
          (Submodule.span F (liftVec F '' (supportedTests D.s D.p
            (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch Q) : Set (Vec C)))).map D.gammaLin) P hP)
    · exact iSup₂_le hW_le_EN
  -- Part 2: `finrank E_N ≤ ∑ P ∈ pts1, finrank K W_{G_P}` via injectivity of `val ↦ P_val` on nonzero slices!
  let valsNZ := vals.filter fun val => jointSliceFin (D.ENsub ch) fr.SWord val ≠ ⊥
  have hdim_NZ : finrank F (D.ENsub ch) = ∑ val ∈ valsNZ, finrank F (jointSliceFin (D.ENsub ch) fr.SWord val) := by
    rw [hfs.2]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro val hval hnot
    have hbot : jointSliceFin (D.ENsub ch) fr.SWord val = ⊥ := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hval, hne⟩)
    rw [hbot, finrank_bot]
  have hchoose : ∀ val : Fin (ch.n - 1) → F,
      ∃ P : Submodule K (Fin ch.n → K),
        val ∈ valsNZ →
        P ∈ pts1 ∧
        (∀ s' : D.Idx, (fun r => fr.SWord r s') = val →
          Submodule.span F {fun i : Fin ch.n => D.uVec ch i s'} =
            Submodule.span F (liftVec F '' (P : Set (Fin ch.n → K)))) ∧
        finrank F (jointSliceFin (D.ENsub ch) fr.SWord val) ≤
          finrank K (supportedTests D.s D.p (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P)) := by
    intro val
    by_cases hmem : val ∈ valsNZ
    · obtain ⟨hval, hne⟩ := Finset.mem_filter.mp hmem
      obtain ⟨P, hP, _, hspan_eq, hle⟩ := hval_point val hval hne
      refine ⟨P, fun _ => ⟨hP, hspan_eq, ?_⟩⟩
      have h1 := Submodule.finrank_mono hle
      have h2 : finrank F ((Submodule.span F (liftVec F '' (supportedTests D.s D.p
          (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P) : Set (Vec C)))).map D.gammaLin) =
          finrank K (supportedTests D.s D.p (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P)) := by
        rw [(Submodule.equivMapOfInjective D.gammaLin (D.gammaLin_injective_of_conciseC tr.hConcC) _).finrank_eq.symm,
          liftSpan_finrank]
      omega
    · exact ⟨⊥, fun h => (hmem h).elim⟩
  choose Pof hPof using hchoose
  have hPof_inj : ∀ v₁ ∈ valsNZ, ∀ v₂ ∈ valsNZ, Pof v₁ = Pof v₂ → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ hPeq
    obtain ⟨s1, _, hs1⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv₁).1
    obtain ⟨s2, _, hs2⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv₂).1
    have hsp1 := (hPof v₁ hv₁).2.1 s1 hs1
    have hsp2 := (hPof v₂ hv₂).2.1 s2 hs2
    rw [hPeq] at hsp1
    have hsame : Submodule.span F {fun i : Fin ch.n => D.uVec ch i s1} =
        Submodule.span F {fun i : Fin ch.n => D.uVec ch i s2} := hsp1.trans hsp2.symm
    have hmem1 : (fun i : Fin ch.n => D.uVec ch i s1) ∈
        Submodule.span F {fun i : Fin ch.n => D.uVec ch i s2} := by
      rw [← hsame]; exact Submodule.subset_span rfl
    rw [Submodule.mem_span_singleton] at hmem1
    obtain ⟨c, hc⟩ := hmem1
    -- Since `(uVec · s1) = c • (uVec · s2)`, every `u ∈ Usub` has `u s1 = c * u s2`!
    have hU_scale : ∀ u ∈ D.Usub ch, u s1 = c * u s2 := fun u hu => by
      rw [Usub, Submodule.mem_span_range_iff_exists_fun] at hu
      obtain ⟨α, rfl⟩ := hu
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      have hi := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      rw [← hi]; ring
    have hc_eq : fr.L s1 = c * fr.L s2 := hU_scale fr.L fr.L_mem_Usub
    funext r
    rw [← hs1, ← hs2]
    have h1 : fr.SWord r s1 * fr.L s1 = fr.uBase ⟨r.1 + 1, by omega⟩ s1 := congrFun (fr.SWord_mul_L r) s1
    have h2 : fr.SWord r s2 * fr.L s2 = fr.uBase ⟨r.1 + 1, by omega⟩ s2 := congrFun (fr.SWord_mul_L r) s2
    have h3 : fr.uBase ⟨r.1 + 1, by omega⟩ s1 = c * fr.uBase ⟨r.1 + 1, by omega⟩ s2 :=
      hU_scale _ (fr.uBase_mem_Usub _)
    apply mul_right_cancel₀ (hL_nz s1)
    rw [h1, h3, ← h2, hc_eq]; ring
  have hsum_le : finrank F (D.ENsub ch) ≤ ∑ P ∈ pts1,
      finrank K (supportedTests D.s D.p (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P)) := by
    rw [hdim_NZ]
    calc ∑ val ∈ valsNZ, finrank F (jointSliceFin (D.ENsub ch) fr.SWord val)
        ≤ ∑ val ∈ valsNZ, finrank K (supportedTests D.s D.p
            (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch (Pof val))) :=
          Finset.sum_le_sum fun val hval => (hPof val hval).2.2
      _ = ∑ P ∈ valsNZ.image Pof, finrank K (supportedTests D.s D.p
            (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P)) :=
          (Finset.sum_image (f := fun P => finrank K (supportedTests D.s D.p
            (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P))) hPof_inj).symm
      _ ≤ ∑ P ∈ pts1, finrank K (supportedTests D.s D.p
            (D.s.filter fun i => (D.p i).x ∈ planeSubspace ch P)) :=
          Finset.sum_le_sum_of_subset (fun P hP => by
            obtain ⟨val, hval, rfl⟩ := Finset.mem_image.mp hP
            exact (hPof val hval).1)
  exact ⟨hEN_eq, hsum_le⟩

/-- **§6 Point Capacity (`f = e`)**: when `finrank D_N = finrank E_N`, for every 1-dimensional
    binary point `P`, `(ν + 1) * δ_P ≤ t_P`, hence `ν * δ_P ≤ r - L_P - s_P`, and summing over
    all `2^n - 1` binary points yields `f ≤ ∑_{dim P = 1} (r - L_P - s_P) / ν`. -/
theorem point_capacity (D : MPDecomp F T) (ch : Chart F T)
    (tr : TransferData F T ch) (fr : Frame D ch)
    (heq : finrank F (D.DNsub ch) = finrank F (D.ENsub ch))
    (L_P : Submodule K (Fin ch.n → K) → ℕ)
    (hLP : ∀ P : Submodule K (Fin ch.n → K), finrank K P = 1 →
      ∀ m, Fits (restrictA T (planeSubspace ch P)) m → L_P P ≤ m) :
    finrank F (D.DNsub ch) ≤
      ∑ P ∈ (Finset.univ.filter fun P : Submodule K (Fin ch.n → K) => finrank K P = 1),
        (D.s.card - L_P P - finrank K (Hsub T (planeSubspace ch P))) / tr.ν := by
  let pts1 := Finset.univ.filter fun P : Submodule K (Fin ch.n → K) => finrank K P = 1
  have hsplit := (D.point_splitting_binary ch tr fr heq).2
  rw [← heq] at hsplit
  refine hsplit.trans (Finset.sum_le_sum fun P hP => ?_)
  have hP1 : finrank K P = 1 := (Finset.mem_filter.mp hP).2
  let G := planeSubspace ch P
  let S_G := D.s.filter fun i => (D.p i).x ∈ G
  let W_G := supportedTests D.s D.p S_G
  have hcoup := coupled_substitution_bounds tr.hConcC D.s D.p D.eq G (L_P P) (hLP P hP1)
  -- Show `(tr.ν + 1) * finrank K W_G ≤ S_G.card` using `tr.hjoint_inj`!
  have hPne : P ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hP1; omega
  obtain ⟨p0, hp0P, hp0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPne
  have hP_eq : P = Submodule.span K {p0} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hp0P)
    rw [finrank_span_singleton hp0_ne, hP1]
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin ch.n, p0 i0 ≠ 0 := by
    by_contra h; push Not at h; exact hp0_ne (funext h)
  have hp0_one : p0 i0 = 1 := f2_eq_one_of_ne_zero hi0
  let WGF : Submodule F (C → F) := Submodule.span F (liftVec F '' (W_G : Set (Vec C)))
  have hWGF_dim : finrank F WGF = finrank K W_G := liftSpan_finrank (F := F) W_G
  have hWGF_supp : ∀ c ∈ WGF, ∀ s' : D.Idx, s'.1 ∉ S_G → D.gammaLin c s' = 0 := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨cK, hcK, rfl⟩ := hy
      intro s' hs'
      have h0 := hcK s'.1 (Finset.mem_sdiff.mpr ⟨s'.2, hs'⟩)
      change ∑ k : C, f2Hom F (cK k) * f2Hom F ((D.p s'.1).z k) = 0
      have : (∑ k : C, f2Hom F (cK k) * f2Hom F ((D.p s'.1).z k)) = f2Hom F (dot cK (D.p s'.1).z) := by
        simp [dot, map_sum, map_mul]
      rw [this, h0, f2Hom_zero]
    | zero => intro _ _; simp
    | add _ _ _ _ ih1 ih2 => intro s' hs'; simp [map_add, ih1 s' hs', ih2 s' hs']
    | smul r _ _ ih => intro s' hs'; simp [map_smul, ih s' hs']
  -- Every `c ∈ WGF` has `Hmat c i r = f2Hom F (p0 i) * Hmat c i0 r`!
  have hH_rank1 : ∀ c ∈ WGF, ∀ (i : Fin ch.n) (r : Fin tr.width),
      tr.Hmat c i r = f2Hom F (p0 i) * tr.Hmat c i0 r := by
    intro c hc i r
    obtain ⟨y, hy⟩ := tr.hX_surj (Pi.single r (1 : F))
    have h1 : ∀ j : Fin ch.n, tr.Hmat c j r =
        ∑ s' : D.Idx, D.gammaLin c s' * D.uVec ch j s' * D.betaLin y s' := fun j => by
      have hdot : tr.Hmat c j r = dotE (sliceAdj T (ch.a j) c) y := by
        rw [tr.hH_orig]; change _ = ∑ r', tr.Hmat c j r' * tr.Xmap y r'; rw [hy]; simp [Pi.single_apply]
      rw [hdot, ← dotE_sliceMap, D.sliceMap_eq, ← D.dotE_gammaLin]
      simp only [dotE, Pi.mul_apply, uVec]; apply Finset.sum_congr rfl; intro s' _; ring
    rw [h1 i, h1 i0, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s' _
    by_cases hs' : s'.1 ∈ S_G
    · have hxP : (D.p s'.1).x ∈ planeSubspace ch P := (Finset.mem_filter.mp hs').2
      rw [mem_planeSubspace_iff, hP_eq] at hxP
      have hsp : Submodule.span F (liftVec F '' (Submodule.span K {p0} : Set (Fin ch.n → K))) ≤
          Submodule.span F {liftVec F p0} := by
        rw [Submodule.span_le]; rintro _ ⟨v, hv, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hv
        obtain ⟨a, rfl⟩ := hv
        rw [liftVec_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp (hsp hxP)
      have hlam_eq : lam = D.uVec ch i0 s' := by
        have := congrFun hlam i0
        change lam * f2Hom F (p0 i0) = D.uVec ch i0 s' at this
        simpa [hp0_one, f2Hom_one] using this
      have hui : D.uVec ch i s' = f2Hom F (p0 i) * D.uVec ch i0 s' := by
        have := congrFun hlam i
        change lam * f2Hom F (p0 i) = D.uVec ch i s' at this
        rw [hlam_eq] at this; rw [← this, mul_comm]
      rw [hui]; ring
    · simp [hWGF_supp c hc s' hs']
  -- Map `(WGF × (Fin tr.ν → WGF)) →ₗ[F] (B → F)` by `(c0, cl) ↦ sliceAdj (a i0) c0 + ∑ lam, sliceAdj (qTrans lam i0) (cl lam)`!
  let Φ : (WGF × (Fin tr.ν → WGF)) →ₗ[F] (B → F) :=
    { toFun := fun q => sliceAdj T (ch.a i0) q.1.1 +
        ∑ lam : Fin tr.ν, sliceAdj T (tr.qTrans lam i0) (q.2 lam).1
      map_add' := fun q₁ q₂ => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Submodule.coe_add, map_add, Finset.sum_add_distrib]; abel
      map_smul' := fun r q => by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        SetLike.val_smul, map_smul, smul_add, Finset.smul_sum, RingHom.id_apply] }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨c0, cl⟩ hker
    have h0 : ∀ (i : Fin ch.n) (y : B → F),
        dotE (sliceAdj T (ch.a i) c0.1) y +
        ∑ lam : Fin tr.ν, dotE (sliceAdj T (tr.qTrans lam i) (cl lam).1) y = 0 := by
      intro i y
      rw [tr.hH_orig]
      have htr : ∀ lam : Fin tr.ν, dotE (sliceAdj T (tr.qTrans lam i) (cl lam).1) y =
          f2Hom F (p0 i) * dotE (sliceAdj T (tr.qTrans lam i0) (cl lam).1) y := fun lam => by
        rw [tr.hH_trans, tr.hH_trans, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        change tr.Hmat (cl lam).1 i r * tr.Xtrans lam y r =
          f2Hom F (p0 i) * (tr.Hmat (cl lam).1 i0 r * tr.Xtrans lam y r)
        rw [hH_rank1 (cl lam).1 (cl lam).2 i r]; ring
      have horig : (∑ r : Fin tr.width, (∑ k : C, c0.1 k * f2Hom F (tr.Hbin (Pi.single k 1) i r)) * tr.Xmap y r) =
          f2Hom F (p0 i) * dotE (sliceAdj T (ch.a i0) c0.1) y := by
        rw [tr.hH_orig, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        change tr.Hmat c0.1 i r * tr.Xmap y r = f2Hom F (p0 i) * (tr.Hmat c0.1 i0 r * tr.Xmap y r)
        rw [hH_rank1 c0.1 c0.2 i r]; ring
      simp_rw [htr]; rw [horig, ← Finset.mul_sum, ← mul_add]
      have hsum : dotE (sliceAdj T (ch.a i0) c0.1) y +
          ∑ lam : Fin tr.ν, dotE (sliceAdj T (tr.qTrans lam i0) (cl lam).1) y =
          dotE (Φ (c0, cl)) y := by
        change _ = dotE (sliceAdj T (ch.a i0) c0.1 + ∑ lam, sliceAdj T (tr.qTrans lam i0) (cl lam).1) y
        rw [dotE_add_left]; congr 1
        simp only [dotE, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [hsum, LinearMap.mem_ker.mp hker, dotE_zero_left, mul_zero]
    obtain ⟨hc0, hcl⟩ := tr.hjoint_inj c0.1 (fun lam => (cl lam).1) h0
    exact Prod.ext (Subtype.ext hc0) (funext fun lam => Subtype.ext (hcl lam))
  let Vy : Submodule F (B → F) := Submodule.span F ((fun i : ℕ => liftVec F (D.p i).y) '' (S_G : Set ℕ))
  have hΦ_range_le : LinearMap.range Φ ≤ Vy := by
    have hslice_in_Vy : ∀ (u : A → F) (c : C → F), c ∈ WGF → sliceAdj T u c ∈ Vy := fun u c hc => by
      rw [D.sliceAdj_eq u c]
      have heq : (fun b => ∑ s' : D.Idx, f2Hom F ((D.p s'.1).y b) * D.alphaLin u s' * D.gammaLin c s') =
          ∑ s' ∈ (Finset.univ.filter fun s' : D.Idx => s'.1 ∈ S_G),
            (D.alphaLin u s' * D.gammaLin c s') • liftVec F (D.p s'.1).y := by
        funext b
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftVec]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · apply Finset.sum_congr rfl; intro s' _; ring
        · intro s' _ hnot
          have hs' : s'.1 ∉ S_G := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hWGF_supp c hc s' hs']
      change (fun b => ∑ s' : D.Idx, f2Hom F ((D.p s'.1).y b) * D.alphaLin u s' * D.gammaLin c s') ∈ Vy
      rw [heq]
      exact Submodule.sum_mem _ fun s' hs' =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨s'.1, (Finset.mem_filter.mp hs').2, rfl⟩)
    rintro _ ⟨⟨c0, cl⟩, rfl⟩
    exact Submodule.add_mem _ (hslice_in_Vy _ _ c0.2)
      (Submodule.sum_mem _ fun lam _ => hslice_in_Vy _ _ (cl lam).2)
  have hVy_le : finrank F Vy ≤ S_G.card := by
    let genMap : (↥S_G → F) →ₗ[F] (B → F) :=
      { toFun := fun c => ∑ i : ↥S_G, c i • liftVec F (D.p i.1).y
        map_add' := fun c₁ c₂ => by funext b; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          funext b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply,
            Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring }
    have hVy_le_range : Vy ≤ LinearMap.range genMap := by
      rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
      refine ⟨Pi.single ⟨i, hi⟩ (1 : F), ?_⟩
      change ∑ j : ↥S_G, (Pi.single ⟨i, hi⟩ (1 : F) : ↥S_G → F) j • liftVec F (D.p j.1).y = _
      rw [Finset.sum_eq_single_of_mem ⟨i, hi⟩ (Finset.mem_univ _)]
      · simp
      · intro j _ hj; simp [hj]
    have hrn := genMap.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card F, Fintype.card_coe] at hrn
    have hmono := Submodule.finrank_mono hVy_le_range
    omega
  have hΦ_dim : (tr.ν + 1) * finrank K W_G ≤ S_G.card := by
    have h3 : finrank F (LinearMap.range Φ) = finrank F (WGF × (Fin tr.ν → WGF)) :=
      (LinearEquiv.ofInjective Φ hΦ_inj).finrank_eq.symm
    rw [Module.finrank_prod, Module.finrank_pi_fintype F, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, hWGF_dim] at h3
    have h2 := Submodule.finrank_mono hΦ_range_le
    have hle := (h3.symm.le.trans h2).trans hVy_le
    nlinarith
  have hsub : S_G.card + L_P P + finrank K (Hsub T G) ≤ D.s.card + finrank K W_G := hcoup.2.2
  have hnu_mul : tr.ν * finrank K W_G ≤ D.s.card - L_P P - finrank K (Hsub T G) := by
    have h1 : finrank K W_G + tr.ν * finrank K W_G ≤ S_G.card := by linarith
    omega
  exact (Nat.le_div_iff_mul_le tr.hν).mpr (by rw [mul_comm]; exact hnu_mul)

/-- Helper for §6 Width Check: under `d = n * width` and `|B| = (ν + 1) * width`,
    `jointX : y ↦ (Xmap y, fun lam => Xtrans lam y)` is bijective. -/
private lemma TransferData.jointX_bijective {ch : Chart F T} (tr : TransferData F T ch)
    (hd_iso : ch.d = ch.n * tr.width) (hb_iso : Fintype.card B = (tr.ν + 1) * tr.width) :
    Function.Bijective
      ({ toFun := fun y : B → F => (tr.Xmap y, fun lam => tr.Xtrans lam y)
         map_add' := fun _ _ => by ext <;> simp [map_add]
         map_smul' := fun _ _ => by ext <;> simp [map_smul] } :
        (B → F) →ₗ[F] ((Fin tr.width → F) × (Fin tr.ν → Fin tr.width → F))) := by
  set t := tr.width
  let jointX : (B → F) →ₗ[F] ((Fin t → F) × (Fin tr.ν → Fin t → F)) :=
    { toFun := fun y => (tr.Xmap y, fun lam => tr.Xtrans lam y)
      map_add' := fun _ _ => by ext <;> simp [map_add]
      map_smul' := fun _ _ => by ext <;> simp [map_smul] }
  have hH_bij : Function.Bijective tr.Hmat := by
    refine ⟨tr.Hmat_injective, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hrn := tr.Hmat.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr tr.Hmat_injective, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card F, ← tr.hd_eq, hd_iso] at hrn
    have hcod : finrank F (Matrix (Fin ch.n) (Fin t) F) = ch.n * t := by
      rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
    rw [hrn, hcod]
  have hjointX_surj : Function.Surjective jointX := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    let flatEquiv : ((Fin t → F) × (Fin tr.ν → Fin t → F)) ≃ₗ[F]
        (Fin t ⊕ (Fin tr.ν × Fin t) → F) :=
      { toFun := fun p s => match s with | Sum.inl r => p.1 r | Sum.inr q => p.2 q.1 q.2
        invFun := fun f => (fun r => f (Sum.inl r), fun lam r => f (Sum.inr (lam, r)))
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => funext fun s => by cases s <;> rfl
        map_add' := fun _ _ => funext fun s => by cases s <;> rfl
        map_smul' := fun _ _ => funext fun s => by cases s <;> rfl }
    let Rflat : Submodule F (Fin t ⊕ (Fin tr.ν × Fin t) → F) :=
      (LinearMap.range jointX).map flatEquiv.toLinearMap
    have hRne : Rflat ≠ ⊤ := fun htop => hne (by
      apply Submodule.eq_top_of_finrank_eq
      have h1 := (Submodule.equivMapOfInjective flatEquiv.toLinearMap flatEquiv.injective
        (LinearMap.range jointX)).finrank_eq
      change finrank F (LinearMap.range jointX) = finrank F Rflat at h1
      rw [htop, finrank_top, ← flatEquiv.finrank_eq] at h1
      exact h1)
    have horth_ne : orthE Rflat ≠ ⊥ := fun hbot => by
      have h := finrank_add_finrank_orthE Rflat
      rw [hbot, finrank_bot, add_zero] at h
      exact hRne (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fintype_fun_eq_card F).symm))
    obtain ⟨w, hw_orth, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    let w0 : Fin t → F := fun r => w (Sum.inl r)
    let wl : Fin tr.ν → Fin t → F := fun lam r => w (Sum.inr (lam, r))
    have hn0 : 0 < ch.n := by have := ch.hn; omega
    let i0 : Fin ch.n := ⟨0, hn0⟩
    obtain ⟨c0, hc0⟩ := hH_bij.2 (fun i r => if i = i0 then w0 r else 0)
    choose cl hcl using fun lam => hH_bij.2 (fun i r => if i = i0 then wl lam r else 0)
    have hzero_all : ∀ (i : Fin ch.n) (y : B → F),
        dotE (sliceAdj T (ch.a i) c0) y +
        ∑ lam : Fin tr.ν, dotE (sliceAdj T (tr.qTrans lam i) (cl lam)) y = 0 := by
      intro i y
      rw [tr.hH_orig]
      simp_rw [tr.hH_trans]
      change (∑ r : Fin t, tr.Hmat c0 i r * tr.Xmap y r) +
        ∑ lam : Fin tr.ν, ∑ r : Fin t, tr.Hmat (cl lam) i r * tr.Xtrans lam y r = 0
      rw [hc0]; simp_rw [hcl]
      by_cases hi : i = i0
      · simp only [hi, ↓reduceIte]
        have hdot := hw_orth (flatEquiv (jointX y)) ⟨jointX y, ⟨y, rfl⟩, rfl⟩
        rw [← hdot]
        change (∑ r : Fin t, w0 r * tr.Xmap y r) +
            ∑ lam : Fin tr.ν, ∑ r : Fin t, wl lam r * tr.Xtrans lam y r =
          ∑ s : Fin t ⊕ (Fin tr.ν × Fin t), flatEquiv (jointX y) s * w s
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        congr 1
        · apply Finset.sum_congr rfl; intro r _; simp only [flatEquiv, jointX, w0,
            LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; ring
        · apply Finset.sum_congr rfl; intro lam _
          apply Finset.sum_congr rfl; intro r _; simp only [flatEquiv, jointX, wl,
            LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; ring
      · simp [hi]
    obtain ⟨hc0_0, hcl_0⟩ := tr.hjoint_inj c0 cl hzero_all
    apply hw_ne
    funext s
    cases s with
    | inl r =>
      have := congrFun (congrFun hc0 i0) r
      rw [hc0_0, map_zero] at this
      simpa [w0] using this.symm
    | inr p =>
      have := congrFun (congrFun (hcl p.1) i0) p.2
      rw [hcl_0 p.1, map_zero] at this
      simpa [wl] using this.symm
  have hjointX_inj : Function.Injective jointX := by
    rw [← LinearMap.ker_eq_bot]
    apply Submodule.finrank_eq_zero.mp
    have hrn := jointX.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hjointX_surj, finrank_top,
      Module.finrank_prod, Module.finrank_fintype_fun_eq_card F, Fintype.card_fin,
      Module.finrank_pi_fintype F, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Module.finrank_fintype_fun_eq_card F, Fintype.card_fin,
      Module.finrank_fintype_fun_eq_card F, hb_iso] at hrn
    nlinarith
  exact ⟨hjointX_inj, hjointX_surj⟩

omit [CharP F 2] [Algebra K F] in
private lemma two_independent {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (hd : 2 ≤ finrank F E) :
    ∃ x y : E, ∀ a b : F, a • x + b • y = 0 → a = 0 ∧ b = 0 := by
  let e := Module.finBasis F E
  let i : Fin (finrank F E) := ⟨0, by omega⟩
  let j : Fin (finrank F E) := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  exact ⟨e i, e j, (LinearIndepOn.pair_iff e hij).mp (e.linearIndependent.linearIndepOn _)⟩

omit [CharP F 2] [Algebra K F] in
private lemma column_bound {I J : Type} [Fintype I] {t ν : ℕ}
    (V : Submodule F (I → F)) (U : J → Submodule F (I → F))
    (hU : iSup U ≤ V) (B : V →ₗ[F] Matrix (Fin t) (Fin ν) F)
    (hinj : Function.Injective B) (w : Fin t → F) (hw : w ≠ 0)
    (hkill : ∀ j (v : V), v.val ∈ U j → ∀ l, dotE w (fun r => B v r l) = 0) :
    finrank F ↥(iSup U) ≤ ν * (t - 1) := by
  let W := orthE (Submodule.span F {w})
  have hdim : finrank F W = t - 1 := by
    have h := finrank_add_finrank_orthE (Submodule.span F {w})
    rw [finrank_span_singleton hw, Fintype.card_fin] at h
    unfold W; omega
  let col (l : Fin ν) : V →ₗ[F] (Fin t → F) :=
    { toFun := fun v r => B v r l
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun a v => by rw [map_smul]; rfl }
  have hcol (l : Fin ν) : iSup U ≤ (W.comap (col l)).map V.subtype := by
    refine iSup_le fun j v hv => ?_
    let x : V := ⟨v, hU (le_iSup U j hv)⟩
    refine ⟨x, ?_, rfl⟩
    change col l x ∈ W
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [dotE_smul_left, show dotE w (col l x) = 0 from hkill j x hv l, mul_zero]
  let g := Submodule.inclusion hU
  have hc (v : ↥(iSup U)) (l : Fin ν) : col l (g v) ∈ W := by
    obtain ⟨x, hx, h⟩ := hcol l v.2
    exact (show x = g v from Subtype.ext h) ▸ (show col l x ∈ W from hx)
  let f : ↥(iSup U) →ₗ[F] (Fin ν → W) :=
    LinearMap.pi fun l => ((col l).comp g).codRestrict W (fun v => hc v l)
  have hf : Function.Injective f := by
    intro x y heq
    apply Submodule.inclusion_injective hU
    apply hinj
    ext r l
    exact congrArg (fun z : Fin ν → W => (z l).val r) heq
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rwa [Module.finrank_pi_fintype F, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, hdim] at h

set_option maxHeartbeats 800000 in
/-- **§6 Width Check**: under the isomorphism hypotheses `d = n * width`, `|B| = (ν + 1) * width`,
    if `width + 1 < e` and `ν * (width - 2) < z`, then `finrank F (D.UZsub ch) ≤ ν * (width - 1)`. -/
theorem width_check (D : MPDecomp F T) (ch : Chart F T)
    (tr : TransferData F T ch)
    (hd_iso : ch.d = ch.n * tr.width)
    (hb_iso : Fintype.card B = (tr.ν + 1) * tr.width)
    (he_gt : tr.width + 1 < finrank F (D.ENsub ch))
    (hz_gt : tr.ν * (tr.width - 2) < finrank F (D.Zsub ch)) :
    finrank F (D.UZsub ch) ≤ tr.ν * (tr.width - 1) := by
  set t := tr.width
  have hsU_univ : D.sU ch = Finset.univ := D.sU_eq_univ_of_cover ch tr.ha_cover
  have hprojU_id : ∀ v : D.Idx → F, D.projU ch v = v := fun v => by
    funext s'; simp [projU, hsU_univ]
  let jointX : (B → F) →ₗ[F] ((Fin t → F) × (Fin tr.ν → Fin t → F)) :=
    { toFun := fun y => (tr.Xmap y, fun lam => tr.Xtrans lam y)
      map_add' := fun _ _ => by ext <;> simp [map_add]
      map_smul' := fun _ _ => by ext <;> simp [map_smul] }
  have hjointX_inj : Function.Injective jointX := (tr.jointX_bijective hd_iso hb_iso).1
  -- Step 2: Unique `β_inv : D.Vsub ch →ₗ[F] (B → F)` landing in `span F (range ch.b)`, with `Xmap = 0`!
  let Bspan : Submodule F (B → F) := Submodule.span F (Set.range ch.b)
  let betaRes : Bspan →ₗ[F] D.Vsub ch :=
    { toFun := fun y => ⟨D.betaLin y.1, by
        have hy := y.2
        rw [Submodule.mem_span_range_iff_exists_fun] at hy
        obtain ⟨α, hα⟩ := hy
        rw [← hα, map_sum]
        exact Submodule.sum_mem _ fun j _ => by
          rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
      map_add' := fun _ _ => Subtype.ext (map_add D.betaLin _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul D.betaLin _ _) }
  have hbetaRes_bij : Function.Bijective betaRes := by
    have hinj : Function.Injective betaRes := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨y, hy⟩ hker
      apply Subtype.ext
      rw [Submodule.mem_span_range_iff_exists_fun] at hy
      obtain ⟨α, rfl⟩ := hy
      have h0 : ∑ j : Fin ch.m, α j • D.vVec ch j = 0 := by
        have := congrArg Subtype.val hker
        simpa [betaRes, vVec, map_sum, map_smul] using this
      have hα0 := Fintype.linearIndependent_iff.mp (D.vVec_linearIndependent ch) α h0
      simp [hα0]
    refine ⟨hinj, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hrn := betaRes.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero,
      finrank_span_eq_card ch.hb_li, Fintype.card_fin] at hrn
    rw [D.finrank_Vsub ch]
    exact hrn
  let betaEquiv : Bspan ≃ₗ[F] D.Vsub ch := LinearEquiv.ofBijective betaRes hbetaRes_bij
  have hXmap_Bspan : ∀ y : Bspan, tr.Xmap y.1 = 0 := fun ⟨y, hy⟩ => by
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨α, rfl⟩ := hy
    rw [map_sum]
    apply Finset.sum_eq_zero; intro j _
    rw [map_smul, tr.hX_zero_b j, smul_zero]
  -- Define `Bmat : D.Vsub ch →ₗ[F] Matrix (Fin t) (Fin tr.ν) F` by `Bmat v r lam = Xtrans lam (β⁻¹ v) r`!
  let Bmat : D.Vsub ch →ₗ[F] Matrix (Fin t) (Fin tr.ν) F :=
    { toFun := fun v r lam => tr.Xtrans lam (betaEquiv.symm v).1 r
      map_add' := fun v₁ v₂ => by
        ext r lam; simp only [map_add, Submodule.coe_add]; rfl
      map_smul' := fun c v => by
        ext r lam; simp only [map_smul, SetLike.val_smul]; rfl }
  have hBmat_inj : Function.Injective Bmat := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hX0 : jointX (betaEquiv.symm v).1 = 0 := by
      ext
      · exact congrFun (hXmap_Bspan (betaEquiv.symm v)) _
      · exact congrArg (fun M : Matrix (Fin t) (Fin tr.ν) F => M _ _) (LinearMap.mem_ker.mp hv)
    have hy0 : (betaEquiv.symm v).1 = 0 := hjointX_inj (hX0.trans (map_zero _).symm)
    have : betaEquiv.symm v = 0 := Subtype.ext hy0
    simpa using congrArg betaEquiv this
  have hUZ_le_V : D.UZsub ch ≤ D.Vsub ch := fun w hw => by
    obtain ⟨v, hvV, hvp⟩ := D.UZsub_le_Vproj ch hw
    rw [hprojU_id] at hvp; rw [← hvp]; exact hvV
  have hZ_mul_V : ∀ (i : Fin ch.n) (y : D.Idx → F), y ∈ D.Zsub ch → D.uVec ch i * y ∈ D.Vsub ch :=
    fun i y hy => hUZ_le_V (D.mul_mem_UZsub ch (Submodule.subset_span ⟨i, rfl⟩) hy)
  -- Step 3: Symmetry `(Hmat c * Bmat (u_j * y)) i lam = (Hmat c * Bmat (u_i * y)) j lam` for all `γ(c) ∈ E_N`!
  have hsymm : ∀ (c : C → F), D.gammaLin c ∈ D.ENsub ch →
      ∀ (y : D.Idx → F) (hy : y ∈ D.Zsub ch) (i j : Fin ch.n) (lam : Fin tr.ν),
        ∑ r : Fin t, tr.Hmat c i r * Bmat ⟨D.uVec ch j * y, hZ_mul_V j y hy⟩ r lam =
        ∑ r : Fin t, tr.Hmat c j r * Bmat ⟨D.uVec ch i * y, hZ_mul_V i y hy⟩ r lam := by
    intro c hc y hy i j lam
    have hgen : ∀ w ∈ D.ENsub ch, ∀ c' : C → F, D.gammaLin c' = w →
        ∑ r : Fin t, tr.Hmat c' i r * Bmat ⟨D.uVec ch j * y, hZ_mul_V j y hy⟩ r lam =
        ∑ r : Fin t, tr.Hmat c' j r * Bmat ⟨D.uVec ch i * y, hZ_mul_V i y hy⟩ r lam := by
      intro w hw
      induction hw using Submodule.iSup_induction' with
      | mem k w' hw' =>
        obtain ⟨x, hxDN, rfl⟩ := hw'
        intro ck hck
        obtain ⟨ci, hci⟩ := hxDN (D.uVec ch i) (Submodule.subset_span ⟨i, rfl⟩)
        obtain ⟨cj, hcj⟩ := hxDN (D.uVec ch j) (Submodule.subset_span ⟨j, rfl⟩)
        have hrec_i : ∀ r : Fin t, tr.Hmat ck i r = tr.Hmat ci k r :=
          fun r => tr.Hmat_reciprocity hck hci r
        have hrec_j : ∀ r : Fin t, tr.Hmat ck j r = tr.Hmat cj k r :=
          fun r => tr.Hmat_reciprocity hck hcj r
        simp_rw [hrec_i, hrec_j]
        have hbeta_eq : ∀ (a : Fin ch.n),
            D.betaLin (betaEquiv.symm ⟨D.uVec ch a * y, hZ_mul_V a y hy⟩).1 = D.uVec ch a * y := fun a =>
          congrArg Subtype.val (betaEquiv.apply_symm_apply ⟨D.uVec ch a * y, hZ_mul_V a y hy⟩)
        calc ∑ r : Fin t, tr.Hmat ci k r * Bmat ⟨D.uVec ch j * y, hZ_mul_V j y hy⟩ r lam
            = dotE (sliceAdj T (tr.qTrans lam k) ci) (betaEquiv.symm ⟨D.uVec ch j * y, hZ_mul_V j y hy⟩).1 :=
              (tr.hH_trans lam ci k _).symm
          _ = dotE (D.gammaLin ci) (D.alphaLin (tr.qTrans lam k) *
                D.betaLin (betaEquiv.symm ⟨D.uVec ch j * y, hZ_mul_V j y hy⟩).1) := by
              rw [← dotE_sliceMap, D.sliceMap_eq, ← D.dotE_gammaLin]
          _ = dotE (D.uVec ch i * x) (D.alphaLin (tr.qTrans lam k) * (D.uVec ch j * y)) := by
              rw [hci, hbeta_eq j]
          _ = dotE (D.uVec ch j * x) (D.alphaLin (tr.qTrans lam k) * (D.uVec ch i * y)) := by
              simp only [dotE, Pi.mul_apply]; apply Finset.sum_congr rfl; intro s' _; ring
          _ = dotE (D.gammaLin cj) (D.alphaLin (tr.qTrans lam k) *
                D.betaLin (betaEquiv.symm ⟨D.uVec ch i * y, hZ_mul_V i y hy⟩).1) := by
              rw [hcj, hbeta_eq i]
          _ = dotE (sliceAdj T (tr.qTrans lam k) cj) (betaEquiv.symm ⟨D.uVec ch i * y, hZ_mul_V i y hy⟩).1 := by
              rw [D.dotE_gammaLin, ← D.sliceMap_eq, dotE_sliceMap]
          _ = ∑ r : Fin t, tr.Hmat cj k r * Bmat ⟨D.uVec ch i * y, hZ_mul_V i y hy⟩ r lam :=
              tr.hH_trans lam cj k _
      | zero =>
        intro c' hc'
        have h0 : c' = 0 := D.gammaLin_injective_of_conciseC tr.hConcC (hc'.trans (map_zero _).symm)
        subst h0; simp
      | add w₁ w₂ hw₁ hw₂ ih1 ih2 =>
        intro c' hc'
        obtain ⟨c₁, hc₁⟩ := D.ENsub_le_Nsub ch hw₁
        obtain ⟨c₂, hc₂⟩ := D.ENsub_le_Nsub ch hw₂
        have hc_eq : c' = c₁ + c₂ := D.gammaLin_injective_of_conciseC tr.hConcC (by
          rw [map_add, hc₁, hc₂, hc'])
        subst hc_eq
        simp only [map_add, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
        rw [ih1 c₁ hc₁, ih2 c₂ hc₂]
    exact hgen (D.gammaLin c) hc c rfl
  -- Step 4: Fix `i0 = 0`; column space `Col0 ≤ (Fin t → F)` has `finrank ≥ t - 1`!
  have hn0 : 0 < ch.n := by have := ch.hn; omega
  let i0 : Fin ch.n := ⟨0, hn0⟩
  let Col0 : Submodule F (Fin t → F) :=
    Submodule.span F { v : Fin t → F | ∃ (y : D.Idx → F) (hy : y ∈ D.Zsub ch) (lam : Fin tr.ν),
      v = fun r => Bmat ⟨D.uVec ch i0 * y, hZ_mul_V i0 y hy⟩ r lam }
  have hCol0_ge : t - 1 ≤ finrank F Col0 := by
    let mapZ : D.Zsub ch →ₗ[F] (Fin tr.ν → Col0) :=
      { toFun := fun y lam => ⟨fun r => Bmat ⟨D.uVec ch i0 * y.1, hZ_mul_V i0 y.1 y.2⟩ r lam,
          Submodule.subset_span ⟨y.1, y.2, lam, rfl⟩⟩
        map_add' := fun y₁ y₂ => by
          ext lam r
          have hsub : (⟨D.uVec ch i0 * (y₁.1 + y₂.1), hZ_mul_V i0 _ (Submodule.add_mem _ y₁.2 y₂.2)⟩ : D.Vsub ch) =
              ⟨D.uVec ch i0 * y₁.1, hZ_mul_V i0 y₁.1 y₁.2⟩ + ⟨D.uVec ch i0 * y₂.1, hZ_mul_V i0 y₂.1 y₂.2⟩ :=
            Subtype.ext (mul_add _ _ _)
          change Bmat ⟨D.uVec ch i0 * (y₁.1 + y₂.1), _⟩ r lam = _
          rw [hsub, map_add]; rfl
        map_smul' := fun c y => by
          ext lam r
          have hsub : (⟨D.uVec ch i0 * (c • y.1), hZ_mul_V i0 _ (Submodule.smul_mem _ c y.2)⟩ : D.Vsub ch) =
              c • ⟨D.uVec ch i0 * y.1, hZ_mul_V i0 y.1 y.2⟩ := by
            apply Subtype.ext; funext s'; simp only [SetLike.val_smul, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
          change Bmat ⟨D.uVec ch i0 * (c • y.1), _⟩ r lam = _
          rw [hsub, map_smul]; rfl }
    have hmapZ_inj : Function.Injective mapZ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      apply Subtype.ext
      have hB0 : Bmat ⟨D.uVec ch i0 * y.1, hZ_mul_V i0 y.1 y.2⟩ = 0 := by
        ext r lam
        have := congrArg (fun f : Fin tr.ν → Col0 => (f lam).1 r) (LinearMap.mem_ker.mp hy)
        exact this
      have hv0 : D.uVec ch i0 * y.1 = 0 :=
        congrArg Subtype.val (hBmat_inj (hB0.trans (map_zero _).symm))
      by_contra hy_ne
      exact D.mul_ne_zero_of_mem_U_Z ch (Submodule.subset_span ⟨i0, rfl⟩)
        ((D.uVec_linearIndependent ch).ne_zero i0) y.2 hy_ne hv0
    have hle := LinearMap.finrank_le_finrank_of_injective hmapZ_inj
    rw [Module.finrank_pi_fintype F, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hle
    have hlt : tr.ν * (t - 2) < tr.ν * finrank F Col0 := hz_gt.trans_le hle
    have h1 : t - 2 < finrank F Col0 := Nat.lt_of_mul_lt_mul_left hlt
    omega
  -- Step 5: Two linearly independent `M₁, M₂ ∈ EN_H` with row `i0` zero force a nonzero `w₀ ∈ orthE Col0`
  -- annihilating EVERY column of `Bmat (u_j * y)`!
  let Epre : Submodule F (C → F) := (D.ENsub ch).comap D.gammaLin
  let EN_H : Submodule F (Matrix (Fin ch.n) (Fin t) F) := Epre.map tr.Hmat
  have hEN_H_dim : finrank F EN_H = finrank F (D.ENsub ch) := by
    have hmap : Epre.map D.gammaLin = D.ENsub ch := Submodule.map_comap_eq_of_le (D.ENsub_le_Nsub ch)
    have h1 := (Submodule.equivMapOfInjective tr.Hmat tr.Hmat_injective Epre).finrank_eq.symm
    have h2 := (Submodule.equivMapOfInjective D.gammaLin (D.gammaLin_injective_of_conciseC tr.hConcC)
      Epre).finrank_eq
    rw [hmap] at h2
    exact h1.trans h2
  let row0 : EN_H →ₗ[F] (Fin t → F) :=
    { toFun := fun M r => M.1 i0 r
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_ge2 : 2 ≤ finrank F (LinearMap.ker row0) := by
    have hrn := row0.finrank_range_add_finrank_ker
    rw [hEN_H_dim] at hrn
    have hle : finrank F (LinearMap.range row0) ≤ t := by
      have := Submodule.finrank_le (LinearMap.range row0)
      rwa [Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at this
    omega
  obtain ⟨v₁, v₂, hv⟩ := two_independent (F := F) (E := ↥(LinearMap.ker row0)) hker_ge2
  let M1 : Matrix (Fin ch.n) (Fin t) F := v₁.1.1
  let M2 : Matrix (Fin ch.n) (Fin t) F := v₂.1.1
  have hM12_li : ∀ (a b : F), a • M1 + b • M2 = 0 → a = 0 ∧ b = 0 :=
    fun a b hab => hv a b (Subtype.ext (Subtype.ext hab))
  have hker_orth : ∀ (M : LinearMap.ker row0) (j : Fin ch.n), (fun r => M.1.1 j r) ∈ orthE Col0 := by
    intro M j
    rw [mem_orthE]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨y, hy, lam, rfl⟩ := hw
      obtain ⟨c, hcE, hcH⟩ := M.1.2
      have hsym := hsymm c hcE y hy j i0 lam
      have hrow0 : ∀ r : Fin t, tr.Hmat c i0 r = 0 := fun r => by
        rw [hcH]; exact congrFun (LinearMap.mem_ker.mp M.2) r
      have hzero : ∑ r : Fin t, tr.Hmat c i0 r * Bmat ⟨D.uVec ch j * y, hZ_mul_V j y hy⟩ r lam = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hrow0 r, zero_mul]
      rw [hzero] at hsym
      rw [← hcH]
      simpa only [dotE, mul_comm] using hsym
    | zero => exact dotE_zero_left _
    | add _ _ _ _ ih1 ih2 => rw [dotE_add_left, ih1, ih2, add_zero]
    | smul c _ _ ih => rw [dotE_smul_left, ih, mul_zero]
  have hM1_ne : M1 ≠ 0 := fun h0 => by
    have := (hM12_li 1 0 (by simp [h0])).1; exact one_ne_zero this
  obtain ⟨j1, r1, hj1r1⟩ : ∃ j1 r1, M1 j1 r1 ≠ 0 := by
    by_contra h; push Not at h; exact hM1_ne (by ext j r; exact h j r)
  let w0 : Fin t → F := fun r => M1 j1 r
  have hw0_ne : w0 ≠ 0 := fun h0 => hj1r1 (congrFun h0 r1)
  have hw0_mem : w0 ∈ orthE Col0 := hker_orth v₁ j1
  have horth_eq : orthE Col0 = Submodule.span F {w0} := by
    have horth_dim : finrank F (orthE Col0) ≤ 1 := by
      have h := finrank_add_finrank_orthE Col0
      rw [Fintype.card_fin] at h; omega
    symm
    apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hw0_mem)
    have hge : 1 ≤ finrank F (orthE Col0) := by
      have := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hw0_mem)
      rwa [finrank_span_singleton hw0_ne] at this
    rw [finrank_span_singleton hw0_ne]; omega
  -- Factor `M1 j = f1 j • w0` and `M2 j = f2 j • w0`, with `f1, f2` linearly independent!
  have hfac1 : ∀ j : Fin ch.n, ∃ a : F, (fun r => M1 j r) = a • w0 := fun j => by
    have hm : (fun r => M1 j r) ∈ Submodule.span F {w0} := by
      rw [← horth_eq]; exact hker_orth v₁ j
    exact (Submodule.mem_span_singleton.mp hm).imp fun _ h => h.symm
  have hfac2 : ∀ j : Fin ch.n, ∃ a : F, (fun r => M2 j r) = a • w0 := fun j => by
    have hm : (fun r => M2 j r) ∈ Submodule.span F {w0} := by
      rw [← horth_eq]; exact hker_orth v₂ j
    exact (Submodule.mem_span_singleton.mp hm).imp fun _ h => h.symm
  choose f1 hf1 using hfac1
  choose f2 hf2 using hfac2
  have hf12_li : ∀ (a b : F), a • f1 + b • f2 = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    apply hM12_li a b
    ext j r
    have h1 := congrFun (hf1 j) r
    have h2 := congrFun (hf2 j) r
    have hj := congrFun hab j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    rw [h1, h2]
    calc a * (f1 j * w0 r) + b * (f2 j * w0 r) = (a * f1 j + b * f2 j) * w0 r := by ring
      _ = 0 := by rw [hj, zero_mul]
  -- Symmetry on `M1, M2` forces `dotE w0 (Bmat (u_j * y) · lam) = 0` for ALL `j, y, lam`!
  have hw0_kill_all : ∀ (y : D.Idx → F) (hy : y ∈ D.Zsub ch) (j : Fin ch.n) (lam : Fin tr.ν),
      dotE w0 (fun r => Bmat ⟨D.uVec ch j * y, hZ_mul_V j y hy⟩ r lam) = 0 := by
    intro y hy j0 lam
    let φ : Fin ch.n → F := fun j => dotE w0 (fun r => Bmat ⟨D.uVec ch j * y, hZ_mul_V j y hy⟩ r lam)
    have hrel1 : ∀ i j : Fin ch.n, f1 i * φ j = f1 j * φ i := by
      intro i j
      obtain ⟨c1, hc1E, hc1H⟩ := v₁.1.2
      have hsym := hsymm c1 hc1E y hy i j lam
      rw [hc1H] at hsym
      have hL : (∑ r : Fin t, M1 i r * Bmat ⟨D.uVec ch j * y, hZ_mul_V j y hy⟩ r lam) = f1 i * φ j := by
        simp only [φ, dotE, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        have hr := congrFun (hf1 i) r; simp only [Pi.smul_apply, smul_eq_mul] at hr
        rw [hr]; ring
      have hR : (∑ r : Fin t, M1 j r * Bmat ⟨D.uVec ch i * y, hZ_mul_V i y hy⟩ r lam) = f1 j * φ i := by
        simp only [φ, dotE, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        have hr := congrFun (hf1 j) r; simp only [Pi.smul_apply, smul_eq_mul] at hr
        rw [hr]; ring
      rw [← hL, ← hR]; exact hsym
    have hrel2 : ∀ i j : Fin ch.n, f2 i * φ j = f2 j * φ i := by
      intro i j
      obtain ⟨c2, hc2E, hc2H⟩ := v₂.1.2
      have hsym := hsymm c2 hc2E y hy i j lam
      rw [hc2H] at hsym
      have hL : (∑ r : Fin t, M2 i r * Bmat ⟨D.uVec ch j * y, hZ_mul_V j y hy⟩ r lam) = f2 i * φ j := by
        simp only [φ, dotE, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        have hr := congrFun (hf2 i) r; simp only [Pi.smul_apply, smul_eq_mul] at hr
        rw [hr]; ring
      have hR : (∑ r : Fin t, M2 j r * Bmat ⟨D.uVec ch i * y, hZ_mul_V i y hy⟩ r lam) = f2 j * φ i := by
        simp only [φ, dotE, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        have hr := congrFun (hf2 j) r; simp only [Pi.smul_apply, smul_eq_mul] at hr
        rw [hr]; ring
      rw [← hL, ← hR]; exact hsym
    by_contra hne
    have hlin : f2 j0 • f1 + f1 j0 • f2 = 0 := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      apply mul_right_cancel₀ hne
      rw [zero_mul, add_mul, mul_assoc, hrel1 i j0, mul_assoc, hrel2 i j0]
      have : f2 j0 * (f1 j0 * φ i) + f1 j0 * (f2 j0 * φ i) =
          (f2 j0 * f1 j0 * φ i) + (f2 j0 * f1 j0 * φ i) := by ring
      rw [this]; exact char2_add_self _
    obtain ⟨hf20, hf10⟩ := hf12_li (f2 j0) (f1 j0) hlin
    -- Both `f1 j0 = 0` and `f2 j0 = 0`, so `f1 = 0` by `hrel1`!
    have hf1_all0 : f1 = 0 := funext fun i => by
      have := hrel1 i j0; rw [hf10, zero_mul] at this
      exact (mul_eq_zero.mp this).resolve_right hne
    exact one_ne_zero (hf12_li 1 0 (by simp [hf1_all0])).1
  -- Step 6: Every `w ∈ UZsub` has all columns of `Bmat w` in `orthE (span {w0})` (dim `t - 1`),
  -- so injectivity of `Bmat` yields `finrank F (D.UZsub ch) ≤ tr.ν * (t - 1)`!
  apply column_bound (D.Vsub ch) (fun i => (D.Zsub ch).map (diagMul (D.uVec ch i)))
    hUZ_le_V Bmat hBmat_inj w0 hw0_ne
  rintro j ⟨v, hv⟩ ⟨y, hy, heq⟩ lam
  change D.uVec ch j * y = v at heq
  subst v
  exact hw0_kill_all y hy j lam

end OutputTransferExtension

/-! ### Section 7. Binary polarization

At equality the span of the evaluation matrices is defined over the binary field.
Extracting the two nonconstant coefficients on the generators therefore induces
linear maps on the product space. These maps let us test relations directly on
words, without choosing a descended basis for the conductor. -/

section Binary

/-- The extra checks on an affine chart. The derivative transfer has constant
pairings with the right list and these form a binary basis of the output. -/
structure BinaryPencil {ch : Chart F T} (tr : TransferData F T ch) where
  t : F
  ht : LinearIndependent K ![1, t, t ^ 2]
  lam : Fin tr.ν
  hA : ∀ i (x : Vec A), ∃ p q : K,
    evalMaskF (ch.a i) x = f2Hom F p + t * f2Hom F q ∧
    evalMaskF (tr.qTrans lam i) x = f2Hom F q
  hB : ∀ j (y : Vec B), ∃ b c : K, evalMaskF (ch.b j) y = f2Hom F b + t * f2Hom F c
  J : Fin ch.n × Fin ch.m → Vec C
  hJ : ∀ i j, sliceMap T (tr.qTrans lam i) (ch.b j) = liftVec F (J (i,j))
  independent : LinearIndependent K J
  full : Fintype.card C = ch.n * ch.m

variable {D : MPDecomp F T} {ch : Chart F T} {tr : TransferData F T ch}

omit [Algebra K F] in
private lemma eval_lift (x y : Vec A) :
    evalMaskF (liftVec F x) y = f2Hom F (dot y x) := by
  simp only [evalMaskF, liftVec, dot, map_sum, map_mul]

omit [Algebra K F] [Fintype C] in
private lemma slice_lift (T : TensorF2 A B C) (x : Vec A) (y : Vec B) :
    sliceMap T (liftVec F x) (liftVec F y) = liftVec F (sliceMap T x y) := by
  have hid (a : K) : f2Hom K a = a := by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp
  funext k
  simp only [sliceMap, LinearMap.coe_mk, AddHom.coe_mk, liftVec, map_sum, map_mul, hid]

/-- For the verifier's two layers at exponents zero and one, the coefficient
at degree two vanishes. Hence the derivative transfer is the same at every
point as at the origin, where its binary rank is checked. -/
def BinaryPencil.ofAffine {ch : Chart (RatF 1) T} (tr : TransferData (RatF 1) T ch)
    (lam : Fin tr.ν) (a₀ a₁ : Fin ch.n → Vec A) (b₀ b₁ : Fin ch.m → Vec B)
    (hA : ∀ i, ch.a i = liftVec (RatF 1) (a₀ i) +
      (algebraMap (Poly 1) (RatF 1) (MvPolynomial.X 0)) • liftVec (RatF 1) (a₁ i))
    (hB : ∀ j, ch.b j = liftVec (RatF 1) (b₀ j) +
      (algebraMap (Poly 1) (RatF 1) (MvPolynomial.X 0)) • liftVec (RatF 1) (b₁ j))
    (htr : ∀ i, tr.qTrans lam i = liftVec (RatF 1) (a₁ i))
    (h₂ : ∀ i j, sliceMap T (a₁ i) (b₁ j) = 0)
    (h₀ : LinearIndependent K (fun ij : Fin ch.n × Fin ch.m => sliceMap T (a₁ ij.1) (b₀ ij.2)))
    (hd : Fintype.card C = ch.n * ch.m) : BinaryPencil tr where
  t := algebraMap (Poly 1) (RatF 1) (MvPolynomial.X 0)
  ht := ratF1_var_props.2
  lam := lam
  hA i x := by
    refine ⟨dot x (a₀ i), dot x (a₁ i), ?_⟩
    rw [hA, htr, evalMaskF_add_mask, evalMaskF_smul_mask, eval_lift, eval_lift]
    exact ⟨rfl, rfl⟩
  hB j y := by
    refine ⟨dot y (b₀ j), dot y (b₁ j), ?_⟩
    rw [hB, evalMaskF_add_mask, evalMaskF_smul_mask, eval_lift, eval_lift]
  J ij := sliceMap T (a₁ ij.1) (b₀ ij.2)
  hJ i j := by
    rw [htr, hB, map_add, map_smul, slice_lift, slice_lift, h₂, liftVec_zero, smul_zero, add_zero]
  independent := h₀
  full := hd

private lemma prescribe {R V W I : Type} [Field R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {v : I → V} (hv : LinearIndependent R v) (w : I → W) :
    ∃ f : V →ₗ[R] W, ∀ i, f (v i) = w i := by
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination R v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_finsuppLinearCombination.mp hv))
  refine ⟨(Finsupp.linearCombination R w).comp g, fun i => ?_⟩
  have h := LinearMap.congr_fun hg (Finsupp.single i 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
    LinearMap.id_apply] at h
  rw [LinearMap.comp_apply, h, Finsupp.linearCombination_single, one_smul]

private lemma map_bit (φ : F →ₗ[K] F) (a : F) (b : K) :
    φ (a * f2Hom F b) = φ a * f2Hom F b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

private lemma binary_span {I : Type} (S : Set (Vec I)) {x : I → F}
    (hx : x ∈ Submodule.span F (liftVec F '' S)) (φ : F →ₗ[K] F) :
    (φ ∘ x) ∈ Submodule.span F (liftVec F '' S) := by
  induction hx using Submodule.span_induction generalizing φ with
  | mem z hz =>
    obtain ⟨y, hy, rfl⟩ := hz
    have h : φ ∘ liftVec F y = φ 1 • liftVec F y := by
      funext i
      simpa [liftVec] using map_bit φ 1 (y i)
    rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  | zero => simp only [Function.comp_def, Pi.zero_apply, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simpa [Function.comp_def, Pi.add_def] using Submodule.add_mem _ (hx φ) (hy φ)
  | smul a x _ hx => exact hx (φ.comp (LinearMap.mulLeft K a))

private lemma gamma_map (D : MPDecomp F T) (φ : F →ₗ[K] F) (c : C → F) :
    D.gammaLin (φ ∘ c) = φ ∘ D.gammaLin c := by
  funext i; simp only [gammaLin, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    map_sum, map_bit]

private lemma tests_binary (tr : TransferData F T ch) (fr : Frame D ch)
    (heq : finrank F (D.DNsub ch) = finrank F (D.ENsub ch))
    {c : C → F} (hc : D.gammaLin c ∈ D.ENsub ch) (φ : F →ₗ[K] F) :
    D.gammaLin (φ ∘ c) ∈ D.ENsub ch := by
  rw [gamma_map]
  have h := (D.point_splitting_binary ch tr fr heq).1
  rw [h] at hc ⊢
  generalize D.gammaLin c = x at *
  induction hc using Submodule.iSup_induction' with
  | mem P v hv =>
    apply Submodule.mem_iSup_of_mem P
    induction hv using Submodule.iSup_induction' with
    | mem hp v hv =>
      apply Submodule.mem_iSup_of_mem hp
      obtain ⟨y, hy, rfl⟩ := hv
      exact ⟨φ ∘ y, binary_span _ hy φ, gamma_map D φ y⟩
    | zero => simp only [Function.comp_def, Pi.zero_apply, map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
      simpa [Function.comp_def, Pi.add_def] using Submodule.add_mem _ ha hb
  | zero => simp only [Function.comp_def, Pi.zero_apply, map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    simpa [Function.comp_def, Pi.add_def] using Submodule.add_mem _ ha hb

private def evaluations (D : MPDecomp F T) (ch : Chart F T) :
    (D.Idx → F) →ₗ[F] (Fin ch.n × Fin ch.m → F) where
  toFun x ij := dotE x (D.uVec ch ij.1 * D.vVec ch ij.2)
  map_add' _ _ := funext fun _ => dotE_add_left _ _ _
  map_smul' _ _ := funext fun _ => dotE_smul_left _ _ _

private def derivativeTests (b : BinaryPencil tr) :
    (C → F) →ₗ[F] (Fin ch.n × Fin ch.m → F) where
  toFun c ij := dotE c (liftVec F (b.J ij))
  map_add' _ _ := funext fun _ => dotE_add_left _ _ _
  map_smul' _ _ := funext fun _ => dotE_smul_left _ _ _

private lemma derivativeTests_inj (b : BinaryPencil tr) :
    Function.Injective (derivativeTests b) := by
  have htop : Submodule.span F (Set.range fun ij => liftVec F (b.J ij)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card (linearIndependent_liftVec F b.independent),
      Module.finrank_fintype_fun_eq_card, b.full, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  apply eq_zero_of_forall_dotE_eq_zero
  intro v
  have hv : v ∈ Submodule.span F (Set.range fun ij => liftVec F (b.J ij)) := by rw [htop]; trivial
  rw [dotE_comm]
  induction hv using Submodule.span_induction with
  | mem _ h => obtain ⟨ij, rfl⟩ := h; exact congrFun (LinearMap.mem_ker.mp hc) ij
  | zero => exact dotE_zero_right _
  | add _ _ _ _ h₁ h₂ => rw [dotE_add_right, h₁, h₂, add_zero]
  | smul _ _ _ h => rw [dotE_smul_right, h, mul_zero]


private lemma derivativeTests_le (D : MPDecomp F T) (b : BinaryPencil tr) :
    ((D.ENsub ch).comap D.gammaLin).map (derivativeTests b) ≤
      LinearMap.range (evaluations D ch) := by
  rintro _ ⟨c, hc, rfl⟩
  have h : D.gammaLin c ∈ D.ENsub ch := hc
  change derivativeTests b c ∈ _
  let Y := (LinearMap.range (evaluations D ch)).comap (derivativeTests b)
  suffices D.ENsub ch ≤ Y.map D.gammaLin by
    obtain ⟨c', hc', heq⟩ := this h
    exact D.gammaLin_injective_of_conciseC tr.hConcC heq ▸ (show c' ∈ Y from hc')
  apply iSup_le
  rintro j _ ⟨x, hx, rfl⟩
  obtain ⟨cj, hcj⟩ := hx (D.uVec ch j) (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨cj, ⟨D.alphaLin (tr.qTrans b.lam j) * x, ?_⟩, hcj⟩
  funext ⟨i, k⟩
  obtain ⟨ci, hci⟩ := hx (D.uVec ch i) (Submodule.subset_span ⟨i, rfl⟩)
  change dotE (D.alphaLin (tr.qTrans b.lam j) * x) (D.uVec ch i * D.betaLin (ch.b k)) =
    dotE cj (liftVec F (b.J (i,k)))
  rw [← b.hJ]
  calc
    _ = dotE (D.uVec ch i * x) (D.alphaLin (tr.qTrans b.lam j) * D.betaLin (ch.b k)) := by
          apply Finset.sum_congr rfl; intro s _; simp only [Pi.mul_apply]; ring
    _ = dotE (sliceAdj T (tr.qTrans b.lam j) ci) (ch.b k) := by
          rw [← hci, D.dotE_gammaLin, ← D.sliceMap_eq, dotE_sliceMap]
    _ = _ := by
          rw [dotE_sliceMap, tr.hH_trans, tr.hH_trans]
          apply Finset.sum_congr rfl; intro r _
          rw [show (∑ k : C, ci k * f2Hom F (tr.Hbin (Pi.single k 1) j r)) =
            ∑ k : C, cj k * f2Hom F (tr.Hbin (Pi.single k 1) i r) from
            tr.Hmat_reciprocity hci hcj r]

private lemma evaluations_eq (D : MPDecomp F T) (b : BinaryPencil tr)
    (he : finrank F (D.ENsub ch) = finrank F (D.UVsub ch)) :
    LinearMap.range (evaluations D ch) =
      ((D.ENsub ch).comap D.gammaLin).map (derivativeTests b) := by
  have ho : orthE (D.UVsub ch) ≤ LinearMap.ker (evaluations D ch) := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    funext ij
    change dotE x (D.uVec ch ij.1 * D.vVec ch ij.2) = 0
    rw [dotE_comm]
    exact hx _ (D.mul_mem_UVsub ch (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.subset_span ⟨_, rfl⟩))
  have hrn := (evaluations D ch).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have horth := finrank_add_finrank_orthE (D.UVsub ch)
  have hker := Submodule.finrank_mono ho
  have hle := derivativeTests_le D b
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  apply le_antisymm (Submodule.finrank_mono hle)
  let Y := (D.ENsub ch).comap D.gammaLin
  have hY : finrank F Y = finrank F (D.UVsub ch) := by
    rw [(Submodule.equivMapOfInjective D.gammaLin (D.gammaLin_injective_of_conciseC tr.hConcC)
      Y).finrank_eq, show Y.map D.gammaLin = D.ENsub ch from
        Submodule.map_comap_eq_of_le (D.ENsub_le_Nsub ch), he]
  rw [← (Submodule.equivMapOfInjective _ (derivativeTests_inj b) Y).finrank_eq, hY]
  omega

/-- Apply any binary-linear coefficient functional to the generators, then
extend by linearity over the large field. -/
private lemma extract (b : BinaryPencil tr) (fr : Frame D ch)
    (heq : finrank F (D.DNsub ch) = finrank F (D.ENsub ch))
    (he : finrank F (D.ENsub ch) = finrank F (D.UVsub ch)) (φ : F →ₗ[K] F) :
    ∃ L : (D.Idx → F) →ₗ[F] (D.Idx → F), ∀ i j,
      L (D.uVec ch i * D.vVec ch j) = φ ∘ (D.uVec ch i * D.vVec ch j) := by
  have hP := evaluations_eq D b he
  have hex (s : D.Idx) : ∃ w : D.Idx → F, ∀ i j,
      dotE w (D.uVec ch i * D.vVec ch j) = φ (D.uVec ch i s * D.vVec ch j s) := by
    let P : Fin ch.n × Fin ch.m → F := fun ij => D.uVec ch ij.1 s * D.vVec ch ij.2 s
    have hm : P ∈ LinearMap.range (evaluations D ch) := by
      refine ⟨Pi.single s 1, ?_⟩
      funext ij
      simp [evaluations, dotE, Pi.single_apply, P]
    rw [hP] at hm
    obtain ⟨c, hc, heval⟩ := hm
    have hm' : φ ∘ P ∈ LinearMap.range (evaluations D ch) := by
      rw [hP]
      refine ⟨φ ∘ c, tests_binary tr fr heq hc φ, ?_⟩
      rw [← heval]
      funext ij
      simp only [derivativeTests, LinearMap.coe_mk, AddHom.coe_mk, dotE, Function.comp_apply,
        liftVec, map_sum, map_bit]
    obtain ⟨w, hw⟩ := hm'
    exact ⟨w, fun i j => congrFun hw (i,j)⟩
  choose w hw using hex
  refine ⟨{ toFun := fun x s => dotE (w s) x
            map_add' := fun _ _ => funext fun _ => dotE_add_right _ _ _
            map_smul' := fun _ _ => funext fun _ => dotE_smul_right _ _ _ },
          fun i j => funext fun s => hw s i j⟩


/-- The two coefficient maps act on product words. Only their restrictions to
the displayed subspaces are prescribed. -/
private structure PolarData (D : MPDecomp F T) (ch : Chart F T) where
  q : Fin ch.n → D.Idx → F
  δ : (D.Idx → F) →ₗ[F] (D.Idx → F)
  L : (D.Idx → F) →ₗ[F] (D.Idx → F)
  M : (D.Idx → F) →ₗ[F] (D.Idx → F)
  h : F
  square : ∀ i s, D.uVec ch i s ^ 2 = D.uVec ch i s + h * q i s
  bit : ∀ i s, q i s = 0 ∨ q i s = 1
  van : ∀ i s, D.uVec ch i s = 0 → q i s = 0
  hz : ∀ i x, x ∈ D.Zsub ch → D.uVec ch i * x ∈ D.Vsub ch
  first : ∀ i v, v ∈ D.Vsub ch → L (D.uVec ch i * v) = q i * v + D.uVec ch i * δ v
  second : ∀ i v, v ∈ D.Vsub ch → M (D.uVec ch i * v) = q i * δ v
  kill : ∀ i v, v ∈ D.Vsub ch → D.WLin (L (D.uVec ch i * v)) = 0
  sep : ∀ v : Fin ch.n → D.Idx → F, (∀ i, v i ∈ D.Vsub ch) →
    D.WLin (∑ i, q i * v i) = 0 → ∀ i, v i = 0

private lemma derivative_sep (D : MPDecomp F T) (b : BinaryPencil tr)
    (v : Fin ch.n → D.Idx → F) (hv : ∀ i, v i ∈ D.Vsub ch)
    (h : D.WLin (∑ i, D.alphaLin (tr.qTrans b.lam i) * v i) = 0) : ∀ i, v i = 0 := by
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun F).mp (hv i)
  let c : Fin ch.n × Fin ch.m → F := fun ij => a ij.1 ij.2
  have hh : ∑ ij, c ij • liftVec F (b.J ij) = 0 := by
    rw [← h, Fintype.sum_prod_type, map_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← ha, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [← b.hJ, D.sliceMap_eq, mul_smul_comm, map_smul]
    rfl
  have hc := Fintype.linearIndependent_iff.mp (linearIndependent_liftVec F b.independent) c hh
  intro i
  rw [← ha]
  exact Finset.sum_eq_zero fun j _ => by rw [show a i j = 0 from hc (i,j), zero_smul]

private lemma affine_coeffs (t : F) (φ ψ : F →ₗ[K] F)
    (hφ : φ 1 = 0 ∧ φ t = 1 ∧ φ (t^2) = 0)
    (hψ : ψ 1 = 0 ∧ ψ t = 0 ∧ ψ (t^2) = 1)
    {u q v : F} (hu : ∃ p a : K, u = f2Hom F p + t * f2Hom F a ∧ q = f2Hom F a)
    (hv : ∃ b c : K, v = f2Hom F b + t * f2Hom F c) :
    φ (u*v) = q*v + u*φ v ∧ ψ (u*v) = q*φ v := by
  obtain ⟨p, a, rfl, rfl⟩ := hu
  obtain ⟨b, c, rfl⟩ := hv
  have hr : (f2Hom F p + t * f2Hom F a) * (f2Hom F b + t * f2Hom F c) =
      1 * f2Hom F (p*b) + t * f2Hom F (a*b + p*c) + t^2 * f2Hom F (a*c) := by
    simp only [map_add, map_mul]; ring
  rw [hr]
  have hb : φ (f2Hom F b) = 0 := by simpa [hφ.1] using map_bit φ 1 b
  rw [map_add φ, map_add φ, map_bit φ, map_bit φ, map_bit φ, map_add φ, hb, map_bit φ,
    map_add ψ, map_add ψ, map_bit ψ, map_bit ψ, map_bit ψ]
  simp only [hφ.1, hφ.2.1, hφ.2.2, hψ.1, hψ.2.1, hψ.2.2,
    zero_mul, one_mul, add_zero, zero_add, map_mul, map_add]
  constructor
  · rw [mul_add, add_mul, add_add_add_comm,
      show f2Hom F a * (t * f2Hom F c) = t * f2Hom F a * f2Hom F c by ring,
      char2_add_self, add_zero]
  · trivial

private lemma extract_polar (b : BinaryPencil tr) (fr : Frame D ch)
    (heq : finrank F (D.DNsub ch) = finrank F (D.ENsub ch))
    (he : finrank F (D.ENsub ch) = finrank F (D.UVsub ch)) :
    Nonempty (PolarData D ch) := by
  obtain ⟨φ, hφ⟩ := prescribe b.ht (![0, 1, 0] : Fin 3 → F)
  obtain ⟨ψ, hψ⟩ := prescribe b.ht (![0, 0, 1] : Fin 3 → F)
  have hc : φ 1 = 0 ∧ φ b.t = 1 ∧ φ (b.t^2) = 0 := ⟨hφ 0, hφ 1, hφ 2⟩
  have hc' : ψ 1 = 0 ∧ ψ b.t = 0 ∧ ψ (b.t^2) = 1 := ⟨hψ 0, hψ 1, hψ 2⟩
  obtain ⟨L, hL⟩ := extract b fr heq he φ
  obtain ⟨M, hM⟩ := extract b fr heq he ψ
  obtain ⟨δ, hδ⟩ := prescribe (D.vVec_linearIndependent ch) (fun j => φ ∘ D.vVec ch j)
  let q := fun i => D.alphaLin (tr.qTrans b.lam i)
  have ha (i : Fin ch.n) (s : D.Idx) : ∃ p a : K,
      D.uVec ch i s = f2Hom F p + b.t * f2Hom F a ∧ q i s = f2Hom F a :=
    b.hA i (D.p s.1).x
  have haff (i : Fin ch.n) (j : Fin ch.m) (s : D.Idx) :=
    affine_coeffs b.t φ ψ hc hc' (ha i s) (b.hB j (D.p s.1).y)
  refine ⟨⟨q, δ, L, M, b.t^2 + b.t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, derivative_sep D b⟩⟩
  · intro i s
    obtain ⟨p, a, hu, hq⟩ := ha i s
    rw [hu, hq]
    have hs (r : K) : f2Hom F r ^ 2 = f2Hom F r := by
      rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp
    rw [add_sq, show (2 : F) = 0 by simpa using CharP.cast_eq_zero F 2,
      zero_mul, zero_mul, add_zero, hs, mul_pow, hs, add_mul,
      add_assoc, add_comm (b.t * f2Hom F a), add_assoc, char2_add_self, add_zero]
  · intro i s
    obtain ⟨_, a, _, hq⟩ := ha i s
    rw [hq]; rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp
  · intro i s hz
    obtain ⟨p, a, hu, hq⟩ := ha i s
    have hh := congrArg φ (hz.symm.trans hu)
    have hp : φ (f2Hom F p) = 0 := by simpa [hc.1] using map_bit φ 1 p
    rw [map_zero, map_add, hp, map_bit, hc.2.1, one_mul, zero_add] at hh
    exact hq.trans hh.symm
  · intro i x hx
    obtain ⟨v, hv, heq'⟩ := hx.2 (D.uVec ch i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [← heq']
    have hv' : D.projU ch v = v := by
      funext s; simp [projU, D.sU_eq_univ_of_cover ch tr.ha_cover]
    rwa [hv']
  · intro i v hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨j, rfl⟩ := h
      rw [hL, hδ]
      exact funext fun s => (haff i j s).1
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add, mul_add]; abel
    | smul _ _ _ h => rw [mul_smul_comm, map_smul, h, smul_add, map_smul, mul_smul_comm, mul_smul_comm]
  · intro i v hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨j, rfl⟩ := h
      rw [hM, hδ]
      exact funext fun s => (haff i j s).2
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
    | smul _ _ _ h => rw [mul_smul_comm, map_smul, h, map_smul, mul_smul_comm]
  · intro i v hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨j, rfl⟩ := h
      rw [hL]
      have hzero : D.WLin (D.uVec ch i * D.vVec ch j) = 0 := by
        rw [uVec, vVec, ← D.sliceMap_eq, ch.hzero]
      funext k
      have hh := congrArg φ (congrFun hzero k)
      simpa only [WLin, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_bit, map_zero,
        Function.comp_apply, Pi.zero_apply] using hh
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂, add_zero]
    | smul _ _ _ h => rw [mul_smul_comm, map_smul, map_smul, h, smul_zero]


namespace PolarData

private def err (P : PolarData D ch) (i : Fin ch.n) (x : D.Idx → F) :=
  P.δ (D.uVec ch i * x) - P.q i * x

private def alt (P : PolarData D ch) (i j : Fin ch.n) (x : D.Idx → F) :=
  P.q i * (D.uVec ch j * x) + P.q j * (D.uVec ch i * x)

private lemma first_quad (P : PolarData D ch) (i j : Fin ch.n)
    {x : D.Idx → F} (hx : x ∈ D.Zsub ch) :
    P.L (D.uVec ch i * (D.uVec ch j * x)) = P.alt i j x + D.uVec ch i * P.err j x := by
  rw [P.first i _ (P.hz j x hx), alt, err]; ring

private lemma second_quad (P : PolarData D ch) (i j : Fin ch.n)
    {x : D.Idx → F} (hx : x ∈ D.Zsub ch) :
    P.M (D.uVec ch i * (D.uVec ch j * x)) = P.q i * (P.q j * x) + P.q i * P.err j x := by
  rw [P.second i _ (P.hz j x hx), err]; ring

private lemma proportional (P : PolarData D ch) (i j : Fin ch.n)
    {x : D.Idx → F} (hx : x ∈ D.Zsub ch) :
    D.uVec ch i * P.err j x = D.uVec ch j * P.err i x ∧
    P.q i * P.err j x = P.q j * P.err i x := by
  constructor
  · apply add_left_cancel (a := P.alt i j x)
    rw [← P.first_quad i j hx, mul_left_comm, P.first_quad j i hx, alt, alt, add_comm
      (P.q j * (D.uVec ch i * x))]
  · apply add_left_cancel (a := P.q i * (P.q j * x))
    rw [← P.second_quad i j hx, mul_left_comm, P.second_quad j i hx, mul_left_comm (P.q j)]

private def Flat (P : PolarData D ch) (s : D.Idx) : Prop :=
  ∀ i j, P.q i s * D.uVec ch j s = P.q j s * D.uVec ch i s

/-- At a position with independent affine coefficients the multiplier has no
first-order error, since that error is proportional to both columns. -/
private lemma err_zero (P : PolarData D ch) {s : D.Idx} (hs : ¬ P.Flat s)
    (k : Fin ch.n) {x : D.Idx → F} (hx : x ∈ D.Zsub ch) : P.err k x s = 0 := by
  by_contra hn
  apply hs
  intro i j
  have ha (l : Fin ch.n) : D.uVec ch l s * P.err k x s = D.uVec ch k s * P.err l x s :=
    congrFun (P.proportional l k hx).1 s
  have hb : P.q i s * P.err j x s = P.q j s * P.err i x s :=
    congrFun (P.proportional i j hx).2 s
  apply mul_right_cancel₀ hn
  rw [mul_assoc, mul_assoc (P.q j s), ha, ha, mul_left_comm (P.q i s),
    mul_left_comm (P.q j s), hb]

private lemma flat_equal (P : PolarData D ch) {s : D.Idx} (hs : P.Flat s)
    {i j : Fin ch.n} (hi : D.uVec ch i s ≠ 0) (hj : D.uVec ch j s ≠ 0) :
    D.uVec ch i s = D.uVec ch j s := by
  have h := hs i j
  rcases P.bit i s with h₁ | h₁ <;> rcases P.bit j s with h₂ | h₂
  · have eq1 (l : Fin ch.n) (hl : D.uVec ch l s ≠ 0) (hq : P.q l s = 0) :
        D.uVec ch l s = 1 := by
      apply mul_left_cancel₀ hl
      rw [← pow_two, P.square, hq, mul_zero, add_zero, mul_one]
    rw [eq1 i hi h₁, eq1 j hj h₂]
  · exact (hi (by simpa [h₁, h₂] using h.symm)).elim
  · simp [h₁, h₂, hj] at h
  · simpa [h₁, h₂] using h.symm

private lemma sep_two (P : PolarData D ch) {i j : Fin ch.n} (hij : i ≠ j)
    {x y : D.Idx → F} (hx : x ∈ D.Vsub ch) (hy : y ∈ D.Vsub ch)
    (he : D.WLin (P.q i * x + P.q j * y) = 0) : x = 0 := by
  let v : Fin ch.n → D.Idx → F := Pi.single i x + Pi.single j y
  have hv (l) : v l ∈ D.Vsub ch := by
    simp only [v, Pi.add_apply, Pi.single_apply]
    split_ifs <;> simp [hx, hy, Submodule.add_mem _ hx hy]
  have h : ∑ l, P.q l * v l = P.q i * x + P.q j * y := by
    simp [v, Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_ite]
  simpa [v, Pi.single_apply, hij] using P.sep v hv (by rw [h]; exact he) i

/-- A two-row relation kills the error on every direction with just the
first row active. The binary quadratic testing precisely those directions
is therefore zero, contradicting separation of the two derivative rows. -/
private lemma pair_zero (P : PolarData D ch) {i j : Fin ch.n} (hij : i ≠ j)
    {x y : D.Idx → F} (hx : x ∈ D.Zsub ch) (hy : y ∈ D.Zsub ch)
    (he : D.uVec ch i * x + D.uVec ch j * y = 0) : x = 0 := by
  have heq := char2_eq_of_add_eq_zero (F := F) he
  have hh : D.uVec ch j * P.err i x = D.uVec ch i * P.err i x := by
    funext s
    simp only [Pi.mul_apply]
    by_cases hflat : P.Flat s
    · by_cases hi : D.uVec ch i s = 0
      · exact (congrFun (P.proportional i j hx).1 s).symm.trans (by simp [hi])
      by_cases hj : D.uVec ch j s = 0
      · have hx0 : x s = 0 := by
          apply (mul_eq_zero.mp (show D.uVec ch i s * x s = 0 by
            simpa [hj] using congrFun heq s)).resolve_left hi
        have hδ : P.δ (D.uVec ch j * y) s = 0 := by
          have h : D.uVec ch i s * P.err j y s = 0 := by
            simpa [hj] using congrFun (P.proportional i j hy).1 s
          simpa [err, P.van j s hj] using (mul_eq_zero.mp h).resolve_left hi
        simp [err, heq, hδ, hx0]
      rw [P.flat_equal hflat hi hj]
    · rw [P.err_zero hflat i hx, mul_zero, mul_zero]
  have hkill := P.kill i _ (P.hz j x hx)
  have hdiag := P.kill i _ (P.hz i x hx)
  rw [P.first_quad i i hx, alt, char2_mod_add_self (F := F), zero_add] at hdiag
  rw [P.first_quad i j hx, (P.proportional i j hx).1, hh, map_add, hdiag, add_zero] at hkill
  have h0 := P.sep_two hij (P.hz j x hx) (P.hz i x hx) hkill
  by_contra hn
  exact D.mul_ne_zero_of_mem_U_Z ch (Submodule.subset_span ⟨j, rfl⟩)
    ((D.uVec_linearIndependent ch).ne_zero j) hx hn h0


private lemma alt_diag (P : PolarData D ch) (i : Fin ch.n) (x : D.Idx → F) :
    P.alt i i x = 0 := char2_mod_add_self (F := F) _

private lemma flat_alt (P : PolarData D ch) {s : D.Idx} (hs : P.Flat s)
    (i j : Fin ch.n) (x : D.Idx → F) : P.alt i j x s = 0 := by
  simp only [alt, Pi.add_apply, Pi.mul_apply, ← mul_assoc, hs i j, char2_add_self]

private lemma offdiag (P : PolarData D ch) {i j k : Fin ch.n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x y z : D.Idx → F} (hx : x ∈ D.Zsub ch) (hy : y ∈ D.Zsub ch) (hz : z ∈ D.Zsub ch)
    (he : P.alt i j x + P.alt j k y + P.alt k i z = 0) : x = 0 := by
  let a := D.uVec ch j * x + D.uVec ch k * z
  let b := D.uVec ch i * x + D.uVec ch k * y
  let c := D.uVec ch j * y + D.uVec ch i * z
  have ha := Submodule.add_mem _ (P.hz j x hx) (P.hz k z hz)
  have hb := Submodule.add_mem _ (P.hz i x hx) (P.hz k y hy)
  have hc := Submodule.add_mem _ (P.hz j y hy) (P.hz i z hz)
  let v : Fin ch.n → D.Idx → F := Pi.single i a + Pi.single j b + Pi.single k c
  have hv (l) : v l ∈ D.Vsub ch := by
    have hsingle (r : Fin ch.n) (w : D.Idx → F) (hw : w ∈ D.Vsub ch) :
        (Pi.single r w : Fin ch.n → D.Idx → F) l ∈ D.Vsub ch := by
      rw [Pi.single_apply]; split <;> simp [hw]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hsingle i a ha) (hsingle j b hb)) (hsingle k c hc)
  have h : ∑ l, P.q l * v l = 0 := by
    rw [show ∑ l, P.q l * v l = P.q i * a + P.q j * b + P.q k * c by
      simp [v, Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_ite]]
    rw [← he]
    simp only [a, b, c, alt, mul_add]
    abel
  have h0 := P.sep v hv (by rw [h, map_zero]) i
  apply P.pair_zero hjk hx hz
  simpa [v, a, Pi.single_apply, hij, hik] using h0

private lemma first_at (P : PolarData D ch) {s : D.Idx} (hs : ¬ P.Flat s)
    (i j : Fin ch.n) {x : D.Idx → F} (hx : x ∈ D.Zsub ch) :
    P.L (D.uVec ch i * (D.uVec ch j * x)) s = P.alt i j x s := by
  rw [P.first_quad i j hx, Pi.add_apply, Pi.mul_apply, P.err_zero hs j hx, mul_zero, add_zero]

private lemma second_at (P : PolarData D ch) {s : D.Idx} (hs : ¬ P.Flat s)
    (i : Fin ch.n) {x : D.Idx → F} (hx : x ∈ D.Zsub ch) :
    P.M (D.uVec ch i * (D.uVec ch i * x)) s = P.q i s * x s := by
  rw [P.second_quad i i hx, Pi.add_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
    P.err_zero hs i hx, mul_zero, add_zero]
  rcases P.bit i s with h | h <;> simp [h]

private lemma diagonal (P : PolarData D ch) {i j k : Fin ch.n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b c : D.Idx → F} (ha : a ∈ D.Zsub ch) (hb : b ∈ D.Zsub ch) (hc : c ∈ D.Zsub ch)
    (he : D.uVec ch i * (D.uVec ch i * a) + D.uVec ch j * (D.uVec ch j * b) +
      D.uVec ch k * (D.uVec ch k * c) = 0) : a = 0 := by
  -- Wedge the square-only relation with row k.
  apply P.offdiag hik hij hjk.symm ha hb (Submodule.zero_mem _)
  funext s
  by_cases hs : P.Flat s
  · simp only [Pi.add_apply, P.flat_alt hs, add_zero, Pi.zero_apply]
  have hq : P.q i s * a s + P.q j s * b s + P.q k s * c s = 0 := by
    have h := congrFun (congrArg P.M he) s
    simpa only [map_add, Pi.add_apply, P.second_at hs i ha, P.second_at hs j hb,
      P.second_at hs k hc, map_zero, Pi.zero_apply] using h
  have hu : D.uVec ch i s * a s + D.uVec ch j s * b s + D.uVec ch k s * c s = 0 := by
    have h := congrFun he s
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply, ← mul_assoc, ← pow_two, Pi.pow_apply, P.square] at h
    calc
      _ = D.uVec ch i s * a s + D.uVec ch j s * b s + D.uVec ch k s * c s +
          P.h * (P.q i s * a s + P.q j s * b s + P.q k s * c s) := by rw [hq, mul_zero, add_zero]
      _ = 0 := by rw [← h]; ring
  simp only [alt, Pi.add_apply, Pi.mul_apply, Pi.zero_apply]
  calc
    _ = P.q k s * (D.uVec ch i s * a s + D.uVec ch j s * b s + D.uVec ch k s * c s) +
        D.uVec ch k s * (P.q i s * a s + P.q j s * b s + P.q k s * c s) -
        (P.q k s * D.uVec ch k s * c s + P.q k s * D.uVec ch k s * c s) := by ring
    _ = 0 := by rw [hu, hq, char2_add_self, mul_zero, mul_zero, add_zero, sub_zero]


private lemma six_independent (P : PolarData D ch) {i j k : Fin ch.n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x y z a b c : D.Zsub ch)
    (he : D.uVec ch i * (D.uVec ch j * x.val) + D.uVec ch j * (D.uVec ch k * y.val) +
      D.uVec ch k * (D.uVec ch i * z.val) + D.uVec ch i * (D.uVec ch i * a.val) +
      D.uVec ch j * (D.uVec ch j * b.val) + D.uVec ch k * (D.uVec ch k * c.val) = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have halt : P.alt i j x + P.alt j k y + P.alt k i z = 0 := by
    funext s
    by_cases hs : P.Flat s
    · simp only [Pi.add_apply, P.flat_alt hs, add_zero, Pi.zero_apply]
    have h := congrFun (congrArg P.L he) s
    simpa only [map_add, map_zero, Pi.add_apply, P.first_at hs i j x.2, P.first_at hs j k y.2,
      P.first_at hs k i z.2, P.first_at hs i i a.2, P.first_at hs j j b.2, P.first_at hs k k c.2,
      P.alt_diag, Pi.zero_apply, add_zero] using h
  have hx := P.offdiag hij hik hjk x.2 y.2 z.2 halt
  have hy := P.offdiag hjk hij.symm hik.symm y.2 z.2 x.2 (by rw [← halt]; abel)
  have hz := P.offdiag hik.symm hjk.symm hij z.2 x.2 y.2 (by rw [← halt]; abel)
  rw [hx, hy, hz] at he
  simp only [mul_zero, zero_add] at he
  refine ⟨Subtype.ext hx, Subtype.ext hy, Subtype.ext hz, Subtype.ext (P.diagonal hij hik hjk
    a.2 b.2 c.2 he), ?_, ?_⟩
  · exact Subtype.ext (P.diagonal hjk hij.symm hik.symm b.2 c.2 a.2 (by rw [← he]; abel))
  · exact Subtype.ext (P.diagonal hik.symm hjk.symm hij c.2 a.2 b.2 (by rw [← he]; abel))

private lemma six_bound (P : PolarData D ch) (hn : ch.n = 3) :
    6 * finrank F (D.Zsub ch) ≤ finrank F (D.UVsub ch) := by
  let i : Fin ch.n := ⟨0, by omega⟩
  let j : Fin ch.n := ⟨1, by omega⟩
  let k : Fin ch.n := ⟨2, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have hik : i ≠ k := by intro h; have := congrArg Fin.val h; simp [i,k] at this
  have hjk : j ≠ k := by intro h; have := congrArg Fin.val h; simp [j,k] at this
  let term (l r : Fin ch.n) (d : Fin 6) : (Fin 6 → D.Zsub ch) →ₗ[F] D.UVsub ch :=
    { toFun := fun v => ⟨D.uVec ch l * (D.uVec ch r * (v d).val),
        D.mul_mem_UVsub ch (Submodule.subset_span ⟨l, rfl⟩) (P.hz r _ (v d).2)⟩
      map_add' := fun _ _ => Subtype.ext (by simp only [Pi.add_apply, Submodule.coe_add, mul_add])
      map_smul' := fun _ _ => Subtype.ext (by
        simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, mul_smul_comm]) }
  let f := term i j 0 + term j k 1 + term k i 2 + term i i 3 + term j j 4 + term k k 5
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := P.six_independent hij hik hjk
      (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (congrArg Subtype.val (LinearMap.mem_ker.mp hv))
    funext d; fin_cases d <;> assumption
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rwa [Module.finrank_pi_fintype F, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h

end PolarData

/-- Equality in the binary transfer budget forces the six products of
three rows with the conductor to be independent. -/
theorem binary_polarization (b : BinaryPencil tr) (fr : Frame D ch)
    (hn : ch.n = 3) (heq : finrank F (D.DNsub ch) = finrank F (D.ENsub ch))
    (he : finrank F (D.ENsub ch) = finrank F (D.UVsub ch)) :
    6 * finrank F (D.Zsub ch) ≤ finrank F (D.UVsub ch) := by
  obtain ⟨P⟩ := extract_polar b fr heq he
  exact P.six_bound hn

end Binary

/-! ### Section 8. The integer relaxation and the exclusion rule -/

section Relaxation
variable {D : MPDecomp F T} {ch : Chart F T}

/-- Make the first pair generic while keeping the whole change of basis invertible. -/
private lemma generic_frame [Infinite F] (D : MPDecomp F T) (ch : Chart F T) :
    ∃ fr : Frame D ch, finrank F (LinearMap.range (fr.Fmap ⟨0, by have := ch.hn; omega⟩)) =
      D.rhoMax ch := by
  let i : Fin ch.n := ⟨0, by have := ch.hn; omega⟩
  let j : Fin ch.n := ⟨1, by have := ch.hn; omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  let e : Fin ch.n ⊕ Fin ch.n → Fin ch.n × Fin ch.n :=
    Sum.elim (fun l => (i,l)) (fun l => (j,l))
  have he : Function.Injective e := by
    rintro (a|a) (b|b) <;> simp [e, hij, hij.symm]
  let X : Matrix (Fin ch.n) (Fin ch.n) (MvPolynomial (Fin ch.n × Fin ch.n) F) :=
    fun r l => MvPolynomial.X (r,l)
  let mat (x : Fin ch.n × Fin ch.n → F) : Matrix (Fin ch.n) (Fin ch.n) F := fun r l => x (r,l)
  have heval (x) : MvPolynomial.eval x X.det = (mat x).det := by
    rw [RingHom.map_det]; congr 1
    ext r l
    change MvPolynomial.eval x (MvPolynomial.X (r,l)) = x (r,l)
    rw [MvPolynomial.eval_X]
  have hX : X.det ≠ 0 := by
    intro h
    let x := fun p : Fin ch.n × Fin ch.n => (1 : Matrix (Fin ch.n) (Fin ch.n) F) p.1 p.2
    have H := heval x
    rw [h, map_zero, show mat x = 1 from rfl, Matrix.det_one] at H
    exact zero_ne_one H
  obtain ⟨p, hp, hnz⟩ := D.zariskiOpen_rhoMax ch
  have hp' : MvPolynomial.rename e p ≠ 0 := by
    intro h; exact hp (MvPolynomial.rename_injective e he (h.trans (map_zero _).symm))
  obtain ⟨x, hx⟩ := mvPoly_exists_eval_ne_zero_fintype _ (mul_ne_zero hp' hX)
  rw [map_mul, MvPolynomial.eval_rename, heval] at hx
  obtain ⟨hL, hρ⟩ := hnz (x ∘ e) (left_ne_zero_of_mul hx)
  have hunit := (Matrix.isUnit_iff_isUnit_det (mat x)).mpr
    (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hx))
  let fr : Frame D ch := ⟨mat x, hunit, hL⟩
  exact ⟨fr, fr.pivot_rank _ hρ⟩

/-- Auxiliary vertical rank used by the three-map test. -/
def Star (m q p ρ z : ℕ) : Prop :=
  ∃ τ : ℕ, τ ≤ ρ ∧ q - ρ ≤ 2 * τ ∧ min 3 z ≤ ρ - τ ∧
    2 * ρ + τ + (m - ρ - z + 1) / 2 ≤ p ∧
    (0 < z → (if z = 1 then 3 else 5) + z + τ ≤ m + 2 * (2 * τ - (q - ρ))) ∧
    (0 < z → 2 * τ = q - ρ →
      max 3 (9 + z - m) ≤ ρ ∧ q + 2 * max 3 (9 + z - m) ≤ 3 * ρ)

private lemma pick_frame [Infinite F] (D : MPDecomp F T) (ch : Chart F T) :
    ∃ fr : Frame D ch,
      finrank F (LinearMap.range (fr.Fmap ⟨0, by have := ch.hn; omega⟩)) = D.rhoMax ch ∧
      (ch.n = 4 → ch.defect = 0 →
        Star ch.m (finrank F (D.UVsub ch) - ch.m) (finrank F (LinearMap.range (skewMap fr.Fmap)))
          (D.rhoMax ch) (finrank F (D.Zsub ch))) := by
  by_cases h : ch.n = 4 ∧ ch.defect = 0
  · obtain ⟨fr, τ, σ, hp, ht, hq, hz, hl, hs, hu, hc⟩ := D.star_three_maps ch h.1 h.2
    refine ⟨fr, hp, fun _ _ => ⟨τ, ht, hq, hz, by omega, hu, ?_⟩⟩
    intro hpos ha
    rw [show 9 + finrank F (D.Zsub ch) = 10 + finrank F (D.Zsub ch) - 1 by omega]
    exact hc hpos ha
  obtain ⟨fr, hp⟩ := generic_frame D ch
  exact ⟨fr, hp, fun hn hd => (h ⟨hn,hd⟩).elim⟩


def pivotCost (k q ρ : ℕ) : ℕ :=
  (k - 1) * ρ + ((k - 2) * (q - ρ) + 1) / 2

omit [Algebra K F] in
private lemma pivot_bounds {J E : Type} [AddCommGroup J] [Module F J]
    [AddCommGroup E] [Module F E] [FiniteDimensional F J] [FiniteDimensional F E]
    {k : ℕ} (hk : 2 ≤ k) (f : Fin k → J →ₗ[F] E) :
    let q := finrank F (⨆ i, LinearMap.range (f i) : Submodule F E)
    let ρ := finrank F (LinearMap.range (f ⟨0, by omega⟩))
    let p := finrank F (LinearMap.range (skewMap f))
    let z := finrank F (⨅ i, LinearMap.ker (f i) : Submodule F J)
    pivotCost k q ρ ≤ p ∧ ρ + z ≤ finrank F J ∧
      finrank F J ≤ ρ + z + (k - 1) * (p - pivotCost k q ρ) := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k-2, by omega⟩
  intro q ρ p z
  let σ := finrank F (⨆ j : Fin (l+1),
    (LinearMap.ker (f 0)).map (f j.succ) : Submodule F E)
  obtain ⟨h, hz, hm⟩ := skewMap_general_bounds f
  change (l+1) * ρ + σ + (l * (q-ρ) + 1) / 2 ≤ p at h
  have hc : pivotCost (l+2) q ρ + σ ≤ p := by
    change (l+1) * ρ + (l * (q-ρ) + 1) / 2 + σ ≤ p
    omega
  exact ⟨by omega, hz, hm.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (l+1)
    (show σ ≤ p - pivotCost (l+2) q ρ by omega)) _)⟩

/-- All bounds on the displacement maps, with the slack variable eliminated. -/
structure Skew (k m h G ell w q ρ p z : ℕ) : Prop where
  qRange : k ≤ q ∧ q ≤ min (k*m) h
  rhoRange : min k m ≤ ρ ∧ ρ ≤ min m q
  upper : p ≤ min (k*q) (k*(k-1)/2*m)
  jet : G + w*p ≤ ell + q + w*(k*h)
  lower : 2 ≤ k → pivotCost k q ρ ≤ p ∧ ρ + z ≤ m ∧
    m ≤ ρ + z + (k-1) * (p - pivotCost k q ρ)
  one : k = 1 → q = ρ ∧ z + ρ = m
  two : k = 2 → p + z = m ∧ p ≤ min m (2*q) ∧ q + min 2 z ≤ 2*p

private lemma skew_bounds [Infinite F] (fr : Frame D ch)
    (hp : finrank F (LinearMap.range (fr.Fmap ⟨0, by have := ch.hn; omega⟩)) = D.rhoMax ch)
    {r : ℕ} (hr : D.s.card ≤ r) :
    Skew (ch.n-1) ch.m (r-ch.d-ch.m) ch.G ch.ell ch.w
      (finrank F (D.UVsub ch)-ch.m) (D.rhoMax ch)
      (finrank F (LinearMap.range (skewMap fr.Fmap))) (finrank F (D.Zsub ch)) := by
  have hn := ch.hn
  have hquot := fr.finrank_Dquot_le
  have hh : finrank F fr.Dquot ≤ r-ch.d-ch.m := by omega
  have hq : finrank F (⨆ i, LinearMap.range (fr.Fmap i) : Submodule F fr.Dquot) =
      finrank F (D.UVsub ch) - ch.m := by have := fr.finrank_sup_range_Fmap; omega
  refine ⟨⟨fr.q_bounds.1, fr.q_bounds.2.trans (min_le_min le_rfl hh)⟩, D.rhoMax_bounds ch,
    ?_, fr.jet_bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)) _),
    ?_, ?_, ?_⟩
  · have h := skewMap_rank_le fr.Fmap
    rwa [hq, fr.finrank_Jsub] at h
  · intro hk
    have h := pivot_bounds hk fr.Fmap
    dsimp only at h
    rwa [hq, hp, ← finrank_Zsub_eq_ker_Fmap fr, fr.finrank_Jsub] at h
  · intro hk
    have h := fr.k1_specialization (by omega)
    dsimp only at h
    rwa [hp, ← finrank_Zsub_eq_ker_Fmap fr] at h
  · intro hk
    have h := fr.k2_specialization (by omega)
    dsimp only at h
    rwa [← finrank_Zsub_eq_ker_Fmap fr] at h


def requiredGrowth (n z : ℕ) := if z = 1 then n - 1 else 2 * (n - 1) - 1

private lemma conductor_growth (D : MPDecomp F T) (ch : Chart F T)
    (hd : ch.defect = 0) (hz : 0 < finrank F (D.Zsub ch)) :
    finrank F (D.Zsub ch) + requiredGrowth ch.n (finrank F (D.Zsub ch)) ≤
      finrank F (D.UZsub ch) := by
  have hn := ch.hn
  unfold requiredGrowth
  split
  · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show D.Zsub ch ≠ ⊥ by intro h; rw [h, finrank_bot] at hz; omega)
    let f : D.Usub ch →ₗ[F] D.UZsub ch :=
      { toFun := fun u => ⟨u.val * x, D.mul_mem_UZsub ch u.2 hx⟩
        map_add' := fun _ _ => Subtype.ext (add_mul _ _ _)
        map_smul' := fun _ _ => Subtype.ext (smul_mul_assoc _ _ _) }
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      apply Subtype.ext
      by_contra h
      exact D.mul_ne_zero_of_mem_U_Z ch u.2 h hx hx0 (congrArg Subtype.val (LinearMap.mem_ker.mp hu))
    have h := LinearMap.finrank_le_finrank_of_injective hf
    rw [D.finrank_Usub] at h
    omega
  · have h := D.conductor_subspace_pair_bound ch hd (D.Zsub ch) le_rfl (by omega)
    change finrank F (D.Zsub ch) + 2 * ch.n ≤ finrank F (D.UZsub ch) + 3 at h
    omega

private lemma conductor_growth_le (D : MPDecomp F T) (ch : Chart F T)
    (hd : ch.defect = 0) (hz : 0 < finrank F (D.Zsub ch)) :
    finrank F (D.Zsub ch) + requiredGrowth ch.n (finrank F (D.Zsub ch)) ≤ ch.m := by
  exact (D.conductor_growth ch hd hz).trans ((Submodule.finrank_mono (D.UZsub_le_Vproj ch)).trans
    ((Submodule.finrank_map_le _ _).trans_eq (D.finrank_Vsub ch)))


/-- A recursive child can select annihilating rows, retain independent
columns and compact the output by a linear map. A shared proof may be
reused on every plane with the same resulting tensor. -/
structure Child (ch : Chart F T) (P : Submodule K (Fin ch.n → K)) (lower : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  rows : Fin a → ↥(orthA (planeSubspace ch P))
  columns : Fin b → B
  projectOut : Vec C →ₗ[K] Vec (Fin c)
  positive : 0 < lower
  exclusion : Exclusion (fun i j => projectOut
    (restrictA T (planeSubspace ch P) (rows i) (columns j))) (lower - 1)

lemma Child.bound {P : Submodule K (Fin ch.n → K)} {lower : ℕ}
    (child : Child ch P lower) (m : ℕ) (fits : Fits (restrictA T (planeSubspace ch P)) m) :
    lower ≤ m := by
  by_contra h
  obtain ⟨s, p, hs, he⟩ := fits
  apply child.exclusion
  refine ⟨s, fun i => ⟨(p i).x ∘ child.rows, (p i).y ∘ child.columns, child.projectOut (p i).z⟩,
    by omega, ?_⟩
  funext a b c
  rw [he]
  have e : expand s p (child.rows a) (child.columns b) =
      ∑ i ∈ s, ((p i).x (child.rows a) * (p i).y (child.columns b)) • (p i).z := by
    funext j; simp [expand]
  rw [e, map_sum]
  simp [expand]

/-- Row-group floor and a checked bound for every binary j-plane. -/
structure Children (ch : Chart F T) where
  j : ℕ
  hj : j < ch.n
  L : ℕ
  coef : Fin L → Fin ch.n → Vec A
  spanA : Submodule.span K (Set.range fun p : Fin L × Fin ch.n => coef p.1 p.2) = ⊤
  rows : RowGroups T coef
  lower : Submodule K (Fin ch.n → K) → ℕ
  child : ∀ P : Submodule K (Fin ch.n → K), finrank K P = j → Nonempty (Child ch P (lower P))

namespace Children

def loss (a : Children ch) (r : ℕ) : ℕ :=
  if ∀ P : Submodule K (Fin ch.n → K), finrank K P = a.j →
    r + 1 < a.lower P + finrank K (Hsub T (planeSubspace ch P)) + a.L then a.j else 0

def points (a : Children ch) (r ν : ℕ) : Option ℕ :=
  if a.j = 1 then some (∑ P ∈ (Finset.univ.filter fun P : Submodule K (Fin ch.n → K) =>
    finrank K P = 1), (r - a.lower P - finrank K (Hsub T (planeSubspace ch P))) / ν)
  else none

private lemma bound (a : Children ch) (P : Submodule K (Fin ch.n → K)) (hp : finrank K P = a.j) :
    ∀ m, Fits (restrictA T (planeSubspace ch P)) m → a.lower P ≤ m := by
  obtain ⟨c⟩ := a.child P hp
  exact c.bound

private lemma growth (a : Children ch) (tr : TransferData F T ch) (fr : Frame D ch)
    {r : ℕ} (hr : D.s.card ≤ r) (hf : 0 < finrank F (D.DNsub ch))
    (hfe : finrank F (D.DNsub ch) ≤ finrank F (D.ENsub ch)) :
    finrank F (D.DNsub ch) + a.loss r ≤ finrank F (D.ENsub ch) := by
  unfold loss
  split
  next hl =>
    apply D.binary_plane_growth ch tr fr a.j a.L a.hj
      (rankFloor_of_rowGroups T tr.hConcC ch.n a.L a.coef a.spanA a.rows) _ hf
    intro P hp
    exact ⟨a.lower P, a.bound P hp, (Nat.add_le_add_right hr 1).trans_lt (hl P hp)⟩
  next => exact hfe

private lemma capacity (a : Children ch) (tr : TransferData F T ch) (fr : Frame D ch)
    {r pts : ℕ} (hr : D.s.card ≤ r)
    (hfe : finrank F (D.DNsub ch) = finrank F (D.ENsub ch))
    (hp : a.points r tr.ν = some pts) :
    finrank F (D.DNsub ch) ≤ pts := by
  unfold points at hp
  split at hp
  next hj =>
    injection hp with he
    rw [← he]
    refine (D.point_capacity ch tr fr hfe a.lower (fun P h => a.bound P (h.trans hj.symm))).trans ?_
    exact Finset.sum_le_sum fun P _ => Nat.div_le_div_right (by omega)
  next => contradiction

end Children

/-- Optional tests on the same transfer family. -/
structure Transfers (ch : Chart F T) where
  tr : TransferData F T ch
  children : Option (Children ch)
  binary : Bool
  pencil : binary = true → tr.ν = 1 ∧ tr.width = ch.m ∧ Nonempty (BinaryPencil tr)

namespace Transfers

def loss (s : Transfers ch) (r : ℕ) : ℕ :=
  match s.children with
  | none => 0
  | some a => a.loss r

def points (s : Transfers ch) (r : ℕ) : Option ℕ :=
  if ch.d = ch.n * s.tr.width ∧ Fintype.card B = (s.tr.ν + 1) * s.tr.width then
    match s.children with
    | none => none
    | some a => a.points r s.tr.ν
  else none

/-- Bounds computed by the verifier, with natural subtraction for the
nonnegative part of the transfer deficit. -/
def fMin (n m d r p : ℕ) := d + p - (n-1) * (r-d-m)
def eMax (n m d q ν width : ℕ) := min d ((m + q + n * width - d) / ν)
def effective (f loss : ℕ) := if f = 0 then 0 else f + loss

structure Budget (n m d defect q z ν width loss f e : ℕ) (pts : Option ℕ)
    (binary : Bool) : Prop where
  room : d ≤ m + q + n * width
  fit : f ≤ e
  growth : effective f loss ≤ e
  count : f = e → ∀ b, pts = some b → f ≤ b
  widthTest : defect = 0 → 0 < z → d = n * width → m + width = (ν+1) * width →
    width + 1 < effective f loss → ν * (width-2) < z →
    z + requiredGrowth n z ≤ ν * (width-1)
  polarization : binary = true → n = 3 → f = m + q → 6*z ≤ m + q

def Feasible (s : Transfers ch) (r q p z : ℕ) : Prop :=
  Budget ch.n ch.m ch.d ch.defect q z s.tr.ν s.tr.width (s.loss r)
    (fMin ch.n ch.m ch.d r p) (eMax ch.n ch.m ch.d q s.tr.ν s.tr.width)
    (s.points r) s.binary

private lemma effective_le (s : Transfers ch) (fr : Frame D ch)
    {r f : ℕ} (hr : D.s.card ≤ r) (hf : f ≤ finrank F (D.DNsub ch))
    (hfe : finrank F (D.DNsub ch) ≤ finrank F (D.ENsub ch)) :
    effective f (s.loss r) ≤ finrank F (D.ENsub ch) := by
  unfold effective
  split
  · exact Nat.zero_le _
  next h =>
    unfold loss
    cases s.children with
    | none => exact hf.trans hfe
    | some a =>
      exact (Nat.add_le_add_right hf (a.loss r)).trans (a.growth s.tr fr hr (by omega) hfe)

private lemma capacity (s : Transfers ch) (fr : Frame D ch)
    {r pts : ℕ} (hr : D.s.card ≤ r)
    (hfe : finrank F (D.DNsub ch) = finrank F (D.ENsub ch))
    (hp : s.points r = some pts) :
    finrank F (D.DNsub ch) ≤ pts := by
  unfold points at hp
  split at hp
  next =>
    split at hp
    · contradiction
    next a _ => exact a.capacity s.tr fr hr hfe hp
  next => contradiction

private lemma feasible (s : Transfers ch) (fr : Frame D ch)
    {r : ℕ} (hr : D.s.card ≤ r) :
    s.Feasible r (finrank F (D.UVsub ch)-ch.m) (finrank F (LinearMap.range (skewMap fr.Fmap)))
      (finrank F (D.Zsub ch)) := by
  let q := finrank F (D.UVsub ch) - ch.m
  let p := finrank F (LinearMap.range (skewMap fr.Fmap))
  let f := fMin ch.n ch.m ch.d r p
  let e := eMax ch.n ch.m ch.d q s.tr.ν s.tr.width
  have huv : finrank F (D.UVsub ch) = ch.m + q := by
    have := fr.finrank_sup_range_Fmap; unfold q; omega
  obtain ⟨hl, hfe, hcap, hroom⟩ := D.transfer_budget ch s.tr fr
  rw [huv] at hroom
  have hf : f ≤ finrank F (D.DNsub ch) := by
    have h := fr.finrank_Dquot_le
    have h' := Nat.mul_le_mul_left (ch.n-1) (show finrank F fr.Dquot ≤ r-ch.d-ch.m by omega)
    change ch.d + p ≤ finrank F (D.DNsub ch) + (ch.n-1) * finrank F fr.Dquot at hl
    unfold f fMin; omega
  have he : finrank F (D.ENsub ch) ≤ e := by
    refine le_min hcap ((Nat.le_div_iff_mul_le s.tr.hν).mpr ?_)
    rw [mul_comm]; omega
  have heff := s.effective_le fr hr hf hfe
  refine ⟨by omega, hf.trans (hfe.trans he), heff.trans he, ?_, ?_, ?_⟩
  · intro hsame b hb
    change f = e at hsame
    exact hf.trans (s.capacity fr hr (by omega) hb)
  · intro hd hz hiso hb hwidth hz'
    exact (D.conductor_growth ch hd hz).trans (D.width_check ch s.tr hiso
      (s.tr.hwidth.symm.trans hb) (hwidth.trans_le heff) hz')
  · intro hbin hn hsat
    obtain ⟨hν, hw, ⟨b⟩⟩ := s.pencil hbin
    have hd : ch.d = ch.n * ch.m := s.tr.hd_eq.trans b.full
    have hmax : e ≤ ch.m + q := by
      unfold e eMax
      apply (min_le_right _ _).trans
      rw [hν, hw, hd, Nat.div_one]; omega
    change f = ch.m + q at hsat
    change 6 * finrank F (D.Zsub ch) ≤ ch.m + q
    rw [← huv]
    exact binary_polarization b fr hn (by omega) (by omega)

end Transfers

/-- The arithmetic tests on a candidate quadruple. The guard on the
gluing inequalities uses only the ordinary probes. -/
structure Feasible (ch : Chart F T) (checks : Option (Transfers ch))
    (r q ρ p z : ℕ) : Prop where
  base : ch.d + ch.m ≤ r
  skew : Skew (ch.n-1) ch.m (r-ch.d-ch.m) ch.G ch.ell ch.w q ρ p z
  rectangular : 3 ≤ ch.n → ch.n < ch.m → ρ = ch.n-1 → q = ch.n-1
  glue : 3 ≤ ch.n → ch.n < ch.m → ρ = ch.n-1 →
    0 < ch.w_ord → ch.defect + ch.w_ord < ch.m-1 → (ch.n-1)*(ch.n-2) ≤ 2*ch.defect
  square : 3 ≤ ch.n → ch.n = ch.m → ρ = ch.n-1 →
    0 < ch.w_ord → ch.defect + ch.w_ord < ch.m-1 → ch.n*(ch.n+1)/2 ≤ ch.m + q + ch.defect
  quadric : ch.defect = 0 → 0 < z → ch.n*(ch.n+1)/2 + z ≤ ch.m + q + 1
  growth : ch.defect = 0 → 0 < z → z + requiredGrowth ch.n z ≤ ch.m
  second : ch.defect = 0 → ch.n = 3 → 4 ≤ z → q + 3 ≤ 2*p
  star : ch.n = 4 → ch.defect = 0 → Star ch.m q p ρ z
  transfer : ∀ s, checks = some s → s.Feasible r q p z

theorem feasible [Infinite F] (D : MPDecomp F T) (ch : Chart F T)
    (checks : Option (Transfers ch)) {r : ℕ} (hr : D.s.card ≤ r) :
    ∃ q ρ p z, Feasible ch checks r q ρ p z := by
  obtain ⟨fr, hp, hstar⟩ := pick_frame D ch
  let q := finrank F (D.UVsub ch) - ch.m
  have huv : finrank F (D.UVsub ch) = ch.m + q := by
    have := fr.finrank_sup_range_Fmap; unfold q; omega
  have hquot := fr.finrank_Dquot_le
  refine ⟨q, D.rhoMax ch, finrank F (LinearMap.range (skewMap fr.Fmap)), finrank F (D.Zsub ch),
    by omega, skew_bounds fr hp hr, ?_, ?_, ?_, ?_, D.conductor_growth_le ch,
    fun hd hn hz => second_conductor_test fr hn hd hz, hstar, fun s _ => s.feasible fr hr⟩
  · intro hn hm hρ
    have := (D.rectangular_gluing ch hn hm.le hρ).1 hm
    omega
  · intro hn hm hρ hw hd
    exact ((D.rectangular_gluing ch hn hm.le hρ).2.1 hm hw hd).2
  · intro hn hm hρ hw hd
    rw [← huv]
    exact ((D.rectangular_gluing ch hn hm.le hρ).2.2 hm hw hd).2
  · intro hd hz
    have h := D.conductor_quadric_bound ch hz
    have hle := Submodule.finrank_mono (D.U2Zsub_le_UVsub ch)
    omega

end Relaxation
end WithChart
end MPDecomp

open MPDecomp
variable [Algebra K F] {T : TensorF2 A B C} {r : ℕ}

/-- An empty feasible region certifies exclusion. All four indices are
bounded by the skew, jet and conductor inequalities. -/
def Closed (ch : Chart F T) (checks : Option (Transfers ch)) (cap : ℕ) : Prop :=
  ∀ q ρ p z, ¬ Feasible ch checks cap q ρ p z

theorem sound_general [Infinite F] (ch : Chart F T) (checks : Option (Transfers ch))
    (closed : Closed ch checks r) : Exclusion T r := by
  intro fits
  obtain ⟨s, p, hr, he, hnz⟩ := fits_nonzero_terms fits
  let D : MPDecomp F T := ⟨s, p, he, hnz⟩
  obtain ⟨q, ρ, p', z, hf⟩ := D.feasible ch checks hr
  exact closed q ρ p' z hf

/-- Semantic certificate for one orientation of opcode 42. The chart
records the verified jet and rank tests over the rational function field.
Transfers optionally carry exclusions for the binary restrictions. -/
structure Evidence (T : TensorF2 A B C) (cap : ℕ) where
  v : ℕ
  positive : 0 < v
  chart : Chart (RatF v) T
  transfers : Option (Transfers chart)
  closed : Closed chart transfers cap

theorem sound (e : Evidence T r) : Exclusion T r := by
  let _ : NeZero e.v := ⟨e.positive.ne'⟩
  exact sound_general e.chart e.transfers e.closed

end ChartAndDecomp
end Sudriter.MovingProducts
