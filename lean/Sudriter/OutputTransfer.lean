module
public import Sudriter.Rules.Quotient
public import Sudriter.Rules.Concision
public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
Certified Output-Transfer, Coupled Substitution, and Three-Mask Binary Support Obstruction
(`OutputTransfer`, SDT v2 Opcode 39 — Astra Rule B + C).

Works over an abstract extension field `F` with `[Field F] [CharP F 2]`, so soundness holds
universally for every irreducible polynomial `f ∈ F₂[t]` without concrete `AdjoinRoot` friction.

- **Part B (`Transfer` + `CoupledSubstitution`)**:
  - Conductor spaces `D = (N : M)`, `E = M D`, `Z = (J : M)` with dimension bounds
    (`k = 2: 2c + y ≤ r + d`; `k = 3: 3(c + y) ≤ 2r + d + z`).
  - Small Growth Lemma and binary injectivity (`z ≤ y - 2`).
  - Simultaneous linear transfers `F_ℓ` giving `c + n * e ≤ r`.
  - Coupled substitution at equality (`d = e`): `b_G(δ_G) ≤ t_G`, `t_G + L_G + s_G ≤ r + δ_G`,
    and `d ≤ ∑_G max δ_G`.
- **Part C (`ThreeMaskObstruction`, C1–C4)**:
  - C1: Reciprocity identities, Pair Obstruction (`2c + 3 ≤ r`), and Dimension Conclusion
    (`d ≥ 3, e - d ≤ 1`, covering all 4 cases including char-2 cross-product `[k]_×`).
  - C2: Finite support premises + Two-Space Capacity Lemma (`b + 4` on every binary 3-subspace).
  - C3: Growth-1 impossibility (`e ≠ d + 1`) under C2 premises.
  - C4: Stationarity (`e = d`), `d = 3` exclusion, and `d ≥ 4` 16-assignment rectangle check
    with disjoint radius-1 Hamming ball rejection (`r < 12 ∨ (r - 12 + 1) * 2^{D₀} > 2^{r - 12}`).
-/

noncomputable section
namespace Sudriter.OutputTransfer
open Finset Module Submodule
open scoped Classical Matrix

/-! ### Section 1: Characteristic 2 Field Arithmetic, Orthogonality, and Binary Base Change -/

/-- Canonical ring homomorphism `F₂ = ZMod 2 →+* F` into any field of characteristic 2. -/
def f2Hom (F : Type) [Field F] [CharP F 2] : K →+* F :=
  ZMod.castHom (dvd_refl 2) F

lemma f2Hom_zero (F : Type) [Field F] [CharP F 2] : f2Hom F 0 = 0 := map_zero _
lemma f2Hom_one (F : Type) [Field F] [CharP F 2] : f2Hom F 1 = 1 := map_one _

lemma f2Hom_injective (F : Type) [Field F] [CharP F 2] : Function.Injective (f2Hom F) :=
  RingHom.injective (f2Hom F)

lemma f2Hom_eq_zero_iff (F : Type) [Field F] [CharP F 2] {x : K} :
    f2Hom F x = 0 ↔ x = 0 := by
  constructor
  · intro h; exact f2Hom_injective F (by simpa using h)
  · rintro rfl; exact map_zero _

/-- Lift a binary vector `v : A → K` to `A → F`. -/
def liftVec (F : Type) [Field F] [CharP F 2] {A : Type} (v : Vec A) : A → F :=
  fun a => f2Hom F (v a)

lemma liftVec_zero (F : Type) [Field F] [CharP F 2] {A : Type} :
    liftVec F (0 : Vec A) = 0 := by
  funext a; simp [liftVec]

lemma liftVec_add (F : Type) [Field F] [CharP F 2] {A : Type} (u v : Vec A) :
    liftVec F (u + v) = liftVec F u + liftVec F v := by
  funext a; simp [liftVec, map_add]

lemma liftVec_smul (F : Type) [Field F] [CharP F 2] {A : Type} (c : K) (v : Vec A) :
    liftVec F (c • v) = f2Hom F c • liftVec F v := by
  funext a; simp [liftVec, map_mul]

lemma liftVec_injective (F : Type) [Field F] [CharP F 2] {A : Type} :
    Function.Injective (liftVec F (A := A)) := by
  intro u v h
  funext a
  exact f2Hom_injective F (congrFun h a)

/-- Standard dot product over any field `E`. -/
def dotE {E ι : Type} [Field E] [Fintype ι] (u v : ι → E) : E :=
  ∑ i, u i * v i

lemma dotE_comm {E ι : Type} [Field E] [Fintype ι] (u v : ι → E) :
    dotE u v = dotE v u := by
  simp only [dotE, mul_comm]

lemma dotE_add_left {E ι : Type} [Field E] [Fintype ι] (u₁ u₂ v : ι → E) :
    dotE (u₁ + u₂) v = dotE u₁ v + dotE u₂ v := by
  simp only [dotE, Pi.add_apply, add_mul, sum_add_distrib]

lemma dotE_add_right {E ι : Type} [Field E] [Fintype ι] (u v₁ v₂ : ι → E) :
    dotE u (v₁ + v₂) = dotE u v₁ + dotE u v₂ := by
  simp only [dotE, Pi.add_apply, mul_add, sum_add_distrib]

lemma dotE_smul_left {E ι : Type} [Field E] [Fintype ι] (c : E) (u v : ι → E) :
    dotE (c • u) v = c * dotE u v := by
  simp only [dotE, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

lemma dotE_smul_right {E ι : Type} [Field E] [Fintype ι] (c : E) (u v : ι → E) :
    dotE u (c • v) = c * dotE u v := by
  rw [dotE_comm, dotE_smul_left, dotE_comm]

lemma dotE_zero_left {E ι : Type} [Field E] [Fintype ι] (v : ι → E) : dotE 0 v = 0 := by
  simp [dotE]

lemma dotE_zero_right {E ι : Type} [Field E] [Fintype ι] (u : ι → E) : dotE u 0 = 0 := by
  simp [dotE]

lemma dotE_liftVec (F : Type) [Field F] [CharP F 2] {ι : Type} [Fintype ι]
    (u v : Vec ι) : dotE (liftVec F u) (liftVec F v) = f2Hom F (dot u v) := by
  simp only [dotE, dot, liftVec, map_sum, map_mul]

/-- Orthogonal complement under `dotE` on `ι → E`. -/
def orthE {E ι : Type} [Field E] [Fintype ι] (S : Submodule E (ι → E)) : Submodule E (ι → E) where
  carrier := { y | ∀ x ∈ S, dotE x y = 0 }
  zero_mem' x _ := dotE_zero_right x
  add_mem' {y₁ y₂} hy₁ hy₂ x hx := by
    rw [dotE_add_right, hy₁ x hx, hy₂ x hx, add_zero]
  smul_mem' c y hy x hx := by
    rw [dotE_smul_right, hy x hx, mul_zero]

lemma mem_orthE {E ι : Type} [Field E] [Fintype ι] {S : Submodule E (ι → E)} {y : ι → E} :
    y ∈ orthE S ↔ ∀ x ∈ S, dotE x y = 0 := Iff.rfl

/-- Dimension formula for the standard dot-product annihilator: `dim S + dim S⊥ = |ι|`. -/
lemma finrank_add_finrank_orthE {E ι : Type} [Field E] [Fintype ι]
    (S : Submodule E (ι → E)) :
    finrank E S + finrank E (orthE S) = Fintype.card ι := by
  let ev : (ι → E) →ₗ[E] Module.Dual E S :=
    { toFun := fun y =>
        { toFun := fun x => dotE x.1 y
          map_add' := fun x₁ x₂ => dotE_add_left x₁.1 x₂.1 y
          map_smul' := fun c x => by simp [dotE_smul_left] }
      map_add' := fun y₁ y₂ => by ext x; exact dotE_add_right x.1 y₁ y₂
      map_smul' := fun c y => by ext x; simp [dotE_smul_right] }
  have hker : LinearMap.ker ev = orthE S := by
    ext y
    simp only [LinearMap.mem_ker, mem_orthE]
    constructor
    · intro h x hx
      have := congrArg (fun f : Module.Dual E S => f ⟨x, hx⟩) h
      simpa [ev] using this
    · intro h
      ext ⟨x, hx⟩
      exact h x hx
  have hsurj : Function.Surjective ev := by
    intro f
    obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
    let g : (ι → E) →ₗ[E] E := f.comp (S.projectionOnto S' hS')
    refine ⟨fun i => g (Pi.single i 1), ?_⟩
    ext ⟨x, hx⟩
    change dotE x (fun i => g (Pi.single i 1)) = f ⟨x, hx⟩
    have hx_sum : x = ∑ i : ι, x i • Pi.single i (1 : E) := by
      funext j
      simp [Pi.single_apply]
    calc
      dotE x (fun i => g (Pi.single i 1))
          = ∑ i : ι, x i * g (Pi.single i 1) := rfl
      _ = g (∑ i : ι, x i • Pi.single i 1) := by
            rw [map_sum]
            apply sum_congr rfl
            intro i _
            rw [map_smul, smul_eq_mul]
      _ = g x := by rw [← hx_sum]
      _ = f ⟨x, hx⟩ := by
            change f (S.projectionOnto S' hS' x) = f ⟨x, hx⟩
            rw [Submodule.projectionOnto_apply_left hS' ⟨x, hx⟩]
  have hrn := ev.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
    Module.finrank_fintype_fun_eq_card E, Subspace.dual_finrank_eq] at hrn
  exact hrn

lemma orthE_orthE {E ι : Type} [Field E] [Fintype ι] (S : Submodule E (ι → E)) :
    orthE (orthE S) = S := by
  have hle : S ≤ orthE (orthE S) := fun x hx y hy => by
    rw [dotE_comm]; exact hy x hx
  have h1 := finrank_add_finrank_orthE S
  have h2 := finrank_add_finrank_orthE (orthE S)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

lemma finrank_add_le_of_orthE {E ι : Type} [Field E] [Fintype ι]
    {S T : Submodule E (ι → E)} (h : ∀ x ∈ S, ∀ y ∈ T, dotE x y = 0) :
    finrank E S + finrank E T ≤ Fintype.card ι := by
  have hle : T ≤ orthE S := fun y hy x hx => h x hx y hy
  have hdim := finrank_add_finrank_orthE S
  have hmono := Submodule.finrank_mono hle
  omega

lemma eq_zero_of_forall_dotE_eq_zero {E ι : Type} [Field E] [Fintype ι]
    {v : ι → E} (h : ∀ u : ι → E, dotE u v = 0) : v = 0 := by
  funext i
  have hi := h (Pi.single i 1)
  simpa [dotE, Pi.single_apply] using hi

/-- Binary linear independence is preserved by lifting `ZMod 2` vectors into any char-2 field `F`. -/
lemma linearIndependent_liftVec (F : Type) [Field F] [CharP F 2]
    {ι κ : Type} [Fintype ι] [Fintype κ]
    {v : κ → Vec ι} (hv : LinearIndependent K v) :
    LinearIndependent F (fun j => liftVec F (v j)) := by
  -- Construct a linear left inverse `L : (ι → K) →ₗ[K] (κ → K)` to `Fintype.linearCombination K v`.
  let U : (κ → K) →ₗ[K] (ι → K) := Fintype.linearCombination K v
  have hU_inj : Function.Injective U := linearIndependent_iff_injective_fintypeLinearCombination.mp hv
  obtain ⟨L, hLU⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hU_inj)
  -- Represent `L` by its matrix `M : Matrix κ ι K`.
  let M : Matrix κ ι K := fun k i => L (Pi.single i 1) k
  have hML : ∀ x : ι → K, ∀ k : κ, L x k = ∑ i : ι, M k i * x i := by
    intro x k
    have hx : x = ∑ i : ι, x i • Pi.single i (1 : K) := by
      funext j; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum, Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hId : ∀ j k : κ, ∑ i : ι, M k i * v j i = if k = j then 1 else 0 := by
    intro j k
    have h1 := congrFun (congrArg (fun f : (κ → K) →ₗ[K] (κ → K) => f (Pi.single j 1)) hLU) k
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Pi.single_apply] at h1
    rw [hML] at h1
    have hUej : U (Pi.single j 1) = v j := by
      simp [U, Fintype.linearCombination_apply, Pi.single_apply]
    rw [hUej] at h1
    exact h1
  -- Lift `M` to `F` to obtain a left inverse to `Fintype.linearCombination F (liftVec F ∘ v)`.
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro c₁ c₂ hEq
  funext k
  have hdiff : ∑ j : κ, (c₁ j - c₂ j) • liftVec F (v j) = 0 := by
    have h1 := congrArg (fun w => w - Fintype.linearCombination F (fun j => liftVec F (v j)) c₂) hEq
    simp only [sub_self, Fintype.linearCombination_apply] at h1
    rw [← sum_sub_distrib] at h1
    convert h1 using 2 with j
    ext i
    simp [sub_mul]
  have h0 : ∑ i : ι, f2Hom F (M k i) * (∑ j : κ, (c₁ j - c₂ j) * f2Hom F (v j i)) = 0 := by
    apply sum_eq_zero
    intro i _
    have hi := congrFun hdiff i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftVec, Pi.zero_apply] at hi
    rw [hi, mul_zero]
  have hswap :
      (∑ i : ι, f2Hom F (M k i) * ∑ j : κ, (c₁ j - c₂ j) * f2Hom F (v j i)) =
      ∑ j : κ, (c₁ j - c₂ j) * f2Hom F (∑ i : ι, M k i * v j i) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [map_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul]
    ring
  rw [hswap] at h0
  simp_rw [hId] at h0
  have hres : c₁ k - c₂ k = 0 := by
    rw [Finset.sum_eq_single k] at h0
    · simpa using h0
    · intro j _ hjk
      have hne : k ≠ j := hjk.symm
      simp [hne]
    · intro hk; exact (hk (mem_univ k)).elim
  exact sub_eq_zero.mp hres

/-- Binary descent for the kernel of a lifted binary matrix `M : Matrix I J K`:
    over any char-2 field `F`, `ker (M.map f2Hom)` is spanned by the lifted binary kernel
    and has the exact same dimension. -/
theorem ker_map_binary (F : Type) [Field F] [CharP F 2]
    {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J K) :
    LinearMap.ker (M.map (f2Hom F)).mulVecLin =
      Submodule.span F (liftVec F '' (LinearMap.ker M.mulVecLin : Set (Vec J))) ∧
    finrank F (LinearMap.ker (M.map (f2Hom F)).mulVecLin) =
      finrank K (LinearMap.ker M.mulVecLin) := by
  let MF := M.map (f2Hom F)
  let kerK := LinearMap.ker M.mulVecLin
  obtain ⟨compK, hcompl⟩ := Submodule.exists_isCompl kerK
  let bKer : Basis (Fin (finrank K kerK)) K kerK := Module.finBasis K kerK
  let bComp : Basis (Fin (finrank K compK)) K compK := Module.finBasis K compK
  -- Images of `bComp` under `M` are `K`-linearly independent.
  have hCompImg_li : LinearIndependent K (fun j => M.mulVec (bComp j).1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : (∑ j, c j • (bComp j).1) ∈ kerK := by
      rw [LinearMap.mem_ker]
      change M.mulVec (∑ j, c j • (bComp j).1) = 0
      rw [Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_smul]
      exact hc
    have hmemC : (∑ j, c j • (bComp j).1) ∈ compK :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bComp j).2
    have h0 : (∑ j, c j • (bComp j).1) = 0 :=
      Submodule.disjoint_def.mp hcompl.disjoint _ hmem hmemC
    have h0' : (∑ j, c j • bComp j) = 0 := Subtype.ext (by simpa using h0)
    exact Fintype.linearIndependent_iff.mp bComp.linearIndependent c h0'
  -- Combined basis `bAll : Fin (dim kerK) ⊕ Fin (dim compK) → Vec J` is `K`-linearly independent.
  let bAll : Fin (finrank K kerK) ⊕ Fin (finrank K compK) → Vec J :=
    Sum.elim (fun i => (bKer i).1) (fun j => (bComp j).1)
  have hbAll_li : LinearIndependent K bAll := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    have hsum1 : (∑ i, c (Sum.inl i) • (bKer i).1) ∈ kerK :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bKer i).2
    have hsum2 : (∑ j, c (Sum.inr j) • (bComp j).1) ∈ compK :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bComp j).2
    have hneg : (∑ i, c (Sum.inl i) • (bKer i).1) = -(∑ j, c (Sum.inr j) • (bComp j).1) :=
      eq_neg_of_add_eq_zero_left hc
    have hmem1 : (∑ i, c (Sum.inl i) • (bKer i).1) ∈ compK := by
      rw [hneg]; exact Submodule.neg_mem _ hsum2
    have h1z : (∑ i, c (Sum.inl i) • (bKer i).1) = 0 :=
      Submodule.disjoint_def.mp hcompl.disjoint _ hsum1 hmem1
    have h2z : (∑ j, c (Sum.inr j) • (bComp j).1) = 0 := by
      change (∑ i, c (Sum.inl i) • (bKer i).1) + (∑ j, c (Sum.inr j) • (bComp j).1) = 0 at hc
      rw [h1z, zero_add] at hc; exact hc
    intro x
    cases x with
    | inl i =>
      exact Fintype.linearIndependent_iff.mp bKer.linearIndependent (fun a => c (Sum.inl a))
        (Subtype.ext (by simpa using h1z)) i
    | inr j =>
      exact Fintype.linearIndependent_iff.mp bComp.linearIndependent (fun a => c (Sum.inr a))
        (Subtype.ext (by simpa using h2z)) j
  -- Lift `bAll` to an `F`-basis of `J → F`.
  have hbAll_F_li : LinearIndependent F (fun x => liftVec F (bAll x)) :=
    linearIndependent_liftVec F hbAll_li
  have hcard : Fintype.card (Fin (finrank K kerK) ⊕ Fin (finrank K compK)) = Fintype.card J := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq kerK compK
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card K] at hsup
    exact hsup.symm
  have hbAll_F_span : Submodule.span F (Set.range (fun x => liftVec F (bAll x))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hbAll_F_li, hcard, Module.finrank_fintype_fun_eq_card F]
  let bAllF : Basis (Fin (finrank K kerK) ⊕ Fin (finrank K compK)) F (J → F) :=
    Basis.mk hbAll_F_li hbAll_F_span.ge
  -- `MF` maps `liftVec F v` to `liftVec F (M.mulVec v)`.
  have hMF_lift : ∀ v : Vec J, MF.mulVec (liftVec F v) = liftVec F (M.mulVec v) := by
    intro v
    funext i
    simp only [MF, Matrix.mulVec, dotProduct, Matrix.map_apply, liftVec, map_sum, map_mul]
  -- Lifted images of `bComp` under `MF` are `F`-linearly independent.
  have hCompImg_F_li : LinearIndependent F (fun j => MF.mulVec (liftVec F (bComp j).1)) := by
    have h := linearIndependent_liftVec F hCompImg_li
    convert h using 1
    funext j
    exact hMF_lift (bComp j).1
  -- Show `ker MF.mulVecLin = span F (range (fun i => liftVec F (bKer i).1))`.
  have hker_eq_bKer : LinearMap.ker MF.mulVecLin =
      Submodule.span F (Set.range (fun i => liftVec F (bKer i).1)) := by
    apply le_antisymm
    · intro x hx
      let c := bAllF.repr x
      have hx_eq : x = ∑ a, c a • liftVec F (bAll a) := by
        simpa [c, bAllF] using (bAllF.sum_repr x).symm
      rw [hx_eq] at hx ⊢
      rw [Fintype.sum_sum_type] at hx ⊢
      have hMx : MF.mulVec (∑ i, c (Sum.inl i) • liftVec F (bKer i).1 +
          ∑ j, c (Sum.inr j) • liftVec F (bComp j).1) = 0 := hx
      rw [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum] at hMx
      have hkill : (∑ i, MF.mulVec (c (Sum.inl i) • liftVec F (bKer i).1)) = 0 := by
        apply sum_eq_zero
        intro i _
        rw [Matrix.mulVec_smul, hMF_lift]
        have hz : M.mulVec (bKer i).1 = 0 := (bKer i).2
        rw [hz, liftVec_zero, smul_zero]
      rw [hkill, zero_add] at hMx
      simp_rw [Matrix.mulVec_smul] at hMx
      have hc0 : ∀ j, c (Sum.inr j) = 0 :=
        Fintype.linearIndependent_iff.mp hCompImg_F_li (fun j => c (Sum.inr j)) hMx
      have h2zero : (∑ j, c (Sum.inr j) • liftVec F (bComp j).1) = 0 := by
        apply sum_eq_zero; intro j _; simp [hc0 j]
      change (∑ i, c (Sum.inl i) • liftVec F (bKer i).1) +
        (∑ j, c (Sum.inr j) • liftVec F (bComp j).1) ∈ _
      rw [h2zero, add_zero]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change MF.mulVec (liftVec F (bKer i).1) = 0
      rw [hMF_lift]
      have hz : M.mulVec (bKer i).1 = 0 := (bKer i).2
      rw [hz, liftVec_zero]
  have hker_sub : Submodule.span F (Set.range (fun i => liftVec F (bKer i).1)) ≤
      Submodule.span F (liftVec F '' (kerK : Set (Vec J))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨(bKer i).1, (bKer i).2, rfl⟩
  have hspan_le_ker : Submodule.span F (liftVec F '' (kerK : Set (Vec J))) ≤
      LinearMap.ker MF.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change MF.mulVec (liftVec F v) = 0
    have hv0 : M.mulVec v = 0 := LinearMap.mem_ker.mp hv
    rw [hMF_lift, hv0, liftVec_zero]
  have hEq : LinearMap.ker MF.mulVecLin =
      Submodule.span F (liftVec F '' (kerK : Set (Vec J))) :=
    le_antisymm (hker_eq_bKer.le.trans hker_sub) hspan_le_ker
  refine ⟨hEq, ?_⟩
  rw [hker_eq_bKer]
  have hbKer_F_li : LinearIndependent F (fun i => liftVec F (bKer i).1) :=
    hbAll_F_li.comp Sum.inl Sum.inl_injective
  rw [finrank_span_eq_card hbKer_F_li, Fintype.card_fin]

lemma binary_inj_iff (F : Type) [Field F] [CharP F 2]
    {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J K) :
    Function.Injective (M.map (f2Hom F)).mulVecLin ↔ Function.Injective M.mulVecLin := by
  have hdim := (ker_map_binary F M).2
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot,
    ← Submodule.finrank_eq_zero (R := F), ← Submodule.finrank_eq_zero (R := K), hdim]

/-- Output contraction matrix `T^h : A → B → K` for an output test `h : Vec C`. -/
def outMat {A B C : Type} [Fintype C] (T : TensorF2 A B C) (h : Vec C) : Matrix A B K :=
  fun a b => ∑ c, h c * T a b c

/-- First-mode support `A_h ≤ Vec A` (column space of `T^h`). -/
def outColSpan {A B C : Type} [Fintype C] (T : TensorF2 A B C) (h : Vec C) : Submodule K (Vec A) :=
  Submodule.span K (Set.range fun b : B => fun a => outMat T h a b)

/-- Second-mode support `B_h ≤ Vec B` (row space of `T^h`). -/
def outRowSpan {A B C : Type} [Fintype C] (T : TensorF2 A B C) (h : Vec C) : Submodule K (Vec B) :=
  Submodule.span K (Set.range fun a : A => fun b => outMat T h a b)

/-- Joint first-mode support of a binary output test subspace `U ≤ Vec C`. -/
def jointA {A B C : Type} [Fintype C] (T : TensorF2 A B C) (U : Submodule K (Vec C)) :
    Submodule K (Vec A) :=
  ⨆ h ∈ U, outColSpan T h

/-- Joint second-mode support of a binary output test subspace `U ≤ Vec C`. -/
def jointB {A B C : Type} [Fintype C] (T : TensorF2 A B C) (U : Submodule K (Vec C)) :
    Submodule K (Vec B) :=
  ⨆ h ∈ U, outRowSpan T h

lemma finrank_outColSpan_eq_rank {A B C : Type} [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (h : Vec C) :
    finrank K (outColSpan T h) = (outMat T h).rank := by
  rw [Matrix.rank_eq_finrank_span_cols]; rfl

lemma finrank_outRowSpan_eq_finrank_outColSpan {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (h : Vec C) :
    finrank K (outRowSpan T h) = finrank K (outColSpan T h) := by
  rw [finrank_outColSpan_eq_rank]
  have hrow : finrank K (outRowSpan T h) = (outMat T h)ᵀ.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]; rfl
  rw [hrow, Matrix.rank_transpose]

/-- Swap the first two modes of a binary tensor. -/
def flipAB {A B C : Type} (T : TensorF2 A B C) : TensorF2 B A C :=
  fun b a c => T a b c

lemma outColSpan_flipAB {A B C : Type} [Fintype C] (T : TensorF2 A B C) (h : Vec C) :
    outColSpan (flipAB T) h = outRowSpan T h := rfl

lemma outRowSpan_flipAB {A B C : Type} [Fintype C] (T : TensorF2 A B C) (h : Vec C) :
    outRowSpan (flipAB T) h = outColSpan T h := rfl

lemma jointA_flipAB {A B C : Type} [Fintype C] (T : TensorF2 A B C) (U : Submodule K (Vec C)) :
    jointA (flipAB T) U = jointB T U := rfl

lemma jointB_flipAB {A B C : Type} [Fintype C] (T : TensorF2 A B C) (U : Submodule K (Vec C)) :
    jointB (flipAB T) U = jointA T U := rfl

/-! ### Section 2: Diagonal Word Algebra, Finite Support Lemma, and Small Growth Lemma -/

section DiagonalAlgebra
variable {F ι : Type} [Field F] [Fintype ι]

/-- Pointwise (diagonal) multiplication by a word `w : ι → F`. -/
def diagMul (w : ι → F) : (ι → F) →ₗ[F] (ι → F) where
  toFun v := w * v
  map_add' u v := mul_add w u v
  map_smul' c v := by funext i; simp [mul_left_comm]

omit [Fintype ι] in
lemma diagMul_apply (w v : ι → F) : diagMul w v = w * v := rfl

/-- Value-class slice of a subspace `V ≤ (ι → F)` where `X` takes value `λ`. -/
def valueSlice (V : Submodule F (ι → F)) (X : ι → F) (lam : F) : Submodule F (ι → F) where
  carrier := { v ∈ V | ∀ i, X i ≠ lam → v i = 0 }
  zero_mem' := ⟨V.zero_mem, fun _ _ => rfl⟩
  add_mem' {u v} hu hv := ⟨V.add_mem hu.1 hv.1, fun i hi => by
    simp [hu.2 i hi, hv.2 i hi]⟩
  smul_mem' c v hv := ⟨V.smul_mem c hv.1, fun i hi => by
    simp [hv.2 i hi]⟩

omit [Fintype ι] in
lemma mem_valueSlice {V : Submodule F (ι → F)} {X : ι → F} {lam : F} {v : ι → F} :
    v ∈ valueSlice V X lam ↔ v ∈ V ∧ ∀ i, X i ≠ lam → v i = 0 := Iff.rfl

omit [Fintype ι] in
lemma mul_eq_smul_of_mem_valueSlice {V : Submodule F (ι → F)} {X : ι → F} {lam : F}
    {v : ι → F} (hv : v ∈ valueSlice V X lam) : X * v = lam • v := by
  funext i
  by_cases hi : X i = lam
  · simp [hi]
  · simp [hv.2 i hi]

/-- **1-Word Finite Support Lemma**: if `V ≤ (ι → F)` is stable under pointwise multiplication
    by `X : ι → F`, then `V` splits as an internal direct sum over the values of `X`. -/
theorem finite_support_one (V : Submodule F (ι → F)) (X : ι → F)
    (hstab : ∀ v ∈ V, X * v ∈ V) :
    (∀ v ∈ V, ∀ lam ∈ (Finset.univ.image X),
      ∃ v_lam ∈ valueSlice V X lam, ∀ i, X i = lam → v_lam i = v i) ∧
    V = ⨆ lam ∈ (Finset.univ.image X), valueSlice V X lam ∧
    finrank F V = ∑ lam ∈ (Finset.univ.image X), finrank F (valueSlice V X lam) := by
  let vals : Finset F := Finset.univ.image X
  let ind : F → ι → F := fun lam =>
    ∏ mu ∈ vals.erase lam, ((lam - mu)⁻¹ • (X - fun _ => mu))
  have hind_stable : ∀ (S : Finset F) (lam : F) (v : ι → F), v ∈ V →
      (∏ mu ∈ S, ((lam - mu)⁻¹ • (X - fun _ => mu))) * v ∈ V := by
    intro S lam
    induction S using Finset.induction_on with
    | empty => intro v hv; simpa using hv
    | @insert mu S' hmu ih =>
      intro v hv
      rw [Finset.prod_insert hmu, mul_assoc]
      let w := (∏ a ∈ S', ((lam - a)⁻¹ • (X - fun _ => a))) * v
      have hw : w ∈ V := ih v hv
      have hstep : ((lam - mu)⁻¹ • (X - fun _ => mu)) * w =
          (lam - mu)⁻¹ • (X * w - mu • w) := by
        funext i
        simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [hstep]
      exact V.smul_mem _ (V.sub_mem (hstab w hw) (V.smul_mem mu hw))
  have hind_eval_eq : ∀ lam ∈ vals, ∀ i : ι, X i = lam → ind lam i = 1 := by
    intro lam _ i hXi
    simp only [ind, Finset.prod_apply]
    apply Finset.prod_eq_one
    intro mu hmu
    have hne : lam - mu ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hmu).symm
    simp [hXi, inv_mul_cancel₀ hne]
  have hind_eval_ne : ∀ lam ∈ vals, ∀ i : ι, X i ≠ lam → ind lam i = 0 := by
    intro lam _ i hXi
    simp only [ind, Finset.prod_apply]
    apply Finset.prod_eq_zero (i := X i)
    · exact Finset.mem_erase.mpr ⟨hXi, Finset.mem_image_of_mem X (Finset.mem_univ i)⟩
    · simp
  have hproj : ∀ v ∈ V, ∀ lam ∈ vals, ind lam * v ∈ valueSlice V X lam := by
    intro v hv lam hlam
    refine ⟨hind_stable (vals.erase lam) lam v hv, fun i hi => ?_⟩
    simp [hind_eval_ne lam hlam i hi]
  have hsum : ∀ v : ι → F, ∑ lam ∈ vals, ind lam * v = v := by
    intro v
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single (X i)]
    · simp [hind_eval_eq (X i) (Finset.mem_image_of_mem X (Finset.mem_univ i)) i rfl]
    · intro lam hlam hne
      simp [hind_eval_ne lam hlam i hne.symm]
    · intro hnot
      exact (hnot (Finset.mem_image_of_mem X (Finset.mem_univ i))).elim
  have hsup : V = ⨆ lam ∈ vals, valueSlice V X lam := by
    apply le_antisymm
    · intro v hv
      rw [← hsum v]
      exact Submodule.sum_mem _ fun lam hlam =>
        Submodule.mem_iSup_of_mem lam (Submodule.mem_iSup_of_mem hlam (hproj v hv lam hlam))
    · exact iSup₂_le fun lam _ v hv => hv.1
  -- Direct clean proof of `finrank F V = ∑ lam ∈ vals, finrank F (valueSlice V X lam)`:
  have hfinrank : finrank F V = ∑ lam ∈ vals, finrank F (valueSlice V X lam) := by
    -- Build explicit linear equiv `V ≃ₗ[F] ∀ lam : vals, valueSlice V X lam.1`.
    let e : V ≃ₗ[F] (∀ lam : ↥vals, valueSlice V X lam.1) :=
      { toFun := fun v lam => ⟨ind lam.1 * v.1, hproj v.1 v.2 lam.1 lam.2⟩
        map_add' := fun u v => by ext lam i; simp [mul_add]
        map_smul' := fun c v => by ext lam i; simp [mul_left_comm]
        invFun := fun f => ⟨∑ lam : ↥vals, (f lam).1,
          Submodule.sum_mem _ fun lam _ => (f lam).2.1⟩
        left_inv := fun v => by
          ext i
          change (∑ lam : ↥vals, ind lam.1 * v.1) i = v.1 i
          rw [Finset.sum_coe_sort vals (fun lam => ind lam * v.1), hsum v.1]
        right_inv := fun f => by
          ext lam i
          change (ind lam.1 * ∑ mu : ↥vals, (f mu).1) i = (f lam).1 i
          by_cases hXi : X i = lam.1
          · simp only [Pi.mul_apply, hind_eval_eq lam.1 lam.2 i hXi, one_mul, Finset.sum_apply]
            rw [Finset.sum_eq_single lam]
            · intro mu _ hmu
              have hne : X i ≠ mu.1 := by
                rw [hXi]; exact fun h => hmu (Subtype.ext h.symm)
              exact (f mu).2.2 i hne
            · intro hnot; exact (hnot (Finset.mem_univ lam)).elim
          · simp only [Pi.mul_apply, hind_eval_ne lam.1 lam.2 i hXi, zero_mul]
            exact ((f lam).2.2 i hXi).symm }
    calc
      finrank F V = finrank F (∀ lam : ↥vals, valueSlice V X lam.1) := e.finrank_eq
      _ = ∑ lam : ↥vals, finrank F (valueSlice V X lam.1) := Module.finrank_pi_fintype F
      _ = ∑ lam ∈ vals, finrank F (valueSlice V X lam) :=
            Finset.sum_coe_sort vals (fun lam => finrank F (valueSlice V X lam))
  exact ⟨fun v hv lam hlam => ⟨ind lam * v, hproj v hv lam hlam, fun i hi => by
    simp [hind_eval_eq lam hlam i hi]⟩, hsup, hfinrank⟩

/-- Joint two-word value-class slice of `V ≤ (ι → F)`. -/
def jointSlice (V : Submodule F (ι → F)) (S U : ι → F) (p : F × F) : Submodule F (ι → F) where
  carrier := { v ∈ V | ∀ i, (S i, U i) ≠ p → v i = 0 }
  zero_mem' := ⟨V.zero_mem, fun _ _ => rfl⟩
  add_mem' {u v} hu hv := ⟨V.add_mem hu.1 hv.1, fun i hi => by
    simp [hu.2 i hi, hv.2 i hi]⟩
  smul_mem' c v hv := ⟨V.smul_mem c hv.1, fun i hi => by
    simp [hv.2 i hi]⟩

omit [Fintype ι] in
lemma mem_jointSlice {V : Submodule F (ι → F)} {S U : ι → F} {p : F × F} {v : ι → F} :
    v ∈ jointSlice V S U p ↔ v ∈ V ∧ ∀ i, (S i, U i) ≠ p → v i = 0 := Iff.rfl

/-- **2-Word Finite Support Lemma**: if `V ≤ (ι → F)` is stable under pointwise multiplication
    by both `S` and `U`, then `V` splits over the joint value classes of `(S, U)`. -/
theorem finite_support_two (V : Submodule F (ι → F)) (S U : ι → F)
    (hS : ∀ v ∈ V, S * v ∈ V) (hU : ∀ v ∈ V, U * v ∈ V) :
    V = ⨆ p ∈ (Finset.univ.image fun i => (S i, U i)), jointSlice V S U p ∧
    finrank F V = ∑ p ∈ (Finset.univ.image fun i => (S i, U i)),
      finrank F (jointSlice V S U p) := by
  let valsS := Finset.univ.image S
  let valsU := Finset.univ.image U
  let valsSU := Finset.univ.image (fun i => (S i, U i))
  have h1 := finite_support_one V S hS
  have hslice_eq : ∀ a b : F, valueSlice (valueSlice V S a) U b = jointSlice V S U (a, b) := by
    intro a b
    ext v
    simp only [mem_valueSlice, mem_jointSlice, ne_eq, Prod.mk.injEq, not_and_or]
    constructor
    · rintro ⟨⟨hvV, hvS⟩, hvU⟩
      refine ⟨hvV, fun i hi => ?_⟩
      rcases hi with hSa | hUb
      · exact hvS i hSa
      · exact hvU i hUb
    · rintro ⟨hvV, hvSU⟩
      exact ⟨⟨hvV, fun i hSa => hvSU i (Or.inl hSa)⟩, fun i hUb => hvSU i (Or.inr hUb)⟩
  have hslice_zero : ∀ p : F × F, p ∉ valsSU → jointSlice V S U p = ⊥ := by
    intro p hp
    ext v
    simp only [mem_jointSlice, Submodule.mem_bot]
    constructor
    · rintro ⟨_, hv⟩
      funext i
      exact hv i fun heq => hp (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
    · rintro rfl
      exact ⟨V.zero_mem, fun _ _ => rfl⟩
  have hU_on_S : ∀ a : F, ∀ v ∈ valueSlice V S a, U * v ∈ valueSlice V S a := by
    intro a v hv
    refine ⟨hU v hv.1, fun i hi => ?_⟩
    simp [hv.2 i hi]
  have hsup : V = ⨆ p ∈ valsSU, jointSlice V S U p := by
    apply le_antisymm
    · conv_lhs => rw [h1.2.1]
      apply iSup₂_le
      intro a _
      have h2 := (finite_support_one (valueSlice V S a) U (hU_on_S a)).2.1
      conv_lhs => rw [h2]
      apply iSup₂_le
      intro b _
      rw [hslice_eq a b]
      by_cases hab : (a, b) ∈ valsSU
      · exact le_iSup₂_of_le (a, b) hab le_rfl
      · rw [hslice_zero (a, b) hab]; exact bot_le
    · exact iSup₂_le fun p _ v hv => hv.1
  have hdim : finrank F V = ∑ p ∈ valsSU, finrank F (jointSlice V S U p) := by
    rw [h1.2.2]
    have hinner : ∀ a ∈ valsS, finrank F (valueSlice V S a) =
        ∑ b ∈ valsU, finrank F (jointSlice V S U (a, b)) := by
      intro a _
      rw [(finite_support_one (valueSlice V S a) U (hU_on_S a)).2.2]
      apply Finset.sum_congr rfl
      intro b _
      rw [hslice_eq a b]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_product']
    symm
    apply Finset.sum_subset
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem S (Finset.mem_univ i),
        Finset.mem_image_of_mem U (Finset.mem_univ i)⟩
    · intro p _ hp
      rw [hslice_zero p hp, finrank_bot]
  exact ⟨hsup, hdim⟩

/-- **Growth-1 Dichotomy**: if `V' = V + S V + U V` has `dim V' = dim V + 1`, then either
    `V'` is stable under both `S` and `U`, or some nonzero combination `α S + β U` preserves `V`. -/
theorem growth_one_dichotomy (V : Submodule F (ι → F)) (S U : ι → F)
    (hgrow : finrank F (V ⊔ V.map (diagMul S) ⊔ V.map (diagMul U) : Submodule F (ι → F)) =
      finrank F V + 1) :
    (∀ v ∈ (V ⊔ V.map (diagMul S) ⊔ V.map (diagMul U) : Submodule F (ι → F)),
      S * v ∈ (V ⊔ V.map (diagMul S) ⊔ V.map (diagMul U) : Submodule F (ι → F)) ∧
      U * v ∈ (V ⊔ V.map (diagMul S) ⊔ V.map (diagMul U) : Submodule F (ι → F))) ∨
    (∃ α β : F, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ v ∈ V, (α • S + β • U) * v ∈ V) := by
  let V' : Submodule F (ι → F) := V ⊔ V.map (diagMul S) ⊔ V.map (diagMul U)
  have hVV' : V ≤ V' := le_sup_left.trans le_sup_left
  let V_in : Submodule F V' := V.comap V'.subtype
  have hVin_dim : finrank F V_in = finrank F V := by
    have hmap : V_in.map V'.subtype = V :=
      Submodule.map_comap_eq_of_le (by simpa [Submodule.range_subtype] using hVV')
    have heq := (Submodule.equivMapOfInjective V'.subtype Subtype.val_injective V_in).finrank_eq
    rwa [hmap] at heq
  have hqdim : finrank F (V' ⧸ V_in) = 1 := by
    have h := V_in.finrank_quotient_add_finrank
    rw [hVin_dim, hgrow] at h
    omega
  let eQ : (V' ⧸ V_in) ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ (by rw [hqdim, Module.finrank_self])
  let q : V' →ₗ[F] F := eQ.toLinearMap.comp V_in.mkQ
  have hker_q : ∀ v : V', q v = 0 ↔ v.1 ∈ V := by
    intro v
    change eQ (Submodule.Quotient.mk v) = 0 ↔ v.1 ∈ V
    rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    rfl
  obtain ⟨w0, hw0⟩ : ∃ w0 : V', q w0 = 1 := by
    obtain ⟨u, hu⟩ := Submodule.mkQ_surjective V_in (eQ.symm 1)
    exact ⟨u, by simp [q, hu]⟩
  have hV'_eq : ∀ z : V', z.1 - q z • w0.1 ∈ V := by
    intro z
    have hq0 : q (z - q z • w0) = 0 := by simp [map_sub, map_smul, hw0]
    exact (hker_q _).mp hq0
  have hSV : ∀ v ∈ V, S * v ∈ V' := fun v hv =>
    Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v, hv, rfl⟩)
  have hUV : ∀ v ∈ V, U * v ∈ V' := fun v hv =>
    Submodule.mem_sup_right ⟨v, hv, rfl⟩
  let f : V →ₗ[F] F :=
    { toFun := fun v => q ⟨S * v.1, hSV v.1 v.2⟩
      map_add' := fun u v => by
        have h : (⟨S * (u + v).1, hSV _ (u + v).2⟩ : V') =
            ⟨S * u.1, hSV u.1 u.2⟩ + ⟨S * v.1, hSV v.1 v.2⟩ :=
          Subtype.ext (mul_add S u.1 v.1)
        rw [h, map_add]
      map_smul' := fun c v => by
        have h : (⟨S * (c • v).1, hSV _ (c • v).2⟩ : V') =
            c • ⟨S * v.1, hSV v.1 v.2⟩ :=
          Subtype.ext (by funext i; simp [mul_left_comm])
        rw [h, map_smul]; rfl }
  let g : V →ₗ[F] F :=
    { toFun := fun v => q ⟨U * v.1, hUV v.1 v.2⟩
      map_add' := fun u v => by
        have h : (⟨U * (u + v).1, hUV _ (u + v).2⟩ : V') =
            ⟨U * u.1, hUV u.1 u.2⟩ + ⟨U * v.1, hUV v.1 v.2⟩ :=
          Subtype.ext (mul_add U u.1 v.1)
        rw [h, map_add]
      map_smul' := fun c v => by
        have h : (⟨U * (c • v).1, hUV _ (c • v).2⟩ : V') =
            c • ⟨U * v.1, hUV v.1 v.2⟩ :=
          Subtype.ext (by funext i; simp [mul_left_comm])
        rw [h, map_smul]; rfl }
  let fg : V →ₗ[F] (Fin 2 → F) :=
    { toFun := fun v => ![f v, g v]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [map_add]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [map_smul] }
  by_cases hsurj : LinearMap.range fg = ⊤
  · left
    have h10 : ∃ x₁ : V, fg x₁ = ![1, 0] := by
      have hm : (![1, 0] : Fin 2 → F) ∈ LinearMap.range fg := by rw [hsurj]; trivial
      exact hm
    have h01 : ∃ x₂ : V, fg x₂ = ![0, 1] := by
      have hm : (![0, 1] : Fin 2 → F) ∈ LinearMap.range fg := by rw [hsurj]; trivial
      exact hm
    obtain ⟨x₁, hx₁⟩ := h10
    obtain ⟨x₂, hx₂⟩ := h01
    have hf1 : f x₁ = 1 := congrFun hx₁ 0
    have hg1 : g x₁ = 0 := congrFun hx₁ 1
    have hf2 : f x₂ = 0 := congrFun hx₂ 0
    have hg2 : g x₂ = 1 := congrFun hx₂ 1
    have hSx1 : S * x₁.1 - w0.1 ∈ V := by
      have h := hV'_eq ⟨S * x₁.1, hSV x₁.1 x₁.2⟩
      change S * x₁.1 - f x₁ • w0.1 ∈ V at h
      simpa [hf1] using h
    have hUx1 : U * x₁.1 ∈ V := (hker_q ⟨U * x₁.1, hUV x₁.1 x₁.2⟩).mp hg1
    have hSx2 : S * x₂.1 ∈ V := (hker_q ⟨S * x₂.1, hSV x₂.1 x₂.2⟩).mp hf2
    have hUx2 : U * x₂.1 - w0.1 ∈ V := by
      have h := hV'_eq ⟨U * x₂.1, hUV x₂.1 x₂.2⟩
      change U * x₂.1 - g x₂ • w0.1 ∈ V at h
      simpa [hg2] using h
    have hUw0 : U * w0.1 ∈ V' := by
      have hcomm : U * w0.1 = S * (U * x₁.1) - U * (S * x₁.1 - w0.1) := by
        funext i; simp only [Pi.mul_apply, Pi.sub_apply]; ring
      rw [hcomm]
      exact V'.sub_mem (hSV _ hUx1) (hUV _ hSx1)
    have hSw0 : S * w0.1 ∈ V' := by
      have hcomm : S * w0.1 = U * (S * x₂.1) - S * (U * x₂.1 - w0.1) := by
        funext i; simp only [Pi.mul_apply, Pi.sub_apply]; ring
      rw [hcomm]
      exact V'.sub_mem (hUV _ hSx2) (hSV _ hUx2)
    intro v hv
    have hdecomp : v = (v - q ⟨v, hv⟩ • w0.1) + q ⟨v, hv⟩ • w0.1 := by abel
    have hv0 : v - q ⟨v, hv⟩ • w0.1 ∈ V := hV'_eq ⟨v, hv⟩
    constructor
    · rw [hdecomp, mul_add]
      have hsc : S * (q ⟨v, hv⟩ • w0.1) = q ⟨v, hv⟩ • (S * w0.1) := by
        funext i; simp [mul_left_comm]
      rw [hsc]
      exact V'.add_mem (hSV _ hv0) (V'.smul_mem _ hSw0)
    · rw [hdecomp, mul_add]
      have hsc : U * (q ⟨v, hv⟩ • w0.1) = q ⟨v, hv⟩ • (U * w0.1) := by
        funext i; simp [mul_left_comm]
      rw [hsc]
      exact V'.add_mem (hUV _ hv0) (V'.smul_mem _ hUw0)
  · right
    -- Since `range fg ≠ ⊤`, `orthE (range fg) ≠ ⊥`, giving `(α, β) ≠ (0, 0)` with `α f + β g = 0`.
    have horth_pos : 0 < finrank F (orthE (LinearMap.range fg)) := by
      have hsum := finrank_add_finrank_orthE (LinearMap.range fg)
      have hlt : finrank F (LinearMap.range fg) < 2 := by
        have hle := Submodule.finrank_le (LinearMap.range fg)
        rw [Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at hle
        by_contra hge
        have heq : finrank F (LinearMap.range fg) = 2 := by omega
        apply hsurj
        exact Submodule.eq_top_of_finrank_eq (by
          rw [Module.finrank_fintype_fun_eq_card F, Fintype.card_fin]; exact heq)
      rw [Fintype.card_fin] at hsum
      omega
    have horth_ne : orthE (LinearMap.range fg) ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at horth_pos; omega
    obtain ⟨ab, hab_mem, hab_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    refine ⟨ab 0, ab 1, ?_, ?_⟩
    · by_contra hboth
      push Not at hboth
      apply hab_ne
      funext i; fin_cases i <;> [exact hboth.1; exact hboth.2]
    · intro v hv
      have horth := hab_mem (fg ⟨v, hv⟩) ⟨⟨v, hv⟩, rfl⟩
      have hdot : f ⟨v, hv⟩ * ab 0 + g ⟨v, hv⟩ * ab 1 = 0 := by
        simpa [dotE, Fin.sum_univ_two, fg] using horth
      have hmemV' : (ab 0 • S + ab 1 • U) * v ∈ V' := by
        have h : (ab 0 • S + ab 1 • U) * v = ab 0 • (S * v) + ab 1 • (U * v) := by
          funext i; simp [add_mul, mul_assoc]
        rw [h]
        exact V'.add_mem (V'.smul_mem _ (hSV v hv)) (V'.smul_mem _ (hUV v hv))
      have hq0 : q ⟨(ab 0 • S + ab 1 • U) * v, hmemV'⟩ = 0 := by
        have hsub : (⟨(ab 0 • S + ab 1 • U) * v, hmemV'⟩ : V') =
            ab 0 • ⟨S * v, hSV v hv⟩ + ab 1 • ⟨U * v, hUV v hv⟩ := by
          ext i; simp [add_mul, mul_assoc]
        rw [hsub, map_add, map_smul, map_smul]
        change ab 0 * f ⟨v, hv⟩ + ab 1 * g ⟨v, hv⟩ = 0
        rw [mul_comm (ab 0), mul_comm (ab 1)]
        exact hdot
      exact (hker_q ⟨_, hmemV'⟩).mp hq0

/-- **Small Growth Lemma**: if `V ≠ ⊥` and `dim (V + S V + U V) ≤ dim V + 1`, then some
    nonzero `v ∈ V` satisfies `dim span {v, S * v, U * v} ≤ 2`. -/
theorem small_growth_lemma (V : Submodule F (ι → F)) (S U : ι → F)
    (hne : V ≠ ⊥)
    (hgrow : finrank F (V ⊔ V.map (diagMul S) ⊔ V.map (diagMul U) : Submodule F (ι → F)) ≤
      finrank F V + 1) :
    ∃ v ∈ V, v ≠ 0 ∧ finrank F (Submodule.span F ({v, S * v, U * v} : Set (ι → F))) ≤ 2 := by
  let V' : Submodule F (ι → F) := V ⊔ V.map (diagMul S) ⊔ V.map (diagMul U)
  have hVV' : V ≤ V' := le_sup_left.trans le_sup_left
  have hle_dim : finrank F V ≤ finrank F V' := Submodule.finrank_mono hVV'
  -- Helper: if `v` lies in a joint slice `jointSlice W S U p`, then `span {v, S*v, U*v} ≤ span {v}`.
  have hspan_one : ∀ (v : ι → F) (a b : F), S * v = a • v → U * v = b • v →
      finrank F (Submodule.span F ({v, S * v, U * v} : Set (ι → F))) ≤ 2 := by
    intro v a b hSv hUv
    have hsub : Submodule.span F ({v, S * v, U * v} : Set (ι → F)) ≤ Submodule.span F {v} := by
      rw [Submodule.span_le]
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact Submodule.subset_span (Set.mem_singleton x)
      · rw [hSv]; exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton v))
      · rw [hUv]; exact Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_singleton v))
    have h1 : finrank F (Submodule.span F ({v} : Set (ι → F))) ≤ 1 := by
      by_cases hv0 : v = 0
      · subst hv0; rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton hv0]
    exact (Submodule.finrank_mono hsub).trans (h1.trans (by omega))
  have hfinrank_pos : ∀ W : Submodule F (ι → F), W ≠ ⊥ → 0 < finrank F W := by
    intro W hW
    by_contra h0
    have hz : finrank F W = 0 := by omega
    exact hW (Submodule.finrank_eq_zero.mp hz)
  by_cases heq : finrank F V' = finrank F V
  · -- Zero growth: `V' = V`, so `V` is stable under both `S` and `U`.
    have hVeq : V' = V := (Submodule.eq_of_le_of_finrank_eq hVV' heq.symm).symm
    have hS : ∀ v ∈ V, S * v ∈ V := fun v hv => by
      rw [← hVeq]; exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v, hv, rfl⟩)
    have hU : ∀ v ∈ V, U * v ∈ V := fun v hv => by
      rw [← hVeq]; exact Submodule.mem_sup_right ⟨v, hv, rfl⟩
    have hsplit := finite_support_two V S U hS hU
    have hpos : 0 < finrank F V := hfinrank_pos V hne
    rw [hsplit.2] at hpos
    obtain ⟨p, _, hp_ne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    have hp_ne : jointSlice V S U p ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hp_ne0; exact hp_ne0 rfl
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp_ne
    refine ⟨v, hv_mem.1, hv_ne, hspan_one v p.1 p.2 ?_ ?_⟩
    · funext i
      by_cases hi : (S i, U i) = p
      · have hSi : S i = p.1 := congrArg Prod.fst hi
        simp [hSi]
      · simp [hv_mem.2 i hi]
    · funext i
      by_cases hi : (S i, U i) = p
      · have hUi : U i = p.2 := congrArg Prod.snd hi
        simp [hUi]
      · simp [hv_mem.2 i hi]
  · -- Growth exactly 1.
    have hgrow1 : finrank F V' = finrank F V + 1 := by
      change finrank F V' ≤ finrank F V + 1 at hgrow
      omega
    rcases growth_one_dichotomy V S U hgrow1 with hV'_stab | ⟨α, β, hab, hcomb⟩
    · -- `V'` is stable under both `S` and `U`.
      have hsplit := finite_support_two V' S U
        (fun v hv => (hV'_stab v hv).1) (fun v hv => (hV'_stab v hv).2)
      let valsSU := Finset.univ.image (fun i => (S i, U i))
      by_cases hmeet : ∃ p ∈ valsSU, V ⊓ jointSlice V' S U p ≠ ⊥
      · obtain ⟨p, _, hp⟩ := hmeet
        obtain ⟨v, ⟨hvV, hvSlice⟩, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
        refine ⟨v, hvV, hv_ne, hspan_one v p.1 p.2 ?_ ?_⟩
        · funext i
          by_cases hi : (S i, U i) = p
          · have hSi : S i = p.1 := congrArg Prod.fst hi; simp [hSi]
          · simp [hvSlice.2 i hi]
        · funext i
          by_cases hi : (S i, U i) = p
          · have hUi : U i = p.2 := congrArg Prod.snd hi; simp [hUi]
          · simp [hvSlice.2 i hi]
      · -- Every slice meets `V` trivially, so each slice has dim ≤ 1; since `dim V' ≥ 2`,
        -- pick two distinct nonzero slices `w₁, w₂` and intersect `span {w₁, w₂}` with `V`.
        push Not at hmeet
        have hslice_le1 : ∀ p ∈ valsSU, finrank F (jointSlice V' S U p) ≤ 1 := by
          intro p hp
          have hdisj := hmeet p hp
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq V (jointSlice V' S U p)
          rw [hdisj, finrank_bot, add_zero] at hsup
          have hle : V ⊔ jointSlice V' S U p ≤ V' :=
            sup_le hVV' (fun v hv => hv.1)
          have hmono := Submodule.finrank_mono hle
          omega
        have hVpos : 1 ≤ finrank F V := Nat.succ_le_of_lt (hfinrank_pos V hne)
        have hsum_ge2 : 2 ≤ ∑ p ∈ valsSU, finrank F (jointSlice V' S U p) := by
          rw [← hsplit.2]; omega
        let act := valsSU.filter fun p => 0 < finrank F (jointSlice V' S U p)
        have hact_ge2 : 2 ≤ act.card := by
          have h1 : ∑ p ∈ valsSU, finrank F (jointSlice V' S U p) ≤ act.card := by
            calc
              ∑ p ∈ valsSU, finrank F (jointSlice V' S U p)
                  = ∑ p ∈ act, finrank F (jointSlice V' S U p) := by
                    symm
                    apply Finset.sum_subset (Finset.filter_subset _ _)
                    intro p hp hnot
                    have : ¬ 0 < finrank F (jointSlice V' S U p) := fun h =>
                      hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
                    omega
              _ ≤ ∑ _p ∈ act, 1 := Finset.sum_le_sum fun p hp =>
                    hslice_le1 p (Finset.mem_filter.mp hp).1
              _ = act.card := by simp
          omega
        obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < act.card)
        have hne1 : jointSlice V' S U p₁ ≠ ⊥ := by
          intro hbot; have := (Finset.mem_filter.mp hp₁).2; rw [hbot, finrank_bot] at this; omega
        have hne2 : jointSlice V' S U p₂ ≠ ⊥ := by
          intro hbot; have := (Finset.mem_filter.mp hp₂).2; rw [hbot, finrank_bot] at this; omega
        obtain ⟨w₁, hw₁, hw₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne1
        obtain ⟨w₂, hw₂, hw₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne2
        -- `w₁` and `w₂` have disjoint supports, so `span {w₁, w₂}` has dim 2.
        have hdisj_w : ∀ c₁ c₂ : F, c₁ • w₁ + c₂ • w₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
          intro c₁ c₂ hsum
          have hc1 : c₁ = 0 := by
            by_contra hc1_ne
            obtain ⟨i, hi⟩ : ∃ i, w₁ i ≠ 0 := by
              by_contra hall; push Not at hall; exact hw₁_ne (funext hall)
            have hpi : (S i, U i) = p₁ := by
              by_contra hne_p; exact hi (hw₁.2 i hne_p)
            have hw2i : w₂ i = 0 := hw₂.2 i (by rw [hpi]; exact hp12)
            have h0 := congrFun hsum i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw2i, mul_zero, add_zero,
              Pi.zero_apply] at h0
            exact (mul_ne_zero hc1_ne hi) h0
          have hc2 : c₂ = 0 := by
            rw [hc1, zero_smul, zero_add] at hsum
            exact (smul_eq_zero.mp hsum).resolve_right hw₂_ne
          exact ⟨hc1, hc2⟩
        let W : Submodule F (ι → F) := Submodule.span F ({w₁, w₂} : Set (ι → F))
        have hWle : W ≤ V' := Submodule.span_le.mpr (by
          rintro x (rfl | rfl) <;> [exact hw₁.1; exact hw₂.1])
        have hWdim : finrank F W = 2 := by
          have hli : LinearIndependent F ![w₁, w₂] := by
            rw [Fintype.linearIndependent_iff]
            intro c hc
            have hsum : c 0 • w₁ + c 1 • w₂ = 0 := by simpa [Fin.sum_univ_two] using hc
            have ⟨h0, h1⟩ := hdisj_w (c 0) (c 1) hsum
            intro i; fin_cases i <;> [exact h0; exact h1]
          have hrange : Set.range ![w₁, w₂] = ({w₁, w₂} : Set (ι → F)) := by
            ext x
            simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
              Set.mem_singleton_iff, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
          have hWeq : W = Submodule.span F (Set.range ![w₁, w₂]) := by
            simp only [W, hrange]
          rw [hWeq, finrank_span_eq_card hli, Fintype.card_fin]
        have hmeetW : V ⊓ W ≠ ⊥ := by
          intro hbot
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq V W
          rw [hbot, finrank_bot, add_zero, hWdim] at hsup
          have hmono := Submodule.finrank_mono (sup_le hVV' hWle)
          omega
        obtain ⟨v, ⟨hvV, hvW⟩, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmeetW
        have hSw1 : S * w₁ = p₁.1 • w₁ := by
          funext i
          by_cases hi : (S i, U i) = p₁
          · have hSi : S i = p₁.1 := congrArg Prod.fst hi; simp [hSi]
          · simp [hw₁.2 i hi]
        have hUw1 : U * w₁ = p₁.2 • w₁ := by
          funext i
          by_cases hi : (S i, U i) = p₁
          · have hUi : U i = p₁.2 := congrArg Prod.snd hi; simp [hUi]
          · simp [hw₁.2 i hi]
        have hSw2 : S * w₂ = p₂.1 • w₂ := by
          funext i
          by_cases hi : (S i, U i) = p₂
          · have hSi : S i = p₂.1 := congrArg Prod.fst hi; simp [hSi]
          · simp [hw₂.2 i hi]
        have hUw2 : U * w₂ = p₂.2 • w₂ := by
          funext i
          by_cases hi : (S i, U i) = p₂
          · have hUi : U i = p₂.2 := congrArg Prod.snd hi; simp [hUi]
          · simp [hw₂.2 i hi]
        have hW_stab : ∀ w ∈ W, S * w ∈ W ∧ U * w ∈ W := by
          intro w hw
          rw [Submodule.mem_span_pair] at hw
          obtain ⟨c₁, c₂, rfl⟩ := hw
          constructor
          · have h1 : S * (c₁ • w₁ + c₂ • w₂) = (c₁ * p₁.1) • w₁ + (c₂ * p₂.1) • w₂ := by
              funext i
              have e1 := congrFun hSw1 i
              have e2 := congrFun hSw2 i
              simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
              calc
                S i * (c₁ * w₁ i + c₂ * w₂ i) = c₁ * (S i * w₁ i) + c₂ * (S i * w₂ i) := by ring
                _ = c₁ * (p₁.1 * w₁ i) + c₂ * (p₂.1 * w₂ i) := by rw [e1, e2]
                _ = c₁ * p₁.1 * w₁ i + c₂ * p₂.1 * w₂ i := by ring
            rw [h1]
            exact W.add_mem (W.smul_mem _ (Submodule.subset_span (Set.mem_insert w₁ _)))
              (W.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem w₁ (Set.mem_singleton w₂))))
          · have h1 : U * (c₁ • w₁ + c₂ • w₂) = (c₁ * p₁.2) • w₁ + (c₂ * p₂.2) • w₂ := by
              funext i
              have e1 := congrFun hUw1 i
              have e2 := congrFun hUw2 i
              simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
              calc
                U i * (c₁ * w₁ i + c₂ * w₂ i) = c₁ * (U i * w₁ i) + c₂ * (U i * w₂ i) := by ring
                _ = c₁ * (p₁.2 * w₁ i) + c₂ * (p₂.2 * w₂ i) := by rw [e1, e2]
                _ = c₁ * p₁.2 * w₁ i + c₂ * p₂.2 * w₂ i := by ring
            rw [h1]
            exact W.add_mem (W.smul_mem _ (Submodule.subset_span (Set.mem_insert w₁ _)))
              (W.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem w₁ (Set.mem_singleton w₂))))
        refine ⟨v, hvV, hv_ne, ?_⟩
        have hsub : Submodule.span F ({v, S * v, U * v} : Set (ι → F)) ≤ W := by
          rw [Submodule.span_le]
          rintro x (rfl | rfl | rfl)
          · exact hvW
          · exact (hW_stab v hvW).1
          · exact (hW_stab v hvW).2
        exact (Submodule.finrank_mono hsub).trans hWdim.le
    · -- `X := α • S + β • U` preserves `V`.
      let X := α • S + β • U
      have hsplit := finite_support_one V X hcomb
      have hpos : 0 < finrank F V := hfinrank_pos V hne
      rw [hsplit.2.2] at hpos
      obtain ⟨lam, _, hlam_ne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      have hlam_ne : valueSlice V X lam ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hlam_ne0; exact hlam_ne0 rfl
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam_ne
      have hXv : X * v = lam • v := mul_eq_smul_of_mem_valueSlice hv_mem
      refine ⟨v, hv_mem.1, hv_ne, ?_⟩
      rcases hab with hα | hβ
      · -- Express `S * v` in terms of `v` and `U * v`.
        have hSv : S * v = (α⁻¹ * lam) • v - (α⁻¹ * β) • (U * v) := by
          funext i
          have hi := congrFun hXv i
          simp only [X, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul] at hi ⊢
          have hadd : α * (S i * v i) + β * (U i * v i) = lam * v i := by
            calc
              α * (S i * v i) + β * (U i * v i) = (α * S i + β * U i) * v i := by ring
              _ = lam * v i := hi
          have h1 : α * (S i * v i) = lam * v i - β * (U i * v i) := eq_sub_of_add_eq hadd
          calc
            S i * v i = α⁻¹ * (α * (S i * v i)) := by rw [inv_mul_cancel_left₀ hα]
            _ = α⁻¹ * (lam * v i - β * (U i * v i)) := by rw [h1]
            _ = α⁻¹ * lam * v i - α⁻¹ * β * (U i * v i) := by ring
        have hsub : Submodule.span F ({v, S * v, U * v} : Set (ι → F)) ≤
            Submodule.span F ({v, U * v} : Set (ι → F)) := by
          rw [Submodule.span_le]
          intro x hx
          rcases hx with rfl | rfl | rfl
          · exact Submodule.subset_span (Set.mem_insert x _)
          · rw [hSv]
            exact Submodule.sub_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert v _)))
              (Submodule.smul_mem _ _ (Submodule.subset_span
                (Set.mem_insert_of_mem v (Set.mem_singleton (U * v)))))
          · exact Submodule.subset_span (Set.mem_insert_of_mem v (Set.mem_singleton (U * v)))
        have hpair : finrank F (Submodule.span F ({v, U * v} : Set (ι → F))) ≤ 2 := by
          have h := finrank_span_le_card (R := F) ({v, U * v} : Set (ι → F))
          exact h.trans (by
            have hle : ({v, U * v} : Finset (ι → F)).card ≤ 2 :=
              (Finset.card_insert_le _ _).trans (by simp)
            simpa using hle)
        exact (Submodule.finrank_mono hsub).trans hpair
      · -- Express `U * v` in terms of `v` and `S * v`.
        have hUv : U * v = (β⁻¹ * lam) • v - (β⁻¹ * α) • (S * v) := by
          funext i
          have hi := congrFun hXv i
          simp only [X, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul] at hi ⊢
          have hadd : β * (U i * v i) + α * (S i * v i) = lam * v i := by
            calc
              β * (U i * v i) + α * (S i * v i) = (α * S i + β * U i) * v i := by ring
              _ = lam * v i := hi
          have h1 : β * (U i * v i) = lam * v i - α * (S i * v i) := eq_sub_of_add_eq hadd
          calc
            U i * v i = β⁻¹ * (β * (U i * v i)) := by rw [inv_mul_cancel_left₀ hβ]
            _ = β⁻¹ * (lam * v i - α * (S i * v i)) := by rw [h1]
            _ = β⁻¹ * lam * v i - β⁻¹ * α * (S i * v i) := by ring
        have hsub : Submodule.span F ({v, S * v, U * v} : Set (ι → F)) ≤
            Submodule.span F ({v, S * v} : Set (ι → F)) := by
          rw [Submodule.span_le]
          intro x hx
          rcases hx with rfl | rfl | rfl
          · exact Submodule.subset_span (Set.mem_insert x _)
          · exact Submodule.subset_span (Set.mem_insert_of_mem v (Set.mem_singleton (S * v)))
          · rw [hUv]
            exact Submodule.sub_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert v _)))
              (Submodule.smul_mem _ _ (Submodule.subset_span
                (Set.mem_insert_of_mem v (Set.mem_singleton (S * v)))))
        have hpair : finrank F (Submodule.span F ({v, S * v} : Set (ι → F))) ≤ 2 := by
          have h := finrank_span_le_card (R := F) ({v, S * v} : Set (ι → F))
          exact h.trans (by
            have hle : ({v, S * v} : Finset (ι → F)).card ≤ 2 :=
              (Finset.card_insert_le _ _).trans (by simp)
            simpa using hle)
        exact (Submodule.finrank_mono hsub).trans hpair

end DiagonalAlgebra

/-! ### Section 3: Extension-Field Decomposition Setup and Tensor Slices -/

/-- Concision on mode `B`: `x ↦ T(·, x, ·)` is injective on `Vec B`. -/
def ConciseB {A B C : Type} [Fintype B] (T : TensorF2 A B C) : Prop :=
  ∀ x : Vec B, (∀ a c, ∑ b, T a b c * x b = 0) → x = 0

/-- Concision on mode `C`: `h ↦ T^h` is injective on `Vec C`. -/
def ConciseC {A B C : Type} [Fintype C] (T : TensorF2 A B C) : Prop :=
  ∀ h : Vec C, (∀ a b, ∑ c, h c * T a b c = 0) → h = 0

/-- Evaluate an `F`-valued mask `u : A → F` on a binary label `a : Vec A`. -/
def evalMask {F A : Type} [Field F] [CharP F 2] [Fintype A]
    (u : A → F) (a : Vec A) : F :=
  ∑ i : A, f2Hom F (a i) * u i

lemma evalMask_zero {F A : Type} [Field F] [CharP F 2] [Fintype A] (u : A → F) :
    evalMask u 0 = 0 := by
  simp [evalMask]

lemma evalMask_add_vec {F A : Type} [Field F] [CharP F 2] [Fintype A]
    (u : A → F) (a₁ a₂ : Vec A) :
    evalMask u (a₁ + a₂) = evalMask u a₁ + evalMask u a₂ := by
  simp only [evalMask, Pi.add_apply, map_add, add_mul, sum_add_distrib]

lemma evalMask_add_mask {F A : Type} [Field F] [CharP F 2] [Fintype A]
    (u₁ u₂ : A → F) (a : Vec A) :
    evalMask (u₁ + u₂) a = evalMask u₁ a + evalMask u₂ a := by
  simp only [evalMask, Pi.add_apply, mul_add, sum_add_distrib]

lemma evalMask_smul_mask {F A : Type} [Field F] [CharP F 2] [Fintype A]
    (c : F) (u : A → F) (a : Vec A) :
    evalMask (c • u) a = c * evalMask u a := by
  simp only [evalMask, Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_sum]

/-- Binary-linear independence of a normalization mask `L : A → F`: every nonzero binary label
    has nonzero evaluation `a(L) ≠ 0`. -/
def BinaryLinIndep {F A : Type} [Field F] [CharP F 2] [Fintype A] (L : A → F) : Prop :=
  ∀ a : Vec A, a ≠ 0 → evalMask L a ≠ 0

/-- Slice map `T_u : B_F →ₗ[F] C_F` for an extension mask `u : A → F`. -/
def sliceMap {F A B C : Type} [Field F] [CharP F 2] [Fintype A] [Fintype B]
    (T : TensorF2 A B C) (u : A → F) : (B → F) →ₗ[F] (C → F) where
  toFun x c := ∑ a : A, ∑ b : B, u a * f2Hom F (T a b c) * x b
  map_add' x y := by
    funext c
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r x := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    ring

/-- Adjoint slice map `T_u^* : C_F^* →ₗ[F] B_F^*` for an extension mask `u : A → F`. -/
def sliceAdj {F A B C : Type} [Field F] [CharP F 2] [Fintype A] [Fintype C]
    (T : TensorF2 A B C) (u : A → F) : (C → F) →ₗ[F] (B → F) where
  toFun h b := ∑ a : A, ∑ c : C, u a * f2Hom F (T a b c) * h c
  map_add' h₁ h₂ := by
    funext b
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r h := by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro c _
    ring

lemma sliceAdj_add_mask {F A B C : Type} [Field F] [CharP F 2] [Fintype A] [Fintype C]
    (T : TensorF2 A B C) (u₁ u₂ : A → F) (h : C → F) :
    sliceAdj T (u₁ + u₂) h = sliceAdj T u₁ h + sliceAdj T u₂ h := by
  funext b
  simp only [sliceAdj, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_mul, sum_add_distrib]

lemma sliceAdj_smul_mask {F A B C : Type} [Field F] [CharP F 2] [Fintype A] [Fintype C]
    (T : TensorF2 A B C) (r : F) (u : A → F) (h : C → F) :
    sliceAdj T (r • u) h = r • sliceAdj T u h := by
  funext b
  simp only [sliceAdj, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro c _
  ring

lemma dotE_sliceMap {F A B C : Type} [Field F] [CharP F 2]
    [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (u : A → F) (h : C → F) (x : B → F) :
    dotE h (sliceMap T u x) = dotE (sliceAdj T u h) x := by
  simp only [dotE, sliceMap, sliceAdj, LinearMap.coe_mk, AddHom.coe_mk, mul_sum, sum_mul]
  have h1 : ∀ a : A,
      (∑ c : C, ∑ b : B, h c * (u a * f2Hom F (T a b c) * x b)) =
      ∑ b : B, ∑ c : C, u a * f2Hom F (T a b c) * h c * x b := by
    intro a
    rw [sum_comm]
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro c _
    ring
  calc
    (∑ c : C, ∑ a : A, ∑ b : B, h c * (u a * f2Hom F (T a b c) * x b))
        = ∑ a : A, ∑ c : C, ∑ b : B, h c * (u a * f2Hom F (T a b c) * x b) := sum_comm
    _ = ∑ a : A, ∑ b : B, ∑ c : C, u a * f2Hom F (T a b c) * h c * x b :=
          sum_congr rfl fun a _ => h1 a
    _ = ∑ b : B, ∑ a : A, ∑ c : C, u a * f2Hom F (T a b c) * h c * x b := sum_comm

/-- For any nonzero binary `h`, `T_L^* h ≠ 0` when `L` is binary-linearly independent and `T` is
    concise on mode `C`. -/
lemma sliceAdj_L_binary_ne_zero {F A B C : Type} [Field F] [CharP F 2]
    [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} (hC : ConciseC T) {L : A → F} (hL : BinaryLinIndep L)
    {h : Vec C} (hh : h ≠ 0) :
    sliceAdj T L (liftVec F h) ≠ 0 := by
  intro h0
  apply hh
  apply hC h
  intro a b
  have hb := congrFun h0 b
  have heval : evalMask L (fun a' => ∑ c, h c * T a' b c) = 0 := by
    have hre : evalMask L (fun a' => ∑ c, h c * T a' b c) =
        ∑ a' : A, ∑ c : C, L a' * f2Hom F (T a' b c) * liftVec F h c := by
      simp only [evalMask, liftVec, map_sum, map_mul, sum_mul]
      apply sum_congr rfl; intro a' _
      apply sum_congr rfl; intro c _
      ring
    rw [hre]
    exact hb
  have hcol0 : (fun a' => ∑ c, h c * T a' b c) = 0 := by
    by_contra hne
    exact hL _ hne heval
  exact congrFun hcol0 a

/-- Remove zero terms from a binary decomposition `Fits T r`. -/
lemma fits_nonzero_terms {A B C : Type} {T : TensorF2 A B C} {r : ℕ}
    (h : Fits T r) :
    ∃ (s : Finset ℕ) (p : ℕ → Product A B C),
      s.card ≤ r ∧ T = expand s p ∧
      ∀ i ∈ s, (p i).x ≠ 0 ∧ (p i).y ≠ 0 ∧ (p i).z ≠ 0 := by
  obtain ⟨s₀, p, hs₀, rfl⟩ := h
  let s := s₀.filter fun i => (p i).x ≠ 0 ∧ (p i).y ≠ 0 ∧ (p i).z ≠ 0
  refine ⟨s, p, (Finset.card_le_card (Finset.filter_subset _ _)).trans hs₀, ?_, ?_⟩
  · funext a b c
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hnot
    have hfail : ¬((p i).x ≠ 0 ∧ (p i).y ≠ 0 ∧ (p i).z ≠ 0) := fun hgood =>
      hnot (Finset.mem_filter.mpr ⟨hi, hgood⟩)
    by_cases hx : (p i).x = 0
    · simp [hx]
    by_cases hy : (p i).y = 0
    · simp [hy]
    have hz : (p i).z = 0 := by
      by_contra hnz; exact hfail ⟨hx, hy, hnz⟩
    simp [hz]
  · intro i hi
    exact (Finset.mem_filter.mp hi).2

/-- Active decomposition data over `F`: normalized words `m(u)`, `β`, `W`, `γ`. -/
structure Decomp (F : Type) [Field F] [CharP F 2]
    {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (L : A → F) where
  s : Finset ℕ
  p : ℕ → Product A B C
  eq : T = expand s p
  nz : ∀ i ∈ s, (p i).x ≠ 0 ∧ (p i).y ≠ 0 ∧ (p i).z ≠ 0
  hL : BinaryLinIndep L

namespace Decomp
variable {F A B C : Type} [Field F] [CharP F 2]
  [Fintype A] [Fintype B] [Fintype C]
  {T : TensorF2 A B C} {L : A → F}

abbrev Idx (D : Decomp F T L) := ↥D.s

def aL (D : Decomp F T L) (i : D.Idx) : F := evalMask L (D.p i.1).x

lemma aL_ne_zero (D : Decomp F T L) (i : D.Idx) : D.aL i ≠ 0 :=
  D.hL (D.p i.1).x (D.nz i.1 i.2).1

/-- Diagonal word `m(u)_i = a_i(u) / a_i(L)`. -/
def wordM (D : Decomp F T L) (u : A → F) : D.Idx → F :=
  fun i => evalMask u (D.p i.1).x / D.aL i

lemma wordM_L (D : Decomp F T L) : D.wordM L = 1 := by
  funext i
  exact div_self (D.aL_ne_zero i)

lemma wordM_add (D : Decomp F T L) (u₁ u₂ : A → F) :
    D.wordM (u₁ + u₂) = D.wordM u₁ + D.wordM u₂ := by
  funext i
  simp only [wordM, evalMask_add_mask, add_div, Pi.add_apply]

lemma wordM_smul (D : Decomp F T L) (c : F) (u : A → F) :
    D.wordM (c • u) = c • D.wordM u := by
  funext i
  simp only [wordM, evalMask_smul_mask, mul_div_assoc, Pi.smul_apply, smul_eq_mul]

/-- Linear map `β : B_F →ₗ[F] (s → F)` sending `x ↦ (b_i(x))_i`. -/
def betaLin (D : Decomp F T L) : (B → F) →ₗ[F] (D.Idx → F) where
  toFun x i := ∑ b : B, f2Hom F ((D.p i.1).y b) * x b
  map_add' x y := by funext i; simp [mul_add, sum_add_distrib]
  map_smul' c x := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl; intro b _; ring

/-- Linear map `W : (s → F) →ₗ[F] C_F` sending `v ↦ ∑_i a_i(L) w_i v_i`. -/
def WLin (D : Decomp F T L) : (D.Idx → F) →ₗ[F] (C → F) where
  toFun v c := ∑ i : D.Idx, D.aL i * f2Hom F ((D.p i.1).z c) * v i
  map_add' u v := by funext c; simp [mul_add, sum_add_distrib]
  map_smul' r v := by
    funext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl; intro i _; ring

/-- Linear map `γ = W^* : C_F^* →ₗ[F] (s → F)` sending `h ↦ (a_i(L) (h · w_i))_i`. -/
def gammaLin (D : Decomp F T L) : (C → F) →ₗ[F] (D.Idx → F) where
  toFun h i := D.aL i * ∑ c : C, f2Hom F ((D.p i.1).z c) * h c
  map_add' h₁ h₂ := by
    funext i; simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r h := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl; intro c _; ring

lemma sliceMap_eq (D : Decomp F T L) (u : A → F) (x : B → F) :
    sliceMap T u x = D.WLin (D.wordM u * D.betaLin x) := by
  funext c
  conv_lhs => rw [D.eq]
  simp only [sliceMap, WLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, wordM, betaLin,
    expand, map_sum, map_mul]
  -- Swap sums to put `i ∈ D.s` outermost.
  have h1 : ∀ a : A,
      (∑ b : B, u a * (∑ n ∈ D.s, f2Hom F ((D.p n).x a) * f2Hom F ((D.p n).y b) *
        f2Hom F ((D.p n).z c)) * x b) =
      ∑ n ∈ D.s, ∑ b : B, u a * (f2Hom F ((D.p n).x a) * f2Hom F ((D.p n).y b) *
        f2Hom F ((D.p n).z c)) * x b := by
    intro a
    simp_rw [mul_sum, sum_mul]
    rw [sum_comm]
  simp_rw [h1]
  rw [sum_comm]
  rw [← Finset.sum_coe_sort D.s]
  apply sum_congr rfl
  intro i _
  have haL : D.aL i * (evalMask u (D.p i.1).x / D.aL i) = evalMask u (D.p i.1).x :=
    mul_div_cancel₀ _ (D.aL_ne_zero i)
  calc
    (∑ a : A, ∑ b : B, u a * (f2Hom F ((D.p i.1).x a) * f2Hom F ((D.p i.1).y b) *
        f2Hom F ((D.p i.1).z c)) * x b)
        = evalMask u (D.p i.1).x * f2Hom F ((D.p i.1).z c) *
            ∑ b : B, f2Hom F ((D.p i.1).y b) * x b := by
          simp only [evalMask, mul_sum, sum_mul]
          rw [sum_comm]
          apply sum_congr rfl; intro a _
          apply sum_congr rfl; intro b _
          ring
    _ = D.aL i * f2Hom F ((D.p i.1).z c) *
          (evalMask u (D.p i.1).x / D.aL i * ∑ b : B, f2Hom F ((D.p i.1).y b) * x b) := by
          conv_lhs => rw [← haL]
          ring

lemma dotE_gammaLin (D : Decomp F T L) (h : C → F) (v : D.Idx → F) :
    dotE (D.gammaLin h) v = dotE h (D.WLin v) := by
  simp only [dotE, gammaLin, WLin, LinearMap.coe_mk, AddHom.coe_mk, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro i _
  ring

lemma sliceAdj_eq (D : Decomp F T L) (u : A → F) (h : C → F) :
    sliceAdj T u h =
      fun b => ∑ i : D.Idx, f2Hom F ((D.p i.1).y b) * D.wordM u i * D.gammaLin h i := by
  funext b
  have hdot := dotE_sliceMap T u h (Pi.single b (1 : F))
  rw [D.sliceMap_eq, ← D.dotE_gammaLin] at hdot
  have hlhs : dotE (sliceAdj T u h) (Pi.single b (1 : F)) = sliceAdj T u h b := by
    simp [dotE, Pi.single_apply]
  rw [hlhs] at hdot
  rw [← hdot]
  simp only [dotE, Pi.mul_apply, betaLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  apply sum_congr rfl
  intro i _
  have hb : (∑ b' : B, f2Hom F ((D.p i.1).y b') * (if b' = b then (1 : F) else 0)) =
      f2Hom F ((D.p i.1).y b) := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb']
    · intro hnot; exact (hnot (mem_univ b)).elim
  rw [hb]
  ring

lemma betaLin_injective (D : Decomp F T L) (hB : ConciseB T) :
    Function.Injective D.betaLin := by
  -- Use `binary_inj_iff` on the binary matrix `M : Matrix (A × C) B K` of `T`.
  let M : Matrix (A × C) B K := fun ac b => T ac.1 b ac.2
  have hM_inj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    apply hB x
    intro a c
    have hac : M.mulVec x (a, c) = 0 := congrFun hx (a, c)
    simpa [M, Matrix.mulVec, dotProduct] using hac
  have hMF_inj := (binary_inj_iff F M).mpr hM_inj
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hbeta0 : D.betaLin x = 0 := hx
  apply hMF_inj
  rw [map_zero]
  funext ac
  rcases ac with ⟨a, c⟩
  have hsl := congrFun (D.sliceMap_eq (Pi.single a 1) x) c
  rw [hbeta0, mul_zero, map_zero, Pi.zero_apply] at hsl
  have hlhs : sliceMap T (Pi.single a (1 : F)) x c =
      (M.map (f2Hom F)).mulVec x (a, c) := by
    simp only [sliceMap, LinearMap.coe_mk, AddHom.coe_mk, M, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single a]
    · apply sum_congr rfl; intro b _; simp only [Pi.single_eq_same, one_mul]; rfl
    · intro a' _ ha'
      apply sum_eq_zero; intro b _; simp [ha']
    · intro hnot; exact (hnot (mem_univ a)).elim
  change (M.map (f2Hom F)).mulVec x (a, c) = 0
  rw [← hlhs]
  exact hsl

lemma gammaLin_injective (D : Decomp F T L) (hC : ConciseC T) :
    Function.Injective D.gammaLin := by
  let M : Matrix (A × B) C K := fun ab c => T ab.1 ab.2 c
  have hM_inj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro h hh
    apply hC h
    intro a b
    have hab : M.mulVec h (a, b) = 0 := congrFun hh (a, b)
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using hab
  have hMF_inj := (binary_inj_iff F M).mpr hM_inj
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro h hh
  have hgam0 : D.gammaLin h = 0 := hh
  apply hMF_inj
  rw [map_zero]
  funext ab
  rcases ab with ⟨a, b⟩
  have hsl := congrFun (D.sliceAdj_eq (Pi.single a 1) h) b
  rw [hgam0] at hsl
  rw [show (∑ i : D.Idx, f2Hom F ((D.p i.1).y b) * D.wordM (Pi.single a 1) i *
      (0 : D.Idx → F) i) = 0 from by simp] at hsl
  have hlhs : sliceAdj T (Pi.single a (1 : F)) h b =
      (M.map (f2Hom F)).mulVec h (a, b) := by
    simp only [sliceAdj, LinearMap.coe_mk, AddHom.coe_mk, M, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single a]
    · apply sum_congr rfl; intro c _; simp only [Pi.single_eq_same, one_mul]; rfl
    · intro a' _ ha'
      apply sum_eq_zero; intro c _; simp [ha']
    · intro hnot; exact (hnot (mem_univ a)).elim
  change (M.map (f2Hom F)).mulVec h (a, b) = 0
  rw [← hlhs]
  exact hsl

/-- Binary support descent for `γ`: for any subset `S ⊆ D.s`, the `F`-subspace of `h : C → F`
    whose word `γ(h)` vanishes outside `S` is spanned by its binary vectors and has dimension
    equal to the binary dimension `dim_K { h : Vec C | ∀ i ∈ D.s \ S, dot h (D.p i).z = 0 }`. -/
lemma gamma_support_binary_descent (D : Decomp F T L) (S : Finset ℕ) :
    let outIdx := D.s \ S
    let UF : Submodule F (C → F) :=
      { carrier := { h | ∀ i : D.Idx, i.1 ∉ S → D.gammaLin h i = 0 }
        zero_mem' := fun _ _ => by simp
        add_mem' := fun {h₁ h₂} h1 h2 i hi => by
          rw [map_add, Pi.add_apply, h1 i hi, h2 i hi, add_zero]
        smul_mem' := fun c h hh i hi => by
          rw [map_smul, Pi.smul_apply, hh i hi, smul_zero] }
    let UK : Submodule K (Vec C) :=
      { carrier := { h | ∀ i ∈ outIdx, dot h (D.p i).z = 0 }
        zero_mem' := fun _ _ => by simp [dot]
        add_mem' := fun {h₁ h₂} h1 h2 i hi => by
          change ∑ c, (h₁ c + h₂ c) * (D.p i).z c = 0
          simp_rw [add_mul, sum_add_distrib]
          rw [show (∑ c, h₁ c * (D.p i).z c) = dot h₁ (D.p i).z from rfl,
            show (∑ c, h₂ c * (D.p i).z c) = dot h₂ (D.p i).z from rfl, h1 i hi, h2 i hi, add_zero]
        smul_mem' := fun r h hh i hi => by
          change ∑ c, (r * h c) * (D.p i).z c = 0
          simp_rw [mul_assoc, ← mul_sum]
          rw [show (∑ c, h c * (D.p i).z c) = dot h (D.p i).z from rfl, hh i hi, mul_zero] }
    UF = Submodule.span F (liftVec F '' (UK : Set (Vec C))) ∧
    finrank F UF = finrank K UK := by
  intro outIdx UF UK
  let M : Matrix (↥outIdx) C K := fun i c => (D.p i.1).z c
  have hUK_eq : UK = LinearMap.ker M.mulVecLin := by
    ext h
    simp only [UK, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, LinearMap.mem_ker]
    constructor
    · intro hh
      funext i
      change ∑ c, (D.p i.1).z c * h c = 0
      simpa [dot, mul_comm] using hh i.1 i.2
    · intro hh i hi
      have h0 : M.mulVec h ⟨i, hi⟩ = 0 := congrFun hh ⟨i, hi⟩
      simpa [dot, M, Matrix.mulVec, dotProduct, mul_comm] using h0
  have hUF_eq : UF = LinearMap.ker (M.map (f2Hom F)).mulVecLin := by
    ext h
    simp only [UF, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, LinearMap.mem_ker]
    constructor
    · intro hh
      funext i
      have hiS : i.1 ∈ D.s := (Finset.mem_sdiff.mp i.2).1
      have hiNot : i.1 ∉ S := (Finset.mem_sdiff.mp i.2).2
      have hg0 : D.gammaLin h ⟨i.1, hiS⟩ = 0 := hh ⟨i.1, hiS⟩ hiNot
      change D.aL ⟨i.1, hiS⟩ * ∑ c, f2Hom F ((D.p i.1).z c) * h c = 0 at hg0
      exact (mul_eq_zero.mp hg0).resolve_left (D.aL_ne_zero ⟨i.1, hiS⟩)
    · intro hh i hi
      have hiOut : i.1 ∈ outIdx := Finset.mem_sdiff.mpr ⟨i.2, hi⟩
      have h0 : (M.map (f2Hom F)).mulVec h ⟨i.1, hiOut⟩ = 0 := congrFun hh ⟨i.1, hiOut⟩
      change D.aL i * ∑ c, f2Hom F ((D.p i.1).z c) * h c = 0
      change ∑ c, f2Hom F ((D.p i.1).z c) * h c = 0 at h0
      rw [h0, mul_zero]
  rw [hUF_eq, hUK_eq]
  exact ker_map_binary F M

end Decomp

/-! ### Section 4: Part B — Conductors, Dimension Bounds, Transfers, and Coupled Substitution -/

section PartB
variable {F A B C : Type} [Field F] [CharP F 2]
  [Fintype A] [Fintype B] [Fintype C]

/-- Common kernel `Y = ⋂_j ker T_{u_j} ≤ B_F`. -/
def commonKer {k' : ℕ} (T : TensorF2 A B C) (masks : Fin (k' + 1) → A → F) :
    Submodule F (B → F) :=
  ⨅ j : Fin (k' + 1), LinearMap.ker (sliceMap T (masks j))

/-- Concatenated output map `H(h) = (T_{u_j}^* h)_j : C_F^* →ₗ[F] (Fin (k'+1) → B_F^*)`. -/
def HMap {k' : ℕ} (T : TensorF2 A B C) (masks : Fin (k' + 1) → A → F) :
    (C → F) →ₗ[F] (Fin (k' + 1) → B → F) where
  toFun h j := sliceAdj T (masks j) h
  map_add' h₁ h₂ := by funext j; simp [map_add]
  map_smul' c h := by funext j; simp [map_smul]

/-- Joint column map of `H` and `n` transfer tuples `q_0, ..., q_{n-1}`. -/
def jointHMap {k' n : ℕ} (T : TensorF2 A B C) (masks : Fin (k' + 1) → A → F)
    (q : Fin n → Fin (k' + 1) → A → F) :
    ((C → F) × (Fin n → C → F)) →ₗ[F] (Fin (k' + 1) → B → F) where
  toFun p := HMap T masks p.1 + ∑ ℓ : Fin n, HMap T (q ℓ) (p.2 ℓ)
  map_add' p₁ p₂ := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, sum_add_distrib]
    abel
  map_smul' c p := by
    funext j b
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]

/-- Binary injectivity condition for 3 masks: for every nonzero binary `x ∈ Vec B`,
    the three vectors `T_{u_0} x, T_{u_1} x, T_{u_2} x ∈ C_F` are `F`-linearly independent. -/
def BinaryInjective (T : TensorF2 A B C) (masks : Fin 3 → A → F) : Prop :=
  ∀ x : Vec B, x ≠ 0 →
    LinearIndependent F (fun j : Fin 3 => sliceMap T (masks j) (liftVec F x))

/-- Linear transfer system of `n` mask tuples `q_ℓ` with shared linear maps `F_ℓ : B_F^* →ₗ B_F^*`. -/
structure TransferSystem (F : Type) [Field F] [CharP F 2]
    {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) {k' : ℕ} (masks : Fin (k' + 1) → A → F) (n : ℕ) where
  q : Fin n → Fin (k' + 1) → A → F
  Fmap : Fin n → (B → F) →ₗ[F] (B → F)
  compat : ∀ (ℓ : Fin n) (i : Fin (k' + 1)),
    sliceAdj T (q ℓ i) = (Fmap ℓ).comp (sliceAdj T (masks i))
  indep : 0 < n → Function.Injective (jointHMap T masks q)

namespace Decomp

/-- Conductor `(V : M) = { v | ∀ j, m(u_j) * v ∈ V }`. -/
def conductor {k' : ℕ} {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin (k' + 1) → A → F)
    (V : Submodule F (D.Idx → F)) : Submodule F (D.Idx → F) :=
  ⨅ j : Fin (k' + 1), V.comap (diagMul (D.wordM (masks j)))

/-- Product span `M V = span { m(u_j) * v | j, v ∈ V }`. -/
def mulM {k' : ℕ} {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin (k' + 1) → A → F)
    (V : Submodule F (D.Idx → F)) : Submodule F (D.Idx → F) :=
  ⨆ j : Fin (k' + 1), V.map (diagMul (D.wordM (masks j)))

def Jsub {k' : ℕ} {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin (k' + 1) → A → F) : Submodule F (D.Idx → F) :=
  (commonKer T masks).map D.betaLin

def Nsub {T : TensorF2 A B C} {L : A → F} (D : Decomp F T L) : Submodule F (D.Idx → F) :=
  LinearMap.range D.gammaLin

def Dsub {k' : ℕ} {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin (k' + 1) → A → F) : Submodule F (D.Idx → F) :=
  D.conductor masks D.Nsub

def Esub {k' : ℕ} {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin (k' + 1) → A → F) : Submodule F (D.Idx → F) :=
  D.mulM masks (D.Dsub masks)

def Zsub {k' : ℕ} {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin (k' + 1) → A → F) : Submodule F (D.Idx → F) :=
  D.conductor masks (D.Jsub masks)

lemma mem_conductor {k' : ℕ} {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin (k' + 1) → A → F)
    {V : Submodule F (D.Idx → F)} {v : D.Idx → F} :
    v ∈ D.conductor masks V ↔ ∀ j : Fin (k' + 1), D.wordM (masks j) * v ∈ V := by
  simp [conductor, Submodule.mem_iInf, diagMul_apply]

lemma conductor_le {k' : ℕ} {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin (k' + 1) → A → F) (h0 : masks 0 = L)
    (V : Submodule F (D.Idx → F)) :
    D.conductor masks V ≤ V := by
  intro v hv
  have h := (D.mem_conductor masks).mp hv 0
  rwa [h0, D.wordM_L, one_mul] at h

lemma le_mulM {k' : ℕ} {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin (k' + 1) → A → F) (h0 : masks 0 = L)
    (V : Submodule F (D.Idx → F)) :
    V ≤ D.mulM masks V := by
  intro v hv
  refine Submodule.mem_iSup_of_mem 0 ⟨v, hv, ?_⟩
  rw [diagMul_apply, h0, D.wordM_L, one_mul]

lemma mulM_conductor_le {k' : ℕ} {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin (k' + 1) → A → F)
    (V : Submodule F (D.Idx → F)) :
    D.mulM masks (D.conductor masks V) ≤ V := by
  apply iSup_le
  intro j
  rintro _ ⟨v, hv, rfl⟩
  exact (D.mem_conductor masks).mp hv j

lemma finrank_Jsub {k' : ℕ} {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin (k' + 1) → A → F) (hB : ConciseB T) :
    finrank F (D.Jsub masks) = finrank F (commonKer T masks) :=
  (Submodule.equivMapOfInjective D.betaLin (D.betaLin_injective hB) (commonKer T masks)).finrank_eq.symm

lemma finrank_Nsub {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (hC : ConciseC T) :
    finrank F D.Nsub = Fintype.card C := by
  rw [Nsub, LinearMap.finrank_range_of_inj (D.gammaLin_injective hC),
    Module.finrank_fintype_fun_eq_card F]

lemma basic_dim_bounds {k' : ℕ} {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin (k' + 1) → A → F) (h0 : masks 0 = L)
    (hB : ConciseB T) (hC : ConciseC T) :
    finrank F (D.Dsub masks) ≤ finrank F (D.Esub masks) ∧
    finrank F (D.Esub masks) ≤ Fintype.card C ∧
    finrank F (D.Zsub masks) ≤ finrank F (commonKer T masks) := by
  refine ⟨Submodule.finrank_mono (D.le_mulM masks h0 _), ?_, ?_⟩
  · calc
      finrank F (D.Esub masks) ≤ finrank F D.Nsub :=
        Submodule.finrank_mono (D.mulM_conductor_le masks D.Nsub)
      _ = Fintype.card C := D.finrank_Nsub hC
  · calc
      finrank F (D.Zsub masks) ≤ finrank F (D.Jsub masks) :=
        Submodule.finrank_mono (D.conductor_le masks h0 _)
      _ = finrank F (commonKer T masks) := D.finrank_Jsub masks hB

/-- Fundamental orthogonality: `M J ⊥ N`. -/
lemma orth_MJ_N {k' : ℕ} {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin (k' + 1) → A → F)
    (j : Fin (k' + 1)) {v w : D.Idx → F} (hv : v ∈ D.Jsub masks) (hw : w ∈ D.Nsub) :
    dotE (D.wordM (masks j) * v) w = 0 := by
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨h, rfl⟩ := hw
  rw [dotE_comm, D.dotE_gammaLin, ← D.sliceMap_eq]
  have hx0 : sliceMap T (masks j) x = 0 :=
    LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx j)
  rw [hx0, dotE_zero_right]

/-- Two-mask dimension bound (`k = 2`): `2c + y ≤ s.card + d`. -/
theorem two_mask_dim_bound {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin 2 → A → F) (h0 : masks 0 = L)
    (hB : ConciseB T) (hC : ConciseC T) :
    2 * Fintype.card C + finrank F (commonKer T masks) ≤
      D.s.card + finrank F (D.Dsub masks) := by
  let S := D.wordM (masks 1)
  let φ : (D.Nsub × D.Nsub) →ₗ[F] (D.Idx → F) :=
    { toFun := fun p => p.1.1 + S * p.2.1
      map_add' := fun p₁ p₂ => by simp [mul_add]; abel
      map_smul' := fun r p => by
        funext i; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, SetLike.val_smul,
          smul_eq_mul, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]; ring }
  have hker_eq : finrank F (LinearMap.ker φ) = finrank F (D.Dsub masks) := by
    let e : D.Dsub masks ≃ₗ[F] LinearMap.ker φ :=
      { toFun := fun x =>
          have hx0 : x.1 ∈ D.Nsub := D.conductor_le masks h0 D.Nsub x.2
          have hx1 : S * x.1 ∈ D.Nsub := (D.mem_conductor masks).mp x.2 1
          ⟨(⟨S * x.1, hx1⟩, ⟨x.1, hx0⟩), by
            rw [LinearMap.mem_ker]
            change S * x.1 + S * x.1 = 0
            funext i; exact CharTwo.add_self_eq_zero _⟩
        map_add' := fun x y => by ext i <;> simp [mul_add]
        map_smul' := fun r x => by ext i <;> simp [mul_left_comm]
        invFun := fun p => ⟨p.1.2.1, (D.mem_conductor masks).mpr fun j => by
          fin_cases j
          · change D.wordM (masks 0) * p.1.2.1 ∈ D.Nsub
            rw [h0, D.wordM_L, one_mul]; exact p.1.2.2
          · change S * p.1.2.1 ∈ D.Nsub
            have h0' : p.1.1.1 + S * p.1.2.1 = 0 := p.2
            have heq : S * p.1.2.1 = p.1.1.1 := by
              funext i
              have hi : p.1.1.1 i + S i * p.1.2.1 i = 0 := congrFun h0' i
              have hsub : S i * p.1.2.1 i = -p.1.1.1 i := eq_neg_of_add_eq_zero_right hi
              simpa [CharTwo.neg_eq] using hsub
            rw [heq]; exact p.1.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun p => by
          ext i
          · have h0' : p.1.1.1 + S * p.1.2.1 = 0 := p.2
            have hi : p.1.1.1 i + S i * p.1.2.1 i = 0 := congrFun h0' i
            have hsub : S i * p.1.2.1 i = -p.1.1.1 i := eq_neg_of_add_eq_zero_right hi
            simpa [CharTwo.neg_eq] using hsub
          · rfl }
    exact e.finrank_eq.symm
  have horth : ∀ x ∈ LinearMap.range φ, ∀ y ∈ D.Jsub masks, dotE x y = 0 := by
    rintro _ ⟨⟨u, v⟩, rfl⟩ y hy
    change dotE (u.1 + S * v.1) y = 0
    rw [dotE_add_left]
    have h1 : dotE u.1 y = 0 := by
      have := D.orth_MJ_N masks 0 hy u.2
      rwa [h0, D.wordM_L, one_mul, dotE_comm] at this
    have h2 : dotE (S * v.1) y = 0 := by
      have := D.orth_MJ_N masks 1 hy v.2
      have hcomm : dotE (S * v.1) y = dotE (S * y) v.1 := by
        simp only [dotE, Pi.mul_apply]; apply sum_congr rfl; intro i _; ring
      rw [hcomm]
      exact this
    rw [h1, h2, add_zero]
  have hsum := finrank_add_le_of_orthE horth
  have hrn := φ.finrank_range_add_finrank_ker
  rw [Module.finrank_prod, D.finrank_Nsub hC, hker_eq] at hrn
  rw [D.finrank_Jsub masks hB, Fintype.card_coe] at hsum
  omega

/-- Three-mask dimension bound (`k = 3`): `3(c + y) ≤ 2 s.card + d + z`. -/
theorem three_mask_dim_bound {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin 3 → A → F) (h0 : masks 0 = L)
    (hB : ConciseB T) (hC : ConciseC T) :
    3 * (Fintype.card C + finrank F (commonKer T masks)) ≤
      2 * D.s.card + finrank F (D.Dsub masks) + finrank F (D.Zsub masks) := by
  let S := D.wordM (masks 1)
  let U := D.wordM (masks 2)
  -- For any subspace `V ≤ (D.Idx → F)`, build `Φ V : V × V × V →ₗ[F] (D.Idx ⊕ D.Idx → F)`
  -- sending `(a, b, c') ↦ Sum.elim (b + S * a) (c' + U * a)`.
  let mkPhi : (V : Submodule F (D.Idx → F)) →
      (V × V × V) →ₗ[F] (D.Idx ⊕ D.Idx → F) := fun V =>
    { toFun := fun p => Sum.elim (p.2.1.1 + S * p.1.1) (p.2.2.1 + U * p.1.1)
      map_add' := fun p₁ p₂ => by
        funext x; cases x <;> simp [mul_add] <;> abel
      map_smul' := fun r p => by
        funext x; cases x <;>
          simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.mul_apply, Pi.smul_apply,
            SetLike.val_smul, smul_eq_mul, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd] <;>
          ring }
  have hker_dim : ∀ V : Submodule F (D.Idx → F),
      finrank F (LinearMap.ker (mkPhi V)) = finrank F (D.conductor masks V) := by
    intro V
    let e : D.conductor masks V ≃ₗ[F] LinearMap.ker (mkPhi V) :=
      { toFun := fun a =>
          have ha0 : a.1 ∈ V := D.conductor_le masks h0 V a.2
          have ha1 : S * a.1 ∈ V := (D.mem_conductor masks).mp a.2 1
          have ha2 : U * a.1 ∈ V := (D.mem_conductor masks).mp a.2 2
          ⟨(⟨a.1, ha0⟩, ⟨S * a.1, ha1⟩, ⟨U * a.1, ha2⟩), by
            rw [LinearMap.mem_ker]
            funext x
            cases x with
            | inl i => exact CharTwo.add_self_eq_zero _
            | inr i => exact CharTwo.add_self_eq_zero _⟩
        map_add' := fun a b => by
          ext i
          · rfl
          · simp [mul_add]
          · simp [mul_add]
        map_smul' := fun r a => by
          ext i
          · rfl
          · simp [mul_left_comm]
          · simp [mul_left_comm]
        invFun := fun p => ⟨p.1.1.1, (D.mem_conductor masks).mpr fun j => by
          fin_cases j
          · change D.wordM (masks 0) * p.1.1.1 ∈ V
            rw [h0, D.wordM_L, one_mul]; exact p.1.1.2
          · change S * p.1.1.1 ∈ V
            have h1 : p.1.2.1.1 + S * p.1.1.1 = 0 := funext fun i => congrFun p.2 (Sum.inl i)
            have heq : S * p.1.1.1 = p.1.2.1.1 := by
              funext i
              have hi : p.1.2.1.1 i + S i * p.1.1.1 i = 0 := congrFun h1 i
              simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hi
            rw [heq]; exact p.1.2.1.2
          · change U * p.1.1.1 ∈ V
            have h2 : p.1.2.2.1 + U * p.1.1.1 = 0 := funext fun i => congrFun p.2 (Sum.inr i)
            have heq : U * p.1.1.1 = p.1.2.2.1 := by
              funext i
              have hi : p.1.2.2.1 i + U i * p.1.1.1 i = 0 := congrFun h2 i
              simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hi
            rw [heq]; exact p.1.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun p => by
          ext i
          · rfl
          · have h1 : p.1.2.1.1 + S * p.1.1.1 = 0 := funext fun k => congrFun p.2 (Sum.inl k)
            have hi : p.1.2.1.1 i + S i * p.1.1.1 i = 0 := congrFun h1 i
            simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hi
          · have h2 : p.1.2.2.1 + U * p.1.1.1 = 0 := funext fun k => congrFun p.2 (Sum.inr k)
            have hi : p.1.2.2.1 i + U i * p.1.1.1 i = 0 := congrFun h2 i
            simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hi }
    exact e.finrank_eq.symm
  -- Swap the two halves of `D.Idx ⊕ D.Idx → F` so the twisted pairing becomes standard `dotE`.
  let swapSum : (D.Idx ⊕ D.Idx → F) ≃ₗ[F] (D.Idx ⊕ D.Idx → F) :=
    LinearEquiv.funCongrLeft F F (Equiv.sumComm D.Idx D.Idx)
  let R_J := LinearMap.range (mkPhi (D.Jsub masks))
  let R_N := (LinearMap.range (mkPhi D.Nsub)).map swapSum.toLinearMap
  have horth : ∀ x ∈ R_J, ∀ y ∈ R_N, dotE x y = 0 := by
    rintro _ ⟨⟨a, b, c'⟩, rfl⟩ _ ⟨_, ⟨⟨a', b', c''⟩, rfl⟩, rfl⟩
    change dotE (Sum.elim (b.1 + S * a.1) (c'.1 + U * a.1))
      (swapSum (Sum.elim (b'.1 + S * a'.1) (c''.1 + U * a'.1))) = 0
    have hdot : dotE (Sum.elim (b.1 + S * a.1) (c'.1 + U * a.1))
        (swapSum (Sum.elim (b'.1 + S * a'.1) (c''.1 + U * a'.1))) =
        dotE (b.1 + S * a.1) (c''.1 + U * a'.1) +
        dotE (c'.1 + U * a.1) (b'.1 + S * a'.1) := by
      simp [dotE, Fintype.sum_sum_type, swapSum]
    rw [hdot, dotE_add_left, dotE_add_right, dotE_add_right,
      dotE_add_left, dotE_add_right, dotE_add_right]
    have h0_orth : ∀ v ∈ D.Jsub masks, ∀ w ∈ D.Nsub, dotE v w = 0 := by
      intro v hv w hw
      have := D.orth_MJ_N masks 0 hv hw
      rwa [h0, D.wordM_L, one_mul] at this
    have h1_orth : ∀ v ∈ D.Jsub masks, ∀ w ∈ D.Nsub, dotE (S * v) w = 0 :=
      fun v hv w hw => D.orth_MJ_N masks 1 hv hw
    have h2_orth : ∀ v ∈ D.Jsub masks, ∀ w ∈ D.Nsub, dotE (U * v) w = 0 :=
      fun v hv w hw => D.orth_MJ_N masks 2 hv hw
    have h1_orth' : ∀ v ∈ D.Jsub masks, ∀ w ∈ D.Nsub, dotE v (S * w) = 0 := by
      intro v hv w hw
      have : dotE v (S * w) = dotE (S * v) w := by
        simp only [dotE, Pi.mul_apply]; apply sum_congr rfl; intro i _; ring
      rw [this]; exact h1_orth v hv w hw
    have h2_orth' : ∀ v ∈ D.Jsub masks, ∀ w ∈ D.Nsub, dotE v (U * w) = 0 := by
      intro v hv w hw
      have : dotE v (U * w) = dotE (U * v) w := by
        simp only [dotE, Pi.mul_apply]; apply sum_congr rfl; intro i _; ring
      rw [this]; exact h2_orth v hv w hw
    rw [h0_orth b.1 b.2 c''.1 c''.2, h2_orth' b.1 b.2 a'.1 a'.2,
      h1_orth a.1 a.2 c''.1 c''.2, h0_orth c'.1 c'.2 b'.1 b'.2,
      h1_orth' c'.1 c'.2 a'.1 a'.2, h2_orth a.1 a.2 b'.1 b'.2]
    have hSU : dotE (S * a.1) (U * a'.1) = dotE (U * a.1) (S * a'.1) := by
      simp only [dotE, Pi.mul_apply]; apply sum_congr rfl; intro i _; ring
    rw [zero_add, zero_add, zero_add, zero_add, zero_add, hSU]
    exact CharTwo.add_self_eq_zero _
  have hsum := finrank_add_le_of_orthE horth
  have hRN_dim : finrank F R_N = finrank F (LinearMap.range (mkPhi D.Nsub)) :=
    (Submodule.equivMapOfInjective swapSum.toLinearMap swapSum.injective _).finrank_eq.symm
  have hrnJ := (mkPhi (D.Jsub masks)).finrank_range_add_finrank_ker
  have hrnN := (mkPhi D.Nsub).finrank_range_add_finrank_ker
  rw [Module.finrank_prod, Module.finrank_prod, D.finrank_Jsub masks hB, hker_dim] at hrnJ
  rw [Module.finrank_prod, Module.finrank_prod, D.finrank_Nsub hC, hker_dim] at hrnN
  rw [hRN_dim, Fintype.card_sum, Fintype.card_coe] at hsum
  change finrank F R_J + finrank F (D.Zsub masks) =
    finrank F (commonKer T masks) + (finrank F (commonKer T masks) + finrank F (commonKer T masks))
    at hrnJ
  change finrank F (LinearMap.range (mkPhi D.Nsub)) + finrank F (D.Dsub masks) =
    Fintype.card C + (Fintype.card C + Fintype.card C) at hrnN
  omega

/-- Binary injectivity implies every nonzero mask combination `m_α` is injective on `β(B_F)`. -/
theorem binary_injective_mul {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin 3 → A → F)
    (hfree : BinaryInjective T masks)
    (α : Fin 3 → F) (hα : α ≠ 0) :
    ∀ x : B → F, (∑ j : Fin 3, α j • D.wordM (masks j)) * D.betaLin x = 0 → x = 0 := by
  intro x hkill
  by_contra hx_ne
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : B, x b₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx_ne (funext hall)
  -- Consider the binary kernel `kerX = { y : Vec B | ∑ b, f2Hom F (y b) * x b = 0 } ≤ Vec B`.
  let kerX : Submodule K (Vec B) :=
    { carrier := { y | ∑ b : B, f2Hom F (y b) * x b = 0 }
      zero_mem' := by simp
      add_mem' := fun {y₁ y₂} h1 h2 => by
        change ∑ b : B, f2Hom F (y₁ b + y₂ b) * x b = 0
        simp_rw [map_add, add_mul, sum_add_distrib]
        rw [h1, h2, add_zero]
      smul_mem' := fun r y hy => by
        change ∑ b : B, f2Hom F (r * y b) * x b = 0
        simp_rw [map_mul, mul_assoc, ← mul_sum]
        rw [hy, mul_zero] }
  have he_not : Pi.single (M := fun _ => K) b₀ (1 : K) ∉ kerX := by
    intro hmem
    have h0 : ∑ b : B, f2Hom F (Pi.single (M := fun _ => K) b₀ (1 : K) b) * x b = 0 := hmem
    rw [Finset.sum_eq_single b₀] at h0
    · simp only [Pi.single_eq_same, map_one, one_mul] at h0
      exact hb₀ h0
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro hnot; exact (hnot (mem_univ b₀)).elim
  rw [← orthE_orthE kerX] at he_not
  simp only [mem_orthE] at he_not
  push Not at he_not
  obtain ⟨x₀, hx₀_orth, hx₀_dot⟩ := he_not
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0; rw [h0, dotE_zero_left] at hx₀_dot; exact hx₀_dot rfl
  -- Every coordinate where `β(x)_i = 0` also has `β(liftVec F x₀)_i = 0`.
  have hbeta_supp : ∀ i : D.Idx, D.betaLin x i = 0 → D.betaLin (liftVec F x₀) i = 0 := by
    intro i hbi
    have hy_mem : (D.p i.1).y ∈ kerX := hbi
    have hdot0 : dotE (D.p i.1).y x₀ = 0 := hx₀_orth (D.p i.1).y hy_mem
    change ∑ b : B, f2Hom F ((D.p i.1).y b) * f2Hom F (x₀ b) = 0
    have hsum_hom : (∑ b : B, f2Hom F ((D.p i.1).y b) * f2Hom F (x₀ b)) =
        f2Hom F (dotE (D.p i.1).y x₀) := by
      simp only [dotE, map_sum, map_mul]
    rw [hsum_hom, hdot0, map_zero]
  -- Hence `(∑ j, α j • wordM (masks j)) * β(liftVec F x₀) = 0`.
  have hkill₀ : (∑ j : Fin 3, α j • D.wordM (masks j)) * D.betaLin (liftVec F x₀) = 0 := by
    funext i
    have hi := congrFun hkill i
    simp only [Pi.mul_apply, Pi.zero_apply] at hi ⊢
    rcases mul_eq_zero.mp hi with hm0 | hbi
    · rw [hm0, zero_mul]
    · rw [hbeta_supp i hbi, mul_zero]
  -- Apply `WLin` to contradict `hfree x₀ hx₀_ne`.
  have hlin : ∑ j : Fin 3, α j • sliceMap T (masks j) (liftVec F x₀) = 0 := by
    calc
      ∑ j : Fin 3, α j • sliceMap T (masks j) (liftVec F x₀)
          = ∑ j : Fin 3, α j • D.WLin (D.wordM (masks j) * D.betaLin (liftVec F x₀)) := by
            simp_rw [D.sliceMap_eq]
      _ = D.WLin ((∑ j : Fin 3, α j • D.wordM (masks j)) * D.betaLin (liftVec F x₀)) := by
            rw [Finset.sum_mul, map_sum]
            apply sum_congr rfl; intro j _
            rw [← map_smul]; congr 1
            funext i; simp [mul_assoc]
      _ = 0 := by rw [hkill₀, map_zero]
  have hα0 := Fintype.linearIndependent_iff.mp (hfree x₀ hx₀_ne) α hlin
  exact hα (funext hα0)

/-- Corollary of Small Growth Lemma + Binary Injectivity: `Z = ⊥` or `dim (M Z) ≥ z + 2`,
    hence `z ≤ y - 2` (equivalently `z ≤ max 0 (y - 2)`). -/
theorem binary_injective_Z_growth {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin 3 → A → F) (h0 : masks 0 = L)
    (hB : ConciseB T) (hfree : BinaryInjective T masks) :
    (D.Zsub masks ≠ ⊥ → finrank F (D.Zsub masks) + 2 ≤ finrank F (D.mulM masks (D.Zsub masks))) ∧
    finrank F (D.Zsub masks) ≤ finrank F (commonKer T masks) - 2 := by
  have hmul_eq : D.mulM masks (D.Zsub masks) =
      D.Zsub masks ⊔ (D.Zsub masks).map (diagMul (D.wordM (masks 1))) ⊔
        (D.Zsub masks).map (diagMul (D.wordM (masks 2))) := by
    unfold mulM
    have h3 : (⨆ j : Fin 3, (D.Zsub masks).map (diagMul (D.wordM (masks j)))) =
        (D.Zsub masks).map (diagMul (D.wordM (masks 0))) ⊔
        (D.Zsub masks).map (diagMul (D.wordM (masks 1))) ⊔
        (D.Zsub masks).map (diagMul (D.wordM (masks 2))) := by
      apply le_antisymm
      · apply iSup_le; intro j; fin_cases j
        · exact le_sup_left.trans le_sup_left
        · exact le_sup_right.trans le_sup_left
        · exact le_sup_right
      · exact sup_le
          (sup_le (le_iSup (fun j : Fin 3 => (D.Zsub masks).map (diagMul (D.wordM (masks j)))) 0)
                  (le_iSup (fun j : Fin 3 => (D.Zsub masks).map (diagMul (D.wordM (masks j)))) 1))
          (le_iSup (fun j : Fin 3 => (D.Zsub masks).map (diagMul (D.wordM (masks j)))) 2)
    rw [h3, h0, D.wordM_L]
    have hid : diagMul (1 : D.Idx → F) = LinearMap.id := by
      ext v i; simp [diagMul_apply]
    rw [hid, Submodule.map_id]
  have hgrow : D.Zsub masks ≠ ⊥ →
      finrank F (D.Zsub masks) + 2 ≤ finrank F (D.mulM masks (D.Zsub masks)) := by
    intro hZne
    by_contra hlt
    have hle : finrank F (D.Zsub masks ⊔ (D.Zsub masks).map (diagMul (D.wordM (masks 1))) ⊔
        (D.Zsub masks).map (diagMul (D.wordM (masks 2))) : Submodule F (D.Idx → F)) ≤
        finrank F (D.Zsub masks) + 1 := by
      rw [← hmul_eq]; omega
    obtain ⟨v, hvZ, hv_ne, hdim2⟩ :=
      small_growth_lemma (D.Zsub masks) (D.wordM (masks 1)) (D.wordM (masks 2)) hZne hle
    -- Since `span {v, S*v, U*v}` has dim ≤ 2, `![v, S*v, U*v]` is linearly dependent.
    have hnot_li : ¬ LinearIndependent F (fun j : Fin 3 => D.wordM (masks j) * v) := by
      intro hli
      have hsub : Submodule.span F (Set.range (fun j : Fin 3 => D.wordM (masks j) * v)) ≤
          Submodule.span F ({v, D.wordM (masks 1) * v, D.wordM (masks 2) * v} : Set (D.Idx → F)) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        fin_cases j
        · change D.wordM (masks 0) * v ∈ _
          rw [h0, D.wordM_L, one_mul]; exact Submodule.subset_span (Set.mem_insert v _)
        · exact Submodule.subset_span (Set.mem_insert_of_mem v (Set.mem_insert _ _))
        · exact Submodule.subset_span (Set.mem_insert_of_mem v
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have h3 := finrank_span_eq_card hli
      rw [Fintype.card_fin] at h3
      have hmono := Submodule.finrank_mono hsub
      omega
    rw [Fintype.linearIndependent_iff] at hnot_li
    push Not at hnot_li
    obtain ⟨α, hα_sum, j₀, hj₀⟩ := hnot_li
    have hα_ne : α ≠ 0 := fun h => hj₀ (congrFun h j₀)
    have hvJ : v ∈ D.Jsub masks := D.conductor_le masks h0 _ hvZ
    obtain ⟨x, _, rfl⟩ := hvJ
    have hkill : (∑ j : Fin 3, α j • D.wordM (masks j)) * D.betaLin x = 0 := by
      rw [Finset.sum_mul]
      convert hα_sum using 2 with j
      funext i; simp [mul_assoc]
    have hx0 : x = 0 := D.binary_injective_mul masks hfree α hα_ne x hkill
    exact hv_ne (by rw [hx0, map_zero])
  refine ⟨hgrow, ?_⟩
  by_cases hZ : D.Zsub masks = ⊥
  · rw [hZ, finrank_bot]; exact Nat.zero_le _
  · have h1 := hgrow hZ
    have h2 : finrank F (D.mulM masks (D.Zsub masks)) ≤ finrank F (commonKer T masks) := by
      calc
        finrank F (D.mulM masks (D.Zsub masks)) ≤ finrank F (D.Jsub masks) :=
          Submodule.finrank_mono (D.mulM_conductor_le masks (D.Jsub masks))
        _ = finrank F (commonKer T masks) := D.finrank_Jsub masks hB
    omega

/-- **Transfer Lower Bound**: `n` independent linear transfers give `c + n * e ≤ s.card`
    (and for `n = 0`, `c ≤ s.card`). -/
theorem transfer_dim_bound {k' n : ℕ} {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin (k' + 1) → A → F)
    (hC : ConciseC T) (tr : TransferSystem F T masks n) :
    Fintype.card C + n * finrank F (D.Esub masks) ≤ D.s.card := by
  by_cases hn : n = 0
  · subst hn
    have hN : finrank F D.Nsub ≤ finrank F (D.Idx → F) := Submodule.finrank_le D.Nsub
    rw [D.finrank_Nsub hC, Module.finrank_fintype_fun_eq_card F, Fintype.card_coe] at hN
    omega
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hinj := tr.indep hpos
    -- Define `PiMap : (D.Idx → F) →ₗ[F] (Fin (k' + 1) → B → F)` by `PiMap v i b = ∑ s, y_{s,b} m(u_i)_s v_s`.
    let PiMap : (D.Idx → F) →ₗ[F] (Fin (k' + 1) → B → F) :=
      { toFun := fun v i b => ∑ s' : D.Idx, f2Hom F ((D.p s'.1).y b) * D.wordM (masks i) s' * v s'
        map_add' := fun u v => by
          funext i b; simp [mul_add, sum_add_distrib]
        map_smul' := fun r v => by
          funext i b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
          apply sum_congr rfl; intro s' _; ring }
    have hPi_gamma : ∀ h : C → F, PiMap (D.gammaLin h) = HMap T masks h := by
      intro h; funext i; exact (D.sliceAdj_eq (masks i) h).symm
    -- Preimage `Epre = E.comap gammaLin ≤ C → F` has dimension `e`.
    let Epre : Submodule F (C → F) := (D.Esub masks).comap D.gammaLin
    have hE_le_N : D.Esub masks ≤ D.Nsub := D.mulM_conductor_le masks D.Nsub
    have hEpre_dim : finrank F Epre = finrank F (D.Esub masks) := by
      have hmap : Epre.map D.gammaLin = D.Esub masks := by
        rw [Submodule.map_comap_eq_of_le hE_le_N]
      have heq := (Submodule.equivMapOfInjective D.gammaLin (D.gammaLin_injective hC) Epre).finrank_eq
      rwa [hmap] at heq
    -- Show `∀ ℓ, ∀ h ∈ Epre, HMap T (tr.q ℓ) h ∈ LinearMap.range PiMap`.
    have htr_mem : ∀ (ℓ : Fin n) (h : C → F), h ∈ Epre →
        HMap T (tr.q ℓ) h ∈ LinearMap.range PiMap := by
      intro ℓ h hh
      have hgam_mem : D.gammaLin h ∈ D.Esub masks := hh
      -- Since `Esub = ⨆ j, (Dsub).map (diagMul (wordM (masks j)))`, every element of `Esub` is
      -- a finite sum `∑ j, wordM (masks j) * x_j` with `x_j ∈ Dsub`.
      have hE_eq : D.Esub masks = LinearMap.range
          ({ toFun := fun (xs : Fin (k' + 1) → D.Dsub masks) =>
               ∑ j : Fin (k' + 1), D.wordM (masks j) * (xs j).1
             map_add' := fun xs ys => by
               funext s'; simp [Finset.sum_apply, mul_add, sum_add_distrib]
             map_smul' := fun r xs => by
               simp only [Pi.smul_apply, SetLike.val_smul, Finset.smul_sum]
               apply sum_congr rfl; intro j _
               funext s'; simp [mul_left_comm] } :
            (Fin (k' + 1) → D.Dsub masks) →ₗ[F] (D.Idx → F)) := by
        apply le_antisymm
        · apply iSup_le
          intro j
          rintro _ ⟨x, hx, rfl⟩
          refine ⟨Pi.single (M := fun _ => D.Dsub masks) j ⟨x, hx⟩, ?_⟩
          change (∑ i : Fin (k' + 1),
            D.wordM (masks i) * (Pi.single (M := fun _ => D.Dsub masks) j ⟨x, hx⟩ i).1) =
            D.wordM (masks j) * x
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [hij]
          · intro hnot; exact (hnot (mem_univ j)).elim
        · rintro _ ⟨xs, rfl⟩
          change (∑ j : Fin (k' + 1), D.wordM (masks j) * (xs j).1) ∈ D.Esub masks
          exact Submodule.sum_mem (D.Esub masks) fun j _ =>
            le_iSup (fun j : Fin (k' + 1) => (D.Dsub masks).map (diagMul (D.wordM (masks j)))) j
              ⟨(xs j).1, (xs j).2, rfl⟩
      rw [hE_eq] at hgam_mem
      obtain ⟨xs, hxs⟩ := hgam_mem
      -- For each `j`, pick `h_j` with `gammaLin h_j = wordM (masks j) * xs j`.
      have hrec : ∀ j : Fin (k' + 1), ∃ hj : C → F, D.gammaLin hj = D.wordM (masks j) * (xs j).1 :=
        fun j => (D.mem_conductor masks).mp (xs j).2 j
      choose hj hhj using hrec
      have hh_sum : h = ∑ j : Fin (k' + 1), hj j := by
        apply D.gammaLin_injective hC
        rw [map_sum]
        simp_rw [hhj]
        exact hxs.symm
      refine ⟨∑ j : Fin (k' + 1), D.wordM (tr.q ℓ j) * (xs j).1, ?_⟩
      rw [hh_sum, map_sum, map_sum]
      apply sum_congr rfl
      intro j _
      -- Check `PiMap (wordM (tr.q ℓ j) * xs j) = HMap T (tr.q ℓ) (hj j)`.
      funext i
      have hxi : ∃ hi : C → F, D.gammaLin hi = D.wordM (masks i) * (xs j).1 :=
        (D.mem_conductor masks).mp (xs j).2 i
      obtain ⟨hi, hhi⟩ := hxi
      have hrecip : sliceAdj T (masks j) hi = sliceAdj T (masks i) (hj j) := by
        rw [D.sliceAdj_eq (masks j) hi, D.sliceAdj_eq (masks i) (hj j), hhi, hhj j]
        funext b
        apply sum_congr rfl; intro s' _
        simp only [Pi.mul_apply]; ring
      calc
        PiMap (D.wordM (tr.q ℓ j) * (xs j).1) i
            = fun b => ∑ s' : D.Idx, f2Hom F ((D.p s'.1).y b) * D.wordM (tr.q ℓ j) s' *
                D.gammaLin hi s' := by
              funext b
              rw [hhi]
              simp only [PiMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply]
              apply sum_congr rfl; intro s' _; ring
        _ = sliceAdj T (tr.q ℓ j) hi := (D.sliceAdj_eq (tr.q ℓ j) hi).symm
        _ = tr.Fmap ℓ (sliceAdj T (masks j) hi) := by
              rw [tr.compat ℓ j]; rfl
        _ = tr.Fmap ℓ (sliceAdj T (masks i) (hj j)) := by rw [hrecip]
        _ = sliceAdj T (tr.q ℓ i) (hj j) := by
              rw [tr.compat ℓ i]; rfl
        _ = HMap T (tr.q ℓ) (hj j) i := rfl
    -- Therefore `jointHMap (⊤ × (Fin n → Epre)) ≤ LinearMap.range PiMap`.
    let domSub : Submodule F ((C → F) × (Fin n → C → F)) :=
      Submodule.prod (⊤ : Submodule F (C → F)) (Submodule.pi Set.univ fun _ : Fin n => Epre)
    have hmap_le : domSub.map (jointHMap T masks tr.q) ≤ LinearMap.range PiMap := by
      rintro _ ⟨⟨h₀, ht⟩, hmem, rfl⟩
      have h0_mem : HMap T masks h₀ ∈ LinearMap.range PiMap := ⟨D.gammaLin h₀, hPi_gamma h₀⟩
      have ht_mem : ∑ ℓ : Fin n, HMap T (tr.q ℓ) (ht ℓ) ∈ LinearMap.range PiMap :=
        Submodule.sum_mem _ fun ℓ _ => htr_mem ℓ (ht ℓ) (hmem.2 ℓ trivial)
      exact Submodule.add_mem _ h0_mem ht_mem
    have hdom_dim : finrank F domSub = Fintype.card C + n * finrank F (D.Esub masks) := by
      let eDom : domSub ≃ₗ[F] ((C → F) × (Fin n → Epre)) :=
        { toFun := fun p => (p.1.1, fun ℓ => ⟨p.1.2 ℓ, p.2.2 ℓ trivial⟩)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun q => ⟨(q.1, fun ℓ => (q.2 ℓ).1), ⟨trivial, fun ℓ _ => (q.2 ℓ).2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [eDom.finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card F,
        Module.finrank_pi_fintype F, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, hEpre_dim]
    have himg_dim : finrank F (domSub.map (jointHMap T masks tr.q)) = finrank F domSub :=
      (Submodule.equivMapOfInjective (jointHMap T masks tr.q) hinj domSub).finrank_eq.symm
    have hrange_le : finrank F (LinearMap.range PiMap) ≤ Fintype.card D.Idx := by
      have hrn := PiMap.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card F] at hrn
      omega
    have hmono := Submodule.finrank_mono hmap_le
    rw [himg_dim, hdom_dim] at hmono
    rw [Fintype.card_coe] at hrange_le
    omega

end Decomp

/-! #### Coupled Substitution at Equality (`d = e`) -/

/-- Orthogonal complement `G⊥ ≤ Vec A` under binary dot product. -/
def orthA {A : Type} [Fintype A] (G : Submodule K (Vec A)) : Submodule K (Vec A) :=
  orthE (E := K) G

/-- Restriction `P_G` of tensor `T` to `G⊥` on the first mode. -/
def restrictA {A B C : Type} [Fintype A] (T : TensorF2 A B C)
    (G : Submodule K (Vec A)) : TensorF2 ↥(orthA G) B C :=
  fun v b c => ∑ a : A, v.1 a * T a b c

/-- Output tests vanishing on `G⊥`: `H_G = { h : Vec C | T^h|_{G⊥} = 0 }`. -/
def Hsub {A B C : Type} [Fintype A] [Fintype C]
    (T : TensorF2 A B C) (G : Submodule K (Vec A)) : Submodule K (Vec C) where
  carrier := { h | ∀ v ∈ orthA G, ∀ b : B, ∑ a : A, v a * outMat T h a b = 0 }
  zero_mem' v _ b := by simp [outMat]
  add_mem' {h₁ h₂} h1 h2 v hv b := by
    have hadd : ∀ a, outMat T (h₁ + h₂) a b = outMat T h₁ a b + outMat T h₂ a b := fun a => by
      simp [outMat, add_mul, sum_add_distrib]
    simp_rw [hadd, mul_add, sum_add_distrib, h1 v hv b, h2 v hv b, add_zero]
  smul_mem' r h hh v hv b := by
    have hsm : ∀ a, outMat T (r • h) a b = r * outMat T h a b := fun a => by
      simp only [outMat, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]
    simp_rw [hsm, ← mul_assoc, mul_comm (v _) r, mul_assoc, ← mul_sum, hh v hv b, mul_zero]

lemma mem_Hsub_iff_outColSpan_le {A B C : Type} [Fintype A] [Fintype C]
    (T : TensorF2 A B C) (G : Submodule K (Vec A)) (h : Vec C) :
    h ∈ Hsub T G ↔ outColSpan T h ≤ G := by
  constructor
  · intro hh
    rw [outColSpan, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    rw [SetLike.mem_coe, ← orthE_orthE G]
    intro v hv
    change ∑ a : A, v a * outMat T h a b = 0
    exact hh v hv b
  · intro hle v hv b
    have hcol : (fun a => outMat T h a b) ∈ G :=
      hle (Submodule.subset_span ⟨b, rfl⟩)
    have h0 : dotE (fun a => outMat T h a b) v = 0 := hv (fun a => outMat T h a b) hcol
    rw [dotE_comm] at h0
    exact h0

/-- Helper: any `Exclusion (Substitution T rows) (L - 1)` for a row matrix `rows` spanning `G⊥`
    certifies `∀ m, Fits (restrictA T G) m → L ≤ m`. -/
lemma lowerBound_of_substitution {A B C D : Type} [Fintype A] [Fintype D]
    {T : TensorF2 A B C} {G : Submodule K (Vec A)} {rows : D → A → K}
    (hkill : ∀ d, rows d ∈ orthA G)
    {L : ℕ} (hex : L = 0 ∨ Exclusion (Substitution T rows) (L - 1)) :
    ∀ m, Fits (restrictA T G) m → L ≤ m := by
  intro m hfits
  rcases hex with rfl | hex
  · exact Nat.zero_le _
  · by_contra hlt
    have hm : m ≤ L - 1 := by omega
    obtain ⟨s, p, hs, heq⟩ := hfits
    apply hex
    refine ⟨s, fun i => ⟨fun d => (p i).x ⟨rows d, hkill d⟩, (p i).y, (p i).z⟩,
      hs.trans hm, ?_⟩
    funext d b c
    change ∑ a : A, rows d a * T a b c = _
    have h1 := congrFun (congrFun (congrFun heq ⟨rows d, hkill d⟩) b) c
    exact h1

/-- Charge lower-bound certificate: every `j`-dimensional subspace `U ≤ H_G` has
    `max(j, dim jointA U, dim jointB U) ≥ b`. -/
def ChargeGE {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (G : Submodule K (Vec A)) (j b : ℕ) : Prop :=
  ∀ U : Submodule K (Vec C), U ≤ Hsub T G → finrank K U = j →
    b ≤ max j (max (finrank K (jointA T U)) (finrank K (jointB T U)))

/-- Binary output tests supported on a subset `S ⊆ s` of a decomposition. -/
def supportedTests {A B C : Type} [Fintype C]
    (s : Finset ℕ) (p : ℕ → Product A B C) (S : Finset ℕ) : Submodule K (Vec C) where
  carrier := { h | ∀ i ∈ s \ S, dot h (p i).z = 0 }
  zero_mem' _ _ := by simp [dot]
  add_mem' {h₁ h₂} h1 h2 i hi := by
    change ∑ c, (h₁ c + h₂ c) * (p i).z c = 0
    simp_rw [add_mul, sum_add_distrib]
    rw [show (∑ c, h₁ c * (p i).z c) = dot h₁ (p i).z from rfl,
      show (∑ c, h₂ c * (p i).z c) = dot h₂ (p i).z from rfl, h1 i hi, h2 i hi, add_zero]
  smul_mem' r h hh i hi := by
    change ∑ c, (r * h c) * (p i).z c = 0
    simp_rw [mul_assoc, ← mul_sum]
    rw [show (∑ c, h c * (p i).z c) = dot h (p i).z from rfl, hh i hi, mul_zero]

/-- **Lower coupled inequality** on ANY subset `S ⊆ s` supporting a test subspace `U ≤ Vec C`:
    `max(dim U, dim jointA U, dim jointB U) ≤ S.card`. -/
theorem support_lower_bound {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} (hC : ConciseC T)
    (s : Finset ℕ) (p : ℕ → Product A B C) (hT : T = expand s p)
    (S : Finset ℕ) (hS : S ⊆ s)
    (U : Submodule K (Vec C)) (hU : U ≤ supportedTests s p S) :
    max (finrank K U) (max (finrank K (jointA T U)) (finrank K (jointB T U))) ≤ S.card := by
  have hout_eq : ∀ h ∈ U, ∀ a b,
      outMat T h a b = ∑ i ∈ S, dot h (p i).z * (p i).x a * (p i).y b := by
    intro h hh a b
    rw [hT]
    simp only [outMat, expand, mul_sum]
    rw [sum_comm]
    have hterm : ∀ i, (∑ c : C, h c * ((p i).x a * (p i).y b * (p i).z c)) =
        dot h (p i).z * (p i).x a * (p i).y b := by
      intro i; simp only [dot, sum_mul]; apply sum_congr rfl; intro c _; ring
    simp_rw [hterm]
    symm
    apply Finset.sum_subset hS
    intro i hi hnot
    have h0 : dot h (p i).z = 0 := hU hh i (Finset.mem_sdiff.mpr ⟨hi, hnot⟩)
    simp [h0]
  -- 1. `finrank K U ≤ S.card`: evaluation `h ↦ (i ↦ dot h (p i).z)` is injective on `U`.
  have h1 : finrank K U ≤ S.card := by
    let ev : U →ₗ[K] (↥S → K) :=
      { toFun := fun h i => dot h.1 (p i.1).z
        map_add' := fun h₁ h₂ => by
          funext i; simp [dot, add_mul, sum_add_distrib]
        map_smul' := fun r h => by
          funext i
          simp only [Pi.smul_apply, SetLike.val_smul, smul_eq_mul, RingHom.id_apply, dot, mul_sum]
          apply sum_congr rfl; intro c _; ring }
    have hinj : Function.Injective ev := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro h hh
      ext c
      have h0 : h.1 = 0 := hC h.1 fun a b => by
        change outMat T h.1 a b = 0
        rw [hout_eq h.1 h.2 a b]
        apply sum_eq_zero
        intro i hi
        have hi0 : dot h.1 (p i).z = 0 := congrFun hh ⟨i, hi⟩
        simp [hi0]
      rw [h0]; rfl
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card K, Fintype.card_coe] at hle
  -- 2. `finrank K (jointA T U) ≤ S.card`.
  have h2 : finrank K (jointA T U) ≤ S.card := by
    have hle : jointA T U ≤ familySpan S (fun i => (p i).x) := by
      apply iSup₂_le
      intro h hh
      rw [outColSpan, Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      have hcol : (fun a => outMat T h a b) =
          ∑ i ∈ S, (dot h (p i).z * (p i).y b) • (p i).x := by
        funext a
        rw [hout_eq h hh a b]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply sum_congr rfl; intro i _; ring
      change (fun a => outMat T h a b) ∈ familySpan S (fun i => (p i).x)
      rw [hcol]
      exact Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hi))
    exact (Submodule.finrank_mono hle).trans (familyBound S _)
  -- 3. `finrank K (jointB T U) ≤ S.card`.
  have h3 : finrank K (jointB T U) ≤ S.card := by
    have hle : jointB T U ≤ familySpan S (fun i => (p i).y) := by
      apply iSup₂_le
      intro h hh
      rw [outRowSpan, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      have hrow : (fun b => outMat T h a b) =
          ∑ i ∈ S, (dot h (p i).z * (p i).x a) • (p i).y := by
        funext b
        rw [hout_eq h hh a b]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change (fun b => outMat T h a b) ∈ familySpan S (fun i => (p i).y)
      rw [hrow]
      exact Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hi))
    exact (Submodule.finrank_mono hle).trans (familyBound S _)
  exact max_le h1 (max_le h2 h3)

/-- **Coupled Substitution Inequalities** for any binary label subspace `G ≤ Vec A`:
    with `S_G = { i ∈ s | (p i).x ∈ G }`, `t_G = S_G.card`, `W_G = supportedTests s p S_G`,
    `δ_G = finrank K W_G`, and `L_G` any lower bound on `restrictA T G`:
    1. `W_G ≤ H_G` (so `δ_G ≤ s_G`),
    2. `max(δ_G, dim jointA W_G, dim jointB W_G) ≤ t_G`,
    3. `t_G + L_G + s_G ≤ s.card + δ_G`. -/
theorem coupled_substitution_bounds {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} (hC : ConciseC T)
    (s : Finset ℕ) (p : ℕ → Product A B C) (hT : T = expand s p)
    (G : Submodule K (Vec A)) (L_G : ℕ)
    (hL : ∀ m, Fits (restrictA T G) m → L_G ≤ m) :
    let S_G := s.filter fun i => (p i).x ∈ G
    let W_G := supportedTests s p S_G
    W_G ≤ Hsub T G ∧
    max (finrank K W_G) (max (finrank K (jointA T W_G)) (finrank K (jointB T W_G))) ≤ S_G.card ∧
    S_G.card + L_G + finrank K (Hsub T G) ≤ s.card + finrank K W_G := by
  intro S_G W_G
  have hSG_sub : S_G ⊆ s := Finset.filter_subset _ _
  have hWG_le : W_G ≤ Hsub T G := by
    intro h hh
    rw [mem_Hsub_iff_outColSpan_le, outColSpan, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    have hcol : (fun a => outMat T h a b) =
        ∑ i ∈ S_G, (dot h (p i).z * (p i).y b) • (p i).x := by
      funext a
      rw [hT]
      simp only [outMat, expand, mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_comm]
      have hterm : ∀ i, (∑ c : C, h c * ((p i).x a * (p i).y b * (p i).z c)) =
          dot h (p i).z * (p i).y b * (p i).x a := by
        intro i; simp only [dot, sum_mul]; apply sum_congr rfl; intro c _; ring
      simp_rw [hterm]
      symm
      apply Finset.sum_subset hSG_sub
      intro i hi hnot
      have h0 : dot h (p i).z = 0 := hh i (Finset.mem_sdiff.mpr ⟨hi, hnot⟩)
      simp [h0]
    change (fun a => outMat T h a b) ∈ G
    rw [hcol]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Finset.mem_filter.mp hi).2
  have hlow := support_lower_bound hC s p hT S_G hSG_sub W_G le_rfl
  -- Upper bound: `S_G.card + L_G + finrank K (Hsub T G) ≤ s.card + finrank K W_G`.
  let Sout := s \ S_G
  have hcard_split : S_G.card + Sout.card = s.card := by
    rw [Finset.card_sdiff_of_subset hSG_sub]
    have := Finset.card_le_card hSG_sub
    omega
  -- Projected rank-one matrices `M i` on `orthA G × B` for `i ∈ Sout`.
  let x' : ℕ → Vec ↥(orthA G) := fun i v => dot v.1 (p i).x
  let M : ℕ → Matrix ↥(orthA G) B K := fun i v b => x' i v * (p i).y b
  have hPG_eq : ∀ v b c, restrictA T G v b c = ∑ i ∈ Sout, M i v b * (p i).z c := by
    intro v b c
    rw [hT]
    simp only [restrictA, expand, mul_sum]
    rw [sum_comm]
    have hterm : ∀ i, (∑ a : A, v.1 a * ((p i).x a * (p i).y b * (p i).z c)) =
        M i v b * (p i).z c := by
      intro i
      simp only [M, x', dot, sum_mul]
      apply sum_congr rfl; intro a _; ring
    simp_rw [hterm]
    symm
    apply Finset.sum_subset Finset.sdiff_subset
    intro i hi hnot
    have hiG : (p i).x ∈ G := by
      by_contra hno
      exact hnot (Finset.mem_sdiff.mpr ⟨hi, fun hf => hno (Finset.mem_filter.mp hf).2⟩)
    have hxv : x' i v = 0 := by
      have h0 : dotE (p i).x v.1 = 0 := v.2 (p i).x hiG
      rw [dotE_comm] at h0
      exact h0
    simp [M, hxv]
  -- Map `Ψ : H_G →ₗ[K] (Sout → K)` sending `h ↦ (i ↦ dot h (p i).z)`.
  let Ψ : Hsub T G →ₗ[K] (↥Sout → K) :=
    { toFun := fun h i => dot h.1 (p i.1).z
      map_add' := fun h₁ h₂ => by funext i; simp [dot, add_mul, sum_add_distrib]
      map_smul' := fun r h => by
        funext i
        simp only [Pi.smul_apply, SetLike.val_smul, smul_eq_mul, RingHom.id_apply, dot, mul_sum]
        apply sum_congr rfl; intro c _; ring }
  have hkerΨ_dim : finrank K (LinearMap.ker Ψ) = finrank K W_G := by
    let e : W_G ≃ₗ[K] LinearMap.ker Ψ :=
      { toFun := fun h => ⟨⟨h.1, hWG_le h.2⟩, by
          rw [LinearMap.mem_ker]; funext i; exact h.2 i.1 i.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun h => ⟨h.1.1, fun i hi => congrFun h.2 ⟨i, hi⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq.symm
  -- Map `Φ : (Sout → K) →ₗ[K] Matrix ↥(orthA G) B K` sending `α ↦ ∑ i ∈ Sout, α i • M i`.
  let Φ : (↥Sout → K) →ₗ[K] Matrix ↥(orthA G) B K :=
    { toFun := fun α => ∑ i : ↥Sout, α i • M i.1
      map_add' := fun α β => by simp [add_smul, sum_add_distrib]
      map_smul' := fun r α => by
        ext v b
        simp only [Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_sum, mul_assoc] }
  have hrange_le_ker : LinearMap.range Ψ ≤ LinearMap.ker Φ := by
    rintro _ ⟨h, rfl⟩
    rw [LinearMap.mem_ker]
    ext v b
    change (∑ i : ↥Sout, dot h.1 (p i.1).z • M i.1) v b = 0
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hsum : (∑ i : ↥Sout, dot h.1 (p i.1).z * M i.1 v b) =
        ∑ c : C, h.1 c * restrictA T G v b c := by
      simp_rw [hPG_eq, mul_sum]
      rw [sum_comm, ← Finset.sum_coe_sort Sout]
      apply sum_congr rfl; intro i _
      simp only [dot, sum_mul]
      apply sum_congr rfl; intro c _; ring
    rw [hsum]
    have hzero : (∑ c : C, h.1 c * restrictA T G v b c) =
        ∑ a : A, v.1 a * outMat T h.1 a b := by
      simp only [restrictA, outMat, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro a _
      apply sum_congr rfl; intro c _; ring
    rw [hzero]
    exact h.2 v.1 v.2 b
  -- Choose a basis subset `I ⊆ Sout` of `LinearMap.range Φ` to construct a rank-`rk(Φ)` fit of `P_G`.
  have hspan_range : Submodule.span K (Set.range fun i : ↥Sout => M i.1) = LinearMap.range Φ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single (M := fun _ => K) i (1 : K), ?_⟩
      change (∑ j : ↥Sout, Pi.single (M := fun _ => K) i (1 : K) j • M j.1) = M i.1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hnot; exact (hnot (mem_univ i)).elim
    · rintro _ ⟨α, rfl⟩
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨Iset, hI_sub, hI_span, hI_li⟩ :=
    exists_linearIndependent K (Set.range fun i : ↥Sout => M i.1)
  let pickIdx : ↥Iset → ↥Sout := fun m => Classical.choose (hI_sub m.2)
  have hpick_spec : ∀ m : ↥Iset, M (pickIdx m).1 = m.1 :=
    fun m => Classical.choose_spec (hI_sub m.2)
  have hI_finite : Iset.Finite := Set.Finite.subset (Set.finite_range _) hI_sub
  let _ : Fintype ↥Iset := hI_finite.fintype
  let hI_basis : Basis ↥Iset K (LinearMap.range Φ) :=
    Basis.mk (v := fun m : ↥Iset => ⟨m.1, by
      rw [← hspan_range]; exact Submodule.subset_span (hI_sub m.2)⟩)
      (by
        rw [Fintype.linearIndependent_iff] at hI_li ⊢
        intro c hc
        have hval := congrArg Subtype.val hc
        simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] at hval
        exact hI_li c hval)
      (by
        intro ⟨y, hy⟩ _
        rw [← hspan_range, ← hI_span] at hy
        have hle_map : (Submodule.span K Iset).comap (LinearMap.range Φ).subtype ≤
            Submodule.span K (Set.range fun m : ↥Iset =>
              (⟨m.1, by rw [← hspan_range]; exact Submodule.subset_span (hI_sub m.2)⟩ :
                LinearMap.range Φ)) := by
          intro ⟨z, hz⟩ hzI
          have hmem : z ∈ (Submodule.span K (Set.range fun m : ↥Iset =>
              (⟨m.1, by rw [← hspan_range]; exact Submodule.subset_span (hI_sub m.2)⟩ :
                LinearMap.range Φ))).map (LinearMap.range Φ).subtype := by
            rw [Submodule.map_span, ← Set.range_comp]
            have hrg : Set.range (fun m : ↥Iset => m.1) = Iset := Subtype.range_coe
            simpa [Function.comp_def, hrg] using hzI
          obtain ⟨w, hw, hzw⟩ := hmem
          have heq : (⟨z, hz⟩ : LinearMap.range Φ) = w := Subtype.ext hzw.symm
          rwa [heq]
        exact hle_map hy)
  have hI_card : Fintype.card ↥Iset = finrank K (LinearMap.range Φ) :=
    (Module.finrank_eq_card_basis hI_basis).symm
  -- Recombine `restrictA T G` over `I_fin : Finset ℕ := Finset.univ.image (fun m : Iset => (pickIdx m).1)`.
  have hpick_inj : Function.Injective (fun m : ↥Iset => (pickIdx m).1) := by
    intro m₁ m₂ heq
    have heq' : (pickIdx m₁).1 = (pickIdx m₂).1 := heq
    exact Subtype.ext (by rw [← hpick_spec m₁, ← hpick_spec m₂, heq'])
  let I_fin : Finset ℕ := Finset.univ.image (fun m : ↥Iset => (pickIdx m).1)
  have hIfin_card : I_fin.card = finrank K (LinearMap.range Φ) := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, hI_card]
  have hM_mem : ∀ i : ↥Sout, M i.1 ∈ LinearMap.range Φ := fun i => by
    rw [← hspan_range]; exact Submodule.subset_span ⟨i, rfl⟩
  let coeff : ↥Sout → ↥Iset → K := fun i m => hI_basis.repr ⟨M i.1, hM_mem i⟩ m
  have hM_decomp : ∀ i : ↥Sout, M i.1 = ∑ m : ↥Iset, coeff i m • M (pickIdx m).1 := by
    intro i
    have h1 := hI_basis.sum_repr ⟨M i.1, hM_mem i⟩
    have hval := congrArg Subtype.val h1
    simp only [Submodule.coe_sum, SetLike.val_smul] at hval
    have hbase : ∀ m : ↥Iset, (hI_basis m).1 = M (pickIdx m).1 := fun m => by
      simp only [hI_basis, Basis.mk_apply]
      exact (hpick_spec m).symm
    simp_rw [hbase] at hval
    exact hval.symm
  -- Build a `Fits (restrictA T G) I_fin.card` witness!
  let w_recomb : ℕ → Vec C := fun n c =>
    if hn : ∃ m : ↥Iset, (pickIdx m).1 = n then
      ∑ i : ↥Sout, coeff i (Classical.choose hn) * (p i.1).z c
    else 0
  have hfits_PG : Fits (restrictA T G) (finrank K (LinearMap.range Φ)) := by
    refine ⟨I_fin, fun n => ⟨x' n, (p n).y, w_recomb n⟩, hIfin_card.le, ?_⟩
    funext v b c
    rw [hPG_eq v b c, ← Finset.sum_coe_sort Sout]
    simp only [expand]
    rw [Finset.sum_image (fun m₁ _ m₂ _ h => hpick_inj h)]
    have hw_eval : ∀ m : ↥Iset,
        w_recomb (pickIdx m).1 c = ∑ i : ↥Sout, coeff i m * (p i.1).z c := by
      intro m
      have hex : ∃ m' : ↥Iset, (pickIdx m').1 = (pickIdx m).1 := ⟨m, rfl⟩
      simp only [w_recomb, dite_eq_left hex]
      have hcm : Classical.choose hex = m := hpick_inj (Classical.choose_spec hex)
      rw [hcm]
    simp_rw [hw_eval, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have hMi := congrFun (congrFun (hM_decomp i) v) b
    rw [hMi]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul]
    apply sum_congr rfl; intro m _
    simp only [M]; ring
  have hLG_le : L_G ≤ finrank K (LinearMap.range Φ) := hL _ hfits_PG
  have hrnΨ := Ψ.finrank_range_add_finrank_ker
  have hrnΦ := Φ.finrank_range_add_finrank_ker
  rw [hkerΨ_dim] at hrnΨ
  rw [Module.finrank_fintype_fun_eq_card K, Fintype.card_coe] at hrnΦ
  have hmono := Submodule.finrank_mono hrange_le_ker
  refine ⟨hWG_le, hlow, by omega⟩

/-- Binary label class subspace for ratio tuple `val : Fin k' → F` with `k' + 1` masks. -/
def classSpace {k' : ℕ} (masks : Fin (k' + 1) → A → F) (val : Fin k' → F) :
    Submodule K (Vec A) where
  carrier := { a | ∀ j : Fin k', evalMask (masks j.succ) a = val j * evalMask (masks 0) a }
  zero_mem' j := by simp [evalMask_zero]
  add_mem' {a₁ a₂} h1 h2 j := by
    rw [evalMask_add_vec, evalMask_add_vec, h1 j, h2 j, mul_add]
  smul_mem' r a ha j := by
    rcases (by decide +revert : r = 0 ∨ r = 1) with rfl | rfl
    · simp [evalMask_zero]
    · simpa using ha j

/-- Ratio tuple `val(a) = (a(u_1)/a(L), ..., a(u_{k'})/a(L))` for a binary label `a : Vec A`. -/
def labelRatio {k' : ℕ} (masks : Fin (k' + 1) → A → F) (a : Vec A) : Fin k' → F :=
  fun j => evalMask (masks j.succ) a / evalMask (masks 0) a

lemma mem_classSpace_iff {k' : ℕ} (masks : Fin (k' + 1) → A → F)
    (hL : BinaryLinIndep (masks 0)) {a : Vec A} (ha : a ≠ 0) (val : Fin k' → F) :
    a ∈ classSpace masks val ↔ labelRatio masks a = val := by
  have haL : evalMask (masks 0) a ≠ 0 := hL a ha
  constructor
  · intro h; funext j
    simp only [labelRatio, h j, mul_div_cancel_right₀ _ haL]
  · intro h j
    have hj := congrFun h j
    simp only [labelRatio] at hj
    rw [← hj, div_mul_cancel₀ _ haL]

/-- All active ratio tuples attained by nonzero binary labels `a ∈ Vec A \ {0}` whose
    class subspace `G = classSpace masks val` has nontrivial `H_G`. -/
def nontrivialClasses {k' : ℕ} (T : TensorF2 A B C) (masks : Fin (k' + 1) → A → F) :
    Finset (Fin k' → F) :=
  ((Finset.univ.filter (fun a : Vec A => a ≠ 0)).image (labelRatio masks)).filter
    fun val => Hsub T (classSpace masks val) ≠ ⊥

/-- Certified occupancy bound for one binary subspace `G ≤ Vec A`:
    any decomposition of `T` of length `≤ r` has `δ_G ≤ maxDelta` (and if `maxDelta` is
    accompanied by `empty = true`, NO feasible `(δ, t)` exists at all!). -/
structure GroupCap (T : TensorF2 A B C) (r : ℕ) (G : Submodule K (Vec A)) where
  L_G : ℕ
  hL : ∀ m, Fits (restrictA T G) m → L_G ≤ m
  b : ℕ → ℕ
  hb : ∀ j, ChargeGE T G j (b j)

/-- A `(δ, t)` pair is feasible for `gc : GroupCap T r G`. -/
def GroupCap.feasible {T : TensorF2 A B C} {r : ℕ} {G : Submodule K (Vec A)}
    (gc : GroupCap T r G) (δ t : ℕ) : Prop :=
  δ ≤ finrank K (Hsub T G) ∧ gc.b δ ≤ t ∧ t + gc.L_G + finrank K (Hsub T G) ≤ r + δ

/-- **Coupled Equality Sum Bound (`d = e`)** for `k = 2` (`k' = 1`) and `k = 3` (`k' = 2`):
    when `finrank F D = finrank F E`, `D` splits over joint value classes, so:
    1. Every nontrivial class `val` has an actual feasible `(δ_val, t_val)` (so an empty feasible
       set immediately gives `False`), and
    2. `finrank F D ≤ ∑ val ∈ nontrivialClasses T masks, cap val` whenever `cap val` upper-bounds
       all feasible `δ` for `val`. -/
theorem coupled_equality_bound {k' : ℕ} (hk : k' = 1 ∨ k' = 2)
    {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (masks : Fin (k' + 1) → A → F) (h0 : masks 0 = L)
    (hC : ConciseC T) {r : ℕ} (hs : D.s.card ≤ r)
    (heq : finrank F (D.Dsub masks) = finrank F (D.Esub masks))
    (gc : ∀ val ∈ nontrivialClasses T masks, GroupCap T r (classSpace masks val))
    (cap : (Fin k' → F) → ℕ)
    (hcap : ∀ val (hval : val ∈ nontrivialClasses T masks), ∀ δ t,
      (gc val hval).feasible δ t → δ ≤ cap val) :
    (∀ val (hval : val ∈ nontrivialClasses T masks),
      ∃ δ t, (gc val hval).feasible δ t) ∧
    finrank F (D.Dsub masks) ≤ ∑ val ∈ nontrivialClasses T masks, cap val := by
  have hDE : D.Esub masks = D.Dsub masks :=
    (Submodule.eq_of_le_of_finrank_eq (D.le_mulM masks h0 _) heq).symm
  have hstab : ∀ j : Fin (k' + 1), ∀ v ∈ D.Dsub masks, D.wordM (masks j) * v ∈ D.Dsub masks := by
    intro j v hv
    rw [← hDE]
    exact Submodule.mem_iSup_of_mem j ⟨v, hv, rfl⟩
  -- For any `val : Fin k' → F`, define the slice `D_val` of `Dsub` supported on
  -- `S_val = { i ∈ D.s | (D.p i).x ∈ classSpace masks val }`.
  let S_of : (Fin k' → F) → Finset ℕ := fun val =>
    D.s.filter fun i => (D.p i).x ∈ classSpace masks val
  let D_of : (Fin k' → F) → Submodule F (D.Idx → F) := fun val =>
    { carrier := { v ∈ D.Dsub masks | ∀ i : D.Idx, i.1 ∉ S_of val → v i = 0 }
      zero_mem' := ⟨(D.Dsub masks).zero_mem, fun _ _ => rfl⟩
      add_mem' := fun {u v} hu hv =>
        ⟨(D.Dsub masks).add_mem hu.1 hv.1, fun i hi => by simp [hu.2 i hi, hv.2 i hi]⟩
      smul_mem' := fun c v hv =>
        ⟨(D.Dsub masks).smul_mem c hv.1, fun i hi => by simp [hv.2 i hi]⟩ }
  -- Bound `finrank F (D_of val) ≤ finrank K (supportedTests D.s D.p (S_of val))`.
  have hDval_le_delta : ∀ val : Fin k' → F,
      finrank F (D_of val) ≤ finrank K (supportedTests D.s D.p (S_of val)) := by
    intro val
    have hdesc := D.gamma_support_binary_descent (S_of val)
    let UF : Submodule F (C → F) :=
      { carrier := { h | ∀ i : D.Idx, i.1 ∉ S_of val → D.gammaLin h i = 0 }
        zero_mem' := fun _ _ => by simp
        add_mem' := fun {h₁ h₂} h1 h2 i hi => by
          rw [map_add, Pi.add_apply, h1 i hi, h2 i hi, add_zero]
        smul_mem' := fun c h hh i hi => by
          rw [map_smul, Pi.smul_apply, hh i hi, smul_zero] }
    have hsub : D_of val ≤ UF.map D.gammaLin := by
      intro v hv
      have hvN : v ∈ D.Nsub := D.conductor_le masks h0 D.Nsub hv.1
      obtain ⟨h, rfl⟩ := hvN
      exact ⟨h, hv.2, rfl⟩
    have hmap_dim : finrank F (UF.map D.gammaLin) = finrank F UF :=
      (Submodule.equivMapOfInjective D.gammaLin (D.gammaLin_injective hC) UF).finrank_eq.symm
    have hUK_eq : finrank F UF = finrank K (supportedTests D.s D.p (S_of val)) := hdesc.2
    exact (Submodule.finrank_mono hsub).trans (by rw [hmap_dim, hUK_eq])
  -- Helper: every `val ∈ nontrivialClasses T masks` has a feasible `(δ, t)` from `coupled_substitution_bounds`.
  have hfeas_all : ∀ val (hval : val ∈ nontrivialClasses T masks),
      ∃ δ t, (gc val hval).feasible δ t ∧ δ = finrank K (supportedTests D.s D.p (S_of val)) := by
    intro val hval
    have hcb := coupled_substitution_bounds hC D.s D.p D.eq (classSpace masks val)
      (gc val hval).L_G (gc val hval).hL
    refine ⟨finrank K (supportedTests D.s D.p (S_of val)), (S_of val).card, ?_, rfl⟩
    refine ⟨Submodule.finrank_mono hcb.1, ?_, ?_⟩
    · exact ((gc val hval).hb _ _ hcb.1 rfl).trans hcb.2.1
    · have hup : (S_of val).card + (gc val hval).L_G + finrank K (Hsub T (classSpace masks val)) ≤
          D.s.card + finrank K (supportedTests D.s D.p (S_of val)) := hcb.2.2
      omega
  -- Helper: if `val ∉ nontrivialClasses T masks` and `val` is realized by some `i : D.Idx`,
  -- then `Hsub T (classSpace masks val) = ⊥`, so `D_of val = ⊥` (`finrank = 0`).
  have hzero_triv : ∀ val : Fin k' → F,
      (∃ i : D.Idx, labelRatio masks (D.p i.1).x = val) →
      val ∉ nontrivialClasses T masks →
      finrank F (D_of val) = 0 := by
    intro val ⟨i, hi⟩ hnot
    have hmem_img : val ∈ (Finset.univ.filter (fun a : Vec A => a ≠ 0)).image (labelRatio masks) :=
      Finset.mem_image.mpr ⟨(D.p i.1).x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.nz i.1 i.2).1⟩, hi⟩
    have hHbot : Hsub T (classSpace masks val) = ⊥ := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hmem_img, hne⟩)
    have hcb := coupled_substitution_bounds hC D.s D.p D.eq (classSpace masks val) 0
      (fun _ _ => Nat.zero_le _)
    have hWbot : supportedTests D.s D.p (S_of val) = ⊥ := by
      rw [hHbot] at hcb; exact le_bot_iff.mp hcb.1
    have hle := hDval_le_delta val
    rw [hWbot, finrank_bot] at hle
    omega
  -- Split `Dsub` via 1-word (`k' = 1`) or 2-word (`k' = 2`) Finite Support Lemma.
  let activeVals : Finset (Fin k' → F) := Finset.univ.image fun i : D.Idx => labelRatio masks (D.p i.1).x
  have hdim_split : finrank F (D.Dsub masks) = ∑ val ∈ activeVals, finrank F (D_of val) := by
    rcases hk with rfl | rfl
    · -- `k' = 1`: 1-word Finite Support Lemma on `S = wordM (masks 1)`.
      let S := D.wordM (masks 1)
      have h1 := finite_support_one (D.Dsub masks) S (hstab 1)
      rw [h1.2.2]
      let toFun1 : F → (Fin 1 → F) := fun lam _ => lam
      have htoFun1_inj : Function.Injective toFun1 := fun a b h => congrFun h 0
      have himg : activeVals = (Finset.univ.image S).image toFun1 := by
        ext val
        simp only [activeVals, toFun1, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          refine ⟨S i, ⟨i, rfl⟩, ?_⟩
          funext j; fin_cases j
          simp [S, Decomp.wordM, Decomp.aL, labelRatio, h0]
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          refine ⟨i, ?_⟩
          funext j; fin_cases j
          simp [S, Decomp.wordM, Decomp.aL, labelRatio, h0]
      rw [himg, Finset.sum_image (fun a _ b _ h => htoFun1_inj h)]
      apply Finset.sum_congr rfl
      intro lam _
      have hslice_eq : valueSlice (D.Dsub masks) S lam = D_of (toFun1 lam) := by
        ext v
        simp only [mem_valueSlice, D_of, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, S_of, Finset.mem_filter]
        refine and_congr_right fun _ => forall_congr' fun i => ?_
        have hiff : S i = lam ↔ (D.p i.1).x ∈ classSpace masks (toFun1 lam) := by
          rw [mem_classSpace_iff masks (h0 ▸ D.hL) (D.nz i.1 i.2).1]
          constructor
          · intro h; funext j; fin_cases j
            simpa [S, Decomp.wordM, Decomp.aL, labelRatio, h0, toFun1] using h
          · intro h
            have h0' := congrFun h 0
            simpa [S, Decomp.wordM, Decomp.aL, labelRatio, h0, toFun1] using h0'
        constructor
        · intro h hnot; exact h (fun hEq => hnot ⟨i.2, hiff.mp hEq⟩)
        · intro h hne; exact h (fun hm => hne (hiff.mpr hm.2))
      rw [hslice_eq]
    · -- `k' = 2`: 2-word Finite Support Lemma on `(wordM (masks 1), wordM (masks 2))`.
      let S := D.wordM (masks 1)
      let U := D.wordM (masks 2)
      have h2 := finite_support_two (D.Dsub masks) S U (hstab 1) (hstab 2)
      rw [h2.2]
      let toFun2 : F × F → (Fin 2 → F) := fun p => ![p.1, p.2]
      have htoFun2_inj : Function.Injective toFun2 := fun a b h =>
        Prod.ext (congrFun h 0) (congrFun h 1)
      have himg : activeVals = (Finset.univ.image fun i => (S i, U i)).image toFun2 := by
        ext val
        simp only [activeVals, toFun2, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          refine ⟨(S i, U i), ⟨i, rfl⟩, ?_⟩
          funext j; fin_cases j <;>
            simp [S, U, Decomp.wordM, Decomp.aL, labelRatio, h0]
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          refine ⟨i, ?_⟩
          funext j; fin_cases j <;>
            simp [S, U, Decomp.wordM, Decomp.aL, labelRatio, h0]
      rw [himg, Finset.sum_image (fun a _ b _ h => htoFun2_inj h)]
      apply Finset.sum_congr rfl
      intro p _
      have hslice_eq : jointSlice (D.Dsub masks) S U p = D_of (toFun2 p) := by
        ext v
        simp only [mem_jointSlice, D_of, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, S_of, Finset.mem_filter]
        refine and_congr_right fun _ => forall_congr' fun i => ?_
        have hiff : (S i, U i) = p ↔ (D.p i.1).x ∈ classSpace masks (toFun2 p) := by
          rw [mem_classSpace_iff masks (h0 ▸ D.hL) (D.nz i.1 i.2).1]
          constructor
          · intro h; funext j; fin_cases j
            · simpa [S, Decomp.wordM, Decomp.aL, labelRatio, h0, toFun2] using congrArg Prod.fst h
            · simpa [U, Decomp.wordM, Decomp.aL, labelRatio, h0, toFun2] using congrArg Prod.snd h
          · intro h
            exact Prod.ext
              (by simpa [S, Decomp.wordM, Decomp.aL, labelRatio, h0, toFun2] using congrFun h 0)
              (by simpa [U, Decomp.wordM, Decomp.aL, labelRatio, h0, toFun2] using congrFun h 1)
        constructor
        · intro h hnot; exact h (fun hEq => hnot ⟨i.2, hiff.mp hEq⟩)
        · intro h hne; exact h (fun hm => hne (hiff.mpr hm.2))
      rw [hslice_eq]
  refine ⟨fun val hval => by obtain ⟨δ, t, hf, _⟩ := hfeas_all val hval; exact ⟨δ, t, hf⟩, ?_⟩
  rw [hdim_split]
  calc
    ∑ val ∈ activeVals, finrank F (D_of val)
        = ∑ val ∈ activeVals.filter (fun val => val ∈ nontrivialClasses T masks),
            finrank F (D_of val) := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro val hval hnot
          have hnotNT : val ∉ nontrivialClasses T masks := fun h =>
            hnot (Finset.mem_filter.mpr ⟨hval, h⟩)
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hval
          exact hzero_triv val ⟨i, hi⟩ hnotNT
    _ ≤ ∑ val ∈ activeVals.filter (fun val => val ∈ nontrivialClasses T masks), cap val := by
          apply Finset.sum_le_sum
          intro val hval
          have hnt : val ∈ nontrivialClasses T masks := (Finset.mem_filter.mp hval).2
          obtain ⟨δ, t, hf, hδ⟩ := hfeas_all val hnt
          exact (hDval_le_delta val).trans (hδ ▸ hcap val hnt δ t hf)
    _ ≤ ∑ val ∈ nontrivialClasses T masks, cap val :=
          Finset.sum_le_sum_of_subset (fun _ h => (Finset.mem_filter.mp h).2)

/-- Complete Rule B certificate over a field `F` of characteristic 2.
    Supports both basic conductor+transfer refutation (`coupled = none`) and coupled
    substitution at equality (`d = e`, where either some nontrivial class has an empty
    feasible set, or `∑ cap < d`). -/
structure RuleBEvidence (F : Type) [Field F] [CharP F 2]
    {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (r : ℕ) where
  k' : ℕ
  hk : k' = 1 ∨ k' = 2
  masks : Fin (k' + 1) → A → F
  concB : ConciseB T
  concC : ConciseC T
  indepL : BinaryLinIndep (masks 0)
  n : ℕ
  transfer : TransferSystem F T masks n
  free : Bool
  hfree : free = true → ∃ hk2 : k' = 2, BinaryInjective T (hk2 ▸ masks)
  /-- Optional coupled substitution certificates at equality `d = e`. -/
  coupled : Option (
    (gc : ∀ val ∈ nontrivialClasses T masks, GroupCap T r (classSpace masks val)) ×'
    (cap : (Fin k' → F) → ℕ) ×'
    (∀ val (hval : val ∈ nontrivialClasses T masks), ∀ δ t,
      (gc val hval).feasible δ t → δ ≤ cap val))
  /-- Arithmetic refutation of all feasible `(d, e, z)` satisfying the conductor + transfer
      inequalities (and coupled equality bound when `coupled` is supplied). -/
  clash :
    let c := Fintype.card C
    let y := finrank F (commonKer T masks)
    let zMax := if k' = 2 ∧ free = true then y - 2 else y
    ∀ d e z : ℕ,
      d ≤ e → e ≤ c → z ≤ zMax →
      (k' = 1 → 2 * c + y ≤ r + d) →
      (k' = 2 → 3 * (c + y) ≤ 2 * r + d + z) →
      c + n * e ≤ r →
      (match coupled with
       | none => True
       | some ⟨gc, cap, _⟩ =>
           d = e →
             (∀ val (hval : val ∈ nontrivialClasses T masks), ∃ δ t, (gc val hval).feasible δ t) ∧
             d ≤ ∑ val ∈ nontrivialClasses T masks, cap val) →
      False

/-- **Soundness of Rule B (`Transfer` + `CoupledSubstitution`)**. -/
theorem ruleB_sound {F A B C : Type} [Field F] [CharP F 2]
    [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} {r : ℕ} (ev : RuleBEvidence F T r) : Exclusion T r := by
  intro hfits
  obtain ⟨s, p, hs, hT, hnz⟩ := fits_nonzero_terms hfits
  rcases ev with ⟨k', hk, masks, concB, concC, indepL, n, transfer, free, hfree, coupled, clash⟩
  let D : Decomp F T (masks 0) := ⟨s, p, hT, hnz, indepL⟩
  have hbasic := D.basic_dim_bounds masks rfl concB concC
  have htr := (D.transfer_dim_bound masks concC transfer).trans hs
  have hz_le : finrank F (D.Zsub masks) ≤
      if k' = 2 ∧ free = true then finrank F (commonKer T masks) - 2
      else finrank F (commonKer T masks) := by
    split_ifs with hcond
    · rcases hcond with ⟨hk2, hfr⟩
      obtain ⟨hk2', hfree_bi⟩ := hfree hfr
      subst hk2
      exact (D.binary_injective_Z_growth masks rfl concB hfree_bi).2
    · exact hbasic.2.2
  have hk1 : k' = 1 →
      2 * Fintype.card C + finrank F (commonKer T masks) ≤ r + finrank F (D.Dsub masks) := by
    intro hk1_eq
    subst hk1_eq
    have h2 := D.two_mask_dim_bound masks rfl concB concC
    have hs' : D.s.card ≤ r := hs
    omega
  have hk2 : k' = 2 →
      3 * (Fintype.card C + finrank F (commonKer T masks)) ≤
        2 * r + finrank F (D.Dsub masks) + finrank F (D.Zsub masks) := by
    intro hk2_eq
    subst hk2_eq
    have h3 := D.three_mask_dim_bound masks rfl concB concC
    have hs' : D.s.card ≤ r := hs
    omega
  apply clash (finrank F (D.Dsub masks)) (finrank F (D.Esub masks))
    (finrank F (D.Zsub masks)) hbasic.1 hbasic.2.1 hz_le hk1 hk2 htr
  cases coupled with
  | none => trivial
  | some data =>
    rcases data with ⟨gc, cap, hcap⟩
    intro hde
    exact coupled_equality_bound hk D masks rfl concC hs hde gc cap hcap

end PartB

/-! ### Section 5: Part C — Three-Mask Binary Support Obstruction (C1–C4) -/

/-! #### 5.0: Rank-One Matrix Spaces and Char-2 Cross-Product Algebra -/

section MatrixHelpers
variable {F : Type} [Field F]

/-- Column space of a matrix `M : Matrix m n F`. -/
def colSpanMat {m n : Type} [Fintype n] (M : Matrix m n F) : Submodule F (m → F) :=
  LinearMap.range M.mulVecLin

lemma finrank_colSpanMat {m n : Type} [Fintype n] (M : Matrix m n F) :
    finrank F (colSpanMat M) = M.rank := rfl

lemma rank_vecMulVec_eq_one {m n : Type} [Fintype m] [Fintype n]
    {p : m → F} {q : n → F} (hp : p ≠ 0) (hq : q ≠ 0) :
    (Matrix.vecMulVec p q).rank = 1 := by
  have hle : (Matrix.vecMulVec p q).rank ≤ 1 := Matrix.rank_vecMulVec_le p q
  have hne : Matrix.vecMulVec p q ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
      by_contra h; push Not at h; exact hp (funext h)
    obtain ⟨j, hj⟩ : ∃ j, q j ≠ 0 := by
      by_contra h; push Not at h; exact hq (funext h)
    intro h0
    have h0ij : p i * q j = 0 := congrFun (congrFun h0 i) j
    exact (mul_ne_zero hi hj) h0ij
  have hpos : 0 < (Matrix.vecMulVec p q).rank := by
    by_contra h0
    have hr0 : (Matrix.vecMulVec p q).rank = 0 := by omega
    have hbot : LinearMap.range (Matrix.vecMulVec p q).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    apply hne
    ext i j
    have hmem : (Matrix.vecMulVec p q).mulVec (Pi.single j 1) ∈ (⊥ : Submodule F (m → F)) := by
      rw [← hbot]; exact ⟨Pi.single j 1, rfl⟩
    rw [Submodule.mem_bot] at hmem
    have hi := congrFun hmem i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  omega

/-- A matrix has rank 1 iff it is an outer product `p qᵀ` with `p ≠ 0, q ≠ 0`. -/
lemma rank_eq_one_iff_vecMulVec {m n : Type} [Fintype m] [Fintype n]
    (M : Matrix m n F) :
    M.rank = 1 ↔ ∃ (p : m → F) (q : n → F), p ≠ 0 ∧ q ≠ 0 ∧ M = Matrix.vecMulVec p q := by
  constructor
  · intro hr1
    have hne_bot : colSpanMat M ≠ ⊥ := by
      intro hbot; have : M.rank = 0 := by rw [← finrank_colSpanMat, hbot, finrank_bot]
      omega
    obtain ⟨p, hp_mem, hp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hspan_eq : Submodule.span F ({p} : Set (m → F)) = colSpanMat M := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]; rintro _ rfl; exact hp_mem
      · rw [finrank_span_singleton hp_ne, finrank_colSpanMat, hr1]
    have hcol : ∀ j : n, ∃ c : F, c • p = fun i => M i j := by
      intro j
      have hmem : (fun i => M i j) ∈ Submodule.span F ({p} : Set (m → F)) := by
        rw [hspan_eq]
        refine ⟨Pi.single j 1, ?_⟩
        funext i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      exact Submodule.mem_span_singleton.mp hmem
    choose q hq using hcol
    have hM : M = Matrix.vecMulVec p q := by
      ext i j
      have hi := congrFun (hq j) i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      change M i j = p i * q j
      rw [← hi, mul_comm]
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hM0 : M = 0 := by rw [hM, hq0]; ext i j; simp [Matrix.vecMulVec]
      rw [hM0, Matrix.rank_zero] at hr1
      omega
    exact ⟨p, q, hp_ne, hq_ne, hM⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact rank_vecMulVec_eq_one hp hq

/-- If `p₁ q₁ᵀ + p₂ q₂ᵀ` has rank `≤ 1`, then `{p₁, p₂}` or `{q₁, q₂}` is linearly dependent. -/
lemma rank_add_vecMulVec_le_one {m n : Type} [Fintype m] [Fintype n]
    {p₁ p₂ : m → F} {q₁ q₂ : n → F}
    (hr : (Matrix.vecMulVec p₁ q₁ + Matrix.vecMulVec p₂ q₂).rank ≤ 1) :
    ¬ LinearIndependent F ![p₁, p₂] ∨ ¬ LinearIndependent F ![q₁, q₂] := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hp_li, hq_li⟩
  -- Pick `α₁` with `dotE q₁ α₁ = 1, dotE q₂ α₁ = 0`, and `α₂` with `dotE q₁ α₂ = 0, dotE q₂ α₂ = 1`.
  have hq1_not : q₁ ∉ Submodule.span F ({q₂} : Set (n → F)) := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 : (1 : F) • q₁ + (-c) • q₂ = 0 := by rw [one_smul, neg_smul, hc, add_neg_cancel]
    have hc0 := Fintype.linearIndependent_iff.mp hq_li ![1, -c] (by
      simpa [Fin.sum_univ_two] using h0) 0
    exact one_ne_zero hc0
  have hq2_not : q₂ ∉ Submodule.span F ({q₁} : Set (n → F)) := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 : (-c) • q₁ + (1 : F) • q₂ = 0 := by rw [one_smul, neg_smul, hc, neg_add_cancel]
    have hc0 := Fintype.linearIndependent_iff.mp hq_li ![-c, 1] (by
      simpa [Fin.sum_univ_two] using h0) 1
    exact one_ne_zero hc0
  rw [← orthE_orthE (Submodule.span F ({q₂} : Set (n → F)))] at hq1_not
  simp only [mem_orthE] at hq1_not
  push Not at hq1_not
  obtain ⟨a₁, ha1_orth, ha1_ne⟩ := hq1_not
  let α₁ : n → F := (dotE a₁ q₁)⁻¹ • a₁
  have hα1_1 : dotE q₁ α₁ = 1 := by
    rw [dotE_comm, dotE_smul_left, inv_mul_cancel₀ ha1_ne]
  have hα1_2 : dotE q₂ α₁ = 0 := by
    rw [dotE_smul_right, ha1_orth q₂ (Submodule.subset_span (Set.mem_singleton q₂)), mul_zero]
  rw [← orthE_orthE (Submodule.span F ({q₁} : Set (n → F)))] at hq2_not
  simp only [mem_orthE] at hq2_not
  push Not at hq2_not
  obtain ⟨a₂, ha2_orth, ha2_ne⟩ := hq2_not
  let α₂ : n → F := (dotE a₂ q₂)⁻¹ • a₂
  have hα2_2 : dotE q₂ α₂ = 1 := by
    rw [dotE_comm, dotE_smul_left, inv_mul_cancel₀ ha2_ne]
  have hα2_1 : dotE q₁ α₂ = 0 := by
    rw [dotE_smul_right, ha2_orth q₁ (Submodule.subset_span (Set.mem_singleton q₁)), mul_zero]
  let M := Matrix.vecMulVec p₁ q₁ + Matrix.vecMulVec p₂ q₂
  have hM_a1 : M.mulVec α₁ = p₁ := by
    funext i
    have hmul : ∀ (p : m → F) (q α : n → F),
        (Matrix.vecMulVec p q).mulVec α i = p i * dotE q α := by
      intro p q α; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec, dotE, mul_sum, mul_assoc]
    simp only [M, Matrix.add_mulVec, Pi.add_apply, hmul, hα1_1, hα1_2, mul_one, mul_zero, add_zero]
  have hM_a2 : M.mulVec α₂ = p₂ := by
    funext i
    have hmul : ∀ (p : m → F) (q α : n → F),
        (Matrix.vecMulVec p q).mulVec α i = p i * dotE q α := by
      intro p q α; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec, dotE, mul_sum, mul_assoc]
    simp only [M, Matrix.add_mulVec, Pi.add_apply, hmul, hα2_1, hα2_2, mul_one, mul_zero, zero_add]
  have hle : Submodule.span F (Set.range ![p₁, p₂]) ≤ colSpanMat M := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact ⟨α₁, hM_a1⟩
    · exact ⟨α₂, hM_a2⟩
  have h2 := finrank_span_eq_card hp_li
  rw [Fintype.card_fin] at h2
  have hmono := Submodule.finrank_mono hle
  rw [h2, finrank_colSpanMat] at hmono
  change M.rank ≤ 1 at hr
  omega

/-- **General Rank-One-Space Lemma**: any nonzero subspace `S ≤ Matrix m n F` whose nonzero
    elements all have rank 1 shares either a common left factor `p` or a common right factor `q`. -/
theorem rank_one_space_dichotomy {m n : Type} [Fintype m] [Fintype n]
    (S : Submodule F (Matrix m n F)) (hne : S ≠ ⊥)
    (hr1 : ∀ M ∈ S, M ≠ 0 → M.rank = 1) :
    (∃ p : m → F, p ≠ 0 ∧ ∀ M ∈ S, ∃ q : n → F, M = Matrix.vecMulVec p q) ∨
    (∃ q : n → F, q ≠ 0 ∧ ∀ M ∈ S, ∃ p : m → F, M = Matrix.vecMulVec p q) := by
  obtain ⟨M₀, hM₀S, hM₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨p₀, q₀, hp₀, hq₀, hM₀_eq⟩ := (rank_eq_one_iff_vecMulVec M₀).mp (hr1 M₀ hM₀S hM₀_ne)
  -- Helper: linear dependence of `![a, b]` with `a ≠ 0` implies `b ∈ span {a}`.
  have hdep_span : ∀ {ι : Type} (a b : ι → F), a ≠ 0 → ¬ LinearIndependent F ![a, b] →
      ∃ c : F, b = c • a := by
    intro ι a b ha hnot
    rw [Fintype.linearIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨g, hsum, k, hk⟩ := hnot
    have hsum' : g 0 • a + g 1 • b = 0 := by simpa [Fin.sum_univ_two] using hsum
    have hg1 : g 1 ≠ 0 := by
      intro h1
      rw [h1, zero_smul, add_zero] at hsum'
      have h0 : g 0 = 0 := (smul_eq_zero.mp hsum').resolve_right ha
      fin_cases k
      · exact hk h0
      · exact hk h1
    refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
    have hb : g 1 • b = -(g 0 • a) := eq_neg_of_add_eq_zero_right hsum'
    calc
      b = (g 1)⁻¹ • (g 1 • b) := by rw [inv_smul_smul₀ hg1]
      _ = (g 1)⁻¹ • (-(g 0 • a)) := by rw [hb]
      _ = (-(g 1)⁻¹ * g 0) • a := by rw [smul_neg, ← neg_smul, smul_smul]
  have hrank_le1 : ∀ M ∈ S, M.rank ≤ 1 := by
    intro M hMS
    by_cases h0 : M = 0
    · rw [h0, Matrix.rank_zero]; exact Nat.zero_le 1
    · exact (hr1 M hMS h0).le
  by_cases hall_left : ∀ M ∈ S, ∃ q : n → F, M = Matrix.vecMulVec p₀ q
  · exact Or.inl ⟨p₀, hp₀, hall_left⟩
  · right
    push Not at hall_left
    obtain ⟨M₂, hM₂S, hM₂_notleft⟩ := hall_left
    have hM₂_ne : M₂ ≠ 0 := by
      intro h0; exact hM₂_notleft 0 (by rw [h0]; ext i j; simp [Matrix.vecMulVec])
    obtain ⟨p₂, q₂, hp₂, hq₂, hM₂_eq⟩ := (rank_eq_one_iff_vecMulVec M₂).mp (hr1 M₂ hM₂S hM₂_ne)
    have hp_li : LinearIndependent F ![p₀, p₂] := by
      by_contra hnot
      obtain ⟨c, hc⟩ := hdep_span p₀ p₂ hp₀ hnot
      apply hM₂_notleft (c • q₂)
      rw [hM₂_eq, hc]
      ext i j; simp [Matrix.vecMulVec]; ring
    -- Since `M₀ + M₂ ∈ S` has rank ≤ 1 and `p₀, p₂` are independent, `q₂ = c₂ • q₀`.
    have hM02 : (Matrix.vecMulVec p₀ q₀ + Matrix.vecMulVec p₂ q₂).rank ≤ 1 := by
      rw [← hM₀_eq, ← hM₂_eq]; exact hrank_le1 _ (S.add_mem hM₀S hM₂S)
    have hq2_dep : ¬ LinearIndependent F ![q₀, q₂] :=
      (rank_add_vecMulVec_le_one hM02).resolve_left (not_not.mpr hp_li)
    obtain ⟨c₂, hc₂⟩ := hdep_span q₀ q₂ hq₀ hq2_dep
    have hc₂_ne : c₂ ≠ 0 := by intro h; rw [h, zero_smul] at hc₂; exact hq₂ hc₂
    -- Now `M₂ = vecMulVec (c₂ • p₂) q₀` with `p₀, c₂ • p₂` independent.
    refine ⟨q₀, hq₀, fun M hMS => ?_⟩
    by_cases hM0 : M = 0
    · exact ⟨0, by rw [hM0]; ext i j; simp [Matrix.vecMulVec]⟩
    · obtain ⟨p, q, hp, hq, hM_eq⟩ := (rank_eq_one_iff_vecMulVec M).mp (hr1 M hMS hM0)
      by_cases hq_dep : ¬ LinearIndependent F ![q₀, q]
      · obtain ⟨d, hd⟩ := hdep_span q₀ q hq₀ hq_dep
        refine ⟨d • p, ?_⟩
        rw [hM_eq, hd]; ext i j; simp [Matrix.vecMulVec]; ring
      · -- Otherwise `q₀, q` are independent; then `M₀ + M ∈ S` forces `p = d • p₀` (`d ≠ 0`),
        -- so `M + M₂ = vecMulVec p₀ (d • q) + vecMulVec (c₂ • p₂) q₀` has rank 2, contradiction!
        push Not at hq_dep
        have hM0M : (Matrix.vecMulVec p₀ q₀ + Matrix.vecMulVec p q).rank ≤ 1 := by
          rw [← hM₀_eq, ← hM_eq]; exact hrank_le1 _ (S.add_mem hM₀S hMS)
        have hp_dep : ¬ LinearIndependent F ![p₀, p] :=
          (rank_add_vecMulVec_le_one hM0M).resolve_right (not_not.mpr hq_dep)
        obtain ⟨d, hd⟩ := hdep_span p₀ p hp₀ hp_dep
        have hd_ne : d ≠ 0 := by intro h; rw [h, zero_smul] at hd; exact hp hd
        have hM_M2 : (Matrix.vecMulVec p₀ (d • q) + Matrix.vecMulVec (c₂ • p₂) q₀).rank ≤ 1 := by
          have heq : Matrix.vecMulVec p₀ (d • q) + Matrix.vecMulVec (c₂ • p₂) q₀ = M + M₂ := by
            rw [hM_eq, hM₂_eq, hd, hc₂]
            ext i j; simp [Matrix.vecMulVec]; ring
          rw [heq]; exact hrank_le1 _ (S.add_mem hMS hM₂S)
        rcases rank_add_vecMulVec_le_one hM_M2 with hbadP | hbadQ
        · exfalso; apply hbadP
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have hsum : g 0 • p₀ + (g 1 * c₂) • p₂ = 0 := by
            have := hg; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              smul_smul] at this; exact this
          have h0 := Fintype.linearIndependent_iff.mp hp_li ![g 0, g 1 * c₂] (by
            simpa [Fin.sum_univ_two] using hsum)
          intro k; fin_cases k
          · exact h0 0
          · exact (mul_eq_zero.mp (h0 1)).resolve_right hc₂_ne
        · exfalso; apply hbadQ
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have hsum : g 1 • q₀ + (g 0 * d) • q = 0 := by
            have := hg; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              smul_smul] at this; rw [add_comm]; exact this
          have h0 := Fintype.linearIndependent_iff.mp hq_dep ![g 1, g 0 * d] (by
            simpa [Fin.sum_univ_two] using hsum)
          intro k; fin_cases k
          · exact (mul_eq_zero.mp (h0 1)).resolve_right hd_ne
          · exact h0 0

/-! #### Char-2 Alternating Cross-Product Matrix `[k]_×` -/

/-- Alternating `3 × 3` cross-product matrix `[k]_×` in characteristic 2 (zero diagonal). -/
def crossMat (k : Fin 3 → F) : Matrix (Fin 3) (Fin 3) F :=
  fun i j =>
    match i.val, j.val with
    | 0, 1 => k 2
    | 0, 2 => k 1
    | 1, 0 => k 2
    | 1, 2 => k 0
    | 2, 0 => k 1
    | 2, 1 => k 0
    | _, _ => 0

lemma crossMat_add (k l : Fin 3 → F) : crossMat (k + l) = crossMat k + crossMat l := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [crossMat]

lemma crossMat_smul (c : F) (k : Fin 3 → F) : crossMat (c • k) = c • crossMat k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [crossMat]

/-- Nondegeneracy of the trace pairing on `Matrix (Fin 3) (Fin 3) F`. -/
lemma finrank_add_finrank_traceOrth (E : Submodule F (Matrix (Fin 3) (Fin 3) F)) :
    let Eorth : Submodule F (Matrix (Fin 3) (Fin 3) F) :=
      { carrier := { M | ∀ C ∈ E, Matrix.trace (C * M) = 0 }
        zero_mem' := fun C _ => by simp
        add_mem' := fun {M₁ M₂} h1 h2 C hC => by
          rw [mul_add, Matrix.trace_add, h1 C hC, h2 C hC, add_zero]
        smul_mem' := fun r M hM C hC => by
          rw [Matrix.mul_smul, Matrix.trace_smul, hM C hC, smul_zero] }
    finrank F E + finrank F Eorth = 9 := by
  intro Eorth
  let toVec : Matrix (Fin 3) (Fin 3) F ≃ₗ[F] (Fin 3 × Fin 3 → F) :=
    { toFun := fun M p => M p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f i j => f (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let toVecT : Matrix (Fin 3) (Fin 3) F ≃ₗ[F] (Fin 3 × Fin 3 → F) :=
    { toFun := fun M p => M p.2 p.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f i j => f (j, i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have htrace_eq : ∀ C M : Matrix (Fin 3) (Fin 3) F,
      Matrix.trace (C * M) = dotE (toVec C) (toVecT M) := by
    intro C M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotE, Fintype.sum_prod_type]
    rfl
  have hEorth_map : Eorth.map toVecT.toLinearMap = orthE (E.map toVec.toLinearMap) := by
    ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_orthE]
    constructor
    · rintro ⟨M, hM, rfl⟩ _ ⟨C, hC, rfl⟩
      rw [← htrace_eq]; exact hM C hC
    · intro hv
      refine ⟨toVecT.symm v, ?_, toVecT.apply_symm_apply v⟩
      intro C hC
      rw [htrace_eq, toVecT.apply_symm_apply v]
      exact hv (toVec C) ⟨C, hC, rfl⟩
  have h1 := finrank_add_finrank_orthE (E.map toVec.toLinearMap)
  rw [← hEorth_map,
    (Submodule.equivMapOfInjective toVec.toLinearMap toVec.injective E).finrank_eq.symm,
    (Submodule.equivMapOfInjective toVecT.toLinearMap toVecT.injective Eorth).finrank_eq.symm,
    Fintype.card_prod, Fintype.card_fin] at h1
  exact h1

lemma crossMat_mulVec_comm (k l : Fin 3 → F) :
    (crossMat k).mulVec l = (crossMat l).mulVec k := by
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, crossMat, Fin.sum_univ_three] <;> ring

section CrossChar2
variable [CharP F 2]

lemma crossMat_mulVec_self (k : Fin 3 → F) : (crossMat k).mulVec k = 0 := by
  funext i
  fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply]
     simp only [crossMat, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, zero_add, add_zero])
  · rw [mul_comm (k 1) (k 2)]; exact CharTwo.add_self_eq_zero _
  · rw [mul_comm (k 0) (k 2)]; exact CharTwo.add_self_eq_zero _
  · rw [mul_comm (k 0) (k 1)]; exact CharTwo.add_self_eq_zero _

lemma dotE_self_crossMat_mulVec (t u : Fin 3 → F) :
    dotE t ((crossMat t).mulVec u) = 0 := by
  simp only [dotE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [crossMat, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, zero_add, add_zero]
  have h1 : t 0 * (t 2 * u 1 + t 1 * u 2) + t 1 * (t 2 * u 0 + t 0 * u 2) +
      t 2 * (t 1 * u 0 + t 0 * u 1) =
      (t 0 * t 2 * u 1 + t 0 * t 2 * u 1) +
      (t 0 * t 1 * u 2 + t 0 * t 1 * u 2) +
      (t 1 * t 2 * u 0 + t 1 * t 2 * u 0) := by ring
  rw [h1]
  simp [CharTwo.add_self_eq_zero]

/-- Trace of a symmetric `3 × 3` matrix times `[k]_×` vanishes in characteristic 2. -/
lemma trace_symm_mul_crossMat (S : Matrix (Fin 3) (Fin 3) F) (hS : Sᵀ = S) (k : Fin 3 → F) :
    Matrix.trace (S * crossMat k) = 0 := by
  have h01 : S 1 0 = S 0 1 := congrFun (congrFun hS 0) 1
  have h02 : S 2 0 = S 0 2 := congrFun (congrFun hS 0) 2
  have h12 : S 2 1 = S 1 2 := congrFun (congrFun hS 1) 2
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.mul_apply]
  simp only [crossMat, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, zero_add, add_zero]
  rw [h01, h02, h12]
  have hre : (S 0 1 * k 2 + S 0 2 * k 1) + (S 0 1 * k 2 + S 1 2 * k 0) +
      (S 0 2 * k 1 + S 1 2 * k 0) =
      (S 0 1 * k 2 + S 0 1 * k 2) + (S 0 2 * k 1 + S 0 2 * k 1) +
      (S 1 2 * k 0 + S 1 2 * k 0) := by ring
  rw [hre]
  simp [CharTwo.add_self_eq_zero]

/-- `k × l = 0` in char 2 implies the `3 × 2` matrix `[k | l]` has rank `≤ 1`. -/
lemma rank_cols_le_one_of_crossMat_zero {k l : Fin 3 → F}
    (h : (crossMat k).mulVec l = 0) :
    (Matrix.of fun (i : Fin 3) (j : Fin 2) => if j = 0 then k i else l i).rank ≤ 1 := by
  set M : Matrix (Fin 3) (Fin 2) F := Matrix.of fun (i : Fin 3) (j : Fin 2) => if j = 0 then k i else l i
  by_cases hk : k = 0
  · have hM : M = Matrix.vecMulVec l ![0, 1] := by
      ext i j; fin_cases j <;> simp [M, hk, Matrix.vecMulVec]
    rw [hM]; exact Matrix.rank_vecMulVec_le _ _
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, k i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hk (funext hall)
    have hprop : l = (l i₀ * (k i₀)⁻¹) • k := by
      funext j
      have hcross : ∀ a b : Fin 3, k a * l b = k b * l a := by
        intro a b
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        have h2 := congrFun h 2
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply] at h0 h1 h2
        simp only [crossMat, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, zero_add,
          add_zero] at h0 h1 h2
        have eq_of_add : ∀ x y : F, x + y = 0 → x = y := fun x y hxy => by
          simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left hxy
        fin_cases a <;> fin_cases b
        · rfl
        · exact (eq_of_add _ _ h2).symm
        · exact (eq_of_add _ _ h1).symm
        · exact eq_of_add _ _ h2
        · rfl
        · exact (eq_of_add _ _ h0).symm
        · exact eq_of_add _ _ h1
        · exact eq_of_add _ _ h0
        · rfl
      have hrel := hcross i₀ j
      simp only [Pi.smul_apply, smul_eq_mul]
      calc
        l j = (k i₀)⁻¹ * (k i₀ * l j) := by rw [inv_mul_cancel_left₀ hi₀]
        _ = (k i₀)⁻¹ * (k j * l i₀) := by rw [hrel]
        _ = l i₀ * (k i₀)⁻¹ * k j := by ring
    have hM : M = Matrix.vecMulVec k ![1, l i₀ * (k i₀)⁻¹] := by
      ext i j; fin_cases j
      · change k i = (Matrix.vecMulVec k ![1, l i₀ * (k i₀)⁻¹]) i 0
        simp [Matrix.vecMulVec_apply]
      · change l i = (Matrix.vecMulVec k ![1, l i₀ * (k i₀)⁻¹]) i 1
        conv_lhs => rw [hprop]
        simp [Matrix.vecMulVec_apply]; ring
    rw [hM]; exact Matrix.rank_vecMulVec_le _ _

/-- For any nonzero `t : Fin 3 → F`, the column space of `[t]_×` equals `t⊥` (dimension 2). -/
lemma range_crossMat_eq_orth {t : Fin 3 → F} (ht : t ≠ 0) :
    LinearMap.range (crossMat t).mulVecLin = orthE (Submodule.span F ({t} : Set (Fin 3 → F))) := by
  have hle : LinearMap.range (crossMat t).mulVecLin ≤
      orthE (Submodule.span F ({t} : Set (Fin 3 → F))) := by
    rintro _ ⟨u, rfl⟩
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [dotE_smul_left]
    change c * dotE t ((crossMat t).mulVec u) = 0
    rw [dotE_self_crossMat_mulVec, mul_zero]
  have horth_dim : finrank F (orthE (Submodule.span F ({t} : Set (Fin 3 → F)))) = 2 := by
    have h1 := finrank_add_finrank_orthE (Submodule.span F ({t} : Set (Fin 3 → F)))
    rw [finrank_span_singleton ht, Fintype.card_fin] at h1
    omega
  -- Show `finrank F (range (crossMat t).mulVecLin) ≥ 2` by exhibiting two independent columns.
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, t i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact ht (funext hall)
  have hge2 : 2 ≤ finrank F (LinearMap.range (crossMat t).mulVecLin) := by
    have htwo : ∀ j₁ j₂ : Fin 3,
        LinearIndependent F ![(crossMat t).mulVec (Pi.single j₁ 1),
                              (crossMat t).mulVec (Pi.single j₂ 1)] →
        2 ≤ finrank F (LinearMap.range (crossMat t).mulVecLin) := by
      intro j₁ j₂ hli
      have hsub : Submodule.span F (Set.range ![(crossMat t).mulVec (Pi.single j₁ 1),
          (crossMat t).mulVec (Pi.single j₂ 1)]) ≤ LinearMap.range (crossMat t).mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        fin_cases k
        · exact ⟨Pi.single j₁ 1, rfl⟩
        · exact ⟨Pi.single j₂ 1, rfl⟩
      have h2 := finrank_span_eq_card hli
      rw [Fintype.card_fin] at h2
      have hmono := Submodule.finrank_mono hsub
      omega
    fin_cases i₀
    · apply htwo 1 2
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h1 := congrFun hc 1
      have h2 := congrFun hc 2
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, crossMat,
        Fin.sum_univ_three, Pi.single_apply, Pi.zero_apply] at h1 h2
      simp only [Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at h1 h2
      intro k; fin_cases k
      · exact (mul_eq_zero.mp h2).resolve_right hi₀
      · exact (mul_eq_zero.mp h1).resolve_right hi₀
    · apply htwo 0 2
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 := congrFun hc 0
      have h2 := congrFun hc 2
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, crossMat,
        Fin.sum_univ_three, Pi.single_apply, Pi.zero_apply] at h0 h2
      simp only [Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at h0 h2
      intro k; fin_cases k
      · exact (mul_eq_zero.mp h2).resolve_right hi₀
      · exact (mul_eq_zero.mp h0).resolve_right hi₀
    · apply htwo 0 1
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, crossMat,
        Fin.sum_univ_three, Pi.single_apply, Pi.zero_apply] at h0 h1
      simp only [Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at h0 h1
      intro k; fin_cases k
      · exact (mul_eq_zero.mp h1).resolve_right hi₀
      · exact (mul_eq_zero.mp h0).resolve_right hi₀
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hmono := Submodule.finrank_mono hle
  omega

/-- For two linearly independent vectors `t₁, t₂ : Fin 3 → F`, `im([t₁]_×) + im([t₂]_×) = F³`. -/
lemma sup_range_crossMat_eq_top {t₁ t₂ : Fin 3 → F} (hli : LinearIndependent F ![t₁, t₂]) :
    LinearMap.range (crossMat t₁).mulVecLin ⊔ LinearMap.range (crossMat t₂).mulVecLin = ⊤ := by
  have ht1 : t₁ ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two, h0]) 0
    exact one_ne_zero this
  have ht2 : t₂ ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.mp hli ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1
    exact one_ne_zero this
  rw [range_crossMat_eq_orth ht1, range_crossMat_eq_orth ht2]
  set P₁ := orthE (Submodule.span F ({t₁} : Set (Fin 3 → F)))
  set P₂ := orthE (Submodule.span F ({t₂} : Set (Fin 3 → F)))
  have hne : P₁ ≠ P₂ := by
    intro heq
    have hsp : Submodule.span F ({t₁} : Set (Fin 3 → F)) =
        Submodule.span F ({t₂} : Set (Fin 3 → F)) := by
      rw [← orthE_orthE (Submodule.span F ({t₁} : Set (Fin 3 → F))),
          ← orthE_orthE (Submodule.span F ({t₂} : Set (Fin 3 → F)))]
      exact congrArg orthE heq
    have ht1_mem : t₁ ∈ Submodule.span F ({t₂} : Set (Fin 3 → F)) := by
      rw [← hsp]; exact Submodule.subset_span (Set.mem_singleton t₁)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ht1_mem
    have hsum : (1 : F) • t₁ + c • t₂ = 0 := by
      rw [one_smul, hc]; funext i; exact CharTwo.add_self_eq_zero _
    have := Fintype.linearIndependent_iff.mp hli ![1, c] (by simpa [Fin.sum_univ_two] using hsum) 0
    exact one_ne_zero this
  have hP1 : finrank F P₁ = 2 := by
    have h := finrank_add_finrank_orthE (Submodule.span F ({t₁} : Set (Fin 3 → F)))
    rw [finrank_span_singleton ht1, Fintype.card_fin] at h
    change 1 + finrank F P₁ = 3 at h; omega
  have hP2 : finrank F P₂ = 2 := by
    have h := finrank_add_finrank_orthE (Submodule.span F ({t₂} : Set (Fin 3 → F)))
    rw [finrank_span_singleton ht2, Fintype.card_fin] at h
    change 1 + finrank F P₂ = 3 at h; omega
  have hgt : 2 < finrank F (P₁ ⊔ P₂ : Submodule F (Fin 3 → F)) := by
    by_contra hle
    have heq1 : finrank F (P₁ ⊔ P₂ : Submodule F (Fin 3 → F)) = 2 := by
      have := Submodule.finrank_mono (le_sup_left (a := P₁) (b := P₂))
      omega
    have h1 : P₁ = P₁ ⊔ P₂ := Submodule.eq_of_le_of_finrank_eq le_sup_left (by omega)
    have h2 : P₂ = P₁ ⊔ P₂ := Submodule.eq_of_le_of_finrank_eq le_sup_right (by omega)
    exact hne (h1.trans h2.symm)
  apply Submodule.eq_top_of_finrank_eq
  have hle3 : finrank F (P₁ ⊔ P₂ : Submodule F (Fin 3 → F)) ≤ 3 := by
    have h := Submodule.finrank_le (P₁ ⊔ P₂)
    rwa [Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at h
  rw [Module.finrank_fintype_fun_eq_card F, Fintype.card_fin]
  omega

end CrossChar2
end MatrixHelpers

/-! #### 5.1: C1 — Matrix Representation, Reciprocity, Pair Obstruction, and Dimension Conclusion -/

section PartC1
variable {F A B C : Type} [Field F] [CharP F 2]
  [Fintype A] [Fintype B] [Fintype C]

/-- Span `X ≤ B_F^*` of all entries of `H(h) = (T_{u_i}^* h)_i` for 3 masks. -/
def Xspan (T : TensorF2 A B C) (masks : Fin 3 → A → F) : Submodule F (B → F) :=
  ⨆ i : Fin 3, LinearMap.range (sliceAdj T (masks i))

lemma commonKer_eq_orthE_Xspan (T : TensorF2 A B C) (masks : Fin 3 → A → F) :
    commonKer T masks = orthE (Xspan T masks) := by
  ext y
  simp only [commonKer, Submodule.mem_iInf, LinearMap.mem_ker, mem_orthE, Xspan]
  constructor
  · intro hy x hx
    have hle : Xspan T masks ≤ orthE (Submodule.span F ({y} : Set (B → F))) := by
      apply iSup_le; intro i
      rintro _ ⟨h, rfl⟩ z hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [dotE_smul_left, dotE_comm, ← dotE_sliceMap, hy i, dotE_zero_right, mul_zero]
    have h0 := hle hx y (Submodule.subset_span (Set.mem_singleton y))
    rwa [dotE_comm] at h0
  · intro hy i
    apply eq_zero_of_forall_dotE_eq_zero
    intro h
    rw [dotE_sliceMap]
    exact hy (sliceAdj T (masks i) h) (le_iSup (fun j : Fin 3 =>
      LinearMap.range (sliceAdj T (masks j))) i ⟨h, rfl⟩)

/-- C1 structural prerequisites for the three-mask obstruction. -/
structure C1Setup (F : Type) [Field F] [CharP F 2]
    {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (r : ℕ) where
  masks : Fin 3 → A → F
  concB : ConciseB T
  concC : ConciseC T
  indepL : BinaryLinIndep (masks 0)
  free : BinaryInjective T masks
  tr : TransferSystem F T masks 2
  hy : finrank F (commonKer T masks) = 6
  hX : finrank F (Xspan T masks) = 3
  hX9 : finrank F (Xspan T masks ⊔ (Xspan T masks).map (tr.Fmap 0) ⊔
    (Xspan T masks).map (tr.Fmap 1) : Submodule F (B → F)) = 9
  hr1 : 5 + 2 * r ≤ 3 * (Fintype.card C + 6)
  hr2 : r ≤ Fintype.card C + 11
  hr3 : r < 2 * Fintype.card C + 3

namespace C1Setup
variable {T : TensorF2 A B C} {r : ℕ}

lemma card_B (S : C1Setup F T r) : Fintype.card B = 9 := by
  have h := finrank_add_finrank_orthE (Xspan T S.masks)
  rw [← commonKer_eq_orthE_Xspan, S.hX, S.hy] at h
  omega

/-- Canonical basis of the 3-dimensional space `X = Xspan T S.masks`. -/
def eX (S : C1Setup F T r) : Basis (Fin 3) F (Xspan T S.masks) :=
  Module.finBasisOfFinrankEq F (Xspan T S.masks) S.hX

/-- Matrix representation `H(h) : Matrix (Fin 3) (Fin 3) F` in basis `eX`, where row `i`
    gives the coordinates of `T_{u_i}^* h` in `eX`. -/
def HMatLin (S : C1Setup F T r) : (C → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F where
  toFun h i k := S.eX.repr ⟨sliceAdj T (S.masks i) h,
    le_iSup (fun j : Fin 3 => LinearMap.range (sliceAdj T (S.masks j))) i ⟨h, rfl⟩⟩ k
  map_add' h₁ h₂ := by
    ext i k
    have hsub : (⟨sliceAdj T (S.masks i) (h₁ + h₂),
        le_iSup (fun j : Fin 3 => LinearMap.range (sliceAdj T (S.masks j))) i ⟨h₁ + h₂, rfl⟩⟩ :
        Xspan T S.masks) =
        ⟨sliceAdj T (S.masks i) h₁,
          le_iSup (fun j : Fin 3 => LinearMap.range (sliceAdj T (S.masks j))) i ⟨h₁, rfl⟩⟩ +
        ⟨sliceAdj T (S.masks i) h₂,
          le_iSup (fun j : Fin 3 => LinearMap.range (sliceAdj T (S.masks j))) i ⟨h₂, rfl⟩⟩ :=
      Subtype.ext (map_add _ h₁ h₂)
    rw [hsub, map_add]; rfl
  map_smul' c h := by
    ext i k
    have hsub : (⟨sliceAdj T (S.masks i) (c • h),
        le_iSup (fun j : Fin 3 => LinearMap.range (sliceAdj T (S.masks j))) i ⟨c • h, rfl⟩⟩ :
        Xspan T S.masks) =
        c • ⟨sliceAdj T (S.masks i) h,
          le_iSup (fun j : Fin 3 => LinearMap.range (sliceAdj T (S.masks j))) i ⟨h, rfl⟩⟩ :=
      Subtype.ext (map_smul _ c h)
    rw [hsub, map_smul]; rfl

lemma HMatLin_sum_eX (S : C1Setup F T r) (h : C → F) (i : Fin 3) :
    ∑ k : Fin 3, S.HMatLin h i k • (S.eX k).1 = sliceAdj T (S.masks i) h := by
  have h1 := S.eX.sum_repr ⟨sliceAdj T (S.masks i) h,
    le_iSup (fun j : Fin 3 => LinearMap.range (sliceAdj T (S.masks j))) i ⟨h, rfl⟩⟩
  have hval := congrArg Subtype.val h1
  simp only [Submodule.coe_sum, SetLike.val_smul] at hval
  exact hval

lemma HMatLin_injective (S : C1Setup F T r) : Function.Injective S.HMatLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro h hh
  have hH0 : HMap T S.masks h = 0 := by
    funext i
    have hrow : ∀ k : Fin 3, S.HMatLin h i k = 0 := fun k => congrFun (congrFun hh i) k
    have hsum := S.HMatLin_sum_eX h i
    simp_rw [hrow, zero_smul, Finset.sum_const_zero] at hsum
    exact hsum.symm
  have hinj := S.tr.indep (by omega : 0 < 2)
  have heq : jointHMap T S.masks S.tr.q (h, 0) = jointHMap T S.masks S.tr.q (0, 0) := by
    simp [jointHMap, hH0]
  exact congrArg Prod.fst (hinj heq)

/-- Matrix representation `Y →ₗ[F] Matrix (Fin 3) (Fin 2) F` sending `y ↦ (⟨F_j e_k, y⟩)_{k, j}`. -/
def BMatLin (S : C1Setup F T r) : commonKer T S.masks →ₗ[F] Matrix (Fin 3) (Fin 2) F where
  toFun y k j := dotE (S.tr.Fmap j (S.eX k).1) y.1
  map_add' y₁ y₂ := by ext k j; exact dotE_add_right _ y₁.1 y₂.1
  map_smul' c y := by ext k j; exact dotE_smul_right c _ y.1

lemma BMatLin_bijective (S : C1Setup F T r) : Function.Bijective S.BMatLin := by
  have hinj : Function.Injective S.BMatLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    ext b
    -- Show `y.1` is orthogonal to `X ⊔ F₀ X ⊔ F₁ X = ⊤`.
    have htop : (Xspan T S.masks ⊔ (Xspan T S.masks).map (S.tr.Fmap 0) ⊔
        (Xspan T S.masks).map (S.tr.Fmap 1) : Submodule F (B → F)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [S.hX9, Module.finrank_fintype_fun_eq_card F, S.card_B]
    have hy_orth_X : ∀ x ∈ Xspan T S.masks, dotE x y.1 = 0 := by
      have hy' : y.1 ∈ orthE (Xspan T S.masks) := by
        rw [← commonKer_eq_orthE_Xspan]; exact y.2
      exact fun x hx => hy' x hx
    have hy_orth_Fj : ∀ (j : Fin 2), ∀ x ∈ (Xspan T S.masks).map (S.tr.Fmap j), dotE x y.1 = 0 := by
      rintro j _ ⟨x, hx, rfl⟩
      have hx_sum : x = ∑ k : Fin 3, S.eX.repr ⟨x, hx⟩ k • (S.eX k).1 := by
        have h1 := congrArg Subtype.val (S.eX.sum_repr ⟨x, hx⟩)
        rw [Submodule.coe_sum] at h1
        exact h1.symm
      rw [hx_sum, map_sum]
      simp_rw [map_smul]
      change dotE (∑ k : Fin 3, S.eX.repr ⟨x, hx⟩ k • S.tr.Fmap j (S.eX k).1) y.1 = 0
      have hdot_sum : dotE (∑ k : Fin 3, S.eX.repr ⟨x, hx⟩ k • S.tr.Fmap j (S.eX k).1) y.1 =
          ∑ k : Fin 3, S.eX.repr ⟨x, hx⟩ k * dotE (S.tr.Fmap j (S.eX k).1) y.1 := by
        simp only [dotE, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl; intro k _
        simp only [mul_sum, mul_assoc]
      rw [hdot_sum]
      apply sum_eq_zero; intro k _
      have hk0 : dotE (S.tr.Fmap j (S.eX k).1) y.1 = 0 := congrFun (congrFun hy k) j
      rw [hk0, mul_zero]
    have hy_orth_all : ∀ x : B → F, dotE x y.1 = 0 := by
      intro x
      have hx : x ∈ Xspan T S.masks ⊔ (Xspan T S.masks).map (S.tr.Fmap 0) ⊔
          (Xspan T S.masks).map (S.tr.Fmap 1) := by rw [htop]; trivial
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hu
      rw [dotE_add_left, dotE_add_left, hy_orth_X x₀ hx₀, hy_orth_Fj 0 x₁ hx₁,
        hy_orth_Fj 1 v hv, add_zero, add_zero]
    exact congrFun (eq_zero_of_forall_dotE_eq_zero hy_orth_all) b
  refine ⟨hinj, ?_⟩
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hinj, S.hy, Module.finrank_matrix,
    Fintype.card_fin, Fintype.card_fin, Module.finrank_self F]

/-- Key matrix multiplication identity: `(H(h) * B(y))_{i, j} = ⟨h, T_{q_i^{(j)}} y⟩`. -/
lemma HMat_mul_BMat (S : C1Setup F T r) (h : C → F) (y : commonKer T S.masks)
    (i : Fin 3) (j : Fin 2) :
    (S.HMatLin h * S.BMatLin y) i j = dotE h (sliceMap T (S.tr.q j i) y.1) := by
  change ∑ k : Fin 3, S.HMatLin h i k * dotE (S.tr.Fmap j (S.eX k).1) y.1 = _
  have hsum : (∑ k : Fin 3, S.HMatLin h i k * dotE (S.tr.Fmap j (S.eX k).1) y.1) =
      dotE (S.tr.Fmap j (∑ k : Fin 3, S.HMatLin h i k • (S.eX k).1)) y.1 := by
    rw [map_sum]
    simp_rw [map_smul]
    simp only [dotE, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro k _
    simp only [mul_sum, mul_assoc]
  rw [hsum, S.HMatLin_sum_eX h i]
  have hcompat : S.tr.Fmap j (sliceAdj T (S.masks i) h) = sliceAdj T (S.tr.q j i) h := by
    rw [S.tr.compat j i]; rfl
  rw [hcompat, ← dotE_sliceMap]

/-! ##### Decomposition-Dependent Operators `C_x(u)`, `B_v(u)`, Reciprocity, and C1 Conclusion -/

section WithDecomp
variable (S : C1Setup F T r) (D : Decomp F T (S.masks 0))

/-- Combined word `m_u = ∑_i u_i m(P_i)` for `u : Fin 3 → F`. -/
def mWord (u : Fin 3 → F) : D.Idx → F :=
  ∑ i : Fin 3, u i • D.wordM (S.masks i)

lemma mWord_add (u w : Fin 3 → F) : S.mWord D (u + w) = S.mWord D u + S.mWord D w := by
  simp only [mWord, Pi.add_apply, add_smul, sum_add_distrib]

lemma mWord_smul (c : F) (u : Fin 3 → F) : S.mWord D (c • u) = c • S.mWord D u := by
  simp only [mWord, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma mWord_single (i : Fin 3) : S.mWord D (Pi.single i 1) = D.wordM (S.masks i) := by
  unfold mWord
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hnot; exact (hnot (mem_univ i)).elim

lemma mWord_mul_D_mem (x : D.Dsub S.masks) (u : Fin 3 → F) :
    S.mWord D u * x.1 ∈ D.Nsub := by
  rw [mWord, Finset.sum_mul]
  refine Submodule.sum_mem D.Nsub fun i _ => ?_
  have h1 : (u i • D.wordM (S.masks i)) * x.1 = u i • (D.wordM (S.masks i) * x.1) := by
    funext s'; simp [mul_assoc]
  rw [h1]
  exact D.Nsub.smul_mem _ ((D.mem_conductor S.masks).mp x.2 i)

lemma mWord_mul_Z_mem (v : D.Zsub S.masks) (u : Fin 3 → F) :
    S.mWord D u * v.1 ∈ D.Jsub S.masks := by
  rw [mWord, Finset.sum_mul]
  refine Submodule.sum_mem (D.Jsub S.masks) fun i _ => ?_
  have h1 : (u i • D.wordM (S.masks i)) * v.1 = u i • (D.wordM (S.masks i) * v.1) := by
    funext s'; simp [mul_assoc]
  rw [h1]
  exact (D.Jsub S.masks).smul_mem _ ((D.mem_conductor S.masks).mp v.2 i)

/-- Unique `h = γ⁻¹(m_u x)` for `x ∈ D` and `u ∈ F³`. -/
def hOf (x : D.Dsub S.masks) (u : Fin 3 → F) : C → F :=
  Classical.choose (S.mWord_mul_D_mem D x u)

lemma gammaLin_hOf (x : D.Dsub S.masks) (u : Fin 3 → F) :
    D.gammaLin (S.hOf D x u) = S.mWord D u * x.1 :=
  Classical.choose_spec (S.mWord_mul_D_mem D x u)

/-- `C_x(u) = H(γ⁻¹(m_u x)) : Matrix (Fin 3) (Fin 3) F`. -/
def Cx (x : D.Dsub S.masks) (u : Fin 3 → F) : Matrix (Fin 3) (Fin 3) F :=
  S.HMatLin (S.hOf D x u)

/-- Matrix subspace `Emat = H(γ⁻¹ E) ≤ Matrix (Fin 3) (Fin 3) F`. -/
def Emat : Submodule F (Matrix (Fin 3) (Fin 3) F) :=
  ((D.Esub S.masks).comap D.gammaLin).map S.HMatLin

lemma finrank_Emat : finrank F (S.Emat D) = finrank F (D.Esub S.masks) := by
  have hE_le : D.Esub S.masks ≤ D.Nsub := D.mulM_conductor_le S.masks D.Nsub
  have h1 : finrank F ((D.Esub S.masks).comap D.gammaLin) = finrank F (D.Esub S.masks) := by
    have hmap : ((D.Esub S.masks).comap D.gammaLin).map D.gammaLin = D.Esub S.masks :=
      Submodule.map_comap_eq_of_le hE_le
    have heq := (Submodule.equivMapOfInjective D.gammaLin (D.gammaLin_injective S.concC)
      ((D.Esub S.masks).comap D.gammaLin)).finrank_eq
    rwa [hmap] at heq
  have h2 : finrank F (S.Emat D) = finrank F ((D.Esub S.masks).comap D.gammaLin) :=
    (Submodule.equivMapOfInjective S.HMatLin S.HMatLin_injective _).finrank_eq.symm
  rw [h2, h1]

lemma Cx_mem_Emat (x : D.Dsub S.masks) (u : Fin 3 → F) : S.Cx D x u ∈ S.Emat D := by
  refine ⟨S.hOf D x u, ?_, rfl⟩
  change D.gammaLin (S.hOf D x u) ∈ D.Esub S.masks
  rw [S.gammaLin_hOf D x u, mWord, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h1 : (u i • D.wordM (S.masks i)) * x.1 = u i • (D.wordM (S.masks i) * x.1) := by
    funext s'; simp [mul_assoc]
  rw [h1]
  exact (D.Esub S.masks).smul_mem _ (le_iSup (fun j : Fin 3 =>
    (D.Dsub S.masks).map (diagMul (D.wordM (S.masks j)))) i ⟨x.1, x.2, rfl⟩)

/-- Unique `y = β⁻¹(m_u v) ∈ Y` for `v ∈ Z` and `u ∈ F³`. -/
def yOf (v : D.Zsub S.masks) (u : Fin 3 → F) : commonKer T S.masks :=
  ⟨Classical.choose (S.mWord_mul_Z_mem D v u),
    (Classical.choose_spec (S.mWord_mul_Z_mem D v u)).1⟩

lemma betaLin_yOf (v : D.Zsub S.masks) (u : Fin 3 → F) :
    D.betaLin (S.yOf D v u).1 = S.mWord D u * v.1 :=
  (Classical.choose_spec (S.mWord_mul_Z_mem D v u)).2

/-- `B_v(u) = BMatLin (β⁻¹(m_u v)) : Matrix (Fin 3) (Fin 2) F`. -/
def Bv (v : D.Zsub S.masks) (u : Fin 3 → F) : Matrix (Fin 3) (Fin 2) F :=
  S.BMatLin (S.yOf D v u)

lemma Bv_add_right (v : D.Zsub S.masks) (u₁ u₂ : Fin 3 → F) :
    S.Bv D v (u₁ + u₂) = S.Bv D v u₁ + S.Bv D v u₂ := by
  have hy : S.yOf D v (u₁ + u₂) = S.yOf D v u₁ + S.yOf D v u₂ := by
    apply Subtype.ext
    apply D.betaLin_injective S.concB
    change D.betaLin (S.yOf D v (u₁ + u₂)).1 =
      D.betaLin ((S.yOf D v u₁).1 + (S.yOf D v u₂).1)
    rw [map_add, S.betaLin_yOf, S.betaLin_yOf, S.betaLin_yOf, S.mWord_add, add_mul]
  simp only [Bv, hy, map_add]

lemma Bv_smul_right (v : D.Zsub S.masks) (c : F) (u : Fin 3 → F) :
    S.Bv D v (c • u) = c • S.Bv D v u := by
  have hy : S.yOf D v (c • u) = c • S.yOf D v u := by
    apply Subtype.ext
    apply D.betaLin_injective S.concB
    change D.betaLin (S.yOf D v (c • u)).1 = D.betaLin (c • (S.yOf D v u).1)
    rw [map_smul, S.betaLin_yOf, S.betaLin_yOf, S.mWord_smul]
    funext s'; simp [mul_assoc]
  simp only [Bv, hy, map_smul]

lemma Bv_add_left (v₁ v₂ : D.Zsub S.masks) (u : Fin 3 → F) :
    S.Bv D (v₁ + v₂) u = S.Bv D v₁ u + S.Bv D v₂ u := by
  have hy : S.yOf D (v₁ + v₂) u = S.yOf D v₁ u + S.yOf D v₂ u := by
    apply Subtype.ext
    apply D.betaLin_injective S.concB
    change D.betaLin (S.yOf D (v₁ + v₂) u).1 = D.betaLin ((S.yOf D v₁ u).1 + (S.yOf D v₂ u).1)
    rw [map_add, S.betaLin_yOf, S.betaLin_yOf, S.betaLin_yOf]
    exact mul_add _ v₁.1 v₂.1
  simp only [Bv, hy, map_add]

lemma Bv_smul_left (c : F) (v : D.Zsub S.masks) (u : Fin 3 → F) :
    S.Bv D (c • v) u = c • S.Bv D v u := by
  have hy : S.yOf D (c • v) u = c • S.yOf D v u := by
    apply Subtype.ext
    apply D.betaLin_injective S.concB
    change D.betaLin (S.yOf D (c • v) u).1 = D.betaLin (c • (S.yOf D v u).1)
    rw [map_smul, S.betaLin_yOf, S.betaLin_yOf]
    funext s'; simp [mul_left_comm]
  simp only [Bv, hy, map_smul]

lemma Bv_eq_zero_iff (v : D.Zsub S.masks) (u : Fin 3 → F) :
    S.Bv D v u = 0 ↔ v = 0 ∨ u = 0 := by
  constructor
  · intro h0
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hv_ne, hu_ne⟩
    have hy0 : S.yOf D v u = 0 := S.BMatLin_bijective.1 (by rw [map_zero]; exact h0)
    have hm0 : S.mWord D u * v.1 = 0 := by
      rw [← S.betaLin_yOf D v u, hy0]; simp
    have hvJ : v.1 ∈ D.Jsub S.masks := D.conductor_le S.masks rfl _ v.2
    obtain ⟨x, _, hx_eq⟩ := hvJ
    rw [← hx_eq] at hm0
    have hx0 : x = 0 := D.binary_injective_mul S.masks S.free u hu_ne x hm0
    exact hv_ne (Subtype.ext (by rw [← hx_eq, hx0, map_zero]; rfl))
  · rintro (rfl | rfl)
    · have h0 : S.Bv D ((0 : F) • (0 : D.Zsub S.masks)) u = 0 := by
        rw [S.Bv_smul_left, zero_smul]
      simpa using h0
    · have h0 : S.Bv D v ((0 : F) • (0 : Fin 3 → F)) = 0 := by
        rw [S.Bv_smul_right, zero_smul]
      simpa using h0

/-- **C1 Reciprocity Identity 1**: `wᵀ C_x(u) = uᵀ C_x(w)`. -/
theorem recip1 (x : D.Dsub S.masks) (u w : Fin 3 → F) :
    Matrix.vecMul w (S.Cx D x u) = Matrix.vecMul u (S.Cx D x w) := by
  -- Both sides are coordinates in `eX` of `∑_i w_i T_{u_i}^* h_x(u) = ∑_i u_i T_{u_i}^* h_x(w)`.
  have hsum_eq : ∑ k : Fin 3, (Matrix.vecMul w (S.Cx D x u) k) • (S.eX k).1 =
      ∑ k : Fin 3, (Matrix.vecMul u (S.Cx D x w) k) • (S.eX k).1 := by
    have hlhs : ∀ v₁ v₂ : Fin 3 → F,
        ∑ k : Fin 3, (Matrix.vecMul v₁ (S.Cx D x v₂) k) • (S.eX k).1 =
        fun b => ∑ s' : D.Idx, f2Hom F ((D.p s'.1).y b) *
          S.mWord D v₁ s' * S.mWord D v₂ s' * x.1 s' := by
      intro v₁ v₂
      calc
        ∑ k : Fin 3, (Matrix.vecMul v₁ (S.Cx D x v₂) k) • (S.eX k).1
            = ∑ i : Fin 3, v₁ i • ∑ k : Fin 3, S.Cx D x v₂ i k • (S.eX k).1 := by
              funext b
              simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                sum_mul, mul_sum]
              rw [sum_comm]
              apply sum_congr rfl; intro i _
              apply sum_congr rfl; intro k _; ring
        _ = ∑ i : Fin 3, v₁ i • sliceAdj T (S.masks i) (S.hOf D x v₂) := by
              apply sum_congr rfl; intro i _; simp only [Cx]; rw [S.HMatLin_sum_eX]
        _ = fun b => ∑ s' : D.Idx, f2Hom F ((D.p s'.1).y b) *
              S.mWord D v₁ s' * S.mWord D v₂ s' * x.1 s' := by
              funext b
              simp_rw [D.sliceAdj_eq, S.gammaLin_hOf]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, Pi.mul_apply]
              rw [sum_comm]
              apply sum_congr rfl; intro s' _
              conv_rhs => rw [mWord]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
              apply sum_congr rfl; intro i _; ring
    rw [hlhs w u, hlhs u w]
    funext b
    apply sum_congr rfl; intro s' _; ring
  have hsub : ∑ k : Fin 3, (Matrix.vecMul w (S.Cx D x u) k) • S.eX k =
      ∑ k : Fin 3, (Matrix.vecMul u (S.Cx D x w) k) • S.eX k := by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_sum]
    exact hsum_eq
  funext k
  have h0 : ∑ j : Fin 3, (Matrix.vecMul w (S.Cx D x u) j - Matrix.vecMul u (S.Cx D x w) j) •
      S.eX j = 0 := by
    have hsplit : ∀ j : Fin 3,
        (Matrix.vecMul w (S.Cx D x u) j - Matrix.vecMul u (S.Cx D x w) j) • S.eX j =
        Matrix.vecMul w (S.Cx D x u) j • S.eX j - Matrix.vecMul u (S.Cx D x w) j • S.eX j :=
      fun j => Subtype.ext (sub_smul _ _ (S.eX j).1)
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, hsub, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp S.eX.linearIndependent _ h0 k)

/-- **C1 Reciprocity Identity 2**: `C_x(u) B_v(w) = C_x(w) B_v(u)`. -/
theorem recip2 (x : D.Dsub S.masks) (v : D.Zsub S.masks) (u w : Fin 3 → F) :
    S.Cx D x u * S.Bv D v w = S.Cx D x w * S.Bv D v u := by
  ext i j
  change (S.HMatLin (S.hOf D x u) * S.BMatLin (S.yOf D v w)) i j =
         (S.HMatLin (S.hOf D x w) * S.BMatLin (S.yOf D v u)) i j
  rw [S.HMat_mul_BMat, S.HMat_mul_BMat, D.sliceMap_eq, D.sliceMap_eq,
    ← D.dotE_gammaLin, ← D.dotE_gammaLin, S.gammaLin_hOf, S.gammaLin_hOf,
    S.betaLin_yOf, S.betaLin_yOf]
  simp only [dotE, Pi.mul_apply]
  apply sum_congr rfl; intro s' _; ring

/-- **C1 Reciprocity Identity 3**: `wᵀ C B_v(u) = uᵀ C B_v(w)` for all `C ∈ Emat`. -/
theorem recip3 {Cmat : Matrix (Fin 3) (Fin 3) F} (hC : Cmat ∈ S.Emat D)
    (v : D.Zsub S.masks) (u w : Fin 3 → F) :
    Matrix.vecMul w (Cmat * S.Bv D v u) = Matrix.vecMul u (Cmat * S.Bv D v w) := by
  -- First prove for generators `Cmat = Cx x t`.
  have hgen : ∀ (x : D.Dsub S.masks) (t : Fin 3 → F),
      Matrix.vecMul w (S.Cx D x t * S.Bv D v u) =
      Matrix.vecMul u (S.Cx D x t * S.Bv D v w) := by
    intro x t
    calc
      Matrix.vecMul w (S.Cx D x t * S.Bv D v u)
          = Matrix.vecMul (Matrix.vecMul w (S.Cx D x t)) (S.Bv D v u) :=
            (Matrix.vecMul_vecMul w (S.Cx D x t) (S.Bv D v u)).symm
      _ = Matrix.vecMul (Matrix.vecMul t (S.Cx D x w)) (S.Bv D v u) := by rw [S.recip1 D x t w]
      _ = Matrix.vecMul t (S.Cx D x w * S.Bv D v u) := Matrix.vecMul_vecMul t _ _
      _ = Matrix.vecMul t (S.Cx D x u * S.Bv D v w) := by rw [S.recip2 D x v w u]
      _ = Matrix.vecMul (Matrix.vecMul t (S.Cx D x u)) (S.Bv D v w) :=
            (Matrix.vecMul_vecMul t _ _).symm
      _ = Matrix.vecMul (Matrix.vecMul u (S.Cx D x t)) (S.Bv D v w) := by rw [S.recip1 D x u t]
      _ = Matrix.vecMul u (S.Cx D x t * S.Bv D v w) := Matrix.vecMul_vecMul u _ _
  -- Show `Emat` is spanned by `{ Cx x (Pi.single i 1) | x ∈ D, i : Fin 3 }`.
  obtain ⟨h, hh, rfl⟩ := hC
  have hgam : D.gammaLin h ∈ D.Esub S.masks := hh
  let genSub : Submodule F (D.Idx → F) :=
    Submodule.span F { y | ∃ (x : D.Dsub S.masks) (i : Fin 3), y = D.wordM (S.masks i) * x.1 }
  have hEle : D.Esub S.masks ≤ genSub := by
    apply iSup_le; intro i
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.subset_span ⟨⟨x, hx⟩, i, rfl⟩
  -- Induct on `Submodule.span_induction` for `y = D.gammaLin h ∈ genSub`.
  have hrec : ∀ y : D.Idx → F, y ∈ genSub →
      ∀ h' : C → F, D.gammaLin h' = y →
      Matrix.vecMul w (S.HMatLin h' * S.Bv D v u) =
      Matrix.vecMul u (S.HMatLin h' * S.Bv D v w) := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x, i, rfl⟩ h' hh'
      have hh_eq : h' = S.hOf D x (Pi.single i 1) := by
        apply D.gammaLin_injective S.concC
        rw [hh', S.gammaLin_hOf, S.mWord_single]
      rw [hh_eq]
      exact hgen x (Pi.single i 1)
    · intro h' hh'
      have h'0 : h' = 0 := D.gammaLin_injective S.concC (by rw [hh', map_zero])
      simp [h'0]
    · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂ h' hh'
      have hy₁N : y₁ ∈ D.Nsub := (Submodule.span_le.mpr (by
        rintro _ ⟨x, i, rfl⟩; exact (D.mem_conductor S.masks).mp x.2 i)) hy₁
      have hy₂N : y₂ ∈ D.Nsub := (Submodule.span_le.mpr (by
        rintro _ ⟨x, i, rfl⟩; exact (D.mem_conductor S.masks).mp x.2 i)) hy₂
      obtain ⟨h₁, hh₁⟩ := hy₁N
      obtain ⟨h₂, hh₂⟩ := hy₂N
      have h'eq : h' = h₁ + h₂ := by
        apply D.gammaLin_injective S.concC
        rw [map_add, hh₁, hh₂, hh']
      rw [h'eq, map_add, Matrix.add_mul, Matrix.add_mul, Matrix.vecMul_add, Matrix.vecMul_add,
        ih₁ h₁ hh₁, ih₂ h₂ hh₂]
    · intro c y₁ hy₁ ih₁ h' hh'
      have hy₁N : y₁ ∈ D.Nsub := (Submodule.span_le.mpr (by
        rintro _ ⟨x, i, rfl⟩; exact (D.mem_conductor S.masks).mp x.2 i)) hy₁
      obtain ⟨h₁, hh₁⟩ := hy₁N
      have h'eq : h' = c • h₁ := by
        apply D.gammaLin_injective S.concC
        rw [map_smul, hh₁, hh']
      rw [h'eq, map_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.vecMul_smul,
        Matrix.vecMul_smul, ih₁ h₁ hh₁]
  exact hrec (D.gammaLin h) (hEle hgam) h rfl

/-- **C1 Pair Obstruction**: if `v₁, v₂ ∈ Z` make `(C₁, C₂) ↦ (u ↦ C₁ B_{v₁}(u) + C₂ B_{v₂}(u))`
    injective on `H(C_F^*)²`, then `2c + 3 ≤ s.card` (contradicting `s.card ≤ r < 2c + 3`). -/
theorem pair_obstruction (v₁ v₂ : D.Zsub S.masks)
    (hinj : ∀ h₁ h₂ : C → F,
      (∀ u : Fin 3 → F, S.HMatLin h₁ * S.Bv D v₁ u + S.HMatLin h₂ * S.Bv D v₂ u = 0) →
      h₁ = 0 ∧ h₂ = 0) :
    2 * Fintype.card C + 3 ≤ D.s.card := by
  let Phi : ((C → F) × (C → F)) →ₗ[F] (D.Idx → F) :=
    { toFun := fun p => D.gammaLin p.1 * v₁.1 + D.gammaLin p.2 * v₂.1
      map_add' := fun p₁ p₂ => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul]; abel
      map_smul' := fun c p => by
        funext s'; simp [mul_add] }
  have hPhi_inj : Function.Injective Phi := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨h₁, h₂⟩ hker
    have hword : D.gammaLin h₁ * v₁.1 + D.gammaLin h₂ * v₂.1 = 0 := hker
    have hmat0 : ∀ u : Fin 3 → F,
        S.HMatLin h₁ * S.Bv D v₁ u + S.HMatLin h₂ * S.Bv D v₂ u = 0 := by
      intro u
      ext i j
      simp only [Matrix.add_apply, Matrix.zero_apply]
      change (S.HMatLin h₁ * S.BMatLin (S.yOf D v₁ u)) i j +
             (S.HMatLin h₂ * S.BMatLin (S.yOf D v₂ u)) i j = 0
      rw [S.HMat_mul_BMat, S.HMat_mul_BMat, D.sliceMap_eq, D.sliceMap_eq,
        ← D.dotE_gammaLin, ← D.dotE_gammaLin, S.betaLin_yOf, S.betaLin_yOf]
      have hcomb : dotE (D.gammaLin h₁) (D.wordM (S.tr.q j i) * (S.mWord D u * v₁.1)) +
          dotE (D.gammaLin h₂) (D.wordM (S.tr.q j i) * (S.mWord D u * v₂.1)) =
          dotE (D.wordM (S.tr.q j i) * S.mWord D u)
            (D.gammaLin h₁ * v₁.1 + D.gammaLin h₂ * v₂.1) := by
        simp only [dotE, Pi.mul_apply, Pi.add_apply, ← sum_add_distrib]
        apply sum_congr rfl; intro s' _; ring
      rw [hcomb, hword, dotE_zero_right]
    have ⟨hh1, hh2⟩ := hinj h₁ h₂ hmat0
    exact Prod.ext hh1 hh2
  -- Show `Mspan = span { wordM (masks i) | i : Fin 3 }` has dim 3 and is orthogonal to `range Phi`.
  let Mspan : Submodule F (D.Idx → F) :=
    Submodule.span F (Set.range fun i : Fin 3 => D.wordM (S.masks i))
  have hM_li : LinearIndependent F (fun i : Fin 3 => D.wordM (S.masks i)) := by
    -- Since `card B = 9 > 0`, pick any nonzero binary `x₀ : Vec B`; binary injectivity gives
    -- linear independence of `wordM (masks ·)`.
    have hB_nonempty : Nonempty B := Fintype.card_pos_iff.mp (by rw [S.card_B]; omega)
    let b₀ : B := Classical.arbitrary B
    let x₀ : Vec B := Pi.single b₀ 1
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0; have := congrFun h0 b₀; simp [x₀] at this
    rw [Fintype.linearIndependent_iff]
    intro α hα
    by_contra hne
    push Not at hne
    obtain ⟨j₀, hj₀⟩ := hne
    have hα_ne : α ≠ 0 := fun h => hj₀ (congrFun h j₀)
    have hkill : (∑ i : Fin 3, α i • D.wordM (S.masks i)) * D.betaLin (liftVec F x₀) = 0 := by
      rw [hα, zero_mul]
    have h0 := D.binary_injective_mul S.masks S.free α hα_ne (liftVec F x₀) hkill
    exact hx₀_ne (liftVec_injective F (by rw [h0, liftVec_zero]))
  have hM_dim : finrank F Mspan = 3 := by
    rw [finrank_span_eq_card hM_li, Fintype.card_fin]
  have horth : ∀ w ∈ Mspan, ∀ z ∈ LinearMap.range Phi, dotE w z = 0 := by
    intro w hw
    rintro _ ⟨⟨h₁, h₂⟩, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, rfl⟩
      change dotE (D.wordM (S.masks i)) (D.gammaLin h₁ * v₁.1 + D.gammaLin h₂ * v₂.1) = 0
      rw [dotE_add_right]
      have hterm : ∀ (h : C → F) (v : D.Zsub S.masks),
          dotE (D.wordM (S.masks i)) (D.gammaLin h * v.1) = 0 := by
        intro h v
        have hv0 : D.wordM (S.masks i) * v.1 ∈ D.Jsub S.masks :=
          (D.mem_conductor S.masks).mp v.2 i
        have h0 := D.orth_MJ_N S.masks 0 hv0 ⟨h, rfl⟩
        rw [D.wordM_L, one_mul] at h0
        have heq : dotE (D.wordM (S.masks i)) (D.gammaLin h * v.1) =
            dotE (D.wordM (S.masks i) * v.1) (D.gammaLin h) := by
          simp only [dotE, Pi.mul_apply]; apply sum_congr rfl; intro s' _; ring
        rw [heq]; exact h0
      rw [hterm h₁ v₁, hterm h₂ v₂, add_zero]
    · exact dotE_zero_left _
    · intro w₁ w₂ _ _ ih₁ ih₂; rw [dotE_add_left, ih₁, ih₂, add_zero]
    · intro c w₁ _ ih₁; rw [dotE_smul_left, ih₁, mul_zero]
  have hsum := finrank_add_le_of_orthE horth
  rw [hM_dim, LinearMap.finrank_range_of_inj hPhi_inj, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card F, Fintype.card_coe] at hsum
  omega

/-- Sufficient column-basis condition for the Pair Obstruction:
    after a `2 × 2` column transformation `P`, if `B_{v₁}(u) P` has zero col 1 and invertible
    col 0, while `B_{v₂}(u) P` has invertible col 1, then `False` (since `s.card ≤ r < 2c + 3`). -/
lemma pair_obstruction_cols (hs : D.s.card ≤ r)
    (v₁ v₂ : D.Zsub S.masks) (P : Matrix (Fin 2) (Fin 2) F)
    (h10 : ∀ u : Fin 3 → F, (S.Bv D v₁ u * P) 0 1 = 0 ∧ (S.Bv D v₁ u * P) 1 1 = 0 ∧
      (S.Bv D v₁ u * P) 2 1 = 0)
    (h1_inj : ∀ u : Fin 3 → F, (∀ k : Fin 3, (S.Bv D v₁ u * P) k 0 = 0) → u = 0)
    (h2_inj : ∀ u : Fin 3 → F, (∀ k : Fin 3, (S.Bv D v₂ u * P) k 1 = 0) → u = 0) :
    False := by
  have hsurj_col : ∀ (v : D.Zsub S.masks) (col : Fin 2),
      (∀ u : Fin 3 → F, (∀ k : Fin 3, (S.Bv D v u * P) k col = 0) → u = 0) →
      ∀ w : Fin 3 → F, ∃ u : Fin 3 → F, ∀ k : Fin 3, (S.Bv D v u * P) k col = w k := by
    intro v col hcol_inj w
    let L : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
      { toFun := fun u k => (S.Bv D v u * P) k col
        map_add' := fun u₁ u₂ => by
          funext k; simp [S.Bv_add_right, Matrix.add_mul]
        map_smul' := fun c u => by
          funext k; simp [S.Bv_smul_right, Matrix.smul_mul] }
    have hLinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      exact hcol_inj u (fun k => congrFun hu k)
    have hLsurj : LinearMap.range L = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [LinearMap.finrank_range_of_inj hLinj])
    have hw : w ∈ LinearMap.range L := by rw [hLsurj]; trivial
    obtain ⟨u, hu⟩ := hw
    exact ⟨u, fun k => congrFun hu k⟩
  have hbound := S.pair_obstruction D v₁ v₂ (fun h₁ h₂ hzero => by
    have hmulP : ∀ u : Fin 3 → F,
        S.HMatLin h₁ * (S.Bv D v₁ u * P) + S.HMatLin h₂ * (S.Bv D v₂ u * P) = 0 := by
      intro u
      calc
        S.HMatLin h₁ * (S.Bv D v₁ u * P) + S.HMatLin h₂ * (S.Bv D v₂ u * P)
            = (S.HMatLin h₁ * S.Bv D v₁ u + S.HMatLin h₂ * S.Bv D v₂ u) * P := by
              rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = 0 := by rw [hzero u, Matrix.zero_mul]
    have hC2_zero : S.HMatLin h₂ = 0 := by
      ext i j
      obtain ⟨u, hu⟩ := hsurj_col v₂ 1 h2_inj (Pi.single j 1)
      have hij : (S.HMatLin h₁ * (S.Bv D v₁ u * P)) i 1 +
          (S.HMatLin h₂ * (S.Bv D v₂ u * P)) i 1 = 0 := congrFun (congrFun (hmulP u) i) 1
      have h1z : (S.HMatLin h₁ * (S.Bv D v₁ u * P)) i 1 = 0 := by
        change ∑ k : Fin 3, S.HMatLin h₁ i k * (S.Bv D v₁ u * P) k 1 = 0
        apply sum_eq_zero; intro k _
        have hk : (S.Bv D v₁ u * P) k 1 = 0 := by
          fin_cases k
          · exact (h10 u).1
          · exact (h10 u).2.1
          · exact (h10 u).2.2
        rw [hk, mul_zero]
      rw [h1z, zero_add] at hij
      change ∑ k : Fin 3, S.HMatLin h₂ i k * (S.Bv D v₂ u * P) k 1 = 0 at hij
      simp_rw [hu] at hij
      rw [Finset.sum_eq_single j] at hij
      · simpa using hij
      · intro k _ hkj; simp [hkj]
      · intro hnot; exact (hnot (mem_univ j)).elim
    have hC1_zero : S.HMatLin h₁ = 0 := by
      ext i j
      obtain ⟨u, hu⟩ := hsurj_col v₁ 0 h1_inj (Pi.single j 1)
      have hij : (S.HMatLin h₁ * (S.Bv D v₁ u * P)) i 0 +
          (S.HMatLin h₂ * (S.Bv D v₂ u * P)) i 0 = 0 := congrFun (congrFun (hmulP u) i) 0
      rw [hC2_zero, Matrix.zero_mul, Matrix.zero_apply, add_zero] at hij
      change ∑ k : Fin 3, S.HMatLin h₁ i k * (S.Bv D v₁ u * P) k 0 = 0 at hij
      simp_rw [hu] at hij
      rw [Finset.sum_eq_single j] at hij
      · simpa using hij
      · intro k _ hkj; simp [hkj]
      · intro hnot; exact (hnot (mem_univ j)).elim
    exact ⟨S.HMatLin_injective (by rw [hC1_zero, map_zero]),
           S.HMatLin_injective (by rw [hC2_zero, map_zero])⟩)
  have hr3 := S.hr3
  omega

/-- **C1 Dimension Conclusion Step 1**: when `z ≥ 3`, every nonzero singular `C ∈ Emat` has
    rank 1, and no invertible `C₀ ∈ Emat` can coexist with a singular nonzero `C ∈ Emat`. -/
lemma c1_step1 (hz3 : 3 ≤ finrank F (D.Zsub S.masks)) :
    (∀ M ∈ S.Emat D, M ≠ 0 → (∃ u : Fin 3 → F, u ≠ 0 ∧ Matrix.vecMul u M = 0) → M.rank = 1) ∧
    (∀ M₀ ∈ S.Emat D, (∀ u : Fin 3 → F, Matrix.vecMul u M₀ = 0 → u = 0) →
      ∀ M ∈ S.Emat D, M ≠ 0 → ∀ u : Fin 3 → F, Matrix.vecMul u M = 0 → u = 0) := by
  have h1 : ∀ M ∈ S.Emat D, M ≠ 0 →
      (∃ u : Fin 3 → F, u ≠ 0 ∧ Matrix.vecMul u M = 0) → M.rank = 1 := by
    intro M hME hMne ⟨u, hu_ne, huM⟩
    -- By `recip3`, `M * B_v(u) = 0` for every `v ∈ Z`.
    have hMB : ∀ v : D.Zsub S.masks, M * S.Bv D v u = 0 := by
      intro v
      ext i j
      have hrow := congrFun (S.recip3 D hME v u (Pi.single i 1)) j
      have hlhs : Matrix.vecMul (Pi.single i 1) (M * S.Bv D v u) j = (M * S.Bv D v u) i j := by
        simp only [Matrix.vecMul, dotProduct]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · intro hnot; exact (hnot (mem_univ i)).elim
      have hrhs : Matrix.vecMul u (M * S.Bv D v (Pi.single i 1)) j = 0 := by
        rw [← Matrix.vecMul_vecMul, huM, Matrix.zero_vecMul]; rfl
      rw [← hlhs, hrow, hrhs]; rfl
    -- Thus `v ↦ Bv v u` injects `Z` into `(ker M.mulVecLin) × (ker M.mulVecLin)`.
    let φ : D.Zsub S.masks →ₗ[F] (LinearMap.ker M.mulVecLin × LinearMap.ker M.mulVecLin) :=
      { toFun := fun v =>
          (⟨fun k => S.Bv D v u k 0, by
              rw [LinearMap.mem_ker]; funext i
              have hij := congrFun (congrFun (hMB v) i) 0
              simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hij⟩,
           ⟨fun k => S.Bv D v u k 1, by
              rw [LinearMap.mem_ker]; funext i
              have hij := congrFun (congrFun (hMB v) i) 1
              simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hij⟩)
        map_add' := fun v₁ v₂ => by ext k <;> simp [S.Bv_add_left]
        map_smul' := fun c v => by ext k <;> simp [S.Bv_smul_left] }
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hB0 : S.Bv D v u = 0 := by
        ext k j
        fin_cases j
        · exact congrFun (congrArg (fun p => p.1.1) hv) k
        · exact congrFun (congrArg (fun p => p.2.1) hv) k
      exact ((S.Bv_eq_zero_iff D v u).mp hB0).resolve_right hu_ne
    have hle := LinearMap.finrank_le_finrank_of_injective hφ_inj
    rw [Module.finrank_prod] at hle
    have hrn := M.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at hrn
    have hpos : 0 < M.rank := by
      by_contra h0
      have hr0 : M.rank = 0 := by omega
      have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
      apply hMne; ext i j
      have hm : M.mulVec (Pi.single j 1) ∈ (⊥ : Submodule F (Fin 3 → F)) := by
        rw [← hbot]; exact ⟨Pi.single j 1, rfl⟩
      rw [Submodule.mem_bot] at hm
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hm i
    change M.rank + finrank F (LinearMap.ker M.mulVecLin) = 3 at hrn
    omega
  refine ⟨h1, ?_⟩
  intro M₀ hM₀E hM₀_inv M hME hMne u huM
  by_contra hu_ne
  have hMr1 : M.rank = 1 := h1 M hME hMne ⟨u, hu_ne, huM⟩
  obtain ⟨p, q, hp, hq, hM_eq⟩ := (rank_eq_one_iff_vecMulVec M).mp hMr1
  -- Pick `w` with `dotE w p = 1`, so `vecMul w M = q ≠ 0`.
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, p i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hp (funext hall)
  let w : Fin 3 → F := (p i₀)⁻¹ • Pi.single i₀ 1
  have hwM : Matrix.vecMul w M = q := by
    funext j
    simp only [Matrix.vecMul, dotProduct, w, hM_eq, Matrix.vecMulVec, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i₀]
    · simp [inv_mul_cancel_left₀ hi₀]
    · intro i _ hi; simp [hi]
    · intro hnot; exact (hnot (mem_univ i₀)).elim
  -- Since `vecMul · M₀` is injective on `Fin 3 → F`, it is surjective; pick `t` with `vecMul t M₀ = q`.
  let rowMap : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
    { toFun := fun a => Matrix.vecMul a M₀
      map_add' := fun a b => Matrix.add_vecMul M₀ a b
      map_smul' := fun c a => Matrix.smul_vecMul c a M₀ }
  have hrow_inj : Function.Injective rowMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; exact hM₀_inv
  have hrow_surj : LinearMap.range rowMap = ⊤ :=
    Submodule.eq_top_of_finrank_eq (LinearMap.finrank_range_of_inj hrow_inj)
  obtain ⟨t, ht⟩ : ∃ t : Fin 3 → F, Matrix.vecMul t M₀ = q := by
    have : q ∈ LinearMap.range rowMap := by rw [hrow_surj]; trivial
    exact this
  have ht_ne : t ≠ 0 := by
    intro ht0; rw [ht0, Matrix.zero_vecMul] at ht; exact hq ht.symm
  -- For EVERY `a ∈ orthE (span {p})`, `vecMul a M = 0`, hence `vecMul a (M₀ * B_v(t)) = 0`!
  let Lker : Submodule F (Fin 3 → F) := orthE (Submodule.span F ({p} : Set (Fin 3 → F)))
  have hLker_orth : ∀ v : D.Zsub S.masks, ∀ a ∈ Lker, Matrix.vecMul a (M₀ * S.Bv D v t) = 0 := by
    intro v a ha
    have haM : Matrix.vecMul a M = 0 := by
      funext j
      have hap : dotE a p = 0 := by
        rw [dotE_comm]; exact ha p (Submodule.subset_span (Set.mem_singleton p))
      calc
        Matrix.vecMul a M j = dotE a p * q j := by
          simp only [Matrix.vecMul, dotProduct, hM_eq, Matrix.vecMulVec_apply, dotE, sum_mul,
            mul_assoc]
        _ = 0 := by rw [hap, zero_mul]
    calc
      Matrix.vecMul a (M₀ * S.Bv D v t)
          = Matrix.vecMul t (M₀ * S.Bv D v a) := S.recip3 D hM₀E v t a
      _ = Matrix.vecMul (Matrix.vecMul t M₀) (S.Bv D v a) := (Matrix.vecMul_vecMul _ _ _).symm
      _ = Matrix.vecMul (Matrix.vecMul w M) (S.Bv D v a) := by rw [ht, hwM]
      _ = Matrix.vecMul w (M * S.Bv D v a) := Matrix.vecMul_vecMul _ _ _
      _ = Matrix.vecMul a (M * S.Bv D v w) := S.recip3 D hME v a w
      _ = Matrix.vecMul (Matrix.vecMul a M) (S.Bv D v w) := (Matrix.vecMul_vecMul _ _ _).symm
      _ = 0 := by rw [haM, Matrix.zero_vecMul]
  -- Since `M₀` is invertible (`M₀ᵀ` injective ⇒ `M₀` injective!), `v ↦ M₀ * B_v(t)` is injective
  -- and maps into `(orthE Lker) × (orthE Lker) = span {p} × span {p}` of dim 2!
  have hM₀_mul_inj : Function.Injective M₀.mulVecLin := by
    have hM₀T_inj : Function.Injective M₀ᵀ.mulVecLin := by
      intro a b hab
      apply hrow_inj
      simpa [rowMap, Matrix.mulVec_transpose] using hab
    have hrk : M₀.rank = 3 := by
      rw [← Matrix.rank_transpose]
      change finrank F (LinearMap.range M₀ᵀ.mulVecLin) = 3
      rw [LinearMap.finrank_range_of_inj hM₀T_inj, Module.finrank_fintype_fun_eq_card F,
        Fintype.card_fin]
    have hrn := M₀.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at hrn
    change M₀.rank + finrank F (LinearMap.ker M₀.mulVecLin) = 3 at hrn
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero (R := F)]
    omega
  let ψ : D.Zsub S.masks →ₗ[F] (orthE Lker × orthE Lker) :=
    { toFun := fun v =>
        (⟨fun i => (M₀ * S.Bv D v t) i 0, fun a ha => by
            simpa [dotE, Matrix.vecMul, dotProduct] using congrFun (hLker_orth v a ha) 0⟩,
         ⟨fun i => (M₀ * S.Bv D v t) i 1, fun a ha => by
            simpa [dotE, Matrix.vecMul, dotProduct] using congrFun (hLker_orth v a ha) 1⟩)
      map_add' := fun v₁ v₂ => by ext i <;> simp [S.Bv_add_left, Matrix.mul_add]
      map_smul' := fun c v => by ext i <;> simp [S.Bv_smul_left, Matrix.mul_smul] }
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hMB0 : M₀ * S.Bv D v t = 0 := by
      ext i j
      fin_cases j
      · exact congrFun (congrArg (fun p => p.1.1) hv) i
      · exact congrFun (congrArg (fun p => p.2.1) hv) i
    have hB0 : S.Bv D v t = 0 := by
      ext k j
      have hcol0 : M₀.mulVecLin (fun i => S.Bv D v t i j) = M₀.mulVecLin 0 := by
        rw [map_zero]
        funext i; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hMB0 i) j
      exact congrFun (hM₀_mul_inj hcol0) k
    exact ((S.Bv_eq_zero_iff D v t).mp hB0).resolve_right ht_ne
  have hle := LinearMap.finrank_le_finrank_of_injective hψ_inj
  rw [Module.finrank_prod, show orthE Lker = Submodule.span F ({p} : Set (Fin 3 → F)) from
    orthE_orthE _, finrank_span_singleton hp] at hle
  omega

/-- **C1 Dimension Conclusion Step 2**: if `z ≥ 3` and every nonzero member of `Emat` has rank 1,
    then `False`. -/
lemma c1_step2 (hs : D.s.card ≤ r)
    (hz3 : 3 ≤ finrank F (D.Zsub S.masks))
    (he_pos : 1 ≤ finrank F (D.Esub S.masks))
    (hall_r1 : ∀ M ∈ S.Emat D, M ≠ 0 → M.rank = 1) : False := by
  have hEne : S.Emat D ≠ ⊥ := by
    intro hbot; have := S.finrank_Emat D; rw [hbot, finrank_bot] at this; omega
  have hZne : D.Zsub S.masks ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hz3; omega
  have hMZ_ge : finrank F (D.Zsub S.masks) + 2 ≤ finrank F (D.mulM S.masks (D.Zsub S.masks)) :=
    (D.binary_injective_Z_growth S.masks rfl S.concB S.free).1 hZne
  -- Helper: if `q ≠ 0` satisfies `qᵀ B_v(u) = 0` for all `v ∈ Z, u ∈ U_sub`, then
  -- `dim (span { m_u v | u ∈ U_sub, v ∈ Z }) ≤ 4`.
  have hdim_le4 : ∀ (q : Fin 3 → F) (hq : q ≠ 0) (U_sub : Submodule F (Fin 3 → F)),
      (∀ v : D.Zsub S.masks, ∀ u ∈ U_sub, Matrix.vecMul q (S.Bv D v u) = 0) →
      finrank F (Submodule.span F { y : D.Idx → F |
        ∃ v : D.Zsub S.masks, ∃ u ∈ U_sub, y = S.mWord D u * v.1 }) ≤ 4 := by
    intro q hq U_sub hkill
    let W := Submodule.span F { y : D.Idx → F |
      ∃ v : D.Zsub S.masks, ∃ u ∈ U_sub, y = S.mWord D u * v.1 }
    have hWle : W ≤ D.Jsub S.masks := by
      rw [Submodule.span_le]
      rintro _ ⟨v, u, _, rfl⟩
      exact S.mWord_mul_Z_mem D v u
    -- Map `W` injectively via `β⁻¹` then `BMatLin` into `{ M : Matrix 3 2 F | vecMul q M = 0 }`.
    let qOrth := orthE (Submodule.span F ({q} : Set (Fin 3 → F)))
    let toQ : W →ₗ[F] (qOrth × qOrth) :=
      { toFun := fun y =>
          let x : commonKer T S.masks :=
            ⟨Classical.choose (hWle y.2), (Classical.choose_spec (hWle y.2)).1⟩
          have hx_beta : D.betaLin x.1 = y.1 := (Classical.choose_spec (hWle y.2)).2
          have hqB : Matrix.vecMul q (S.BMatLin x) = 0 := by
            have hmem : ∀ z : D.Idx → F, z ∈ W →
                ∀ x' : commonKer T S.masks, D.betaLin x'.1 = z →
                Matrix.vecMul q (S.BMatLin x') = 0 := by
              intro z hz
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
              · rintro _ ⟨v, u, hu, rfl⟩ x' hx'
                have hx_eq : x' = S.yOf D v u :=
                  Subtype.ext (D.betaLin_injective S.concB (by rw [hx', S.betaLin_yOf]))
                rw [hx_eq]; exact hkill v u hu
              · intro x' hx'
                have hx0 : x' = 0 := Subtype.ext (D.betaLin_injective S.concB (by
                  change D.betaLin x'.1 = D.betaLin 0; rw [hx', map_zero]))
                simp [hx0]
              · intro z₁ z₂ hz₁ hz₂ ih₁ ih₂ x' hx'
                obtain ⟨x₁, hx₁Y, hx₁⟩ := hWle hz₁
                obtain ⟨x₂, hx₂Y, hx₂⟩ := hWle hz₂
                have hx_eq : x' = ⟨x₁, hx₁Y⟩ + ⟨x₂, hx₂Y⟩ :=
                  Subtype.ext (D.betaLin_injective S.concB (by
                    change D.betaLin x'.1 = D.betaLin (x₁ + x₂)
                    rw [map_add, hx₁, hx₂, hx']))
                rw [hx_eq, map_add, Matrix.vecMul_add, ih₁ ⟨x₁, hx₁Y⟩ hx₁, ih₂ ⟨x₂, hx₂Y⟩ hx₂,
                  add_zero]
              · intro c z₁ hz₁ ih₁ x' hx'
                obtain ⟨x₁, hx₁Y, hx₁⟩ := hWle hz₁
                have hx_eq : x' = c • ⟨x₁, hx₁Y⟩ :=
                  Subtype.ext (D.betaLin_injective S.concB (by
                    change D.betaLin x'.1 = D.betaLin (c • x₁)
                    rw [map_smul, hx₁, hx']))
                rw [hx_eq, map_smul, Matrix.vecMul_smul, ih₁ ⟨x₁, hx₁Y⟩ hx₁, smul_zero]
            exact hmem y.1 y.2 x hx_beta
          (⟨fun k => S.BMatLin x k 0, fun a ha => by
              obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
              rw [dotE_smul_left]
              have h0 := congrFun hqB 0
              simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h0
              change c * dotE q (fun k => S.BMatLin x k 0) = 0
              rw [show dotE q (fun k => S.BMatLin x k 0) = 0 from h0, mul_zero]⟩,
           ⟨fun k => S.BMatLin x k 1, fun a ha => by
              obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
              rw [dotE_smul_left]
              have h1 := congrFun hqB 1
              simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h1
              change c * dotE q (fun k => S.BMatLin x k 1) = 0
              rw [show dotE q (fun k => S.BMatLin x k 1) = 0 from h1, mul_zero]⟩)
        map_add' := fun y₁ y₂ => by
          let x₁ : commonKer T S.masks := ⟨Classical.choose (hWle y₁.2), (Classical.choose_spec (hWle y₁.2)).1⟩
          let x₂ : commonKer T S.masks := ⟨Classical.choose (hWle y₂.2), (Classical.choose_spec (hWle y₂.2)).1⟩
          let x₁₂ : commonKer T S.masks := ⟨Classical.choose (hWle (y₁ + y₂).2), (Classical.choose_spec (hWle (y₁ + y₂).2)).1⟩
          have heq : x₁₂ = x₁ + x₂ := Subtype.ext (D.betaLin_injective S.concB (by
            have h1 := (Classical.choose_spec (hWle y₁.2)).2
            have h2 := (Classical.choose_spec (hWle y₂.2)).2
            have h12 := (Classical.choose_spec (hWle (y₁ + y₂).2)).2
            change D.betaLin x₁₂.1 = D.betaLin (x₁.1 + x₂.1)
            rw [map_add, h1, h2, h12]; rfl))
          ext k
          · change S.BMatLin x₁₂ k 0 = S.BMatLin x₁ k 0 + S.BMatLin x₂ k 0
            rw [heq, map_add]; rfl
          · change S.BMatLin x₁₂ k 1 = S.BMatLin x₁ k 1 + S.BMatLin x₂ k 1
            rw [heq, map_add]; rfl
        map_smul' := fun c y => by
          let x₁ : commonKer T S.masks := ⟨Classical.choose (hWle y.2), (Classical.choose_spec (hWle y.2)).1⟩
          let xc : commonKer T S.masks := ⟨Classical.choose (hWle (c • y).2), (Classical.choose_spec (hWle (c • y).2)).1⟩
          have heq : xc = c • x₁ := Subtype.ext (D.betaLin_injective S.concB (by
            have h1 := (Classical.choose_spec (hWle y.2)).2
            have hc := (Classical.choose_spec (hWle (c • y).2)).2
            change D.betaLin xc.1 = D.betaLin (c • x₁.1)
            rw [map_smul, h1, hc]; rfl))
          ext k
          · change S.BMatLin xc k 0 = c * S.BMatLin x₁ k 0
            rw [heq, map_smul]; rfl
          · change S.BMatLin xc k 1 = c * S.BMatLin x₁ k 1
            rw [heq, map_smul]; rfl }
    have htoQ_inj : Function.Injective toQ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      let x : commonKer T S.masks :=
        ⟨Classical.choose (hWle y.2), (Classical.choose_spec (hWle y.2)).1⟩
      have hB0 : S.BMatLin x = 0 := by
        ext k j
        fin_cases j
        · exact congrFun (congrArg (fun p => p.1.1) hy) k
        · exact congrFun (congrArg (fun p => p.2.1) hy) k
      have hx0 : x = 0 := S.BMatLin_bijective.1 (by rw [map_zero]; exact hB0)
      apply Subtype.ext
      rw [← (Classical.choose_spec (hWle y.2)).2]
      change D.betaLin x.1 = 0
      rw [hx0]; simp
    have hle := LinearMap.finrank_le_finrank_of_injective htoQ_inj
    rw [Module.finrank_prod] at hle
    have hqdim : finrank F qOrth = 2 := by
      have h := finrank_add_finrank_orthE (Submodule.span F ({q} : Set (Fin 3 → F)))
      rw [finrank_span_singleton hq, Fintype.card_fin] at h
      change 1 + finrank F qOrth = 3 at h; omega
    change finrank F W ≤ 4
    omega
  -- Split by `rank_one_space_dichotomy`.
  rcases rank_one_space_dichotomy (S.Emat D) hEne hall_r1 with
      ⟨p, hp, hleft⟩ | ⟨q, hq, hright⟩
  · -- Common left factor `p ≠ 0`.
    by_cases he2 : 2 ≤ finrank F (D.Esub S.masks)
    · -- Pick two linearly independent matrices `p q₁ᵀ, p q₂ᵀ ∈ Emat`.
      have hEdim2 : 2 ≤ finrank F (S.Emat D) := by rw [S.finrank_Emat]; exact he2
      let bE := Module.finBasis F (S.Emat D)
      have h0lt : 0 < finrank F (S.Emat D) := by omega
      have h1lt : 1 < finrank F (S.Emat D) := by omega
      let M₁ := (bE ⟨0, h0lt⟩).1
      let M₂ := (bE ⟨1, h1lt⟩).1
      obtain ⟨q₁, hq₁⟩ := hleft M₁ (bE ⟨0, h0lt⟩).2
      obtain ⟨q₂, hq₂⟩ := hleft M₂ (bE ⟨1, h1lt⟩).2
      have hq_li : LinearIndependent F ![q₁, q₂] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hMsum : c 0 • M₁ + c 1 • M₂ = 0 := by
          rw [hq₁, hq₂]
          ext i j
          have hcj := congrFun hc j
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcj
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec,
            Matrix.zero_apply]
          calc
            c 0 * (p i * q₁ j) + c 1 * (p i * q₂ j) = p i * (c 0 * q₁ j + c 1 * q₂ j) := by ring
            _ = 0 := by rw [hcj, mul_zero]
        have hlin : (c 0 • bE ⟨0, h0lt⟩ + c 1 • bE ⟨1, h1lt⟩ : S.Emat D) = 0 :=
          Subtype.ext hMsum
        have h0 := Fintype.linearIndependent_iff.mp bE.linearIndependent
          (fun idx => if idx = ⟨0, h0lt⟩ then c 0 else if idx = ⟨1, h1lt⟩ then c 1 else 0) (by
            have hne01 : (⟨0, h0lt⟩ : Fin (finrank F (S.Emat D))) ≠ ⟨1, h1lt⟩ := by
              intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
            have hsub : (∑ idx : Fin (finrank F (S.Emat D)),
                (if idx = ⟨0, h0lt⟩ then c 0 else if idx = ⟨1, h1lt⟩ then c 1 else 0) • bE idx) =
                c 0 • bE ⟨0, h0lt⟩ + c 1 • bE ⟨1, h1lt⟩ := by
              rw [← Finset.sum_subset (s₁ := {⟨0, h0lt⟩, ⟨1, h1lt⟩}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hne01]; simp [hne01.symm]
              · intro idx _ hnot
                have h0 : idx ≠ ⟨0, h0lt⟩ := fun h => hnot (by simp [h])
                have h1 : idx ≠ ⟨1, h1lt⟩ := fun h => hnot (by simp [h])
                simp [h0, h1]
            rw [hsub]; exact hlin)
        intro k; fin_cases k
        · simpa using h0 ⟨0, h0lt⟩
        · have hne10 : (⟨1, h1lt⟩ : Fin (finrank F (S.Emat D))) ≠ ⟨0, h0lt⟩ := by
            intro h; exact Nat.one_ne_zero (congrArg Fin.val h)
          simpa [hne10] using h0 ⟨1, h1lt⟩
      -- Pick `u ≠ 0` with `dotE u p = 0`, and `w` with `dotE w p = 1`.
      have hp_orth_dim : finrank F (orthE (Submodule.span F ({p} : Set (Fin 3 → F)))) = 2 := by
        have h := finrank_add_finrank_orthE (Submodule.span F ({p} : Set (Fin 3 → F)))
        rw [finrank_span_singleton hp, Fintype.card_fin] at h; omega
      have hp_orth_ne : orthE (Submodule.span F ({p} : Set (Fin 3 → F))) ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hp_orth_dim; omega
      obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp_orth_ne
      have hup : dotE u p = 0 := by
        rw [dotE_comm]; exact hu_mem p (Submodule.subset_span (Set.mem_singleton p))
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, p i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hp (funext hall)
      let w : Fin 3 → F := (p i₀)⁻¹ • Pi.single i₀ 1
      have hwp : dotE w p = 1 := by
        simp only [dotE, w, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i₀]
        · simp [inv_mul_cancel₀ hi₀]
        · intro i _ hi; simp [hi]
        · intro hnot; exact (hnot (mem_univ i₀)).elim
      have hqB : ∀ (q' : Fin 3 → F), Matrix.vecMulVec p q' ∈ S.Emat D →
          ∀ v : D.Zsub S.masks, Matrix.vecMul q' (S.Bv D v u) = 0 := by
        intro q' hM' v
        have hrec := S.recip3 D hM' v u w
        have hvec : ∀ a : Fin 3 → F, Matrix.vecMul a (Matrix.vecMulVec p q') = dotE a p • q' := by
          intro a; funext j
          simp only [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, dotE, Pi.smul_apply,
            smul_eq_mul, sum_mul, mul_assoc]
        rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hvec w, hvec u, hwp, hup,
          one_smul, zero_smul, Matrix.zero_vecMul] at hrec
        exact hrec
      have hq1B := hqB q₁ (hq₁ ▸ (bE ⟨0, h0lt⟩).2)
      have hq2B := hqB q₂ (hq₂ ▸ (bE ⟨1, h1lt⟩).2)
      let Qorth := orthE (Submodule.span F (Set.range ![q₁, q₂]))
      let ψ : D.Zsub S.masks →ₗ[F] (Qorth × Qorth) :=
        { toFun := fun v =>
            (⟨fun k => S.Bv D v u k 0, fun a ha => by
                refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
                · rintro _ ⟨k, rfl⟩
                  fin_cases k
                  · exact congrFun (hq1B v) 0
                  · exact congrFun (hq2B v) 0
                · exact dotE_zero_left _
                · intro x y _ _ ih1 ih2; rw [dotE_add_left, ih1, ih2, add_zero]
                · intro c x _ ih1; rw [dotE_smul_left, ih1, mul_zero]⟩,
             ⟨fun k => S.Bv D v u k 1, fun a ha => by
                refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
                · rintro _ ⟨k, rfl⟩
                  fin_cases k
                  · exact congrFun (hq1B v) 1
                  · exact congrFun (hq2B v) 1
                · exact dotE_zero_left _
                · intro x y _ _ ih1 ih2; rw [dotE_add_left, ih1, ih2, add_zero]
                · intro c x _ ih1; rw [dotE_smul_left, ih1, mul_zero]⟩)
          map_add' := fun v₁ v₂ => by ext k <;> simp [S.Bv_add_left]
          map_smul' := fun c v => by ext k <;> simp [S.Bv_smul_left] }
      have hψ_inj : Function.Injective ψ := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        have hB0 : S.Bv D v u = 0 := by
          ext k j; fin_cases j
          · exact congrFun (congrArg (fun p => p.1.1) hv) k
          · exact congrFun (congrArg (fun p => p.2.1) hv) k
        exact ((S.Bv_eq_zero_iff D v u).mp hB0).resolve_right hu_ne
      have hle := LinearMap.finrank_le_finrank_of_injective hψ_inj
      rw [Module.finrank_prod] at hle
      have hQdim : finrank F Qorth = 1 := by
        have h := finrank_add_finrank_orthE (Submodule.span F (Set.range ![q₁, q₂]))
        rw [finrank_span_eq_card hq_li, Fintype.card_fin, Fintype.card_fin] at h
        change 2 + finrank F Qorth = 3 at h; omega
      omega
    · -- `e = 1`, hence `d = 1` and `z ≥ 4`; use the 2-space `U₀ = p⊥` where `M₀ Z` lies in a 4-space
      -- yet `dim (M₀ Z) ≥ z + 1 ≥ 5`.
      have he1 : finrank F (D.Esub S.masks) = 1 := by omega
      have hbasic := D.basic_dim_bounds S.masks rfl S.concB S.concC
      have h3 := D.three_mask_dim_bound S.masks rfl S.concB S.concC
      have hy := S.hy
      have hr1 := S.hr1
      have hz4 : 4 ≤ finrank F (D.Zsub S.masks) := by omega
      obtain ⟨M₀, hM₀E, hM₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEne
      obtain ⟨q₀, hM₀_eq⟩ := hleft M₀ hM₀E
      have hq₀ : q₀ ≠ 0 := by
        intro h0; exact hM₀ne (by rw [hM₀_eq, h0]; ext i j; simp [Matrix.vecMulVec])
      let U₀ : Submodule F (Fin 3 → F) := orthE (Submodule.span F ({p} : Set (Fin 3 → F)))
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, p i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hp (funext hall)
      let w : Fin 3 → F := (p i₀)⁻¹ • Pi.single i₀ 1
      have hwp : dotE w p = 1 := by
        simp only [dotE, w, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i₀]
        · simp [inv_mul_cancel₀ hi₀]
        · intro i _ hi; simp [hi]
        · intro hnot; exact (hnot (mem_univ i₀)).elim
      have hkill_U₀ : ∀ v : D.Zsub S.masks, ∀ u ∈ U₀, Matrix.vecMul q₀ (S.Bv D v u) = 0 := by
        intro v u hu
        have hup : dotE u p = 0 := by
          rw [dotE_comm]; exact hu p (Submodule.subset_span (Set.mem_singleton p))
        have hrec := S.recip3 D (hM₀_eq ▸ hM₀E) v u w
        have hvec : ∀ a : Fin 3 → F, Matrix.vecMul a (Matrix.vecMulVec p q₀) = dotE a p • q₀ := by
          intro a; funext j
          simp only [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, dotE, Pi.smul_apply,
            smul_eq_mul, sum_mul, mul_assoc]
        rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hvec w, hvec u, hwp, hup,
          one_smul, zero_smul, Matrix.zero_vecMul] at hrec
        exact hrec
      have hle4 := hdim_le4 q₀ hq₀ U₀ hkill_U₀
      -- Prove `finrank F M₀Z ≥ z + 1`!
      set M₀Z := Submodule.span F { y : D.Idx → F |
        ∃ v : D.Zsub S.masks, ∃ u ∈ U₀, y = S.mWord D u * v.1 }
      have hU₀_dim : finrank F U₀ = 2 := by
        have h := finrank_add_finrank_orthE (Submodule.span F ({p} : Set (Fin 3 → F)))
        rw [finrank_span_singleton hp, Fintype.card_fin] at h
        change 1 + finrank F U₀ = 3 at h; omega
      let bU₀ := Module.finBasisOfFinrankEq F U₀ hU₀_dim
      let u₁ := (bU₀ 0).1
      let u₂ := (bU₀ 1).1
      have hu₁_ne : u₁ ≠ 0 := by
        intro h0; exact (bU₀.ne_zero 0) (Subtype.ext h0)
      have hmul_inj : ∀ u : Fin 3 → F, u ≠ 0 →
          Function.Injective (fun v : D.Zsub S.masks => S.mWord D u * v.1) := by
        intro u hu v₁ v₂ heq
        have heq' : S.mWord D u * v₁.1 = S.mWord D u * v₂.1 := heq
        have hdiff : S.mWord D u * (v₁ - v₂).1 = 0 := by
          change S.mWord D u * (v₁.1 - v₂.1) = 0
          rw [mul_sub, heq', sub_self]
        have hB0 : S.Bv D (v₁ - v₂) u = 0 := by
          have hy0 : S.yOf D (v₁ - v₂) u = 0 := Subtype.ext (D.betaLin_injective S.concB (by
            change D.betaLin (S.yOf D (v₁ - v₂) u).1 = D.betaLin 0
            rw [S.betaLin_yOf, hdiff, map_zero]))
          simp [Bv, hy0]
        exact sub_eq_zero.mp (((S.Bv_eq_zero_iff D (v₁ - v₂) u).mp hB0).resolve_right hu)
      -- Pick nonzero `v₀ ∈ Z`; since `m_{u₁} * v₀ ≠ 0`, pick coordinate `idx` where it is nonzero.
      obtain ⟨v₀, hv₀Z, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZne
      have hprod_ne : S.mWord D u₁ * v₀ ≠ 0 := by
        intro h0
        have := @hmul_inj u₁ hu₁_ne ⟨v₀, hv₀Z⟩ 0 (by simpa using h0)
        exact hv₀_ne (congrArg Subtype.val this)
      obtain ⟨idx, hidx⟩ : ∃ idx : D.Idx, (S.mWord D u₁ * v₀) idx ≠ 0 := by
        by_contra hall; push Not at hall; exact hprod_ne (funext hall)
      have hmu1_idx : S.mWord D u₁ idx ≠ 0 := left_ne_zero_of_mul hidx
      -- Choose `u' = (m_{u₂} idx) • u₁ + (m_{u₁} idx) • u₂ ∈ U₀`: nonzero, vanishes at `idx`!
      let u' : Fin 3 → F := S.mWord D u₂ idx • u₁ + S.mWord D u₁ idx • u₂
      have hu'_mem : u' ∈ U₀ :=
        U₀.add_mem (U₀.smul_mem _ (bU₀ 0).2) (U₀.smul_mem _ (bU₀ 1).2)
      have hu'_ne : u' ≠ 0 := by
        intro h0
        have hlin : (S.mWord D u₂ idx • bU₀ 0 + S.mWord D u₁ idx • bU₀ 1 : U₀) = 0 :=
          Subtype.ext h0
        have h1 := Fintype.linearIndependent_iff.mp bU₀.linearIndependent
          ![S.mWord D u₂ idx, S.mWord D u₁ idx] (by simpa [Fin.sum_univ_two] using hlin) 1
        exact hmu1_idx h1
      have hmu'_idx : S.mWord D u' idx = 0 := by
        rw [S.mWord_add, S.mWord_smul, S.mWord_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_comm (S.mWord D u₂ idx) (S.mWord D u₁ idx)]
        exact CharTwo.add_self_eq_zero _
      -- Image `W' = (D.Zsub S.masks).map (diagMul (S.mWord D u'))` has dim `z`, lies in `M₀Z`,
      -- and DOES NOT contain `S.mWord D u₁ * v₀ ∈ M₀Z`!
      let W' : Submodule F (D.Idx → F) := (D.Zsub S.masks).map (diagMul (S.mWord D u'))
      have hW'_le : W' ≤ M₀Z := by
        rintro _ ⟨v, hv, rfl⟩
        exact Submodule.subset_span ⟨⟨v, hv⟩, u', hu'_mem, rfl⟩
      have hW'_dim : finrank F W' = finrank F (D.Zsub S.masks) := by
        have hinj' : Function.Injective ((diagMul (S.mWord D u')).domRestrict (D.Zsub S.masks)) :=
          hmul_inj u' hu'_ne
        have hrg : LinearMap.range ((diagMul (S.mWord D u')).domRestrict (D.Zsub S.masks)) = W' := by
          ext y; simp [W', Submodule.mem_map]
        rw [← hrg, LinearMap.finrank_range_of_inj hinj']
      have hnot_in : S.mWord D u₁ * v₀ ∉ W' := by
        rintro ⟨v, _, hv_eq⟩
        have hi := congrFun hv_eq idx
        simp only [diagMul_apply, Pi.mul_apply, hmu'_idx, zero_mul] at hi
        exact hidx hi.symm
      have hin_M0Z : S.mWord D u₁ * v₀ ∈ M₀Z :=
        Submodule.subset_span ⟨⟨v₀, hv₀Z⟩, u₁, (bU₀ 0).2, rfl⟩
      have hlt : finrank F W' < finrank F M₀Z := by
        by_contra hge
        have hmono := Submodule.finrank_mono hW'_le
        have heq := Submodule.eq_of_le_of_finrank_eq hW'_le (by omega)
        exact hnot_in (heq ▸ hin_M0Z)
      change finrank F M₀Z ≤ 4 at hle4
      omega
  · -- Common right factor `q ≠ 0`:
    by_cases he2 : 2 ≤ finrank F (D.Esub S.masks)
    · -- Two independent `p₁ qᵀ, p₂ qᵀ ∈ Emat` force `qᵀ B_v(u) = 0` for ALL `u, v`,
      -- giving `dim (M Z) ≤ 4`, contradicting `dim (M Z) ≥ z + 2 ≥ 5`!
      have hEdim2 : 2 ≤ finrank F (S.Emat D) := by rw [S.finrank_Emat]; exact he2
      let bE := Module.finBasis F (S.Emat D)
      have h0lt : 0 < finrank F (S.Emat D) := by omega
      have h1lt : 1 < finrank F (S.Emat D) := by omega
      obtain ⟨p₁, hp₁⟩ := hright (bE ⟨0, h0lt⟩).1 (bE ⟨0, h0lt⟩).2
      obtain ⟨p₂, hp₂⟩ := hright (bE ⟨1, h1lt⟩).1 (bE ⟨1, h1lt⟩).2
      have hp_li : LinearIndependent F ![p₁, p₂] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hMsum : c 0 • (bE ⟨0, h0lt⟩).1 + c 1 • (bE ⟨1, h1lt⟩).1 = 0 := by
          rw [hp₁, hp₂]
          ext i j
          have hci := congrFun hc i
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec,
            Matrix.zero_apply]
          calc
            c 0 * (p₁ i * q j) + c 1 * (p₂ i * q j) = (c 0 * p₁ i + c 1 * p₂ i) * q j := by ring
            _ = 0 := by rw [hci, zero_mul]
        have hlin : (c 0 • bE ⟨0, h0lt⟩ + c 1 • bE ⟨1, h1lt⟩ : S.Emat D) = 0 :=
          Subtype.ext hMsum
        have hne01 : (⟨0, h0lt⟩ : Fin (finrank F (S.Emat D))) ≠ ⟨1, h1lt⟩ := by
          intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
        have h0 := Fintype.linearIndependent_iff.mp bE.linearIndependent
          (fun idx => if idx = ⟨0, h0lt⟩ then c 0 else if idx = ⟨1, h1lt⟩ then c 1 else 0) (by
            have hsub : (∑ idx : Fin (finrank F (S.Emat D)),
                (if idx = ⟨0, h0lt⟩ then c 0 else if idx = ⟨1, h1lt⟩ then c 1 else 0) • bE idx) =
                c 0 • bE ⟨0, h0lt⟩ + c 1 • bE ⟨1, h1lt⟩ := by
              rw [← Finset.sum_subset (s₁ := {⟨0, h0lt⟩, ⟨1, h1lt⟩}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hne01]; simp [hne01.symm]
              · intro idx _ hnot
                have ha : idx ≠ ⟨0, h0lt⟩ := fun h => hnot (by simp [h])
                have hb : idx ≠ ⟨1, h1lt⟩ := fun h => hnot (by simp [h])
                simp [ha, hb]
            rw [hsub]; exact hlin)
        intro k; fin_cases k
        · simpa using h0 ⟨0, h0lt⟩
        · simpa [hne01.symm] using h0 ⟨1, h1lt⟩
      -- Pick `w₁` with `dotE w₁ p₁ = 1, dotE w₁ p₂ = 0` and `w₂` with `dotE w₂ p₁ = 0, dotE w₂ p₂ = 1`.
      have hp1_not : p₁ ∉ Submodule.span F ({p₂} : Set (Fin 3 → F)) := by
        intro hm; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
        have h0 := Fintype.linearIndependent_iff.mp hp_li ![1, -c] (by
          simp [Fin.sum_univ_two, hc]) 0
        exact one_ne_zero h0
      have hp2_not : p₂ ∉ Submodule.span F ({p₁} : Set (Fin 3 → F)) := by
        intro hm; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
        have h0 := Fintype.linearIndependent_iff.mp hp_li ![-c, 1] (by
          simp [Fin.sum_univ_two, hc]) 1
        exact one_ne_zero h0
      rw [← orthE_orthE (Submodule.span F ({p₂} : Set (Fin 3 → F)))] at hp1_not
      simp only [mem_orthE] at hp1_not; push Not at hp1_not
      obtain ⟨a₁, ha1_orth, ha1_ne⟩ := hp1_not
      let w₁ : Fin 3 → F := (dotE a₁ p₁)⁻¹ • a₁
      have hw1_1 : dotE w₁ p₁ = 1 := by rw [dotE_smul_left, inv_mul_cancel₀ ha1_ne]
      have hw1_2 : dotE w₁ p₂ = 0 := by
        rw [dotE_smul_left, dotE_comm a₁ p₂,
          ha1_orth p₂ (Submodule.subset_span (Set.mem_singleton p₂)), mul_zero]
      rw [← orthE_orthE (Submodule.span F ({p₁} : Set (Fin 3 → F)))] at hp2_not
      simp only [mem_orthE] at hp2_not; push Not at hp2_not
      obtain ⟨a₂, ha2_orth, ha2_ne⟩ := hp2_not
      let w₂ : Fin 3 → F := (dotE a₂ p₂)⁻¹ • a₂
      have hw2_2 : dotE w₂ p₂ = 1 := by rw [dotE_smul_left, inv_mul_cancel₀ ha2_ne]
      have hw2_1 : dotE w₂ p₁ = 0 := by
        rw [dotE_smul_left, dotE_comm a₂ p₁,
          ha2_orth p₁ (Submodule.subset_span (Set.mem_singleton p₁)), mul_zero]
      have hvec : ∀ (p' a : Fin 3 → F),
          Matrix.vecMul a (Matrix.vecMulVec p' q) = dotE a p' • q := by
        intro p' a; funext j
        simp only [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, dotE, Pi.smul_apply,
          smul_eq_mul, sum_mul, mul_assoc]
      have hkill_all : ∀ v : D.Zsub S.masks, ∀ u : Fin 3 → F,
          Matrix.vecMul q (S.Bv D v u) = 0 := by
        intro v u
        have heq1 : ∀ w, dotE w p₁ • Matrix.vecMul q (S.Bv D v u) =
            dotE u p₁ • Matrix.vecMul q (S.Bv D v w) := by
          intro w
          have hr := S.recip3 D (hp₁ ▸ (bE ⟨0, h0lt⟩).2) v u w
          rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hvec p₁ w, hvec p₁ u,
            Matrix.smul_vecMul, Matrix.smul_vecMul] at hr
          exact hr
        have heq2 : ∀ w, dotE w p₂ • Matrix.vecMul q (S.Bv D v u) =
            dotE u p₂ • Matrix.vecMul q (S.Bv D v w) := by
          intro w
          have hr := S.recip3 D (hp₂ ▸ (bE ⟨1, h1lt⟩).2) v u w
          rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hvec p₂ w, hvec p₂ u,
            Matrix.smul_vecMul, Matrix.smul_vecMul] at hr
          exact hr
        by_cases hu2 : dotE u p₂ = 0
        · have h := heq2 w₂; rw [hw2_2, one_smul, hu2, zero_smul] at h; exact h
        · have h := heq2 w₁; rw [hw1_2, zero_smul] at h
          have hqBw1 : Matrix.vecMul q (S.Bv D v w₁) = 0 :=
            (smul_eq_zero.mp h.symm).resolve_left hu2
          have h' := heq1 w₁; rw [hw1_1, one_smul, hqBw1, smul_zero] at h'; exact h'
      have hle4 := hdim_le4 q hq ⊤ (fun v u _ => hkill_all v u)
      have hMZ_le : D.mulM S.masks (D.Zsub S.masks) ≤
          Submodule.span F { y : D.Idx → F |
            ∃ v : D.Zsub S.masks, ∃ u ∈ (⊤ : Submodule F (Fin 3 → F)), y = S.mWord D u * v.1 } := by
        apply iSup_le; intro i
        rintro _ ⟨v, hv, rfl⟩
        exact Submodule.subset_span ⟨⟨v, hv⟩, Pi.single i 1, trivial, by rw [S.mWord_single]; rfl⟩
      have hmono := Submodule.finrank_mono hMZ_le
      omega
    · -- `e = 1`: single rank-1 matrix `p₀ qᵀ` ALSO has a common left factor `p₀`!
      -- Reduce to the exact same proof as the `e = 1` branch above!
      obtain ⟨M₀, hM₀E, hM₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEne
      obtain ⟨p₀, hM₀_eq⟩ := hright M₀ hM₀E
      have hp₀ : p₀ ≠ 0 := by
        intro h0; exact hM₀ne (by rw [hM₀_eq, h0]; ext i j; simp [Matrix.vecMulVec])
      have he1 : finrank F (D.Esub S.masks) = 1 := by omega
      have hbasic := D.basic_dim_bounds S.masks rfl S.concB S.concC
      have h3 := D.three_mask_dim_bound S.masks rfl S.concB S.concC
      have hy := S.hy
      have hr1 := S.hr1
      have hz4 : 4 ≤ finrank F (D.Zsub S.masks) := by omega
      let U₀ : Submodule F (Fin 3 → F) := orthE (Submodule.span F ({p₀} : Set (Fin 3 → F)))
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, p₀ i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hp₀ (funext hall)
      let w : Fin 3 → F := (p₀ i₀)⁻¹ • Pi.single i₀ 1
      have hwp : dotE w p₀ = 1 := by
        simp only [dotE, w, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i₀]
        · simp [inv_mul_cancel₀ hi₀]
        · intro i _ hi; simp [hi]
        · intro hnot; exact (hnot (mem_univ i₀)).elim
      have hkill_U₀ : ∀ v : D.Zsub S.masks, ∀ u ∈ U₀, Matrix.vecMul q (S.Bv D v u) = 0 := by
        intro v u hu
        have hup : dotE u p₀ = 0 := by
          rw [dotE_comm]; exact hu p₀ (Submodule.subset_span (Set.mem_singleton p₀))
        have hrec := S.recip3 D (hM₀_eq ▸ hM₀E) v u w
        have hvec : ∀ a : Fin 3 → F, Matrix.vecMul a (Matrix.vecMulVec p₀ q) = dotE a p₀ • q := by
          intro a; funext j
          simp only [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, dotE, Pi.smul_apply,
            smul_eq_mul, sum_mul, mul_assoc]
        rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hvec w, hvec u, hwp, hup,
          one_smul, zero_smul, Matrix.zero_vecMul] at hrec
        exact hrec
      have hle4 := hdim_le4 q hq U₀ hkill_U₀
      set M₀Z := Submodule.span F { y : D.Idx → F |
        ∃ v : D.Zsub S.masks, ∃ u ∈ U₀, y = S.mWord D u * v.1 }
      have hU₀_dim : finrank F U₀ = 2 := by
        have h := finrank_add_finrank_orthE (Submodule.span F ({p₀} : Set (Fin 3 → F)))
        rw [finrank_span_singleton hp₀, Fintype.card_fin] at h
        change 1 + finrank F U₀ = 3 at h; omega
      let bU₀ := Module.finBasisOfFinrankEq F U₀ hU₀_dim
      let u₁ := (bU₀ 0).1
      let u₂ := (bU₀ 1).1
      have hu₁_ne : u₁ ≠ 0 := fun h0 => (bU₀.ne_zero 0) (Subtype.ext h0)
      have hmul_inj : ∀ u : Fin 3 → F, u ≠ 0 →
          Function.Injective (fun v : D.Zsub S.masks => S.mWord D u * v.1) := by
        intro u hu v₁ v₂ heq
        have heq' : S.mWord D u * v₁.1 = S.mWord D u * v₂.1 := heq
        have hdiff : S.mWord D u * (v₁ - v₂).1 = 0 := by
          change S.mWord D u * (v₁.1 - v₂.1) = 0; rw [mul_sub, heq', sub_self]
        have hB0 : S.Bv D (v₁ - v₂) u = 0 := by
          have hy0 : S.yOf D (v₁ - v₂) u = 0 := Subtype.ext (D.betaLin_injective S.concB (by
            change D.betaLin (S.yOf D (v₁ - v₂) u).1 = D.betaLin 0
            rw [S.betaLin_yOf, hdiff, map_zero]))
          simp [Bv, hy0]
        exact sub_eq_zero.mp (((S.Bv_eq_zero_iff D (v₁ - v₂) u).mp hB0).resolve_right hu)
      obtain ⟨v₀, hv₀Z, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZne
      have hprod_ne : S.mWord D u₁ * v₀ ≠ 0 := fun h0 =>
        hv₀_ne (congrArg Subtype.val (@hmul_inj u₁ hu₁_ne ⟨v₀, hv₀Z⟩ 0 (by simpa using h0)))
      obtain ⟨idx, hidx⟩ : ∃ idx : D.Idx, (S.mWord D u₁ * v₀) idx ≠ 0 := by
        by_contra hall; push Not at hall; exact hprod_ne (funext hall)
      have hmu1_idx : S.mWord D u₁ idx ≠ 0 := left_ne_zero_of_mul hidx
      let u' : Fin 3 → F := S.mWord D u₂ idx • u₁ + S.mWord D u₁ idx • u₂
      have hu'_mem : u' ∈ U₀ :=
        U₀.add_mem (U₀.smul_mem _ (bU₀ 0).2) (U₀.smul_mem _ (bU₀ 1).2)
      have hu'_ne : u' ≠ 0 := by
        intro h0
        have hlin : (S.mWord D u₂ idx • bU₀ 0 + S.mWord D u₁ idx • bU₀ 1 : U₀) = 0 := Subtype.ext h0
        have h1 := Fintype.linearIndependent_iff.mp bU₀.linearIndependent
          ![S.mWord D u₂ idx, S.mWord D u₁ idx] (by simpa [Fin.sum_univ_two] using hlin) 1
        exact hmu1_idx h1
      have hmu'_idx : S.mWord D u' idx = 0 := by
        rw [S.mWord_add, S.mWord_smul, S.mWord_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_comm (S.mWord D u₂ idx) (S.mWord D u₁ idx)]
        exact CharTwo.add_self_eq_zero _
      let W' : Submodule F (D.Idx → F) := (D.Zsub S.masks).map (diagMul (S.mWord D u'))
      have hW'_le : W' ≤ M₀Z := by
        rintro _ ⟨v, hv, rfl⟩; exact Submodule.subset_span ⟨⟨v, hv⟩, u', hu'_mem, rfl⟩
      have hW'_dim : finrank F W' = finrank F (D.Zsub S.masks) := by
        have hinj' : Function.Injective ((diagMul (S.mWord D u')).domRestrict (D.Zsub S.masks)) :=
          hmul_inj u' hu'_ne
        have hrg : LinearMap.range ((diagMul (S.mWord D u')).domRestrict (D.Zsub S.masks)) = W' := by
          ext y; simp [W', Submodule.mem_map]
        rw [← hrg, LinearMap.finrank_range_of_inj hinj']
      have hnot_in : S.mWord D u₁ * v₀ ∉ W' := by
        rintro ⟨v, _, hv_eq⟩
        have hi := congrFun hv_eq idx
        simp only [diagMul_apply, Pi.mul_apply, hmu'_idx, zero_mul] at hi
        exact hidx hi.symm
      have hin_M0Z : S.mWord D u₁ * v₀ ∈ M₀Z :=
        Submodule.subset_span ⟨⟨v₀, hv₀Z⟩, u₁, (bU₀ 0).2, rfl⟩
      have hlt : finrank F W' < finrank F M₀Z := by
        by_contra hge
        have hmono := Submodule.finrank_mono hW'_le
        have heq := Submodule.eq_of_le_of_finrank_eq hW'_le (by omega)
        exact hnot_in (heq ▸ hin_M0Z)
      change finrank F M₀Z ≤ 4 at hle4
      omega

/-- **C1 Dimension Conclusion Step 3**: if `z ≥ 3` and every nonzero member of `Emat` is
    invertible, then `False`. -/
lemma c1_step3 (hs : D.s.card ≤ r)
    (hd_pos : 1 ≤ finrank F (D.Dsub S.masks))
    (hall_inv : ∀ M ∈ S.Emat D, M ≠ 0 → ∀ u : Fin 3 → F, Matrix.vecMul u M = 0 → u = 0) :
    False := by
  -- 1. Evaluation `M ↦ uᵀ M` at any `u ≠ 0` is injective on `Emat`, hence `e ≤ 3`.
  have heval_inj : ∀ u : Fin 3 → F, u ≠ 0 →
      Function.Injective (fun M : S.Emat D => Matrix.vecMul u M.1) := by
    intro u hu M₁ M₂ heq
    have heq' : Matrix.vecMul u M₁.1 = Matrix.vecMul u M₂.1 := heq
    have hdiff : Matrix.vecMul u (M₁ - M₂).1 = 0 := by
      change Matrix.vecMul u (M₁.1 - M₂.1) = 0
      rw [Matrix.vecMul_sub, heq', sub_self]
    by_contra hne
    have hne' : (M₁ - M₂).1 ≠ 0 := fun h0 => hne (sub_eq_zero.mp (Subtype.ext h0))
    exact hu (hall_inv (M₁ - M₂).1 (M₁ - M₂).2 hne' u hdiff)
  have he_le3 : finrank F (D.Esub S.masks) ≤ 3 := by
    let ev0 : S.Emat D →ₗ[F] (Fin 3 → F) :=
      { toFun := fun M => Matrix.vecMul (Pi.single 0 1) M.1
        map_add' := fun M₁ M₂ => Matrix.vecMul_add M₁.1 M₂.1 _
        map_smul' := fun c M => Matrix.vecMul_smul _ c M.1 }
    have hinj : Function.Injective ev0 :=
      heval_inj (Pi.single 0 (1 : F))
        (fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h 0))
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [S.finrank_Emat, Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at hle
    exact hle
  -- 2. For every nonzero `x ∈ D`, `u ↦ C_x(u)` is injective, so `dim (M x) = 3`.
  have hCx_inj : ∀ x : D.Dsub S.masks, x ≠ 0 → ∀ u : Fin 3 → F, S.Cx D x u = 0 → u = 0 := by
    intro x hx u hu
    by_contra hu_ne
    have hkill : ∀ w : Fin 3 → F, S.Cx D x w = 0 := by
      intro w
      by_contra hne
      have huCw : Matrix.vecMul u (S.Cx D x w) = 0 := by
        rw [S.recip1 D x w u, hu, Matrix.vecMul_zero]
      exact hu_ne (hall_inv _ (S.Cx_mem_Emat D x w) hne u huCw)
    have h0 := hkill (Pi.single 0 1)
    have hh0 : S.hOf D x (Pi.single 0 1) = 0 := S.HMatLin_injective (by rw [map_zero]; exact h0)
    have hx0 : x.1 = 0 := by
      have h := S.gammaLin_hOf D x (Pi.single 0 1)
      rw [hh0, map_zero, S.mWord_single, D.wordM_L, one_mul] at h
      exact h.symm
    exact hx (Subtype.ext hx0)
  have hDne : D.Dsub S.masks ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hd_pos; omega
  obtain ⟨x₀, hx₀D, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDne
  have he_eq3 : finrank F (D.Esub S.masks) = 3 := by
    let φ : (Fin 3 → F) →ₗ[F] S.Emat D :=
      { toFun := fun u => ⟨S.Cx D ⟨x₀, hx₀D⟩ u, S.Cx_mem_Emat D ⟨x₀, hx₀D⟩ u⟩
        map_add' := fun u₁ u₂ => by
          apply Subtype.ext
          have hh : S.hOf D ⟨x₀, hx₀D⟩ (u₁ + u₂) =
              S.hOf D ⟨x₀, hx₀D⟩ u₁ + S.hOf D ⟨x₀, hx₀D⟩ u₂ := by
            apply D.gammaLin_injective S.concC
            rw [map_add, S.gammaLin_hOf, S.gammaLin_hOf, S.gammaLin_hOf, S.mWord_add, add_mul]
          simp [Cx, hh, map_add]
        map_smul' := fun c u => by
          apply Subtype.ext
          have hh : S.hOf D ⟨x₀, hx₀D⟩ (c • u) = c • S.hOf D ⟨x₀, hx₀D⟩ u := by
            apply D.gammaLin_injective S.concC
            rw [map_smul, S.gammaLin_hOf, S.gammaLin_hOf, S.mWord_smul]
            funext s'; simp [mul_assoc]
          simp [Cx, hh, map_smul] }
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      exact hCx_inj ⟨x₀, hx₀D⟩ (fun h => hx₀_ne (congrArg Subtype.val h)) u
        (congrArg Subtype.val hu)
    have hle := LinearMap.finrank_le_finrank_of_injective hφ_inj
    rw [S.finrank_Emat, Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at hle
    omega
  -- 3. `d = 1` (else `d ≥ 2` gives `e = 3 ≤ d + 1`, so Small Growth Lemma yields `x ≠ 0`
  -- with `dim (M x) ≤ 2`, contradicting injectivity of `u ↦ C_x(u)`).
  have hd_eq1 : finrank F (D.Dsub S.masks) = 1 := by
    by_contra hne1
    have hd_ge2 : 2 ≤ finrank F (D.Dsub S.masks) := by omega
    have hmul_eq : D.Esub S.masks =
        D.Dsub S.masks ⊔ (D.Dsub S.masks).map (diagMul (D.wordM (S.masks 1))) ⊔
          (D.Dsub S.masks).map (diagMul (D.wordM (S.masks 2))) := by
      unfold Decomp.Esub Decomp.mulM
      have h3 : (⨆ j : Fin 3, (D.Dsub S.masks).map (diagMul (D.wordM (S.masks j)))) =
          (D.Dsub S.masks).map (diagMul (D.wordM (S.masks 0))) ⊔
          (D.Dsub S.masks).map (diagMul (D.wordM (S.masks 1))) ⊔
          (D.Dsub S.masks).map (diagMul (D.wordM (S.masks 2))) := by
        apply le_antisymm
        · apply iSup_le; intro j; fin_cases j
          · exact le_sup_left.trans le_sup_left
          · exact le_sup_right.trans le_sup_left
          · exact le_sup_right
        · exact sup_le
            (sup_le (le_iSup (fun j : Fin 3 => (D.Dsub S.masks).map (diagMul (D.wordM (S.masks j)))) 0)
                    (le_iSup (fun j : Fin 3 => (D.Dsub S.masks).map (diagMul (D.wordM (S.masks j)))) 1))
            (le_iSup (fun j : Fin 3 => (D.Dsub S.masks).map (diagMul (D.wordM (S.masks j)))) 2)
      rw [h3, D.wordM_L]
      have hid : diagMul (1 : D.Idx → F) = LinearMap.id := by ext v i; simp [diagMul_apply]
      rw [hid, Submodule.map_id]
    have hgrow : finrank F (D.Dsub S.masks ⊔ (D.Dsub S.masks).map (diagMul (D.wordM (S.masks 1))) ⊔
        (D.Dsub S.masks).map (diagMul (D.wordM (S.masks 2))) : Submodule F (D.Idx → F)) ≤
        finrank F (D.Dsub S.masks) + 1 := by
      rw [← hmul_eq, he_eq3]; omega
    obtain ⟨x, hxD, hx_ne, hdim2⟩ :=
      small_growth_lemma (D.Dsub S.masks) (D.wordM (S.masks 1)) (D.wordM (S.masks 2)) hDne hgrow
    have hnot_li : ¬ LinearIndependent F (fun j : Fin 3 => D.wordM (S.masks j) * x) := by
      intro hli
      have hsub : Submodule.span F (Set.range (fun j : Fin 3 => D.wordM (S.masks j) * x)) ≤
          Submodule.span F ({x, D.wordM (S.masks 1) * x, D.wordM (S.masks 2) * x} : Set (D.Idx → F)) := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
        fin_cases j
        · change D.wordM (S.masks 0) * x ∈ _
          rw [D.wordM_L, one_mul]; exact Submodule.subset_span (Set.mem_insert x _)
        · exact Submodule.subset_span (Set.mem_insert_of_mem x (Set.mem_insert _ _))
        · exact Submodule.subset_span (Set.mem_insert_of_mem x
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have h3 := finrank_span_eq_card hli; rw [Fintype.card_fin] at h3
      have hmono := Submodule.finrank_mono hsub; omega
    rw [Fintype.linearIndependent_iff] at hnot_li; push Not at hnot_li
    obtain ⟨u, hu_sum, j₀, hj₀⟩ := hnot_li
    have hu_ne : u ≠ 0 := fun h => hj₀ (congrFun h j₀)
    have hmu0 : S.mWord D u * x = 0 := by
      rw [mWord, Finset.sum_mul]
      convert hu_sum using 2 with j
      funext s'; simp [mul_assoc]
    have hCx0 : S.Cx D ⟨x, hxD⟩ u = 0 := by
      have hh0 : S.hOf D ⟨x, hxD⟩ u = 0 := D.gammaLin_injective S.concC (by
        rw [S.gammaLin_hOf, hmu0, map_zero])
      simp [Cx, hh0]
    exact hu_ne (hCx_inj ⟨x, hxD⟩ (fun h => hx_ne (congrArg Subtype.val h)) u hCx0)
  -- 4. Since `d = 1`, we have `z ≥ 4`, and for every `u ≠ 0`, `M ↦ uᵀ M` surjects `Emat → F³`.
  have h3 := D.three_mask_dim_bound S.masks rfl S.concB S.concC
  have hy := S.hy
  have hr1 := S.hr1
  have hz4 : 4 ≤ finrank F (D.Zsub S.masks) := by omega
  have heval_surj : ∀ u : Fin 3 → F, u ≠ 0 → ∀ a : Fin 3 → F,
      ∃ M ∈ S.Emat D, Matrix.vecMul u M = a := by
    intro u hu a
    let ev : S.Emat D →ₗ[F] (Fin 3 → F) :=
      { toFun := fun M => Matrix.vecMul u M.1
        map_add' := fun M₁ M₂ => Matrix.vecMul_add M₁.1 M₂.1 u
        map_smul' := fun c M => Matrix.vecMul_smul u c M.1 }
    have hrg : LinearMap.range ev = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [LinearMap.finrank_range_of_inj (heval_inj u hu), S.finrank_Emat, he_eq3,
        Module.finrank_fintype_fun_eq_card F, Fintype.card_fin])
    have ha : a ∈ LinearMap.range ev := by rw [hrg]; trivial
    obtain ⟨M, hM⟩ := ha
    exact ⟨M.1, M.2, hM⟩
  -- 5. Column dichotomy: for every `v ∈ Z` and `j : Fin 2`, if column `j` of `B_v(u)` vanishes
  --    at some `u ≠ 0`, then column `j` vanishes for ALL `w`!
  have hcol_dichot : ∀ (v : D.Zsub S.masks) (j : Fin 2) (u : Fin 3 → F), u ≠ 0 →
      (∀ k : Fin 3, S.Bv D v u k j = 0) → ∀ w : Fin 3 → F, ∀ k : Fin 3, S.Bv D v w k j = 0 := by
    intro v j u hu hcol0 w
    have horth : ∀ a : Fin 3 → F, dotE a (fun k => S.Bv D v w k j) = 0 := by
      intro a
      obtain ⟨M, hME, hMa⟩ := heval_surj u hu a
      have hrec := congrFun (S.recip3 D hME v w u) j
      rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hMa] at hrec
      have hrhs : Matrix.vecMul (Matrix.vecMul w M) (S.Bv D v u) j = 0 := by
        simp only [Matrix.vecMul, dotProduct]
        apply sum_eq_zero; intro k _; rw [hcol0 k, mul_zero]
      rw [hrhs] at hrec
      exact hrec
    intro k
    exact congrFun (eq_zero_of_forall_dotE_eq_zero horth) k
  -- 6. Pick `v₁ ≠ 0` with col 1 identically 0 (since `v ↦ col₁(B_v(e₀))` maps `Z` of dim ≥ 4
  --    into `F³`) and `v₂` with col 1 nonzero (else `v ↦ col₀(B_v(e₀))` injects `Z` into `F³`).
  let u₀ : Fin 3 → F := Pi.single 0 1
  have hu₀_ne : u₀ ≠ 0 := fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [u₀] using congrFun h 0)
  let col1Map : D.Zsub S.masks →ₗ[F] (Fin 3 → F) :=
    { toFun := fun v k => S.Bv D v u₀ k 1
      map_add' := fun v₁ v₂ => by funext k; simp [S.Bv_add_left]
      map_smul' := fun c v => by funext k; simp [S.Bv_smul_left] }
  have hker_pos : 0 < finrank F (LinearMap.ker col1Map) := by
    have hrn := col1Map.finrank_range_add_finrank_ker
    have hrg : finrank F (LinearMap.range col1Map) ≤ 3 := by
      have h := Submodule.finrank_le (LinearMap.range col1Map)
      rwa [Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at h
    omega
  obtain ⟨v₁, hv₁_ker, hv₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := LinearMap.ker col1Map) (by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega)
  have hv₁_col1 : ∀ u : Fin 3 → F, ∀ k : Fin 3, S.Bv D v₁ u k 1 = 0 :=
    hcol_dichot v₁ 1 u₀ hu₀_ne (fun k => congrFun hv₁_ker k)
  have hv₁_col0_inj : ∀ u : Fin 3 → F, (∀ k : Fin 3, S.Bv D v₁ u k 0 = 0) → u = 0 := by
    intro u hu0
    have hB0 : S.Bv D v₁ u = 0 := by
      ext k j; fin_cases j
      · exact hu0 k
      · exact hv₁_col1 u k
    exact ((S.Bv_eq_zero_iff D v₁ u).mp hB0).resolve_left hv₁_ne
  have hex_v₂ : ∃ v₂ : D.Zsub S.masks, col1Map v₂ ≠ 0 := by
    by_contra hall
    push Not at hall
    let col0Map : D.Zsub S.masks →ₗ[F] (Fin 3 → F) :=
      { toFun := fun v k => S.Bv D v u₀ k 0
        map_add' := fun v₁ v₂ => by funext k; simp [S.Bv_add_left]
        map_smul' := fun c v => by funext k; simp [S.Bv_smul_left] }
    have h0_inj : Function.Injective col0Map := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hB0 : S.Bv D v u₀ = 0 := by
        ext k j; fin_cases j
        · exact congrFun hv k
        · exact congrFun (hall v) k
      exact ((S.Bv_eq_zero_iff D v u₀).mp hB0).resolve_right hu₀_ne
    have hle := LinearMap.finrank_le_finrank_of_injective h0_inj
    rw [Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at hle
    omega
  obtain ⟨v₂, hv₂_ne⟩ := hex_v₂
  have hv₂_col1_inj : ∀ u : Fin 3 → F, (∀ k : Fin 3, S.Bv D v₂ u k 1 = 0) → u = 0 := by
    intro u hu1
    by_contra hu_ne
    have hall0 := hcol_dichot v₂ 1 u hu_ne hu1 u₀
    exact hv₂_ne (funext hall0)
  exact S.pair_obstruction_cols D hs v₁ v₂ 1
    (fun u => ⟨by simpa using hv₁_col1 u 0, by simpa using hv₁_col1 u 1, by simpa using hv₁_col1 u 2⟩)
    (fun u hu => hv₁_col0_inj u (fun k => by simpa using hu k))
    (fun u hu => hv₂_col1_inj u (fun k => by simpa using hu k))

/-- **C1 Dimension Conclusion Step 4**: `z = 2` and `e = 5` is impossible (char-2 cross-product
    argument `[k]_×` forcing proportionality of columns of `B_v`, then Pair Obstruction). -/
lemma c1_step4 (hs : D.s.card ≤ r)
    (hz2 : finrank F (D.Zsub S.masks) = 2)
    (he5 : finrank F (D.Esub S.masks) = 5) : False := by
  -- For any `v ∈ Z`, let `colMat v j : Matrix (Fin 3) (Fin 3) F` represent `u ↦ (B_v(u)) · j`.
  let colMat : D.Zsub S.masks → Fin 2 → Matrix (Fin 3) (Fin 3) F :=
    fun v j i k => S.Bv D v (Pi.single k 1) i j
  have hcolMat_mulVec : ∀ (v : D.Zsub S.masks) (j : Fin 2) (u : Fin 3 → F) (i : Fin 3),
      (colMat v j).mulVec u i = S.Bv D v u i j := by
    intro v j u i
    have hu_sum : u = ∑ k : Fin 3, u k • Pi.single k (1 : F) := by
      funext a; simp [Pi.single_apply]
    conv_rhs => rw [hu_sum]
    have hBv_sum : ∀ (S' : Finset (Fin 3)),
        S.Bv D v (∑ k ∈ S', u k • Pi.single k (1 : F)) =
        ∑ k ∈ S', u k • S.Bv D v (Pi.single k 1) := by
      intro S'
      induction S' using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact (S.Bv_eq_zero_iff D v 0).mpr (Or.inr rfl)
      | @insert a S' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, S.Bv_add_right, S.Bv_smul_right, ih]
    rw [hBv_sum]
    simp only [Matrix.mulVec, dotProduct, colMat, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, mul_comm]
  -- 1. For every `v ≠ 0`, `colMat v 0` and `colMat v 1` are proportional (`∃ L_v f_v`).
  have hprop_v : ∀ v : D.Zsub S.masks, v ≠ 0 →
      ∃ (Lv : Matrix (Fin 3) (Fin 3) F) (fv : Fin 2 → F),
        (∀ u, Lv.mulVec u = 0 → u = 0) ∧ fv ≠ 0 ∧
        ∀ u i j, S.Bv D v u i j = Lv.mulVec u i * fv j := by
    intro v hv_ne
    let A0 := colMat v 0
    let A1 := colMat v 1
    have hcommon_ker : ∀ u : Fin 3 → F, A0.mulVec u = 0 → A1.mulVec u = 0 → u = 0 := by
      intro u h0 h1
      have hB0 : S.Bv D v u = 0 := by
        ext i j; fin_cases j
        · rw [← hcolMat_mulVec]; exact congrFun h0 i
        · rw [← hcolMat_mulVec]; exact congrFun h1 i
      exact ((S.Bv_eq_zero_iff D v u).mp hB0).resolve_left hv_ne
    -- For every `M ∈ Emat`, `M * A0` and `M * A1` are symmetric!
    have hsymm : ∀ M ∈ S.Emat D, ∀ j : Fin 2, (M * colMat v j)ᵀ = M * colMat v j := by
      intro M hME j
      ext a b
      have hrec := congrFun (S.recip3 D hME v (Pi.single a 1) (Pi.single b 1)) j
      have hmat : ∀ p q : Fin 3,
          Matrix.vecMul (Pi.single p 1) (M * S.Bv D v (Pi.single q 1)) j =
          (M * colMat v j) p q := by
        intro p q
        simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, colMat]
        rw [Finset.sum_eq_single p]
        · simp; rfl
        · intro x _ hxp; simp [hxp]
        · intro hnot; exact (hnot (mem_univ p)).elim
      rw [hmat b a, hmat a b] at hrec
      exact hrec
    -- Define `Ψ : (Fin 3 → F) × (Fin 3 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F` by
    -- `(k, l) ↦ A0 * crossMat k + A1 * crossMat l`.
    let Ψ : ((Fin 3 → F) × (Fin 3 → F)) →ₗ[F] Matrix (Fin 3) (Fin 3) F :=
      { toFun := fun kl => A0 * crossMat kl.1 + A1 * crossMat kl.2
        map_add' := fun p₁ p₂ => by
          simp only [Prod.fst_add, Prod.snd_add, crossMat_add, mul_add]; abel
        map_smul' := fun c p => by
          simp only [Prod.smul_fst, Prod.smul_snd, crossMat_smul, Matrix.mul_smul, smul_add]
          rfl }
    let Eorth : Submodule F (Matrix (Fin 3) (Fin 3) F) :=
      { carrier := { M | ∀ C ∈ S.Emat D, Matrix.trace (C * M) = 0 }
        zero_mem' := fun C _ => by simp
        add_mem' := fun {M₁ M₂} h1 h2 C hC => by
          rw [mul_add, Matrix.trace_add, h1 C hC, h2 C hC, add_zero]
        smul_mem' := fun r M hM C hC => by
          rw [Matrix.mul_smul, Matrix.trace_smul, hM C hC, smul_zero] }
    have hrange_le : LinearMap.range Ψ ≤ Eorth := by
      rintro _ ⟨⟨k, l⟩, rfl⟩ C hCE
      change Matrix.trace (C * (A0 * crossMat k + A1 * crossMat l)) = 0
      rw [mul_add, Matrix.trace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        trace_symm_mul_crossMat (C * A0) (hsymm C hCE 0) k,
        trace_symm_mul_crossMat (C * A1) (hsymm C hCE 1) l, add_zero]
    have hEorth_dim : finrank F Eorth = 4 := by
      have h := finrank_add_finrank_traceOrth (S.Emat D)
      rw [S.finrank_Emat, he5] at h
      change 5 + finrank F Eorth = 9 at h
      omega
    have hker_ge2 : 2 ≤ finrank F (LinearMap.ker Ψ) := by
      have hrn := Ψ.finrank_range_add_finrank_ker
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at hrn
      have hmono := Submodule.finrank_mono hrange_le
      omega
    -- Every `(k, l) ∈ ker Ψ` has `k × l = 0`!
    have hker_cross : ∀ kl ∈ LinearMap.ker Ψ, (crossMat kl.1).mulVec kl.2 = 0 := by
      rintro ⟨k, l⟩ hkl
      have heq : A0 * crossMat k + A1 * crossMat l = 0 := hkl
      have hA1 : A1.mulVec ((crossMat k).mulVec l) = 0 := by
        have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) F => M.mulVec k) heq
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          crossMat_mulVec_self, Matrix.mulVec_zero, zero_add, Matrix.zero_mulVec,
          crossMat_mulVec_comm] at h
        exact h
      have hA0 : A0.mulVec ((crossMat k).mulVec l) = 0 := by
        have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) F => M.mulVec l) heq
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          crossMat_mulVec_self, Matrix.mulVec_zero, add_zero, Matrix.zero_mulVec] at h
        exact h
      exact hcommon_ker _ hA0 hA1
    -- Map `ker Ψ` into `Matrix (Fin 3) (Fin 2) F` by `(k, l) ↦ [k | l]`; apply `rank_one_space_dichotomy`.
    let to32 : ((Fin 3 → F) × (Fin 3 → F)) ≃ₗ[F] Matrix (Fin 3) (Fin 2) F :=
      { toFun := fun kl i j => if j = 0 then kl.1 i else kl.2 i
        map_add' := fun p₁ p₂ => by ext i j; fin_cases j <;> rfl
        map_smul' := fun c p => by ext i j; fin_cases j <;> rfl
        invFun := fun M => (fun i => M i 0, fun i => M i 1)
        left_inv := fun ⟨k, l⟩ => by ext i <;> rfl
        right_inv := fun M => by ext i j; fin_cases j <;> rfl }
    let Kmat : Submodule F (Matrix (Fin 3) (Fin 2) F) := (LinearMap.ker Ψ).map to32.toLinearMap
    have hKmat_dim : 2 ≤ finrank F Kmat := by
      have heq := (Submodule.equivMapOfInjective to32.toLinearMap to32.injective (LinearMap.ker Ψ)).finrank_eq
      change finrank F (LinearMap.ker Ψ) = finrank F Kmat at heq
      omega
    have hKmat_ne : Kmat ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hKmat_dim; omega
    have hKmat_r1 : ∀ M ∈ Kmat, M ≠ 0 → M.rank = 1 := by
      rintro _ ⟨⟨k, l⟩, hkl, rfl⟩ hne
      have hle1 : (to32 (k, l)).rank ≤ 1 := rank_cols_le_one_of_crossMat_zero (hker_cross (k, l) hkl)
      have hpos : 0 < (to32 (k, l)).rank := by
        by_contra h0
        have hr0 : (to32 (k, l)).rank = 0 := by omega
        have hbot : LinearMap.range (to32 (k, l)).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
        apply hne; ext i j
        have hm : (to32 (k, l)).mulVec (Pi.single j 1) ∈ (⊥ : Submodule F (Fin 3 → F)) := by
          rw [← hbot]; exact ⟨Pi.single j 1, rfl⟩
        rw [Submodule.mem_bot] at hm
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hm i
      change (to32 (k, l)).rank = 1
      omega
    rcases rank_one_space_dichotomy Kmat hKmat_ne hKmat_r1 with
        ⟨k₀, hk₀, hleft⟩ | ⟨ab, hab, hright⟩
    · -- Common column direction `k₀ ≠ 0`: forces `(k₀, 0), (0, k₀) ∈ ker Ψ`, contradicting
      -- trivial common kernel of `A0, A1` (since `im([k₀]_×)` has dim 2!).
      exfalso
      let fK : (Fin 2 → F) →ₗ[F] Matrix (Fin 3) (Fin 2) F :=
        { toFun := fun f : Fin 2 → F => Matrix.vecMulVec k₀ f
          map_add' := fun f₁ f₂ => by ext i j; simp [Matrix.vecMulVec, mul_add]
          map_smul' := fun c f => by ext i j; simp [Matrix.vecMulVec]; ring }
      let allK0 : Submodule F (Matrix (Fin 3) (Fin 2) F) := LinearMap.range fK
      have hKmat_le : Kmat ≤ allK0 := by
        intro M hM; obtain ⟨f, rfl⟩ := hleft M hM; exact ⟨f, rfl⟩
      have hallK0_dim : finrank F allK0 ≤ 2 := by
        have hrn := fK.finrank_range_add_finrank_ker
        rw [Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at hrn
        change finrank F allK0 + finrank F (LinearMap.ker fK) = 2 at hrn; omega
      have hKmat_eq : Kmat = allK0 := Submodule.eq_of_le_of_finrank_eq hKmat_le (by
        have hmono := Submodule.finrank_mono hKmat_le; omega)
      have hm1 : to32 (k₀, 0) ∈ Kmat := by
        rw [hKmat_eq]; refine ⟨![1, 0], ?_⟩
        ext i j; fin_cases j
        · change (Matrix.vecMulVec k₀ ![1, 0]) i 0 = k₀ i; simp [Matrix.vecMulVec_apply]
        · change (Matrix.vecMulVec k₀ ![1, 0]) i 1 = 0; simp [Matrix.vecMulVec_apply]
      have hm2 : to32 (0, k₀) ∈ Kmat := by
        rw [hKmat_eq]; refine ⟨![0, 1], ?_⟩
        ext i j; fin_cases j
        · change (Matrix.vecMulVec k₀ ![0, 1]) i 0 = 0; simp [Matrix.vecMulVec_apply]
        · change (Matrix.vecMulVec k₀ ![0, 1]) i 1 = k₀ i; simp [Matrix.vecMulVec_apply]
      have hker1 : (k₀, 0) ∈ LinearMap.ker Ψ := by
        obtain ⟨kl, hkl, heq⟩ := hm1; rwa [to32.injective heq] at hkl
      have hker2 : (0, k₀) ∈ LinearMap.ker Ψ := by
        obtain ⟨kl, hkl, heq⟩ := hm2; rwa [to32.injective heq] at hkl
      have hA0k : A0 * crossMat k₀ = 0 := by
        have h : A0 * crossMat k₀ + A1 * crossMat 0 = 0 := hker1
        have hc0 : crossMat (0 : Fin 3 → F) = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [crossMat]
        simpa [hc0] using h
      have hA1k : A1 * crossMat k₀ = 0 := by
        have h : A0 * crossMat 0 + A1 * crossMat k₀ = 0 := hker2
        have hc0 : crossMat (0 : Fin 3 → F) = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [crossMat]
        simpa [hc0] using h
      have hrg := range_crossMat_eq_orth hk₀
      have hdim2 : finrank F (LinearMap.range (crossMat k₀).mulVecLin) = 2 := by
        rw [hrg]
        have h := finrank_add_finrank_orthE (Submodule.span F ({k₀} : Set (Fin 3 → F)))
        rw [finrank_span_singleton hk₀, Fintype.card_fin] at h; omega
      have hrg_ne : LinearMap.range (crossMat k₀).mulVecLin ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hdim2; omega
      obtain ⟨w, ⟨u, rfl⟩, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrg_ne
      have h0 : A0.mulVec ((crossMat k₀).mulVec u) = 0 := by
        rw [Matrix.mulVec_mulVec, hA0k, Matrix.zero_mulVec]
      have h1 : A1.mulVec ((crossMat k₀).mulVec u) = 0 := by
        rw [Matrix.mulVec_mulVec, hA1k, Matrix.zero_mulVec]
      exact hw_ne (hcommon_ker _ h0 h1)
    · -- Common row direction `ab ≠ 0`: pick two independent `t₁, t₂` with `(ab 0 • t_i, ab 1 • t_i) ∈ ker Ψ`.
      let bK := Module.finBasis F Kmat
      have h0lt : 0 < finrank F Kmat := by omega
      have h1lt : 1 < finrank F Kmat := by omega
      obtain ⟨t₁, ht₁⟩ := hright (bK ⟨0, h0lt⟩).1 (bK ⟨0, h0lt⟩).2
      obtain ⟨t₂, ht₂⟩ := hright (bK ⟨1, h1lt⟩).1 (bK ⟨1, h1lt⟩).2
      have ht_li : LinearIndependent F ![t₁, t₂] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hMsum : c 0 • (bK ⟨0, h0lt⟩).1 + c 1 • (bK ⟨1, h1lt⟩).1 = 0 := by
          rw [ht₁, ht₂]
          ext i j
          have hci := congrFun hc i
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec,
            Matrix.zero_apply]
          calc
            c 0 * (t₁ i * ab j) + c 1 * (t₂ i * ab j) = (c 0 * t₁ i + c 1 * t₂ i) * ab j := by ring
            _ = 0 := by rw [hci, zero_mul]
        have hlin : (c 0 • bK ⟨0, h0lt⟩ + c 1 • bK ⟨1, h1lt⟩ : Kmat) = 0 := Subtype.ext hMsum
        have hne01 : (⟨0, h0lt⟩ : Fin (finrank F Kmat)) ≠ ⟨1, h1lt⟩ := by
          intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
        have h0 := Fintype.linearIndependent_iff.mp bK.linearIndependent
          (fun idx => if idx = ⟨0, h0lt⟩ then c 0 else if idx = ⟨1, h1lt⟩ then c 1 else 0) (by
            have hsub : (∑ idx : Fin (finrank F Kmat),
                (if idx = ⟨0, h0lt⟩ then c 0 else if idx = ⟨1, h1lt⟩ then c 1 else 0) • bK idx) =
                c 0 • bK ⟨0, h0lt⟩ + c 1 • bK ⟨1, h1lt⟩ := by
              rw [← Finset.sum_subset (s₁ := {⟨0, h0lt⟩, ⟨1, h1lt⟩}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hne01]; simp [hne01.symm]
              · intro idx _ hnot
                have ha : idx ≠ ⟨0, h0lt⟩ := fun h => hnot (by simp [h])
                have hb : idx ≠ ⟨1, h1lt⟩ := fun h => hnot (by simp [h])
                simp [ha, hb]
            rw [hsub]; exact hlin)
        intro k; fin_cases k
        · simpa using h0 ⟨0, h0lt⟩
        · simpa [hne01.symm] using h0 ⟨1, h1lt⟩
      have hcomb_kill : ∀ t : Fin 3 → F, Matrix.vecMulVec t ab ∈ Kmat →
          (ab 0 • A0 + ab 1 • A1) * crossMat t = 0 := by
        intro t htK
        obtain ⟨kl, hkl, heq⟩ := htK
        have hkl_eq : kl = (ab 0 • t, ab 1 • t) := by
          apply to32.injective
          change to32 kl = to32 (ab 0 • t, ab 1 • t)
          change to32 kl = Matrix.vecMulVec t ab at heq
          rw [heq]
          ext i j; fin_cases j
          · change (Matrix.vecMulVec t ab) i 0 = (ab 0 • t) i
            simp [Matrix.vecMulVec_apply, mul_comm]
          · change (Matrix.vecMulVec t ab) i 1 = (ab 1 • t) i
            simp [Matrix.vecMulVec_apply, mul_comm]
        rw [hkl_eq] at hkl
        have h : A0 * crossMat (ab 0 • t) + A1 * crossMat (ab 1 • t) = 0 := hkl
        rw [crossMat_smul, crossMat_smul, Matrix.mul_smul, Matrix.mul_smul,
          ← Matrix.smul_mul, ← Matrix.smul_mul, ← add_mul] at h
        exact h
      have hk1 := hcomb_kill t₁ (ht₁ ▸ (bK ⟨0, h0lt⟩).2)
      have hk2 := hcomb_kill t₂ (ht₂ ▸ (bK ⟨1, h1lt⟩).2)
      have hcomb_zero : ab 0 • A0 + ab 1 • A1 = 0 := by
        let M := ab 0 • A0 + ab 1 • A1
        have htop := sup_range_crossMat_eq_top ht_li
        have hker : LinearMap.ker M.mulVecLin = ⊤ := by
          rw [eq_top_iff, ← htop]
          apply sup_le
          · rintro _ ⟨u, rfl⟩
            rw [LinearMap.mem_ker]
            change (ab 0 • A0 + ab 1 • A1).mulVec ((crossMat t₁).mulVec u) = 0
            rw [Matrix.mulVec_mulVec, hk1, Matrix.zero_mulVec]
          · rintro _ ⟨u, rfl⟩
            rw [LinearMap.mem_ker]
            change (ab 0 • A0 + ab 1 • A1).mulVec ((crossMat t₂).mulVec u) = 0
            rw [Matrix.mulVec_mulVec, hk2, Matrix.zero_mulVec]
        ext i j
        have hm : Pi.single j (1 : F) ∈ LinearMap.ker M.mulVecLin := by rw [hker]; trivial
        have hi := congrFun hm i
        simpa [M, Matrix.mulVec, dotProduct, Pi.single_apply] using hi
      -- Extract `Lv` and `fv` from `ab 0 • A0 + ab 1 • A1 = 0` with `ab ≠ 0`.
      by_cases ha0 : ab 0 ≠ 0
      · refine ⟨A1, ![(ab 0)⁻¹ * ab 1, 1], ?_, ?_, ?_⟩
        · intro u hu
          have hA0u : A0.mulVec u = 0 := by
            have h0 : A0 = ((ab 0)⁻¹ * ab 1) • A1 := by
              have h1 : ab 0 • A0 = ab 1 • A1 := by
                ext i j
                have hij : ab 0 * A0 i j + ab 1 * A1 i j = 0 := congrFun (congrFun hcomb_zero i) j
                simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left hij
              calc
                A0 = (ab 0)⁻¹ • (ab 0 • A0) := by rw [inv_smul_smul₀ ha0]
                _ = (ab 0)⁻¹ • (ab 1 • A1) := by rw [h1]
                _ = ((ab 0)⁻¹ * ab 1) • A1 := by rw [smul_smul]
            rw [h0, Matrix.smul_mulVec, hu, smul_zero]
          exact hcommon_ker u hA0u hu
        · intro h0; exact (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h0 1)
        · intro u i j
          rw [← hcolMat_mulVec]
          fin_cases j
          · have h0 : A0 = ((ab 0)⁻¹ * ab 1) • A1 := by
              have h1 : ab 0 • A0 = ab 1 • A1 := by
                ext a b
                have hij : ab 0 * A0 a b + ab 1 * A1 a b = 0 := congrFun (congrFun hcomb_zero a) b
                simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left hij
              calc
                A0 = (ab 0)⁻¹ • (ab 0 • A0) := by rw [inv_smul_smul₀ ha0]
                _ = (ab 0)⁻¹ • (ab 1 • A1) := by rw [h1]
                _ = ((ab 0)⁻¹ * ab 1) • A1 := by rw [smul_smul]
            change A0.mulVec u i = A1.mulVec u i * ((ab 0)⁻¹ * ab 1)
            rw [h0, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]
          · simp [A1]
      · push Not at ha0
        have ha1 : ab 1 ≠ 0 := by
          intro h1; apply hab; funext j; fin_cases j <;> [exact ha0; exact h1]
        have hA1_zero : A1 = 0 := by
          rw [ha0, zero_smul, zero_add] at hcomb_zero
          exact (smul_eq_zero.mp hcomb_zero).resolve_left ha1
        refine ⟨A0, ![1, 0], ?_, ?_, ?_⟩
        · intro u hu
          exact hcommon_ker u hu (by rw [hA1_zero, Matrix.zero_mulVec])
        · intro h0; exact (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h0 0)
        · intro u i j
          rw [← hcolMat_mulVec]
          fin_cases j
          · simp [A0]
          · change A1.mulVec u i = A0.mulVec u i * 0
            rw [hA1_zero, Matrix.zero_mulVec, Pi.zero_apply, mul_zero]
  -- 2. Take a basis `v₁, v₂` of `Z` (`z = 2`), extract `(L₁, f₁)` and `(L₂, f₂)`.
  let bZ := Module.finBasisOfFinrankEq F (D.Zsub S.masks) hz2
  let v₁ := bZ 0
  let v₂ := bZ 1
  obtain ⟨L₁, f₁, hL₁, hf₁, hB₁⟩ := hprop_v v₁ (bZ.ne_zero 0)
  obtain ⟨L₂, f₂, hL₂, hf₂, hB₂⟩ := hprop_v v₂ (bZ.ne_zero 1)
  -- 3. `f₁, f₂` must be linearly independent (else `M Z` sits in a 3-dim space, contradicting `dim M Z ≥ 4`).
  have hf_li : LinearIndependent F ![f₁, f₂] := by
    by_contra hnot
    -- Express `f₂ = c • f₁`.
    rw [Fintype.linearIndependent_iff] at hnot; push Not at hnot
    obtain ⟨g, hg_sum, k₀, hk₀⟩ := hnot
    have hsum' : g 0 • f₁ + g 1 • f₂ = 0 := by simpa [Fin.sum_univ_two] using hg_sum
    have hg1 : g 1 ≠ 0 := by
      intro h1; rw [h1, zero_smul, add_zero] at hsum'
      have h0 := (smul_eq_zero.mp hsum').resolve_right hf₁
      fin_cases k₀ <;> [exact hk₀ h0; exact hk₀ h1]
    have hf2_eq : f₂ = ((g 1)⁻¹ * g 0) • f₁ := by
      have h1 : g 1 • f₂ = g 0 • f₁ := by
        funext j; have := congrFun hsum' j
        simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right this
      calc
        f₂ = (g 1)⁻¹ • (g 1 • f₂) := by rw [inv_smul_smul₀ hg1]
        _ = (g 1)⁻¹ • (g 0 • f₁) := by rw [h1]
        _ = ((g 1)⁻¹ * g 0) • f₁ := by rw [smul_smul]
    -- Every `B_v(u)` for `v ∈ Z, u ∈ F³` lies in `{ x ⊗ f₁ | x : Fin 3 → F }` (dim ≤ 3)!
    have hZne : D.Zsub S.masks ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hz2; omega
    have hMZ_ge4 : 4 ≤ finrank F (D.mulM S.masks (D.Zsub S.masks)) := by
      have h := (D.binary_injective_Z_growth S.masks rfl S.concB S.free).1 hZne
      omega
    -- Map `M Z` injectively into `Fin 3 → F` via `β⁻¹` then `BMatLin`, picking `j₀` with `f₁ j₀ ≠ 0`.
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 2, f₁ j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hf₁ (funext hall)
    have hMZ_leJ : D.mulM S.masks (D.Zsub S.masks) ≤ D.Jsub S.masks :=
      D.mulM_conductor_le S.masks _
    -- Every `BMatLin x` for `β(x) ∈ M Z` has `M i j = (f₁ j₀)⁻¹ * f₁ j * M i j₀`.
    have hrow_prop : ∀ y ∈ D.mulM S.masks (D.Zsub S.masks), ∀ x : commonKer T S.masks,
        D.betaLin x.1 = y →
        ∀ i j, S.BMatLin x i j = ((f₁ j₀)⁻¹ * f₁ j) * S.BMatLin x i j₀ := by
      intro y hy
      have hspan : D.mulM S.masks (D.Zsub S.masks) ≤
          Submodule.span F { z | ∃ (v : D.Zsub S.masks) (k : Fin 3), z = D.wordM (S.masks k) * v.1 } := by
        apply iSup_le; intro k; rintro _ ⟨v, hv, rfl⟩
        exact Submodule.subset_span ⟨⟨v, hv⟩, k, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ (hspan hy)
      · rintro _ ⟨v, k, rfl⟩ x hx i j
        have hx_eq : x = S.yOf D v (Pi.single k 1) := Subtype.ext (D.betaLin_injective S.concB (by
          rw [hx, S.betaLin_yOf, S.mWord_single]))
        rw [hx_eq]
        change S.Bv D v (Pi.single k 1) i j = ((f₁ j₀)⁻¹ * f₁ j) * S.Bv D v (Pi.single k 1) i j₀
        have hv_eq : v = bZ.repr v 0 • v₁ + bZ.repr v 1 • v₂ := by
          have h := (bZ.sum_repr v).symm
          rw [Fin.sum_univ_two] at h
          exact h
        rw [hv_eq, S.Bv_add_left, S.Bv_smul_left, S.Bv_smul_left]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hB₁, hB₂, hf2_eq,
          Pi.smul_apply]
        have hmul : (f₁ j₀)⁻¹ * f₁ j₀ = 1 := inv_mul_cancel₀ hj₀
        calc
          bZ.repr v 0 * (L₁.mulVec (Pi.single k 1) i * f₁ j) +
              bZ.repr v 1 * (L₂.mulVec (Pi.single k 1) i * ((g 1)⁻¹ * g 0 * f₁ j))
              = ((f₁ j₀)⁻¹ * f₁ j₀) * (bZ.repr v 0 * (L₁.mulVec (Pi.single k 1) i * f₁ j) +
                bZ.repr v 1 * (L₂.mulVec (Pi.single k 1) i * ((g 1)⁻¹ * g 0 * f₁ j))) := by
                rw [hmul, one_mul]
          _ = (f₁ j₀)⁻¹ * f₁ j * (bZ.repr v 0 * (L₁.mulVec (Pi.single k 1) i * f₁ j₀) +
                bZ.repr v 1 * (L₂.mulVec (Pi.single k 1) i * ((g 1)⁻¹ * g 0 * f₁ j₀))) := by
                ring
      · intro x hx i j
        have hx0 : x = 0 := Subtype.ext (D.betaLin_injective S.concB (by
          change D.betaLin x.1 = D.betaLin 0; rw [hx, map_zero]))
        simp [hx0]
      · intro z₁ z₂ hz₁ hz₂ ih₁ ih₂ x hx i j
        have hz_le : Submodule.span F { z | ∃ (v : D.Zsub S.masks) (k : Fin 3),
            z = D.wordM (S.masks k) * v.1 } ≤ D.Jsub S.masks := by
          rw [Submodule.span_le]; rintro _ ⟨v, k, rfl⟩; exact (D.mem_conductor S.masks).mp v.2 k
        obtain ⟨x₁, hx₁Y, hx₁⟩ := hz_le hz₁
        obtain ⟨x₂, hx₂Y, hx₂⟩ := hz_le hz₂
        have hx_eq : x = ⟨x₁, hx₁Y⟩ + ⟨x₂, hx₂Y⟩ := Subtype.ext (D.betaLin_injective S.concB (by
          change D.betaLin x.1 = D.betaLin (x₁ + x₂); rw [map_add, hx₁, hx₂, hx]))
        rw [hx_eq, map_add, Matrix.add_apply, Matrix.add_apply,
          ih₁ ⟨x₁, hx₁Y⟩ hx₁ i j, ih₂ ⟨x₂, hx₂Y⟩ hx₂ i j, mul_add]
      · intro c z₁ hz₁ ih₁ x hx i j
        have hz_le : Submodule.span F { z | ∃ (v : D.Zsub S.masks) (k : Fin 3),
            z = D.wordM (S.masks k) * v.1 } ≤ D.Jsub S.masks := by
          rw [Submodule.span_le]; rintro _ ⟨v, k, rfl⟩; exact (D.mem_conductor S.masks).mp v.2 k
        obtain ⟨x₁, hx₁Y, hx₁⟩ := hz_le hz₁
        have hx_eq : x = c • ⟨x₁, hx₁Y⟩ := Subtype.ext (D.betaLin_injective S.concB (by
          change D.betaLin x.1 = D.betaLin (c • x₁); rw [map_smul, hx₁, hx]))
        rw [hx_eq, map_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
          ih₁ ⟨x₁, hx₁Y⟩ hx₁ i j]; ring
    -- Build injection `M Z →ₗ[F] (Fin 3 → F)` taking column `j₀` of `BMatLin (β⁻¹ y)`.
    let proj : D.mulM S.masks (D.Zsub S.masks) →ₗ[F] (Fin 3 → F) :=
      { toFun := fun y i =>
          S.BMatLin ⟨Classical.choose (hMZ_leJ y.2), (Classical.choose_spec (hMZ_leJ y.2)).1⟩ i j₀
        map_add' := fun y₁ y₂ => by
          let x₁ : commonKer T S.masks := ⟨Classical.choose (hMZ_leJ y₁.2), (Classical.choose_spec (hMZ_leJ y₁.2)).1⟩
          let x₂ : commonKer T S.masks := ⟨Classical.choose (hMZ_leJ y₂.2), (Classical.choose_spec (hMZ_leJ y₂.2)).1⟩
          let x₁₂ : commonKer T S.masks := ⟨Classical.choose (hMZ_leJ (y₁ + y₂).2), (Classical.choose_spec (hMZ_leJ (y₁ + y₂).2)).1⟩
          have heq : x₁₂ = x₁ + x₂ := Subtype.ext (D.betaLin_injective S.concB (by
            have h1 := (Classical.choose_spec (hMZ_leJ y₁.2)).2
            have h2 := (Classical.choose_spec (hMZ_leJ y₂.2)).2
            have h12 := (Classical.choose_spec (hMZ_leJ (y₁ + y₂).2)).2
            change D.betaLin x₁₂.1 = D.betaLin (x₁.1 + x₂.1)
            rw [map_add, h1, h2, h12]; rfl))
          funext i
          change S.BMatLin x₁₂ i j₀ = S.BMatLin x₁ i j₀ + S.BMatLin x₂ i j₀
          rw [heq, map_add]; rfl
        map_smul' := fun c y => by
          let x₁ : commonKer T S.masks := ⟨Classical.choose (hMZ_leJ y.2), (Classical.choose_spec (hMZ_leJ y.2)).1⟩
          let xc : commonKer T S.masks := ⟨Classical.choose (hMZ_leJ (c • y).2), (Classical.choose_spec (hMZ_leJ (c • y).2)).1⟩
          have heq : xc = c • x₁ := Subtype.ext (D.betaLin_injective S.concB (by
            have h1 := (Classical.choose_spec (hMZ_leJ y.2)).2
            have hc := (Classical.choose_spec (hMZ_leJ (c • y).2)).2
            change D.betaLin xc.1 = D.betaLin (c • x₁.1)
            rw [map_smul, h1, hc]; rfl))
          funext i
          change S.BMatLin xc i j₀ = c * S.BMatLin x₁ i j₀
          rw [heq, map_smul]; rfl }
    have hproj_inj : Function.Injective proj := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      let x : commonKer T S.masks :=
        ⟨Classical.choose (hMZ_leJ y.2), (Classical.choose_spec (hMZ_leJ y.2)).1⟩
      have hx_beta : D.betaLin x.1 = y.1 := (Classical.choose_spec (hMZ_leJ y.2)).2
      have hB0 : S.BMatLin x = 0 := by
        ext i j
        have hcol0 : S.BMatLin x i j₀ = 0 := congrFun hy i
        rw [hrow_prop y.1 y.2 x hx_beta i j, hcol0, mul_zero]; rfl
      have hx0 : x = 0 := S.BMatLin_bijective.1 (by rw [map_zero]; exact hB0)
      apply Subtype.ext; rw [← hx_beta]; change D.betaLin x.1 = 0; rw [hx0]; simp
    have hle := LinearMap.finrank_le_finrank_of_injective hproj_inj
    rw [Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at hle
    omega
  -- 4. Build `2 × 2` column change `P` sending `f₁ ↦ (1, 0)` and `f₂ ↦ (0, 1)`; apply `pair_obstruction_cols`!
  let detF : F := f₁ 0 * f₂ 1 + f₁ 1 * f₂ 0
  have hdet_ne : detF ≠ 0 := by
    intro h0
    have hlin : f₂ 1 • f₁ + f₁ 1 • f₂ = 0 := by
      funext j; fin_cases j
      · change f₂ 1 * f₁ 0 + f₁ 1 * f₂ 0 = 0; rw [mul_comm (f₂ 1) (f₁ 0)]; exact h0
      · change f₂ 1 * f₁ 1 + f₁ 1 * f₂ 1 = 0
        rw [mul_comm (f₂ 1) (f₁ 1)]; exact CharTwo.add_self_eq_zero _
    have hc1 := Fintype.linearIndependent_iff.mp hf_li ![f₂ 1, f₁ 1]
      (by simpa [Fin.sum_univ_two] using hlin)
    have hf1_1 : f₁ 1 = 0 := hc1 1
    have hf2_1 : f₂ 1 = 0 := hc1 0
    have hlin0 : f₂ 0 • f₁ + f₁ 0 • f₂ = 0 := by
      funext j; fin_cases j
      · change f₂ 0 * f₁ 0 + f₁ 0 * f₂ 0 = 0
        rw [mul_comm (f₂ 0) (f₁ 0)]; exact CharTwo.add_self_eq_zero _
      · change f₂ 0 * f₁ 1 + f₁ 0 * f₂ 1 = 0; simp [hf1_1, hf2_1]
    have hc0 := Fintype.linearIndependent_iff.mp hf_li ![f₂ 0, f₁ 0]
      (by simpa [Fin.sum_univ_two] using hlin0)
    exact hf₁ (funext fun j => by fin_cases j <;> [exact hc0 1; exact hf1_1])
  let P : Matrix (Fin 2) (Fin 2) F := fun i j =>
    match i.val, j.val with
    | 0, 0 => f₂ 1
    | 0, 1 => f₁ 1
    | 1, 0 => f₂ 0
    | _, _ => f₁ 0
  have hB1P : ∀ u i j, (S.Bv D v₁ u * P) i j = if j = 0 then L₁.mulVec u i * detF else 0 := by
    intro u i j
    fin_cases j
    · change (S.Bv D v₁ u * P) i 0 = L₁.mulVec u i * detF
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [hB₁, P, detF, Fin.val_zero, Fin.val_one]; ring
    · change (S.Bv D v₁ u * P) i 1 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [hB₁, P, Fin.val_zero, Fin.val_one]
      have hre : L₁.mulVec u i * f₁ 0 * f₁ 1 + L₁.mulVec u i * f₁ 1 * f₁ 0 =
          L₁.mulVec u i * (f₁ 0 * f₁ 1) + L₁.mulVec u i * (f₁ 0 * f₁ 1) := by ring
      rw [hre]; exact CharTwo.add_self_eq_zero _
  have hB2P : ∀ u i, (S.Bv D v₂ u * P) i 1 = L₂.mulVec u i * detF := by
    intro u i
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [hB₂, P, detF, Fin.val_zero, Fin.val_one]; ring
  exact S.pair_obstruction_cols D hs v₁ v₂ P
    (fun u => ⟨by simp [hB1P], by simp [hB1P], by simp [hB1P]⟩)
    (fun u hu => hL₁ u (funext fun i => (mul_eq_zero.mp (by simpa [hB1P] using hu i)).resolve_right hdet_ne))
    (fun u hu => hL₂ u (funext fun i => (mul_eq_zero.mp (by simpa [hB2P] using hu i)).resolve_right hdet_ne))

/-- **C1 Dimension Conclusion**: under C1 premises, any decomposition of length `≤ r` satisfies
    `3 ≤ d`, `e ≤ d + 1`, and `z ≤ 2` (with `z = 2 → e ≤ 4`). -/
theorem c1_dim_conclusion (hs : D.s.card ≤ r) :
    3 ≤ finrank F (D.Dsub S.masks) ∧
    finrank F (D.Esub S.masks) ≤ finrank F (D.Dsub S.masks) + 1 ∧
    finrank F (D.Zsub S.masks) ≤ 2 := by
  have hbasic := D.basic_dim_bounds S.masks rfl S.concB S.concC
  have h3 := D.three_mask_dim_bound S.masks rfl S.concB S.concC
  have hz_le4 : finrank F (D.Zsub S.masks) ≤ 4 := by
    have h := (D.binary_injective_Z_growth S.masks rfl S.concB S.free).2
    rw [S.hy] at h; exact h
  have htr := (D.transfer_dim_bound S.masks S.concC S.tr).trans hs
  have hr1 := S.hr1
  have hr2 := S.hr2
  have hy := S.hy
  have he_le5 : finrank F (D.Esub S.masks) ≤ 5 := by omega
  have hdz_ge5 : 5 ≤ finrank F (D.Dsub S.masks) + finrank F (D.Zsub S.masks) := by omega
  have hd_ge1 : 1 ≤ finrank F (D.Dsub S.masks) := by omega
  have he_ge1 : 1 ≤ finrank F (D.Esub S.masks) := by omega
  -- Exclude `z ≥ 3` by Steps 1, 2, 3.
  have hz_le2 : finrank F (D.Zsub S.masks) ≤ 2 := by
    by_contra hgt
    have hz3 : 3 ≤ finrank F (D.Zsub S.masks) := by omega
    have ⟨hr1_sing, hno_mix⟩ := S.c1_step1 D hz3
    by_cases hall_inv : ∀ M ∈ S.Emat D, M ≠ 0 → ∀ u : Fin 3 → F, Matrix.vecMul u M = 0 → u = 0
    · exact S.c1_step3 D hs hd_ge1 hall_inv
    · push Not at hall_inv
      obtain ⟨M₀, hM₀E, hM₀_ne, u₀, hu₀M, hu₀_ne⟩ := hall_inv
      -- Every nonzero `M ∈ Emat` must be singular (by `hno_mix`), hence has rank 1!
      have hall_r1 : ∀ M ∈ S.Emat D, M ≠ 0 → M.rank = 1 := by
        intro M hME hMne
        have hsing : ∃ u : Fin 3 → F, u ≠ 0 ∧ Matrix.vecMul u M = 0 := by
          by_contra hns
          push Not at hns
          exact hu₀_ne (hno_mix M hME (fun u hu => by
            by_contra hune; exact hns u hune hu) M₀ hM₀E hM₀_ne u₀ hu₀M)
        exact hr1_sing M hME hMne hsing
      exact S.c1_step2 D hs hz3 he_ge1 hall_r1
  -- Exclude `z = 2 ∧ e = 5` by Step 4.
  have hz2_e4 : finrank F (D.Zsub S.masks) = 2 → finrank F (D.Esub S.masks) ≤ 4 := by
    intro hz2
    by_contra hgt
    have he5 : finrank F (D.Esub S.masks) = 5 := by omega
    exact S.c1_step4 D hs hz2 he5
  omega

end WithDecomp
end C1Setup
end PartC1

/-! #### 5.2: Part C2 — Finite Support Premises, Two-Space Capacity Lemma, and Rectangle Hamming Bound -/

section PartC2

/-- Point occupancy certificate (`t_G ≤ 3`, `δ_G ≤ 1`, `t_G = 3 → δ_G = 1`) via Rule B's
    coupled substitution bounds. -/
structure PointCapCert {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (r : ℕ) (G : Submodule K (Vec A)) where
  gc : GroupCap T r G
  hcap : ∀ δ t, gc.feasible δ t → t ≤ 3 ∧ δ ≤ 1 ∧ (t = 3 → δ = 1)

lemma PointCapCert.apply {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} {r : ℕ} {G : Submodule K (Vec A)}
    (cert : PointCapCert T r G) (hC : ConciseC T)
    (s : Finset ℕ) (p : ℕ → Product A B C) (hs : s.card ≤ r) (hT : T = expand s p) :
    let S_G := s.filter fun i => (p i).x ∈ G
    let W_G := supportedTests s p S_G
    S_G.card ≤ 3 ∧ finrank K W_G ≤ 1 ∧ (S_G.card = 3 → finrank K W_G = 1) := by
  intro S_G W_G
  have hcb := coupled_substitution_bounds hC s p hT G cert.gc.L_G cert.gc.hL
  have hfeas : cert.gc.feasible (finrank K W_G) S_G.card := by
    refine ⟨Submodule.finrank_mono hcb.1, ?_, ?_⟩
    · exact (cert.gc.hb _ _ hcb.1 rfl).trans hcb.2.1
    · have hup : S_G.card + cert.gc.L_G + finrank K (Hsub T G) ≤ s.card + finrank K W_G := hcb.2.2
      omega
  exact cert.hcap _ _ hfeas

/-- Three-subspace length lower bound certificate for C2's Two-Space Capacity Lemma:
    any of the three elementary binary tests guarantees `bound ≤ S'.card` whenever
    `U ≤ supportedTests s p S'`. -/
inductive ThreeSubspaceCert {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (U : Submodule K (Vec C)) (bound : ℕ) : Prop where
  | jointAB (h : bound ≤ max (finrank K (jointA T U)) (finrank K (jointB T U))) :
      ThreeSubspaceCert T U bound
  | halfSum (u v : Vec C) (hu : u ∈ U) (hv : v ∈ U)
      (h : 2 * bound ≤ finrank K (outColSpan T u) + finrank K (outColSpan T v) +
        finrank K (outColSpan T (u + v)) + 1) :
      ThreeSubspaceCert T U bound
  | diffAB (V : Submodule K (Vec C)) (hVU : V ≤ U)
      (h : bound + finrank K (jointA T V) ≤ finrank K (jointA T U) + finrank K (jointB T V)) :
      ThreeSubspaceCert T U bound
  | diffBA (V : Submodule K (Vec C)) (hVU : V ≤ U)
      (h : bound + finrank K (jointB T V) ≤ finrank K (jointB T U) + finrank K (jointA T V)) :
      ThreeSubspaceCert T U bound

/-- Helper for `diffAB`: if `V ≤ U ≤ supportedTests s p S'`, then
    `dim(jointA U) + dim(jointB V) ≤ |S'| + dim(jointA V)`. -/
lemma diffAB_support_bound {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} (s : Finset ℕ) (p : ℕ → Product A B C) (hT : T = expand s p)
    (S' : Finset ℕ) (hS' : S' ⊆ s)
    (U V : Submodule K (Vec C)) (hVU : V ≤ U) (hU : U ≤ supportedTests s p S') :
    finrank K (jointA T U) + finrank K (jointB T V) ≤
      S'.card + finrank K (jointA T V) := by
  have hout_eq : ∀ h ∈ U, ∀ a b,
      outMat T h a b = ∑ i ∈ S', dot h (p i).z * (p i).x a * (p i).y b := by
    intro h hh a b
    rw [hT]
    simp only [outMat, expand, mul_sum]
    rw [sum_comm]
    have hterm : ∀ i, (∑ c : C, h c * ((p i).x a * (p i).y b * (p i).z c)) =
        dot h (p i).z * (p i).x a * (p i).y b := by
      intro i; simp only [dot, sum_mul]; apply sum_congr rfl; intro c _; ring
    simp_rw [hterm]
    symm
    apply Finset.sum_subset hS'
    intro i hi hnot
    have h0 : dot h (p i).z = 0 := hU hh i (Finset.mem_sdiff.mpr ⟨hi, hnot⟩)
    simp [h0]
  have hAU_le : jointA T U ≤ familySpan S' (fun i => (p i).x) := by
    apply iSup₂_le; intro h hh
    rw [outColSpan, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    have hcol : (fun a => outMat T h a b) =
        ∑ i ∈ S', (dot h (p i).z * (p i).y b) • (p i).x := by
      funext a; rw [hout_eq h hh a b]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply sum_congr rfl; intro i _; ring
    change (fun a => outMat T h a b) ∈ familySpan S' (fun i => (p i).x)
    rw [hcol]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hi))
  -- Quotient by `AV := jointA T V` and choose a basis subset `I ⊆ S'` of `(familySpan S').map q`.
  let AV : Submodule K (Vec A) := jointA T V
  let q : Vec A →ₗ[K] (Vec A ⧸ AV) := AV.mkQ
  have hAV_le_AU : AV ≤ jointA T U := iSup₂_le fun h hh => le_iSup₂_of_le h (hVU hh) le_rfl
  -- Dimension of `(jointA T U).map q` equals `dim(jointA U) - dim(jointA V)`.
  have hqAU_dim : finrank K ((jointA T U).map q) + finrank K AV = finrank K (jointA T U) := by
    have hrn := (q.domRestrict (jointA T U)).finrank_range_add_finrank_ker
    have hrg : LinearMap.range (q.domRestrict (jointA T U)) = (jointA T U).map q := by
      ext y; simp [Submodule.mem_map]
    have hker : finrank K (LinearMap.ker (q.domRestrict (jointA T U))) = finrank K AV := by
      let e : AV ≃ₗ[K] LinearMap.ker (q.domRestrict (jointA T U)) :=
        { toFun := fun v => ⟨⟨v.1, hAV_le_AU v.2⟩, by
            rw [LinearMap.mem_ker]; exact (Submodule.Quotient.mk_eq_zero AV).mpr v.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun v => ⟨v.1.1, (Submodule.Quotient.mk_eq_zero AV).mp v.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq.symm
    rw [hrg, hker] at hrn
    exact hrn
  -- Pick a subset `I ⊆ S'` whose images under `q ∘ (p ·).x` form a basis of `(familySpan S').map q`.
  obtain ⟨Iset, hI_sub, hI_span, hI_li⟩ :=
    exists_linearIndependent K (Set.range fun i : ↥S' => q (p i.1).x)
  let pick : ↥Iset → ↥S' := fun m => Classical.choose (hI_sub m.2)
  have hpick_spec : ∀ m : ↥Iset, q (p (pick m).1).x = m.1 := fun m => Classical.choose_spec (hI_sub m.2)
  have hpick_inj : Function.Injective (fun m : ↥Iset => (pick m).1) := by
    intro m₁ m₂ heq
    have heq' : (pick m₁).1 = (pick m₂).1 := heq
    exact Subtype.ext (by rw [← hpick_spec m₁, ← hpick_spec m₂, heq'])
  have hI_fin : Iset.Finite := Set.Finite.subset (Set.finite_range _) hI_sub
  let _ : Fintype ↥Iset := hI_fin.fintype
  let I : Finset ℕ := Finset.univ.image fun m : ↥Iset => (pick m).1
  have hI_sub_S' : I ⊆ S' := by
    intro n hn; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hn; exact (pick m).2
  have hI_card : I.card = Fintype.card ↥Iset := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ]
  have hspan_qS' : Submodule.span K Iset = (familySpan S' (fun i => (p i).x)).map q := by
    rw [hI_span, familySpan, Submodule.map_span]
    congr 1; ext y
    simp only [Set.mem_range, Subtype.exists, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨(p i).x, ⟨i, hi, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
  have hI_ge : finrank K ((jointA T U).map q) ≤ I.card := by
    have hcard_eq : finrank K ((familySpan S' (fun i => (p i).x)).map q) = Fintype.card ↥Iset := by
      have h2 := finrank_span_eq_card hI_li
      rw [Subtype.range_coe, hspan_qS'] at h2
      exact h2
    rw [hI_card, ← hcard_eq]
    exact Submodule.finrank_mono (Submodule.map_mono hAU_le)
  -- `W_I := familySpan I (fun i => (p i).x)` is disjoint from `AV`!
  let WI : Submodule K (Vec A) := familySpan I (fun i => (p i).x)
  have hdisj : Disjoint WI AV := by
    rw [Submodule.disjoint_def]
    intro x hxW hxAV
    have hx_span : x ∈ Submodule.span K (Set.range fun m : ↥Iset => (p (pick m).1).x) := by
      have hrg : Set.range (fun m : ↥Iset => (p (pick m).1).x) = (fun i => (p i).x) '' (I : Set ℕ) := by
        ext y; simp [I]
      rwa [hrg]
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
    obtain ⟨c, rfl⟩ := hx_span
    have hq0 : ∑ m : ↥Iset, c m • m.1 = 0 := by
      have h1 : q (∑ m : ↥Iset, c m • (p (pick m).1).x) = 0 :=
        (Submodule.Quotient.mk_eq_zero AV).mpr hxAV
      rw [map_sum] at h1
      simp_rw [map_smul, hpick_spec] at h1
      exact h1
    have hc0 : ∀ m : ↥Iset, c m = 0 := Fintype.linearIndependent_iff.mp hI_li c hq0
    simp [hc0]
  -- For every `a₀ : A`, build `w : Vec A` with `dot w x = x a₀` on `AV` and `dot w y = 0` on `WI`.
  obtain ⟨Comp, hComp⟩ := Submodule.exists_isCompl (AV ⊔ WI)
  have h_dual : ∀ a₀ : A, ∃ w : Vec A,
      (∀ x ∈ AV, dot w x = x a₀) ∧ (∀ y ∈ WI, dot w y = 0) := by
    intro a₀
    -- Define `φ : Vec A →ₗ[K] K` via projection onto `AV ⊔ WI` then projection onto `AV` along `WI`.
    have hproj1 : ∀ z : Vec A, ∃! p : ↥(AV ⊔ WI) × ↥Comp, p.1.1 + p.2.1 = z := by
      intro z
      have htop : (AV ⊔ WI) ⊔ Comp = ⊤ := hComp.sup_eq_top
      have hz : z ∈ (AV ⊔ WI) ⊔ Comp := by rw [htop]; trivial
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hz
      refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv, ?_⟩
      rintro ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ huv'
      have hsub : u - u' = v' - v := by
        have h : u + v = u' + v' := huv.trans huv'.symm
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm v' u', ← h, add_comm])
      have hmem : u - u' ∈ (AV ⊔ WI) ⊓ Comp :=
        ⟨(AV ⊔ WI).sub_mem hu hu', hsub ▸ Comp.sub_mem hv' hv⟩
      rw [hComp.inf_eq_bot, Submodule.mem_bot] at hmem
      have hu_eq : u' = u := (sub_eq_zero.mp hmem).symm
      have hv_eq : v' = v := sub_eq_zero.mp (hsub ▸ hmem)
      exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext hv_eq)
    have hproj2 : ∀ z : ↥(AV ⊔ WI), ∃! p : AV × WI, p.1.1 + p.2.1 = z.1 := by
      intro z
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp z.2
      refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv, ?_⟩
      rintro ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ huv'
      have hsub : v - v' = u' - u := by
        have h : u + v = u' + v' := huv.trans huv'.symm
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm v u, h, add_comm])
      have hmem : v - v' ∈ WI ⊓ AV := ⟨WI.sub_mem hv hv', hsub ▸ AV.sub_mem hu' hu⟩
      rw [hdisj.eq_bot, Submodule.mem_bot] at hmem
      have hv_eq : v' = v := (sub_eq_zero.mp hmem).symm
      have hu_eq : u' = u := sub_eq_zero.mp (hsub ▸ hmem)
      exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext hv_eq)
    let piAV : Vec A →ₗ[K] Vec A :=
      { toFun := fun z => (Classical.choose (hproj2 (Classical.choose (hproj1 z)).1)).1.1
        map_add' := fun z₁ z₂ => by
          let p1 := Classical.choose (hproj1 z₁)
          let p2 := Classical.choose (hproj1 z₂)
          let q1 := Classical.choose (hproj2 p1.1)
          let q2 := Classical.choose (hproj2 p2.1)
          have hp1 := (Classical.choose_spec (hproj1 z₁)).1
          have hp2 := (Classical.choose_spec (hproj1 z₂)).1
          have hq1 := (Classical.choose_spec (hproj2 p1.1)).1
          have hq2 := (Classical.choose_spec (hproj2 p2.1)).1
          have hp12 : Classical.choose (hproj1 (z₁ + z₂)) = (p1.1 + p2.1, p1.2 + p2.2) := by
            have hu := (Classical.choose_spec (hproj1 (z₁ + z₂))).2
            have ha := hu (Classical.choose (hproj1 (z₁ + z₂))) (Classical.choose_spec (hproj1 (z₁ + z₂))).1
            have hb := hu (p1.1 + p2.1, p1.2 + p2.2) (by
              change (p1.1.1 + p2.1.1) + (p1.2.1 + p2.2.1) = z₁ + z₂
              rw [← hp1, ← hp2]; abel)
            exact ha.trans hb.symm
          have hq12 : Classical.choose (hproj2 (Classical.choose (hproj1 (z₁ + z₂))).1) =
              (q1.1 + q2.1, q1.2 + q2.2) := by
            have hu := (Classical.choose_spec (hproj2 (Classical.choose (hproj1 (z₁ + z₂))).1)).2
            have ha := hu _ (Classical.choose_spec (hproj2 _)).1
            have hb := hu (q1.1 + q2.1, q1.2 + q2.2) (by
              rw [hp12]
              change (q1.1.1 + q2.1.1) + (q1.2.1 + q2.2.1) = p1.1.1 + p2.1.1
              rw [← hq1, ← hq2]; abel)
            exact ha.trans hb.symm
          change (Classical.choose (hproj2 (Classical.choose (hproj1 (z₁ + z₂))).1)).1.1 =
            q1.1.1 + q2.1.1
          rw [hq12]; rfl
        map_smul' := fun r z => by
          rcases (by decide +revert : r = 0 ∨ r = 1) with rfl | rfl
          · simp only [zero_smul, RingHom.id_apply]
            have hp0 : Classical.choose (hproj1 0) = (0, 0) :=
              ((Classical.choose_spec (hproj1 0)).2 _ (Classical.choose_spec (hproj1 0)).1).trans
                ((Classical.choose_spec (hproj1 0)).2 (0, 0) (add_zero 0)).symm
            have hq0 : Classical.choose (hproj2 (Classical.choose (hproj1 0)).1) = (0, 0) :=
              ((Classical.choose_spec (hproj2 _)).2 _ (Classical.choose_spec (hproj2 _)).1).trans
                ((Classical.choose_spec (hproj2 _)).2 (0, 0) (by rw [hp0]; exact add_zero 0)).symm
            rw [hq0]; rfl
          · simp }
    have hpi_AV : ∀ x ∈ AV, piAV x = x := by
      intro x hx
      have hp : Classical.choose (hproj1 x) = (⟨x, Submodule.mem_sup_left hx⟩, 0) :=
        ((Classical.choose_spec (hproj1 x)).2 _ (Classical.choose_spec (hproj1 x)).1).trans
          ((Classical.choose_spec (hproj1 x)).2 (⟨x, Submodule.mem_sup_left hx⟩, 0) (add_zero x)).symm
      have hq : Classical.choose (hproj2 (Classical.choose (hproj1 x)).1) = (⟨x, hx⟩, 0) :=
        ((Classical.choose_spec (hproj2 _)).2 _ (Classical.choose_spec (hproj2 _)).1).trans
          ((Classical.choose_spec (hproj2 _)).2 (⟨x, hx⟩, 0) (by rw [hp]; exact add_zero x)).symm
      change (Classical.choose (hproj2 (Classical.choose (hproj1 x)).1)).1.1 = x
      rw [hq]
    have hpi_WI : ∀ y ∈ WI, piAV y = 0 := by
      intro y hy
      have hp : Classical.choose (hproj1 y) = (⟨y, Submodule.mem_sup_right hy⟩, 0) :=
        ((Classical.choose_spec (hproj1 y)).2 _ (Classical.choose_spec (hproj1 y)).1).trans
          ((Classical.choose_spec (hproj1 y)).2 (⟨y, Submodule.mem_sup_right hy⟩, 0) (add_zero y)).symm
      have hq : Classical.choose (hproj2 (Classical.choose (hproj1 y)).1) = (0, ⟨y, hy⟩) :=
        ((Classical.choose_spec (hproj2 _)).2 _ (Classical.choose_spec (hproj2 _)).1).trans
          ((Classical.choose_spec (hproj2 _)).2 (0, ⟨y, hy⟩) (by rw [hp]; exact zero_add y)).symm
      change (Classical.choose (hproj2 (Classical.choose (hproj1 y)).1)).1.1 = 0
      rw [hq]; rfl
    let w : Vec A := fun a => piAV (Pi.single a 1) a₀
    have hw_eval : ∀ z : Vec A, dot w z = piAV z a₀ := by
      intro z
      have hz : z = ∑ a : A, z a • Pi.single a (1 : K) := by
        funext a'; simp [Pi.single_apply]
      conv_rhs => rw [hz, map_sum]
      simp only [dot, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, w]
      apply sum_congr rfl; intro a _; ring
    exact ⟨w, fun x hx => by rw [hw_eval, hpi_AV x hx], fun y hy => by rw [hw_eval, hpi_WI y hy]; rfl⟩
  -- Deduce `jointB T V ≤ familySpan (S' \ I) (fun i => (p i).y)`.
  have hBV_le : jointB T V ≤ familySpan (S' \ I) (fun i => (p i).y) := by
    apply iSup₂_le; intro h hh
    rw [outRowSpan, Submodule.span_le]
    rintro _ ⟨a₀, rfl⟩
    obtain ⟨w, hwAV, hwWI⟩ := h_dual a₀
    have hrow : (fun b => outMat T h a₀ b) =
        ∑ i ∈ S' \ I, (dot h (p i).z * dot w (p i).x) • (p i).y := by
      funext b
      have hcol_mem : (fun a => outMat T h a b) ∈ AV :=
        Submodule.mem_iSup_of_mem h (Submodule.mem_iSup_of_mem hh (Submodule.subset_span ⟨b, rfl⟩))
      have hlhs : outMat T h a₀ b = dot w (fun a => outMat T h a b) := (hwAV _ hcol_mem).symm
      rw [hlhs]
      calc
        dot w (fun a => outMat T h a b)
            = ∑ a : A, w a * ∑ i ∈ S', dot h (p i).z * (p i).x a * (p i).y b := by
              simp only [dot, hout_eq h (hVU hh) _ b]
        _ = ∑ i ∈ S', dot h (p i).z * dot w (p i).x * (p i).y b := by
              simp_rw [mul_sum]
              rw [sum_comm]
              apply sum_congr rfl; intro i _
              conv_rhs => rw [show dot w (p i).x = ∑ a : A, w a * (p i).x a from rfl]
              simp only [mul_sum, sum_mul]
              apply sum_congr rfl; intro a _; ring
        _ = ∑ i ∈ S' \ I, dot h (p i).z * dot w (p i).x * (p i).y b := by
              symm
              apply Finset.sum_subset Finset.sdiff_subset
              intro i hi hnot
              have hiI : i ∈ I := by
                by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hi, hno⟩)
              have hxWI : (p i).x ∈ WI := Submodule.subset_span (Set.mem_image_of_mem _ hiI)
              rw [hwWI _ hxWI, mul_zero, zero_mul]
        _ = (∑ i ∈ S' \ I, (dot h (p i).z * dot w (p i).x) • (p i).y) b := by
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (fun b => outMat T h a₀ b) ∈ familySpan (S' \ I) (fun i => (p i).y)
    rw [hrow]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hi))
  have hBV_card : finrank K (jointB T V) ≤ (S' \ I).card :=
    (Submodule.finrank_mono hBV_le).trans (familyBound (S' \ I) _)
  rw [Finset.card_sdiff_of_subset hI_sub_S'] at hBV_card
  have hI_le_S' : I.card ≤ S'.card := Finset.card_le_card hI_sub_S'
  change finrank K ((jointA T U).map q) + finrank K (jointA T V) = finrank K (jointA T U) at hqAU_dim
  omega

/-- Soundness of `ThreeSubspaceCert`: every certified `U ≤ supportedTests s p S'` forces `bound ≤ S'.card`. -/
theorem ThreeSubspaceCert.apply {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} (hC : ConciseC T)
    (s : Finset ℕ) (p : ℕ → Product A B C) (hT : T = expand s p)
    (S' : Finset ℕ) (hS' : S' ⊆ s)
    (U : Submodule K (Vec C)) (hU : U ≤ supportedTests s p S')
    {bound : ℕ} (cert : ThreeSubspaceCert T U bound) :
    bound ≤ S'.card := by
  cases cert with
  | jointAB h =>
    have hlow := support_lower_bound hC s p hT S' hS' U hU
    omega
  | halfSum u v hu hv h =>
    have hrank_le : ∀ w ∈ U,
        finrank K (outColSpan T w) ≤ (S'.filter fun i => dot w (p i).z ≠ 0).card := by
      intro w hw
      have hle : outColSpan T w ≤ familySpan (S'.filter fun i => dot w (p i).z ≠ 0) (fun i => (p i).x) := by
        rw [outColSpan, Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        have hcol : (fun a => outMat T w a b) =
            ∑ i ∈ S'.filter (fun i => dot w (p i).z ≠ 0), (dot w (p i).z * (p i).y b) • (p i).x := by
          funext a
          rw [hT]
          simp only [outMat, expand, mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [sum_comm]
          have hterm : ∀ i, (∑ c : C, w c * ((p i).x a * (p i).y b * (p i).z c)) =
              dot w (p i).z * (p i).y b * (p i).x a := by
            intro i; simp only [dot, sum_mul]; apply sum_congr rfl; intro c _; ring
          simp_rw [hterm]
          symm
          apply Finset.sum_subset ((Finset.filter_subset _ _).trans hS')
          intro i hi hnot
          by_cases hiS' : i ∈ S'
          · have h0 : dot w (p i).z = 0 := by
              by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hiS', hne⟩)
            simp [h0]
          · have h0 : dot w (p i).z = 0 := hU hw i (Finset.mem_sdiff.mpr ⟨hi, hiS'⟩)
            simp [h0]
        change (fun a => outMat T w a b) ∈ _
        rw [hcol]
        exact Submodule.sum_mem _ fun i hi =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hi))
      exact (Submodule.finrank_mono hle).trans (familyBound _ _)
    have h1 := hrank_le u hu
    have h2 := hrank_le v hv
    have h3 := hrank_le (u + v) (U.add_mem hu hv)
    have hsum_le : (S'.filter fun i => dot u (p i).z ≠ 0).card +
        (S'.filter fun i => dot v (p i).z ≠ 0).card +
        (S'.filter fun i => dot (u + v) (p i).z ≠ 0).card ≤ 2 * S'.card := by
      simp_rw [Finset.card_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      calc
        ∑ i ∈ S', ((if dot u (p i).z ≠ 0 then 1 else 0) +
            (if dot v (p i).z ≠ 0 then 1 else 0) +
            (if dot (u + v) (p i).z ≠ 0 then 1 else 0))
            ≤ ∑ _i ∈ S', 2 := by
              apply Finset.sum_le_sum; intro i _
              have hadd : dot (u + v) (p i).z = dot u (p i).z + dot v (p i).z := by
                simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
              rw [hadd]
              generalize dot u (p i).z = α
              generalize dot v (p i).z = β
              revert α β; decide
        _ = 2 * S'.card := by simp [mul_comm]
    omega
  | diffAB V hVU h =>
    have hd := diffAB_support_bound s p hT S' hS' U V hVU hU
    omega
  | diffBA V hVU h =>
    let p' : ℕ → Product B A C := fun i => ⟨(p i).y, (p i).x, (p i).z⟩
    have hT' : flipAB T = expand s p' := by
      funext b a c
      have := congrFun (congrFun (congrFun hT a) b) c
      simp only [flipAB, expand, p'] at this ⊢
      rw [this]; apply sum_congr rfl; intro i _; ring
    have hU' : U ≤ supportedTests s p' S' := hU
    have hd := diffAB_support_bound s p' hT' S' hS' U V hVU hU'
    rw [jointA_flipAB, jointB_flipAB, jointA_flipAB] at hd
    omega

/-- Two-space capacity certificate (`t_G ≤ 7`, `δ_G ≤ 2`) via C2's Two-Space Capacity Lemma. -/
structure PlaneCapCert {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (r : ℕ) (G : Submodule K (Vec A)) where
  L_G : ℕ
  hL : ∀ m, Fits (restrictA T G) m → L_G ≤ m
  hr : r ≤ L_G + finrank K (Hsub T G) + 5
  h3sub : ∀ U : Submodule K (Vec C), U ≤ Hsub T G → finrank K U = 3 →
    ∃ bound : ℕ, r + 4 ≤ bound + L_G + finrank K (Hsub T G) ∧ ThreeSubspaceCert T U bound

/-- **C2 Two-Space Capacity Lemma**: a `PlaneCapCert` certifies `δ_G ≤ 2` and `t_G ≤ 7`. -/
theorem PlaneCapCert.apply {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} {r : ℕ} {G : Submodule K (Vec A)}
    (cert : PlaneCapCert T r G) (hC : ConciseC T)
    (s : Finset ℕ) (p : ℕ → Product A B C) (hs : s.card ≤ r) (hT : T = expand s p) :
    let S_G := s.filter fun i => (p i).x ∈ G
    let W_G := supportedTests s p S_G
    S_G.card ≤ 7 ∧ finrank K W_G ≤ 2 := by
  intro S_G W_G
  have hcb := coupled_substitution_bounds hC s p hT G cert.L_G cert.hL
  have hδ_le2 : finrank K W_G ≤ 2 := by
    by_contra hgt
    have hδ3 : 3 ≤ finrank K W_G := by omega
    -- Evaluation map `ev : W_G →ₗ[K] (↥S_G → K)` is injective (`hC`), so coordinate functionals
    -- `{ coord i | i ∈ S_G }` span `Dual K W_G`. Pick a basis `I ⊆ S_G` of size `δ_G`.
    let coord : ↥S_G → Module.Dual K W_G := fun i =>
      { toFun := fun h => dot h.1 (p i.1).z
        map_add' := fun h₁ h₂ => by simp [dot, add_mul, sum_add_distrib]
        map_smul' := fun c h => by
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dot, mul_sum]
          apply sum_congr rfl; intro x _; ring }
    have hcoord_span : Submodule.span K (Set.range coord) = ⊤ := by
      -- Equivalently, `orthE` in `W_G` is `⊥`: any `h ∈ W_G` killed by all `coord i` is `0`.
      by_contra hne
      have hlt : finrank K (Submodule.span K (Set.range coord)) < finrank K (Module.Dual K W_G) :=
        Submodule.finrank_lt hne
      rw [Subspace.dual_finrank_eq] at hlt
      let ev : W_G →ₗ[K] (↥S_G → K) :=
        { toFun := fun h i => coord i h
          map_add' := fun h₁ h₂ => by funext i; exact (coord i).map_add h₁ h₂
          map_smul' := fun c h => by funext i; exact (coord i).map_smul c h }
      -- Actually `Dual K (Dual K W_G) ≃ W_G`: even simpler, `finrank (span range coord) = finrank (range ev)`!
      -- Define `Φ : (↥S_G → K) →ₗ[K] Dual K W_G` by `α ↦ ∑ i, α i • coord i`.
      let Φ : (↥S_G → K) →ₗ[K] Module.Dual K W_G :=
        { toFun := fun α => ∑ i : ↥S_G, α i • coord i
          map_add' := fun α β => by simp [add_smul, sum_add_distrib]
          map_smul' := fun c α => by simp [mul_smul, Finset.smul_sum] }
      have hrgΦ : LinearMap.range Φ = Submodule.span K (Set.range coord) := by
        apply le_antisymm
        · rintro _ ⟨α, rfl⟩
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
          refine ⟨Pi.single (M := fun _ => K) i (1 : K), ?_⟩
          change ∑ j : ↥S_G, Pi.single (M := fun _ => K) i (1 : K) j • coord j = coord i
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · intro hnot; exact (hnot (mem_univ i)).elim
      have hev_inj : Function.Injective ev := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro h hh
        apply Subtype.ext
        apply hC h.1
        intro a b
        have hout : outMat T h.1 a b = ∑ i ∈ S_G, dot h.1 (p i).z * (p i).x a * (p i).y b := by
          rw [hT]; simp only [outMat, expand, mul_sum]; rw [sum_comm]
          have hterm : ∀ i, (∑ c : C, h.1 c * ((p i).x a * (p i).y b * (p i).z c)) =
              dot h.1 (p i).z * (p i).x a * (p i).y b := by
            intro i; simp only [dot, sum_mul]; apply sum_congr rfl; intro c _; ring
          simp_rw [hterm]; symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro i hi hnot
          have h0 : dot h.1 (p i).z = 0 := h.2 i (Finset.mem_sdiff.mpr ⟨hi, hnot⟩)
          simp [h0]
        change outMat T h.1 a b = 0
        rw [hout]; apply sum_eq_zero; intro i hi
        have h0 : dot h.1 (p i).z = 0 := congrFun hh ⟨i, hi⟩
        simp [h0]
      -- `ker Φ = orthE (range ev)`: hence `dim (range Φ) = card S_G - dim (ker Φ) = dim (range ev) = dim W_G`!
      have hkerΦ_eq : LinearMap.ker Φ = orthE (LinearMap.range ev) := by
        ext α
        simp only [LinearMap.mem_ker, mem_orthE]
        constructor
        · rintro hα _ ⟨h, rfl⟩
          have h0 : (Φ α) h = 0 := by rw [hα]; rfl
          simpa [Φ, ev, dotE, mul_comm] using h0
        · intro hα
          ext h
          have h0 := hα (ev h) ⟨h, rfl⟩
          simpa [Φ, ev, dotE, mul_comm] using h0
      have hrnΦ := Φ.finrank_range_add_finrank_ker
      have horth := finrank_add_finrank_orthE (LinearMap.range ev)
      rw [Module.finrank_fintype_fun_eq_card K] at hrnΦ
      rw [hkerΦ_eq, hrgΦ] at hrnΦ
      rw [LinearMap.finrank_range_of_inj hev_inj] at horth
      omega
    -- Extract a basis subset `Iset` of `Set.range coord` of size `finrank K W_G`.
    obtain ⟨Iset, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent K (Set.range coord)
    have hI_fin : Iset.Finite := Set.Finite.subset (Set.finite_range _) hI_sub
    let _ : Fintype ↥Iset := hI_fin.fintype
    have hI_card : Fintype.card ↥Iset = finrank K W_G := by
      have h1 : Submodule.span K (Set.range (Subtype.val : ↥Iset → Module.Dual K W_G)) = ⊤ := by
        rw [Subtype.range_coe, hI_span, hcoord_span]
      have h2 := finrank_span_eq_card hI_li
      rw [h1, finrank_top, Subspace.dual_finrank_eq] at h2
      exact h2.symm
    let pick : ↥Iset → ↥S_G := fun m => Classical.choose (hI_sub m.2)
    have hpick_spec : ∀ m : ↥Iset, coord (pick m) = m.1 := fun m => Classical.choose_spec (hI_sub m.2)
    have hpick_inj : Function.Injective (fun m : ↥Iset => (pick m).1) := by
      intro m₁ m₂ heq
      have heq' : (pick m₁).1 = (pick m₂).1 := heq
      have hsub : pick m₁ = pick m₂ := Subtype.ext heq'
      exact Subtype.ext (by rw [← hpick_spec m₁, ← hpick_spec m₂, hsub])
    -- Pick a subset `Jset ⊆ Finset.univ` (of `↥Iset`) of size `finrank K W_G - 3`.
    obtain ⟨Jset, _, hJ_card⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset ↥Iset))
        (n := finrank K W_G - 3) (by rw [Finset.card_univ, hI_card]; omega)
    let J : Finset ℕ := Jset.image fun m => (pick m).1
    have hJ_sub : J ⊆ S_G := by
      intro n hn; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hn; exact (pick m).2
    have hJ_card_eq : J.card = finrank K W_G - 3 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => hpick_inj h), hJ_card]
    -- Restrict `W_G` to the common kernel `U` of `{ coord (pick m) | m ∈ Jset }`.
    let killMap : W_G →ₗ[K] (↥Jset → K) :=
      { toFun := fun h m => coord (pick m.1) h
        map_add' := fun h₁ h₂ => by funext m; exact (coord (pick m.1)).map_add h₁ h₂
        map_smul' := fun c h => by funext m; exact (coord (pick m.1)).map_smul c h }
    -- `killMap` is surjective because `{ m.1 | m ∈ Jset }` are linearly independent in `Dual K W_G`!
    have hkill_surj : LinearMap.range killMap = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fintype_fun_eq_card K]
      -- Equivalently `orthE (range killMap) = ⊥`!
      have horth_bot : orthE (LinearMap.range killMap) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro α hα
        have hlin : ∑ m : ↥Iset, (if hm : m ∈ Jset then α ⟨m, hm⟩ else 0) • m.1 = 0 := by
          ext h
          have h0 : dotE (killMap h) α = 0 := hα (killMap h) ⟨h, rfl⟩
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
          have hsub : ∑ m : ↥Iset, (if hm : m ∈ Jset then α ⟨m, hm⟩ else 0) * m.1 h =
              ∑ m : ↥Jset, α m * coord (pick m.1) h := by
            rw [← Finset.sum_subset (Finset.subset_univ Jset) (by intro m _ hm; simp [hm])]
            rw [← Finset.sum_coe_sort Jset (fun m => (if hm : m ∈ Jset then α ⟨m, hm⟩ else 0) * m.1 h)]
            apply Finset.sum_congr rfl; intro m _; simp [m.2, hpick_spec]
          rw [hsub]
          have h0' : ∑ m : ↥Jset, α m * coord (pick m.1) h = 0 := by
            simpa [dotE, killMap, mul_comm] using h0
          exact h0'
        have h0 := Fintype.linearIndependent_iff.mp hI_li _ hlin
        funext ⟨m, hm⟩
        simpa [hm] using h0 m
      have horth := finrank_add_finrank_orthE (LinearMap.range killMap)
      rw [horth_bot, finrank_bot, add_zero] at horth
      exact horth
    let U : Submodule K (Vec C) := (LinearMap.ker killMap).map W_G.subtype
    have hU_le_WG : U ≤ W_G := by rintro _ ⟨h, _, rfl⟩; exact h.2
    have hU_le_HG : U ≤ Hsub T G := hU_le_WG.trans hcb.1
    have hU_dim : finrank K U = 3 := by
      have hmap_dim : finrank K U = finrank K (LinearMap.ker killMap) :=
        (Submodule.equivMapOfInjective W_G.subtype Subtype.val_injective _).finrank_eq.symm
      have hrn := killMap.finrank_range_add_finrank_ker
      rw [hkill_surj, finrank_top, Module.finrank_fintype_fun_eq_card K, Fintype.card_coe,
        hJ_card] at hrn
      omega
    have hU_supp : U ≤ supportedTests s p (S_G \ J) := by
      rintro _ ⟨h, hker, rfl⟩ i hi
      rw [Finset.mem_sdiff] at hi
      by_cases hiSG : i ∈ S_G
      · have hiJ : i ∈ J := by
          by_contra hnot; exact hi.2 (Finset.mem_sdiff.mpr ⟨hiSG, hnot⟩)
        obtain ⟨m, hmJ, hm_eq⟩ := Finset.mem_image.mp hiJ
        have h0 : coord (pick m) h = 0 := congrFun hker ⟨m, hmJ⟩
        simpa [coord, hm_eq] using h0
      · exact h.2 i (Finset.mem_sdiff.mpr ⟨hi.1, hiSG⟩)
    obtain ⟨bound, hbound_r, hcert⟩ := cert.h3sub U hU_le_HG hU_dim
    have hbound_le : bound ≤ (S_G \ J).card :=
      hcert.apply hC s p hT (S_G \ J) (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) U hU_supp
    rw [Finset.card_sdiff_of_subset hJ_sub, hJ_card_eq] at hbound_le
    have hJ_le_SG : J.card ≤ S_G.card := Finset.card_le_card hJ_sub
    rw [hJ_card_eq] at hJ_le_SG
    have hup : S_G.card + cert.L_G + finrank K (Hsub T G) ≤ s.card + finrank K W_G := hcb.2.2
    omega
  have hup : S_G.card + cert.L_G + finrank K (Hsub T G) ≤ s.card + finrank K W_G := hcb.2.2
  have hr := cert.hr
  exact ⟨by omega, hδ_le2⟩

/-! #### C4 Rectangle Restriction & Disjoint Radius-1 Hamming Ball Bound -/

/-- Left/right restricted rectangle bilinear map `rectMap T h mask` for 4 binary tests
    `h : Fin 4 → Vec C` and side assignment `mask : Fin 4 → Bool`.
    When `mask k = false`, `outColSpan T (h k)` is annihilated on the left (`A`);
    when `mask k = true`, `outRowSpan T (h k)` is annihilated on the right (`B`). -/
def rectLeftSub {A B C : Type} [Fintype C] (T : TensorF2 A B C)
    (h : Fin 4 → Vec C) (mask : Fin 4 → Bool) : Submodule K (Vec A) :=
  ⨆ (k : Fin 4) (_ : mask k = false), outColSpan T (h k)

def rectRightSub {A B C : Type} [Fintype C] (T : TensorF2 A B C)
    (h : Fin 4 → Vec C) (mask : Fin 4 → Bool) : Submodule K (Vec B) :=
  ⨆ (k : Fin 4) (_ : mask k = true), outRowSpan T (h k)

def rectMap {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (h : Fin 4 → Vec C) (mask : Fin 4 → Bool) :
    Vec C →ₗ[K] Matrix ↥(orthA (rectLeftSub T h mask)) ↥(orthA (rectRightSub T h mask)) K where
  toFun w u v := ∑ a : A, ∑ b : B, u.1 a * v.1 b * outMat T w a b
  map_add' w₁ w₂ := by
    ext u v
    have hout : ∀ a b, outMat T (w₁ + w₂) a b = outMat T w₁ a b + outMat T w₂ a b := by
      intro a b; simp [outMat, add_mul, sum_add_distrib]
    change (∑ a : A, ∑ b : B, u.1 a * v.1 b * outMat T (w₁ + w₂) a b) =
      (∑ a : A, ∑ b : B, u.1 a * v.1 b * outMat T w₁ a b) +
      (∑ a : A, ∑ b : B, u.1 a * v.1 b * outMat T w₂ a b)
    simp only [hout, mul_add, sum_add_distrib]
  map_smul' c w := by
    ext u v
    rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl
    · change (∑ a : A, ∑ b : B, u.1 a * v.1 b * outMat T ((0 : K) • w) a b) =
        (0 : K) * ∑ a : A, ∑ b : B, u.1 a * v.1 b * outMat T w a b
      simp [outMat]
    · change (∑ a : A, ∑ b : B, u.1 a * v.1 b * outMat T ((1 : K) • w) a b) =
        (1 : K) * ∑ a : A, ∑ b : B, u.1 a * v.1 b * outMat T w a b
      simp

/-- A rectangle is retained iff every nonzero matrix in its image has rank `≥ 3`. -/
def isRetainedRect {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (h : Fin 4 → Vec C) (mask : Fin 4 → Bool) : Prop :=
  ∀ w : Vec C, rectMap T h mask w ≠ 0 → 3 ≤ (rectMap T h mask w).rank

/-- Common kernel of all retained rectangles for a quadruple `h : Fin 4 → Vec C`. -/
def retainedCommonKer {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (h : Fin 4 → Vec C) : Submodule K (Vec C) :=
  ⨅ (mask : Fin 4 → Bool) (_ : isRetainedRect T h mask), LinearMap.ker (rectMap T h mask)

/-- Joint rank `D₀ = c - dim(retainedCommonKer T h)` of the retained rectangle maps. -/
def retainedJointRank {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (h : Fin 4 → Vec C) : ℕ :=
  Fintype.card C - finrank K (retainedCommonKer T h)

/-- **C4 Disjoint Radius-1 Hamming Ball Contradiction**:
    if 4 pairwise disjoint 3-element subsets `I_0, ..., I_3 ⊆ s` satisfy
    `∀ k, ∀ i ∈ I k, (p i).x ∈ outColSpan T (h k) ∧ (p i).y ∈ outRowSpan T (h k)`,
    and `r < 12 ∨ 2 ^ (r - 12) < (r - 12 + 1) * 2 ^ (retainedJointRank T h)`, then `False`. -/
theorem rectangle_hamming_contradiction {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} {r : ℕ}
    (s : Finset ℕ) (p : ℕ → Product A B C) (hs : s.card ≤ r) (hT : T = expand s p)
    (h : Fin 4 → Vec C) (I : Fin 4 → Finset ℕ)
    (hI_sub : ∀ k, I k ⊆ s)
    (hI_card : ∀ k, (I k).card = 3)
    (hI_disj : Pairwise fun j k => Disjoint (I j) (I k))
    (hI_supp : ∀ k, ∀ i ∈ I k, (p i).x ∈ outColSpan T (h k) ∧ (p i).y ∈ outRowSpan T (h k))
    (hrej : r < 12 ∨ 2 ^ (r - 12) < (r - 12 + 1) * 2 ^ (retainedJointRank T h)) :
    False := by
  let Itot : Finset ℕ := Finset.univ.biUnion I
  have hItot_sub : Itot ⊆ s := Finset.biUnion_subset.mpr fun k _ => hI_sub k
  have hItot_card : Itot.card = 12 := by
    rw [Finset.card_biUnion (fun j _ k _ hjk => hI_disj hjk)]
    simp [hI_card]
  have hr_ge12 : 12 ≤ r := by
    have := Finset.card_le_card hItot_sub
    omega
  have hball_fail : 2 ^ (r - 12) < (r - 12 + 1) * 2 ^ (retainedJointRank T h) :=
    hrej.resolve_left (by omega)
  let Srem : Finset ℕ := s \ Itot
  have hSrem_card : Srem.card ≤ r - 12 := by
    rw [Finset.card_sdiff_of_subset hItot_sub, hItot_card]; omega
  -- Every retained rectangle kills all 12 terms in `Itot`, so `rank (rectMap mask w) ≤ weight on Srem`.
  have hrect_rank_le : ∀ (mask : Fin 4 → Bool) (w : Vec C),
      (rectMap T h mask w).rank ≤ (Srem.filter fun i => dot w (p i).z ≠ 0).card := by
    intro mask w
    let Sact := Srem.filter fun i => dot w (p i).z ≠ 0
    have hM_eq : ∀ u v, rectMap T h mask w u v =
        ∑ i ∈ Sact, dot w (p i).z * dot u.1 (p i).x * dot v.1 (p i).y := by
      intro u v
      change (∑ a : A, ∑ b : B, u.1 a * v.1 b * outMat T w a b) = _
      have hlhs : ∀ (u0 : Vec A) (v0 : Vec B),
          (∑ a : A, ∑ b : B, u0 a * v0 b * outMat T w a b) =
          ∑ i ∈ s, dot w (p i).z * dot u0 (p i).x * dot v0 (p i).y := by
        intro u0 v0
        rw [hT]
        simp only [outMat, expand, mul_sum]
        have hstep : ∀ a : A, (∑ b : B, ∑ c : C, ∑ i ∈ s,
            u0 a * v0 b * (w c * ((p i).x a * (p i).y b * (p i).z c))) =
            ∑ i ∈ s, u0 a * (p i).x a * (dot w (p i).z * dot v0 (p i).y) := by
          intro a
          rw [sum_comm]
          conv_lhs =>
            arg 2; ext c; rw [sum_comm]
          rw [sum_comm]
          apply sum_congr rfl; intro i _
          simp only [dot, mul_sum, sum_mul]
          rw [sum_comm]
          apply sum_congr rfl; intro c _
          apply sum_congr rfl; intro b _; ring
        simp_rw [hstep]
        rw [sum_comm]
        apply sum_congr rfl; intro i _
        simp only [dot, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl; intro b _
        apply sum_congr rfl; intro a _
        apply sum_congr rfl; intro c _; ring
      rw [hlhs u.1 v.1]
      symm
      apply Finset.sum_subset ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      intro i hi hnot
      by_cases hiItot : i ∈ Itot
      · obtain ⟨k, _, hik⟩ := Finset.mem_biUnion.mp hiItot
        cases hm : mask k
        · have hx : (p i).x ∈ rectLeftSub T h mask :=
            Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hm (hI_supp k i hik).1)
          have hu0 : dot u.1 (p i).x = 0 := by
            have h0 : dotE (p i).x u.1 = 0 := u.2 (p i).x hx
            rw [dotE_comm] at h0; exact h0
          simp [hu0]
        · have hy : (p i).y ∈ rectRightSub T h mask :=
            Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hm (hI_supp k i hik).2)
          have hv0 : dot v.1 (p i).y = 0 := by
            have h0 : dotE (p i).y v.1 = 0 := v.2 (p i).y hy
            rw [dotE_comm] at h0; exact h0
          simp [hv0]
      · have hiSrem : i ∈ Srem := Finset.mem_sdiff.mpr ⟨hi, hiItot⟩
        have hw0 : dot w (p i).z = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hiSrem, hne⟩)
        simp [hw0]
    have hrg_le : LinearMap.range (rectMap T h mask w).mulVecLin ≤
        familySpan Sact (fun i (u : ↥(orthA (rectLeftSub T h mask))) => dot u.1 (p i).x) := by
      rintro _ ⟨y, rfl⟩
      have hcol : (rectMap T h mask w).mulVec y =
          ∑ i ∈ Sact, (dot w (p i).z * ∑ v : ↥(orthA (rectRightSub T h mask)),
            dot v.1 (p i).y * y v) • (fun u : ↥(orthA (rectLeftSub T h mask)) => dot u.1 (p i).x) := by
        funext u
        simp only [Matrix.mulVec, dotProduct, hM_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          sum_mul]
        rw [sum_comm]
        apply sum_congr rfl; intro i _
        simp only [mul_sum, sum_mul]
        apply sum_congr rfl; intro v _; ring
      change (rectMap T h mask w).mulVec y ∈ _
      rw [hcol]
      exact Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hi))
    exact (Submodule.finrank_mono hrg_le).trans (familyBound Sact _)
  -- Take a complement `W` of `retainedCommonKer T h` in `Vec C`.
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (retainedCommonKer T h)
  have hW_dim : finrank K W = retainedJointRank T h := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (retainedCommonKer T h) W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card K] at hsum
    unfold retainedJointRank
    omega
  -- Every nonzero `w ∈ W` has Hamming weight `≥ 3` on `Srem`.
  let enc : W →ₗ[K] (↥Srem → K) :=
    { toFun := fun w i => dot w.1 (p i.1).z
      map_add' := fun w₁ w₂ => by funext i; simp [dot, add_mul, sum_add_distrib]
      map_smul' := fun c w => by
        funext i
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dot, mul_sum]
        apply sum_congr rfl; intro x _; ring }
  have hmin_dist : ∀ w : W, w ≠ 0 → 3 ≤ (Finset.univ.filter fun i : ↥Srem => enc w i ≠ 0).card := by
    intro w hw
    have hnot : w.1 ∉ retainedCommonKer T h := by
      intro hm
      have hbot : w.1 ∈ retainedCommonKer T h ⊓ W := ⟨hm, w.2⟩
      rw [hW.inf_eq_bot, Submodule.mem_bot] at hbot
      exact hw (Subtype.ext hbot)
    simp only [retainedCommonKer, Submodule.mem_iInf, LinearMap.mem_ker] at hnot
    push Not at hnot
    obtain ⟨mask, hret, hne0⟩ := hnot
    have h3 : 3 ≤ (rectMap T h mask w.1).rank := hret w.1 hne0
    have hle := hrect_rank_le mask w.1
    have hcard_eq : (Finset.univ.filter fun i : ↥Srem => enc w i ≠ 0).card =
        (Srem.filter fun i => dot w.1 (p i).z ≠ 0).card := by
      refine Finset.card_bij (fun (i : ↥Srem) _ => i.1) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ heq; exact Subtype.ext heq
      · intro n hn
        have hn' := Finset.mem_filter.mp hn
        exact ⟨⟨n, hn'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'.2⟩, rfl⟩
    omega
  -- Radius-1 Hamming ball map `W × Option ↥Srem → (↥Srem → K)` is injective!
  let errVec : Option ↥Srem → (↥Srem → K) := fun e =>
    match e with
    | none => 0
    | some i => Pi.single i 1
  let ball : W × Option ↥Srem → (↥Srem → K) := fun p => enc p.1 + errVec p.2
  have hball_inj : Function.Injective ball := by
    rintro ⟨w₁, e₁⟩ ⟨w₂, e₂⟩ heq
    have heq' : enc w₁ + errVec e₁ = enc w₂ + errVec e₂ := heq
    have hdiff : enc (w₁ - w₂) = errVec e₂ - errVec e₁ := by
      rw [map_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [heq', add_comm])
    have hw_eq : w₁ = w₂ := by
      by_contra hne
      have hge3 := hmin_dist (w₁ - w₂) (sub_ne_zero.mpr hne)
      -- Support of `errVec e₂ - errVec e₁` has cardinality `≤ 2`!
      let supp1 : Finset ↥Srem := match e₁ with | none => ∅ | some i => {i}
      let supp2 : Finset ↥Srem := match e₂ with | none => ∅ | some j => {j}
      let supp : Finset ↥Srem := supp1 ∪ supp2
      have hsub : Finset.univ.filter (fun i : ↥Srem => enc (w₁ - w₂) i ≠ 0) ⊆ supp := by
        intro i hi
        have hnz : (errVec e₂ - errVec e₁) i ≠ 0 := by rw [← hdiff]; exact (Finset.mem_filter.mp hi).2
        by_contra hnot
        apply hnz
        have h1 : errVec e₁ i = 0 := by
          cases e₁ with
          | none => rfl
          | some i₁ =>
            have hne1 : i ≠ i₁ := fun h => hnot (Finset.mem_union_left _ (by simp [supp1, h]))
            simp [errVec, hne1]
        have h2 : errVec e₂ i = 0 := by
          cases e₂ with
          | none => rfl
          | some i₂ =>
            have hne2 : i ≠ i₂ := fun h => hnot (Finset.mem_union_right _ (by simp [supp2, h]))
            simp [errVec, hne2]
        simp [h1, h2]
      have hsupp_le2 : supp.card ≤ 2 := by
        have h1 : supp1.card ≤ 1 := by cases e₁ <;> simp [supp1]
        have h2 : supp2.card ≤ 1 := by cases e₂ <;> simp [supp2]
        exact (Finset.card_union_le supp1 supp2).trans (by omega)
      have hle := (Finset.card_le_card hsub).trans hsupp_le2
      omega
    subst hw_eq
    have herr_eq : errVec e₁ = errVec e₂ := by
      have h0 : errVec e₂ - errVec e₁ = 0 := by rw [← hdiff, sub_self, map_zero]
      exact (sub_eq_zero.mp h0).symm
    have he_eq : e₁ = e₂ := by
      cases e₁ with
      | none =>
        cases e₂ with
        | none => rfl
        | some j =>
          have h := congrFun herr_eq j
          simp [errVec] at h
      | some i =>
        cases e₂ with
        | none =>
          have h := congrFun herr_eq i
          simp [errVec] at h
        | some j =>
          by_contra hne
          have hne' : i ≠ j := fun h => hne (congrArg some h)
          have h := congrFun herr_eq i
          simp [errVec, hne'] at h
    exact Prod.ext rfl he_eq
  have hcard_le := Fintype.card_le_of_injective ball hball_inj
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, ZMod.card 2,
    Module.card_eq_pow_finrank (K := K) (V := W), ZMod.card 2, hW_dim, Fintype.card_coe] at hcard_le
  -- Monotonicity: `(a + 1) * 2 ^ D₀ ≤ 2 ^ a` and `a ≤ b` imply `(b + 1) * 2 ^ D₀ ≤ 2 ^ b`.
  have hmono : ∀ a b : ℕ, a ≤ b → (a + 1) * 2 ^ retainedJointRank T h ≤ 2 ^ a →
      (b + 1) * 2 ^ retainedJointRank T h ≤ 2 ^ b := by
    intro a b hab
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact id
    | succ m ih =>
      intro hbase
      by_cases hle : a ≤ m
      · have hm := ih hle hbase
        calc
          (m + 1 + 1) * 2 ^ retainedJointRank T h
              ≤ (2 * (m + 1)) * 2 ^ retainedJointRank T h :=
                Nat.mul_le_mul_right _ (by omega)
          _ = 2 * ((m + 1) * 2 ^ retainedJointRank T h) := by ring
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hm
          _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
      · have ham : a = m + 1 := by omega
        rwa [← ham]
  have hfinal := hmono Srem.card (r - 12) hSrem_card (by rw [mul_comm]; exact hcard_le)
  omega

/-! #### Binary Test Directions, Point/Plane Subspaces, and Complete `ThreeMaskEvidence` -/

section ThreeMaskDefs
variable {F A B C : Type} [Field F] [CharP F 2] [Fintype A] [Fintype B] [Fintype C]
variable {T : TensorF2 A B C} {r : ℕ}

/-- Compressed `3 × 3` matrix `H(h)` for a binary output test `h : Vec C`. -/
def C1Setup.HBin (S : C1Setup F T r) (h : Vec C) : Matrix (Fin 3) (Fin 3) F :=
  S.HMatLin (liftVec F h)

/-- Row 0 of `H(h)`: always nonzero for nonzero binary `h` (since `T_L^* h ≠ 0`). -/
def C1Setup.tDir (S : C1Setup F T r) (h : Vec C) : Fin 3 → F :=
  fun k => S.HBin h 0 k

lemma C1Setup.tDir_ne_zero (S : C1Setup F T r) {h : Vec C} (hh : h ≠ 0) :
    S.tDir h ≠ 0 := by
  intro h0
  have hsum := S.HMatLin_sum_eX (liftVec F h) 0
  have hzero : ∑ k : Fin 3, S.HMatLin (liftVec F h) 0 k • (S.eX k).1 = 0 := by
    apply sum_eq_zero; intro k _
    have hk : S.HMatLin (liftVec F h) 0 k = 0 := congrFun h0 k
    rw [hk, zero_smul]
  rw [hzero] at hsum
  exact sliceAdj_L_binary_ne_zero S.concC S.indepL hh hsum.symm

/-- Predicate that binary test `h : Vec C` has compressed matrix `H(h)` of rank 1. -/
def C1Setup.isRankOne (S : C1Setup F T r) (h : Vec C) : Prop :=
  (S.HBin h).rank = 1

lemma C1Setup.ne_zero_of_isRankOne (S : C1Setup F T r) {h : Vec C} (hr1 : S.isRankOne h) :
    h ≠ 0 := by
  intro h0
  have hM0 : S.HBin h = 0 := by simp [C1Setup.HBin, h0, liftVec_zero]
  rw [C1Setup.isRankOne, hM0, Matrix.rank_zero] at hr1
  omega

/-- Every rank-1 binary test `h` admits a unique normalized left factor `p` with `p 0 = 1`
    and `H(h) = p (tDir h)ᵀ`. -/
lemma C1Setup.exists_normalized_rankOne (S : C1Setup F T r) {h : Vec C} (hr1 : S.isRankOne h) :
    ∃ p : Fin 3 → F, p 0 = 1 ∧ S.HBin h = Matrix.vecMulVec p (S.tDir h) := by
  obtain ⟨p₀, q₀, hp₀, hq₀, hM⟩ := (rank_eq_one_iff_vecMulVec (S.HBin h)).mp hr1
  have ht_ne : S.tDir h ≠ 0 := S.tDir_ne_zero (S.ne_zero_of_isRankOne hr1)
  have ht_eq : S.tDir h = p₀ 0 • q₀ := by
    funext k; exact congrFun (congrFun hM 0) k
  have hp0_ne : p₀ 0 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at ht_eq; exact ht_ne ht_eq
  refine ⟨(p₀ 0)⁻¹ • p₀, by simp [inv_mul_cancel₀ hp0_ne], ?_⟩
  ext i k
  have hik := congrFun (congrFun hM i) k
  have h0k := congrFun ht_eq k
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul] at hik h0k ⊢
  rw [hik, h0k]
  calc
    p₀ i * q₀ k = ((p₀ 0)⁻¹ * p₀ 0) * (p₀ i * q₀ k) := by rw [inv_mul_cancel₀ hp0_ne, one_mul]
    _ = (p₀ 0)⁻¹ * p₀ i * (p₀ 0 * q₀ k) := by ring

/-- Normalized left direction `pDir S h` (`pDir S h 0 = 1`) of a rank-1 binary test `h`. -/
def C1Setup.pDir (S : C1Setup F T r) (h : Vec C) : Fin 3 → F :=
  if hr1 : S.isRankOne h then Classical.choose (S.exists_normalized_rankOne hr1) else 0

lemma C1Setup.pDir_zero_eq_one (S : C1Setup F T r) {h : Vec C} (hr1 : S.isRankOne h) :
    S.pDir h 0 = 1 := by
  simp only [C1Setup.pDir, dite_eq_left hr1]
  exact (Classical.choose_spec (S.exists_normalized_rankOne hr1)).1

lemma C1Setup.HBin_eq_vecMulVec (S : C1Setup F T r) {h : Vec C} (hr1 : S.isRankOne h) :
    S.HBin h = Matrix.vecMulVec (S.pDir h) (S.tDir h) := by
  simp only [C1Setup.pDir, dite_eq_left hr1]
  exact (Classical.choose_spec (S.exists_normalized_rankOne hr1)).2

lemma C1Setup.pDir_eq_of_vecMulVec (S : C1Setup F T r) {h : Vec C} (hr1 : S.isRankOne h)
    {p q : Fin 3 → F} (hp0 : p 0 = 1) (hM : S.HBin h = Matrix.vecMulVec p q) :
    S.pDir h = p ∧ S.tDir h = q := by
  have hq : S.tDir h = q := by
    funext k
    have h0k := congrFun (congrFun hM 0) k
    simpa [C1Setup.tDir, Matrix.vecMulVec_apply, hp0] using h0k
  have ht_ne : S.tDir h ≠ 0 := S.tDir_ne_zero (S.ne_zero_of_isRankOne hr1)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 3, S.tDir h k₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact ht_ne (funext hall)
  have hp : S.pDir h = p := by
    funext i
    have h1 := congrFun (congrFun ((S.HBin_eq_vecMulVec hr1).symm.trans hM) i) k₀
    simp only [Matrix.vecMulVec_apply, ← hq] at h1
    exact mul_right_cancel₀ hk₀ h1
  exact ⟨hp, hq⟩

/-- Normalized projective point `(1, a(P)/a(L), a(Q)/a(L))` of a nonzero binary label `a : Vec A`. -/
def C1Setup.labelPt (S : C1Setup F T r) (a : Vec A) : Fin 3 → F :=
  fun i => evalMask (S.masks i) a / evalMask (S.masks 0) a

lemma C1Setup.labelPt_zero (S : C1Setup F T r) {a : Vec A} (ha : a ≠ 0) :
    S.labelPt a 0 = 1 :=
  div_self (S.indepL a ha)

/-- Binary span `G_p` of all binary labels `a : Vec A` with normalized projective point `p`. -/
def C1Setup.pointSpace (S : C1Setup F T r) (p : Fin 3 → F) : Submodule K (Vec A) where
  carrier := { a | ∀ i : Fin 3, evalMask (S.masks i) a = p i * evalMask (S.masks 0) a }
  zero_mem' i := by simp [evalMask_zero]
  add_mem' {a₁ a₂} h1 h2 i := by rw [evalMask_add_vec, evalMask_add_vec, h1 i, h2 i, mul_add]
  smul_mem' c a ha i := by
    rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl
    · simp [evalMask_zero]
    · simpa using ha i

lemma C1Setup.mem_pointSpace_iff (S : C1Setup F T r) {p : Fin 3 → F}
    {a : Vec A} (ha : a ≠ 0) :
    a ∈ S.pointSpace p ↔ S.labelPt a = p := by
  have haL : evalMask (S.masks 0) a ≠ 0 := S.indepL a ha
  constructor
  · intro h; funext i
    simp only [C1Setup.labelPt, h i, mul_div_cancel_right₀ _ haL]
  · intro h i
    have hi := congrFun h i
    simp only [C1Setup.labelPt] at hi
    rw [← hi, div_mul_cancel₀ _ haL]

/-- Binary span `G_P` of all binary labels `a : Vec A` whose mask evaluation vector lies in `Psub`. -/
def C1Setup.planeSpace (S : C1Setup F T r) (Psub : Submodule F (Fin 3 → F)) : Submodule K (Vec A) where
  carrier := { a | (fun i : Fin 3 => evalMask (S.masks i) a) ∈ Psub }
  zero_mem' := by
    change (fun i : Fin 3 => evalMask (S.masks i) (0 : Vec A)) ∈ Psub
    have h0 : (fun i : Fin 3 => evalMask (S.masks i) (0 : Vec A)) = 0 := by
      funext i; exact evalMask_zero _
    rw [h0]; exact Psub.zero_mem
  add_mem' {a₁ a₂} h1 h2 := by
    change (fun i : Fin 3 => evalMask (S.masks i) (a₁ + a₂)) ∈ Psub
    have hadd : (fun i : Fin 3 => evalMask (S.masks i) (a₁ + a₂)) =
        (fun i => evalMask (S.masks i) a₁) + (fun i => evalMask (S.masks i) a₂) := by
      funext i; exact evalMask_add_vec _ a₁ a₂
    rw [hadd]; exact Psub.add_mem h1 h2
  smul_mem' c a ha := by
    change (fun i : Fin 3 => evalMask (S.masks i) (c • a)) ∈ Psub
    rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl
    · have h0 : (fun i : Fin 3 => evalMask (S.masks i) ((0 : K) • a)) = 0 := by
        funext i; simp [evalMask_zero]
      rw [h0]; exact Psub.zero_mem
    · simpa using ha

lemma C1Setup.mem_planeSpace_iff (S : C1Setup F T r) (Psub : Submodule F (Fin 3 → F))
    {a : Vec A} (ha : a ≠ 0) :
    a ∈ S.planeSpace Psub ↔ S.labelPt a ∈ Psub := by
  have haL : evalMask (S.masks 0) a ≠ 0 := S.indepL a ha
  have hrel : (fun i : Fin 3 => evalMask (S.masks i) a) = evalMask (S.masks 0) a • S.labelPt a := by
    funext i; simp [C1Setup.labelPt, mul_div_cancel₀ _ haL]
  constructor
  · intro h
    have h1 : (evalMask (S.masks 0) a)⁻¹ • (fun i : Fin 3 => evalMask (S.masks i) a) ∈ Psub :=
      Psub.smul_mem _ h
    rwa [hrel, inv_smul_smul₀ haL] at h1
  · intro h
    change (fun i : Fin 3 => evalMask (S.masks i) a) ∈ Psub
    rw [hrel]
    exact Psub.smul_mem _ h

lemma C1Setup.pointSpace_le_planeSpace (S : C1Setup F T r) {p : Fin 3 → F}
    {Psub : Submodule F (Fin 3 → F)} (hp : p ∈ Psub) :
    S.pointSpace p ≤ S.planeSpace Psub := by
  intro a ha
  change (fun i : Fin 3 => evalMask (S.masks i) a) ∈ Psub
  have hEq : (fun i : Fin 3 => evalMask (S.masks i) a) = evalMask (S.masks 0) a • p := by
    funext i; simp [ha i, mul_comm]
  rw [hEq]
  exact Psub.smul_mem _ hp

/-- Listed left points `p` (attained by some rank-1 binary test `h`). -/
def C1Setup.isListedLeftPt (S : C1Setup F T r) (p : Fin 3 → F) : Prop :=
  ∃ h : Vec C, S.isRankOne h ∧ S.pDir h = p

/-- Listed left planes `Psub` (dim 2, generated by a rank-2 binary test or two distinct listed left points). -/
def C1Setup.isListedLeftPlane (S : C1Setup F T r) (Psub : Submodule F (Fin 3 → F)) : Prop :=
  finrank F Psub = 2 ∧
  ((∃ h : Vec C, (S.HBin h).rank = 2 ∧ colSpanMat (S.HBin h) = Psub) ∨
   (∃ h₁ h₂ : Vec C, S.isRankOne h₁ ∧ S.isRankOne h₂ ∧ S.pDir h₁ ≠ S.pDir h₂ ∧
     Submodule.span F ({S.pDir h₁, S.pDir h₂} : Set (Fin 3 → F)) = Psub))

/-- Listed right planes `PR` (dim 2, generated by two rank-1 right directions `tDir h₁, tDir h₂`). -/
def C1Setup.isListedRightPlane (S : C1Setup F T r) (PR : Submodule F (Fin 3 → F)) : Prop :=
  finrank F PR = 2 ∧
  ∃ h₁ h₂ : Vec C, S.isRankOne h₁ ∧ S.isRankOne h₂ ∧
    Submodule.span F ({S.tDir h₁, S.tDir h₂} : Set (Fin 3 → F)) = PR

/-- Right binary plane subspace: sum of all listed right supports whose `tDir` lies in `PR`. -/
def C1Setup.rightPlaneSpace (S : C1Setup F T r) (PR : Submodule F (Fin 3 → F)) :
    Submodule K (Vec B) :=
  ⨆ (h : Vec C) (_ : S.isRankOne h ∧ S.tDir h ∈ PR), outRowSpan T h

/-- Admissible quadruple of rank-1 binary tests for C4: every triple is linearly independent on
    both left (`pDir`) and right (`tDir`) directions. -/
def C1Setup.isAdmissibleQuad (S : C1Setup F T r) (h : Fin 4 → Vec C) : Prop :=
  (∀ k : Fin 4, S.isRankOne (h k)) ∧
  ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    LinearIndependent F ![S.pDir (h i), S.pDir (h j), S.pDir (h k)] ∧
    LinearIndependent F ![S.tDir (h i), S.tDir (h j), S.tDir (h k)]

/-- Complete **Part C (Three-Mask Binary Support Obstruction)** certificate combining
    C1 setup, C2 finite support & capacity premises, and C4 rectangle rejections. -/
structure ThreeMaskEvidence (F : Type) [Field F] [CharP F 2]
    {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (r : ℕ) where
  c1 : C1Setup F T r
  /-- Every rank-1 binary test `h` has `dim A_h = dim B_h = 3` and `A_h = pointSpace (pDir h)`. -/
  hRank1_supp : ∀ h : Vec C, c1.isRankOne h →
    finrank K (outColSpan T h) = 3 ∧
    finrank K (outRowSpan T h) = 3 ∧
    outColSpan T h = c1.pointSpace (c1.pDir h)
  /-- `B_h` depends only on the projective direction `span {tDir h}`. -/
  hB_dep : ∀ h₁ h₂ : Vec C, c1.isRankOne h₁ → c1.isRankOne h₂ →
    Submodule.span F ({c1.tDir h₁} : Set (Fin 3 → F)) =
      Submodule.span F ({c1.tDir h₂} : Set (Fin 3 → F)) →
    outRowSpan T h₁ = outRowSpan T h₂
  /-- Every unlisted left point `p` (with `p 0 = 1`) has `dim (pointSpace p) ≤ 1`. -/
  hUnlisted_pt : ∀ p : Fin 3 → F, p 0 = 1 → ¬ c1.isListedLeftPt p →
    finrank K (c1.pointSpace p) ≤ 1
  /-- Point occupancy certificates (`t ≤ 3, δ ≤ 1, t = 3 → δ = 1`) on every listed left support. -/
  hLeftPtCap : ∀ h : Vec C, c1.isRankOne h → PointCapCert T r (outColSpan T h)
  /-- Point occupancy certificates (`t ≤ 3, δ ≤ 1, t = 3 → δ = 1`) on every listed right support. -/
  hRightPtCap : ∀ h : Vec C, c1.isRankOne h → PointCapCert (flipAB T) r (outRowSpan T h)
  /-- Two-space capacity certificates (`t ≤ 7, δ ≤ 2`) on every listed left plane. -/
  hLeftPlaneCap : ∀ Psub : Submodule F (Fin 3 → F), c1.isListedLeftPlane Psub →
    PlaneCapCert T r (c1.planeSpace Psub)
  /-- Combined first support of two distinct listed points in a listed left plane has dim `≥ 6`. -/
  hLeftPlane_pair : ∀ Psub : Submodule F (Fin 3 → F), c1.isListedLeftPlane Psub →
    ∀ h₁ h₂ : Vec C, c1.isRankOne h₁ → c1.isRankOne h₂ →
    c1.pDir h₁ ∈ Psub → c1.pDir h₂ ∈ Psub → c1.pDir h₁ ≠ c1.pDir h₂ →
    6 ≤ finrank K ↥(outColSpan T h₁ ⊔ outColSpan T h₂)
  /-- Every nonzero `h ∈ H_G` outside the rank-1 list in a listed left plane has `rank T^h ≥ 6`. -/
  hLeftPlane_nonr1 : ∀ Psub : Submodule F (Fin 3 → F), c1.isListedLeftPlane Psub →
    ∀ h : Vec C, h ∈ Hsub T (c1.planeSpace Psub) → h ≠ 0 → ¬ c1.isRankOne h →
    6 ≤ finrank K (outColSpan T h)
  /-- Two-space capacity certificates (`t ≤ 7, δ ≤ 2`) on every listed right plane. -/
  hRightPlaneCap : ∀ PR : Submodule F (Fin 3 → F), c1.isListedRightPlane PR →
    PlaneCapCert (flipAB T) r (c1.rightPlaneSpace PR)
  /-- C4 rectangle Hamming-ball rejection on every admissible quadruple of rank-1 tests. -/
  hRectReject : ∀ h : Fin 4 → Vec C, c1.isAdmissibleQuad h →
    r < 12 ∨ 2 ^ (r - 12) < (r - 12 + 1) * 2 ^ (retainedJointRank T h)

end ThreeMaskDefs
end PartC2

/-! #### 5.3: Parts C3 & C4 — Growth-1 Impossibility, Stationarity Exclusion, and Top-Level Soundness -/

section PartC34

lemma zmod2_eq_zero_or_one (x : K) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma outMat_expand_col {A B C : Type} [Fintype C] {T : TensorF2 A B C}
    (s : Finset ℕ) (p : ℕ → Product A B C) (hT : T = expand s p)
    (S' : Finset ℕ) (hS' : S' ⊆ s) (h : Vec C) (hh : h ∈ supportedTests s p S') (b : B) :
    (fun a => outMat T h a b) = ∑ i ∈ S', (dot h (p i).z * (p i).y b) • (p i).x := by
  funext a; rw [hT]
  simp only [outMat, expand, mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  have hterm : ∀ i, (∑ c : C, h c * ((p i).x a * (p i).y b * (p i).z c)) =
      dot h (p i).z * (p i).y b * (p i).x a := by
    intro i; simp only [dot, sum_mul]; apply sum_congr rfl; intro c _; ring
  simp_rw [hterm]; symm
  apply Finset.sum_subset hS'
  intro i hi hnot
  have h0 : dot h (p i).z = 0 := hh i (Finset.mem_sdiff.mpr ⟨hi, hnot⟩)
  simp [h0]

lemma outColSpan_le_familySpan_of_supported {A B C : Type} [Fintype C] {T : TensorF2 A B C}
    (s : Finset ℕ) (p : ℕ → Product A B C) (hT : T = expand s p)
    (S' : Finset ℕ) (hS' : S' ⊆ s) (h : Vec C) (hh : h ∈ supportedTests s p S') :
    outColSpan T h ≤ familySpan S' (fun i => (p i).x) := by
  rw [outColSpan, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  change (fun a => outMat T h a b) ∈ familySpan S' (fun i => (p i).x)
  rw [outMat_expand_col s p hT S' hS' h hh b]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hi))

lemma gammaLin_liftVec_apply {F A B C : Type} [Field F] [CharP F 2]
    [Fintype A] [Fintype B] [Fintype C] {T : TensorF2 A B C} {L : A → F}
    (D : Decomp F T L) (h : Vec C) (i : D.Idx) :
    D.gammaLin (liftVec F h) i = D.aL i * f2Hom F (dot h (D.p i.1).z) := by
  change D.aL i * ∑ c : C, f2Hom F ((D.p i.1).z c) * f2Hom F (h c) = _
  rw [dot, map_sum]
  congr 1
  apply sum_congr rfl; intro c _
  rw [map_mul, mul_comm]

/-- If `S' ⊆ s` has linearly independent left labels (`dim familySpan S' = S'.card`),
    and `h ∈ supportedTests s p S'` satisfies `dot h (p i₀).z = 1` for `i₀ ∈ S'`,
    then `(p i₀).y ∈ outRowSpan T h`. -/
lemma extract_right_label_of_indep {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} (s : Finset ℕ) (p : ℕ → Product A B C) (hT : T = expand s p)
    (S' : Finset ℕ) (hS' : S' ⊆ s)
    (hdim : finrank K (familySpan S' (fun i => (p i).x)) = S'.card)
    (h : Vec C) (hh : h ∈ supportedTests s p S')
    {i₀ : ℕ} (hi₀ : i₀ ∈ S') (hdot : dot h (p i₀).z = 1) :
    (p i₀).y ∈ outRowSpan T h := by
  have hnot : (p i₀).x ∉ familySpan (S'.erase i₀) (fun i => (p i).x) := by
    intro hmem
    have hle : familySpan S' (fun i => (p i).x) ≤ familySpan (S'.erase i₀) (fun i => (p i).x) := by
      rw [familySpan, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      by_cases hEq : i = i₀
      · rwa [hEq]
      · exact Submodule.subset_span (Set.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hEq, hi⟩))
    have hcard_pos : 0 < S'.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
    have h1 := (Submodule.finrank_mono hle).trans (familyBound (S'.erase i₀) _)
    rw [hdim, Finset.card_erase_of_mem hi₀] at h1
    omega
  rw [← orthE_orthE (familySpan (S'.erase i₀) (fun i => (p i).x))] at hnot
  simp only [mem_orthE] at hnot
  push Not at hnot
  obtain ⟨w, hw_orth, hw_ne⟩ := hnot
  have hw1 : dot w (p i₀).x = 1 := by
    rcases zmod2_eq_zero_or_one (dot w (p i₀).x) with h0 | h1
    · exact (hw_ne h0).elim
    · exact h1
  have hw0 : ∀ j ∈ S', j ≠ i₀ → dot w (p j).x = 0 := by
    intro j hj hne
    have hmem : (p j).x ∈ familySpan (S'.erase i₀) (fun i => (p i).x) :=
      Submodule.subset_span (Set.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hj⟩))
    have h0 : dotE (p j).x w = 0 := hw_orth (p j).x hmem
    rw [dotE_comm] at h0; exact h0
  have hcomb : (p i₀).y = ∑ a : A, w a • (fun b => outMat T h a b) := by
    funext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ a : A, w a * outMat T h a b) =
        ∑ i ∈ S', dot h (p i).z * dot w (p i).x * (p i).y b := by
      rw [hT]
      simp only [outMat, expand, mul_sum]
      rw [sum_comm]
      have hterm : ∀ c : C, (∑ a : A, ∑ i ∈ s,
          w a * (h c * ((p i).x a * (p i).y b * (p i).z c))) =
          ∑ i ∈ s, h c * (p i).z c * dot w (p i).x * (p i).y b := by
        intro c
        rw [sum_comm]
        apply sum_congr rfl; intro i _
        conv_rhs => rw [show dot w (p i).x = ∑ a : A, w a * (p i).x a from rfl]
        simp only [mul_sum, sum_mul]
        apply sum_congr rfl; intro a _; ring
      simp_rw [hterm]
      rw [sum_comm]
      have hterm2 : ∀ i, (∑ c : C, h c * (p i).z c * dot w (p i).x * (p i).y b) =
          dot h (p i).z * dot w (p i).x * (p i).y b := by
        intro i
        conv_rhs => rw [show dot h (p i).z = ∑ c : C, h c * (p i).z c from rfl]
        simp only [sum_mul]
      simp_rw [hterm2]
      symm
      apply Finset.sum_subset hS'
      intro i hi hnotS'
      have h0 : dot h (p i).z = 0 := hh i (Finset.mem_sdiff.mpr ⟨hi, hnotS'⟩)
      simp [h0]
    rw [hsum, Finset.sum_eq_single i₀]
    · simp [hdot, hw1]
    · intro j hj hne; simp [hw0 j hj hne]
    · intro hnoti; exact (hnoti hi₀).elim
  rw [hcomb]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- Dual basis lemma in `F³`: any linearly independent triple `v : Fin 3 → Fin 3 → F` has a
    dual linearly independent triple `u` with `dotE (u j) (v i) = δ_{ij}`. -/
lemma dual_basis_fin3 {F : Type} [Field F] {v : Fin 3 → Fin 3 → F}
    (hv : LinearIndependent F v) :
    ∃ u : Fin 3 → Fin 3 → F, LinearIndependent F u ∧
      ∀ i j : Fin 3, dotE (u j) (v i) = if i = j then 1 else 0 := by
  let M : Matrix (Fin 3) (Fin 3) F := fun i j => v i j
  have hMT_inj : Function.Injective Mᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hsum : ∑ i : Fin 3, c i • v i = 0 := by
      funext j
      have hj : ∑ i : Fin 3, v i j * c i = 0 := by
        have h0 := congrFun hc j
        exact h0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hj]
      apply sum_congr rfl; intro i _; ring
    exact funext (Fintype.linearIndependent_iff.mp hv c hsum)
  have hMrk : M.rank = 3 := by
    rw [← Matrix.rank_transpose]
    change finrank F (LinearMap.range Mᵀ.mulVecLin) = 3
    rw [LinearMap.finrank_range_of_inj hMT_inj, Module.finrank_fintype_fun_eq_card F, Fintype.card_fin]
  have hM_surj : LinearMap.range M.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      change M.rank = finrank F (Fin 3 → F)
      rw [hMrk, Module.finrank_fintype_fun_eq_card F, Fintype.card_fin])
  have hex : ∀ j : Fin 3, ∃ w : Fin 3 → F, M.mulVec w = Pi.single j 1 := fun j => by
    have hm : Pi.single j (1 : F) ∈ LinearMap.range M.mulVecLin := by rw [hM_surj]; trivial
    exact hm
  choose u hu using hex
  have hdot : ∀ i j : Fin 3, dotE (u j) (v i) = if i = j then 1 else 0 := by
    intro i j
    have hi := congrFun (hu j) i
    rw [dotE_comm]
    simpa [M, Matrix.mulVec, dotProduct, dotE, Pi.single_apply] using hi
  have hu_li : LinearIndependent F u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : dotE (∑ j : Fin 3, c j • u j) (v i) = 0 := by rw [hc, dotE_zero_left]
    have hsum : dotE (∑ j : Fin 3, c j • u j) (v i) = ∑ j : Fin 3, c j * dotE (u j) (v i) := by
      simp only [dotE, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl; intro j _
      simp only [mul_sum, mul_assoc]
    rw [hsum] at h0
    simp_rw [hdot i] at h0
    rw [Finset.sum_eq_single i] at h0
    · simpa using h0
    · intro j _ hji; simp [hji.symm]
    · intro hnot; exact (hnot (mem_univ i)).elim
  exact ⟨u, hu_li, hdot⟩

lemma conciseC_flipAB {A B C : Type} [Fintype C] {T : TensorF2 A B C} (hC : ConciseC T) :
    ConciseC (flipAB T) := fun h hh => hC h (fun a b => hh b a)

lemma expand_flipAB {A B C : Type} {T : TensorF2 A B C}
    (s : Finset ℕ) (p : ℕ → Product A B C) (hT : T = expand s p) :
    flipAB T = expand s (fun i => ⟨(p i).y, (p i).x, (p i).z⟩) := by
  funext b a c
  have h := congrFun (congrFun (congrFun hT a) b) c
  simp only [flipAB, expand] at h ⊢
  rw [h]; apply sum_congr rfl; intro i _; ring

variable {F A B C : Type} [Field F] [CharP F 2] [Fintype A] [Fintype B] [Fintype C]
variable {T : TensorF2 A B C} {r : ℕ}

/-- **Part C3**: Under the finite premises `ThreeMaskEvidence`, growth by one (`e = d + 1`)
    is impossible. -/
theorem ThreeMaskEvidence.c3_no_growth_one (ev : ThreeMaskEvidence F T r)
    (D : Decomp F T (ev.c1.masks 0)) (hs : D.s.card ≤ r)
    (hgrow : finrank F (D.Esub ev.c1.masks) = finrank F (D.Dsub ev.c1.masks) + 1) : False := by
  let S := ev.c1
  let S₁ := D.wordM (S.masks 1)
  let S₂ := D.wordM (S.masks 2)
  have hE_eq : D.Esub S.masks =
      D.Dsub S.masks ⊔ (D.Dsub S.masks).map (diagMul S₁) ⊔ (D.Dsub S.masks).map (diagMul S₂) := by
    unfold Decomp.Esub Decomp.mulM
    have h3 : (⨆ j : Fin 3, (D.Dsub S.masks).map (diagMul (D.wordM (S.masks j)))) =
        (D.Dsub S.masks).map (diagMul (D.wordM (S.masks 0))) ⊔
        (D.Dsub S.masks).map (diagMul S₁) ⊔ (D.Dsub S.masks).map (diagMul S₂) := by
      apply le_antisymm
      · apply iSup_le; intro j; fin_cases j
        · exact le_sup_left.trans le_sup_left
        · exact le_sup_right.trans le_sup_left
        · exact le_sup_right
      · exact sup_le
          (sup_le (le_iSup (fun j : Fin 3 => (D.Dsub S.masks).map (diagMul (D.wordM (S.masks j)))) 0)
                  (le_iSup (fun j : Fin 3 => (D.Dsub S.masks).map (diagMul (D.wordM (S.masks j)))) 1))
          (le_iSup (fun j : Fin 3 => (D.Dsub S.masks).map (diagMul (D.wordM (S.masks j)))) 2)
    rw [h3, D.wordM_L]
    have hid : diagMul (1 : D.Idx → F) = LinearMap.id := by ext v i; simp [diagMul_apply]
    rw [hid, Submodule.map_id]
  have hgrow' : finrank F ↥(D.Dsub S.masks ⊔ (D.Dsub S.masks).map (diagMul S₁) ⊔
      (D.Dsub S.masks).map (diagMul S₂)) = finrank F (D.Dsub S.masks) + 1 := by
    rw [← hE_eq]; exact hgrow
  -- 1. By `growth_one_dichotomy`, `E` cannot be `(S₁, S₂)`-stable, so some `X₀ = α S₁ + β S₂` preserves `D`.
  have hstab_ex : ∃ α β : F, (α ≠ 0 ∨ β ≠ 0) ∧
      ∀ v ∈ D.Dsub S.masks, (α • S₁ + β • S₂) * v ∈ D.Dsub S.masks := by
    rcases growth_one_dichotomy (D.Dsub S.masks) S₁ S₂ hgrow' with hEstab | hpres
    · exfalso
      have hED : D.Esub S.masks ≤ D.Dsub S.masks := by
        intro v hv
        rw [Decomp.Dsub, D.mem_conductor S.masks]
        intro j
        have hEN : D.Esub S.masks ≤ D.Nsub := D.mulM_conductor_le S.masks D.Nsub
        fin_cases j
        · change D.wordM (S.masks 0) * v ∈ D.Nsub
          rw [D.wordM_L, one_mul]; exact hEN hv
        · exact hEN (hE_eq ▸ (hEstab v (hE_eq ▸ hv)).1)
        · exact hEN (hE_eq ▸ (hEstab v (hE_eq ▸ hv)).2)
      have hmono := Submodule.finrank_mono hED
      change finrank F (D.Esub S.masks) = finrank F (D.Dsub S.masks) + 1 at hgrow
      omega
    · exact hpres
  obtain ⟨α, β, hαβ, hstabD⟩ := hstab_ex
  let X₀ : D.Idx → F := α • S₁ + β • S₂
  -- `X₀` also preserves `E = D + S₁ D + S₂ D` by commutativity of pointwise multiplication!
  have hstabE : ∀ v ∈ D.Esub S.masks, X₀ * v ∈ D.Esub S.masks := by
    intro v hv
    rw [hE_eq] at hv ⊢
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨u₀, hu₀, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp hu
    rw [mul_add, mul_add]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (hstabD u₀ hu₀))
    · obtain ⟨y, hy, rfl⟩ := hu₁
      have hcomm : X₀ * (S₁ * y) = S₁ * (X₀ * y) := by funext i; simp [mul_left_comm]
      rw [diagMul_apply, hcomm]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨X₀ * y, hstabD y hy, rfl⟩)
    · obtain ⟨y, hy, rfl⟩ := hw
      have hcomm : X₀ * (S₂ * y) = S₂ * (X₀ * y) := by funext i; simp [mul_left_comm]
      rw [diagMul_apply, hcomm]
      exact Submodule.mem_sup_right ⟨X₀ * y, hstabD y hy, rfl⟩
  -- 2. Split `D` and `E` over values of `X₀`; find `lam₀` where `E` grows by 1.
  have hsplitD := finite_support_one (D.Dsub S.masks) X₀ hstabD
  have hsplitE := finite_support_one (D.Esub S.masks) X₀ hstabE
  let vals : Finset F := Finset.univ.image X₀
  have hle_slice : ∀ lam : F,
      valueSlice (D.Dsub S.masks) X₀ lam ≤ valueSlice (D.Esub S.masks) X₀ lam := fun lam v hv =>
    ⟨D.le_mulM S.masks rfl _ hv.1, hv.2⟩
  have hmul_slice_le : ∀ lam : F,
      D.mulM S.masks (valueSlice (D.Dsub S.masks) X₀ lam) ≤ valueSlice (D.Esub S.masks) X₀ lam := by
    intro lam
    apply iSup_le; intro j
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨le_iSup (fun k : Fin 3 => (D.Dsub S.masks).map (diagMul (D.wordM (S.masks k)))) j
        ⟨v, hv.1, rfl⟩, ?_⟩
    intro i hi
    simp only [diagMul_apply, Pi.mul_apply, hv.2 i hi, mul_zero]
  have hmul_slice_eq : ∀ lam : F,
      D.mulM S.masks (valueSlice (D.Dsub S.masks) X₀ lam) = valueSlice (D.Esub S.masks) X₀ lam := by
    intro lam
    apply le_antisymm (hmul_slice_le lam)
    intro v hv
    by_cases hlam : lam ∈ vals
    · have hE_le : D.Esub S.masks ≤
          ⨆ lam' ∈ vals, D.mulM S.masks (valueSlice (D.Dsub S.masks) X₀ lam') := by
        apply iSup_le; intro j
        conv_lhs => rw [hsplitD.2.1]
        rw [Submodule.map_iSup]
        apply iSup_le; intro lam'
        rw [Submodule.map_iSup]
        apply iSup_le; intro hlam'
        exact le_iSup₂_of_le lam' hlam' (le_iSup (fun k : Fin 3 =>
          (valueSlice (D.Dsub S.masks) X₀ lam').map (diagMul (D.wordM (S.masks k)))) j)
      have hv_sup : v ∈ ⨆ lam' ∈ vals, D.mulM S.masks (valueSlice (D.Dsub S.masks) X₀ lam') :=
        hE_le hv.1
      -- Extract `f : F → D.Idx → F` with `f lam' ∈ mulM (valueSlice D lam')` and `∑ lam' ∈ vals, f lam' = v`.
      have hex_sum : ∀ (Tset : Finset F) (w : D.Idx → F),
          w ∈ ⨆ lam' ∈ Tset, D.mulM S.masks (valueSlice (D.Dsub S.masks) X₀ lam') →
          ∃ f : F → D.Idx → F,
            (∀ lam' ∈ Tset, f lam' ∈ D.mulM S.masks (valueSlice (D.Dsub S.masks) X₀ lam')) ∧
            ∑ lam' ∈ Tset, f lam' = w := by
        intro Tset
        induction Tset using Finset.induction_on with
        | empty =>
          intro w hw
          simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hw
          exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, by simp [hw]⟩
        | @insert a T' ha ih =>
          intro w hw
          have hsup_eq : (⨆ lam' ∈ insert a T', D.mulM S.masks (valueSlice (D.Dsub S.masks) X₀ lam')) =
              D.mulM S.masks (valueSlice (D.Dsub S.masks) X₀ a) ⊔
              ⨆ lam' ∈ T', D.mulM S.masks (valueSlice (D.Dsub S.masks) X₀ lam') := by
            apply le_antisymm
            · apply iSup₂_le; intro lam' hlam'
              rcases Finset.mem_insert.mp hlam' with rfl | hT'
              · exact le_sup_left
              · exact le_sup_right.trans' (le_iSup₂_of_le lam' hT' le_rfl)
            · exact sup_le (le_iSup₂_of_le a (Finset.mem_insert_self a T') le_rfl)
                (iSup₂_le fun lam' hT' => le_iSup₂_of_le lam' (Finset.mem_insert_of_mem hT') le_rfl)
          rw [hsup_eq] at hw
          obtain ⟨u, hu, w', hw', rfl⟩ := Submodule.mem_sup.mp hw
          obtain ⟨f', hf', hsum'⟩ := ih w' hw'
          refine ⟨fun lam' => if lam' = a then u else f' lam', ?_, ?_⟩
          · intro lam' hlam'
            rcases Finset.mem_insert.mp hlam' with rfl | hT'
            · simpa using hu
            · have hne : lam' ≠ a := fun h => ha (h ▸ hT')
              simpa [hne] using hf' lam' hT'
          · rw [Finset.sum_insert ha]
            simp only [↓reduceIte]
            congr 1
            rw [← hsum']
            apply Finset.sum_congr rfl; intro lam' hT'
            have hne : lam' ≠ a := fun h => ha (h ▸ hT')
            simp [hne]
      obtain ⟨f, hf, hsum⟩ := hex_sum vals v hv_sup
      have hv_eq : v = f lam := by
        funext i
        by_cases hi : X₀ i = lam
        · rw [← hsum, Finset.sum_apply, Finset.sum_eq_single lam]
          · intro lam' hlam' hne
            exact (hmul_slice_le lam' (hf lam' hlam')).2 i (by rw [hi]; exact hne.symm)
          · intro hnot; exact (hnot hlam).elim
        · rw [hv.2 i hi, (hmul_slice_le lam (hf lam hlam)).2 i hi]
      rw [hv_eq]
      exact hf lam hlam
    · have hv0 : v = 0 := by
        funext i
        exact hv.2 i (fun hEq => hlam (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hEq⟩))
      rw [hv0]; exact Submodule.zero_mem _
  -- Find the unique `lam₀ ∈ vals` where `finrank (valueSlice E lam₀) = finrank (valueSlice D lam₀) + 1`.
  have hex_grow : ∃ lam₀ ∈ vals,
      finrank F (valueSlice (D.Esub S.masks) X₀ lam₀) =
        finrank F (valueSlice (D.Dsub S.masks) X₀ lam₀) + 1 := by
    have hsum_eq : ∑ lam ∈ vals, finrank F (valueSlice (D.Esub S.masks) X₀ lam) =
        (∑ lam ∈ vals, finrank F (valueSlice (D.Dsub S.masks) X₀ lam)) + 1 := by
      rw [← hsplitE.2.2, ← hsplitD.2.2, hgrow]
    have hle_all : ∀ lam ∈ vals,
        finrank F (valueSlice (D.Dsub S.masks) X₀ lam) ≤
        finrank F (valueSlice (D.Esub S.masks) X₀ lam) := fun lam _ =>
      Submodule.finrank_mono (hle_slice lam)
    have hdiff_sum : ∑ lam ∈ vals, (finrank F (valueSlice (D.Esub S.masks) X₀ lam) -
        finrank F (valueSlice (D.Dsub S.masks) X₀ lam)) = 1 := by
      have hadd : ∑ lam ∈ vals, ((finrank F (valueSlice (D.Esub S.masks) X₀ lam) -
          finrank F (valueSlice (D.Dsub S.masks) X₀ lam)) +
          finrank F (valueSlice (D.Dsub S.masks) X₀ lam)) =
          ∑ lam ∈ vals, finrank F (valueSlice (D.Esub S.masks) X₀ lam) := by
        apply Finset.sum_congr rfl; intro lam hlam
        exact Nat.sub_add_cancel (hle_all lam hlam)
      rw [Finset.sum_add_distrib] at hadd
      omega
    have hex_nz : ∃ lam₀ ∈ vals,
        finrank F (valueSlice (D.Esub S.masks) X₀ lam₀) -
        finrank F (valueSlice (D.Dsub S.masks) X₀ lam₀) ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [hdiff_sum]; exact one_ne_zero)
    obtain ⟨lam₀, hlam₀, hne0⟩ := hex_nz
    have hle1 : finrank F (valueSlice (D.Esub S.masks) X₀ lam₀) -
        finrank F (valueSlice (D.Dsub S.masks) X₀ lam₀) ≤ 1 := by
      rw [← hdiff_sum]
      exact Finset.single_le_sum
        (f := fun lam => finrank F (valueSlice (D.Esub S.masks) X₀ lam) -
          finrank F (valueSlice (D.Dsub S.masks) X₀ lam))
        (fun _ _ => Nat.zero_le _) hlam₀
    have hle_l := hle_all lam₀ hlam₀
    exact ⟨lam₀, hlam₀, by omega⟩
  obtain ⟨lam₀, _, hgrow0⟩ := hex_grow
  -- 3. Define the projective plane `Psub = ν⊥` (`ν = ![lam₀, α, β] ≠ 0`) and binary label space `G = planeSpace Psub`.
  let ν : Fin 3 → F := ![lam₀, α, β]
  have hν_ne : ν ≠ 0 := by
    intro h0
    rcases hαβ with hα | hβ
    · exact hα (by simpa [ν] using congrFun h0 1)
    · exact hβ (by simpa [ν] using congrFun h0 2)
  let Psub : Submodule F (Fin 3 → F) := orthE (Submodule.span F ({ν} : Set (Fin 3 → F)))
  have hPsub_dim : finrank F Psub = 2 := by
    have h := finrank_add_finrank_orthE (Submodule.span F ({ν} : Set (Fin 3 → F)))
    rw [finrank_span_singleton hν_ne, Fintype.card_fin] at h
    change 1 + finrank F Psub = 3 at h; omega
  let G : Submodule K (Vec A) := S.planeSpace Psub
  let S_G : Finset ℕ := D.s.filter fun i => (D.p i).x ∈ G
  let W_G : Submodule K (Vec C) := supportedTests D.s D.p S_G
  -- Equivalence `i.1 ∈ S_G ↔ X₀ i = lam₀`.
  have hmWord_ν : ∀ i : D.Idx, S.mWord D ν i = lam₀ + X₀ i := by
    intro i
    simp only [C1Setup.mWord, Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ν, X₀, S₁, S₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Pi.add_apply]
    have h0 : D.wordM (S.masks 0) i = 1 := congrFun D.wordM_L i
    change lam₀ * D.wordM (S.masks 0) i + α * D.wordM (S.masks 1) i + β * D.wordM (S.masks 2) i =
      lam₀ + (α * D.wordM (S.masks 1) i + β * D.wordM (S.masks 2) i)
    rw [h0]; ring
  have hSG_iff : ∀ i : D.Idx, i.1 ∈ S_G ↔ X₀ i = lam₀ := by
    intro i
    have hmemG : (D.p i.1).x ∈ G ↔ dotE ν (S.labelPt (D.p i.1).x) = 0 := by
      rw [S.mem_planeSpace_iff Psub (D.nz i.1 i.2).1]
      constructor
      · intro h; exact h ν (Submodule.subset_span (Set.mem_singleton ν))
      · intro h y hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [dotE_smul_left, h, mul_zero]
    have hdot_eq : dotE ν (S.labelPt (D.p i.1).x) = lam₀ + X₀ i := by
      rw [← hmWord_ν i]
      simp only [dotE, C1Setup.mWord, C1Setup.labelPt, Decomp.wordM, Decomp.aL, Fin.sum_univ_three,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [S_G, Finset.mem_filter, i.2, true_and, hmemG, hdot_eq]
    constructor
    · intro h
      have h' := eq_neg_of_add_eq_zero_right h
      simpa [CharTwo.neg_eq] using h'
    · intro h; rw [h]; exact CharTwo.add_self_eq_zero lam₀
  -- 4. Pick `x ∈ D₀ = valueSlice D lam₀` with `M x` of dimension 2 and `ker (u ↦ m_u * x) = span {ν}`.
  let D₀ := valueSlice (D.Dsub S.masks) X₀ lam₀
  let E₀ := valueSlice (D.Esub S.masks) X₀ lam₀
  have hx_exists : ∃ x : D.Idx → F, x ∈ D₀ ∧ ∃ j : Fin 3, D.wordM (S.masks j) * x ∉ D₀ := by
    by_contra hall
    push Not at hall
    have hle : E₀ ≤ D₀ := by
      change valueSlice (D.Esub S.masks) X₀ lam₀ ≤ D₀
      rw [← hmul_slice_eq lam₀]
      apply iSup_le; intro j
      rintro _ ⟨x, hx, rfl⟩
      exact hall x hx j
    have hmono := Submodule.finrank_mono hle
    change finrank F E₀ = finrank F D₀ + 1 at hgrow0
    omega
  obtain ⟨x, hxD₀, j₀, hj₀_not⟩ := hx_exists
  have hxD : x ∈ D.Dsub S.masks := hxD₀.1
  let mulX : (Fin 3 → F) →ₗ[F] (D.Idx → F) :=
    { toFun := fun u => S.mWord D u * x
      map_add' := fun u₁ u₂ => by rw [S.mWord_add, add_mul]
      map_smul' := fun c u => by rw [S.mWord_smul]; funext i; simp [mul_assoc] }
  have hν_ker : ν ∈ LinearMap.ker mulX := by
    rw [LinearMap.mem_ker]
    funext i
    simp only [mulX, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Pi.zero_apply]
    by_cases hi : X₀ i = lam₀
    · rw [hmWord_ν i, hi, CharTwo.add_self_eq_zero, zero_mul]
    · rw [hxD₀.2 i hi, mul_zero]
  have hrg_ge2 : 2 ≤ finrank F (LinearMap.range mulX) := by
    have hx_in : x ∈ LinearMap.range mulX := by
      refine ⟨Pi.single 0 1, ?_⟩
      change S.mWord D (Pi.single 0 1) * x = x
      rw [S.mWord_single, D.wordM_L, one_mul]
    have hj_in : D.wordM (S.masks j₀) * x ∈ LinearMap.range mulX :=
      ⟨Pi.single j₀ 1, by simp [mulX, S.mWord_single]⟩
    have hx_ne : x ≠ 0 := by intro h0; apply hj₀_not; rw [h0, mul_zero]; exact D₀.zero_mem
    have hnot_span : D.wordM (S.masks j₀) * x ∉ Submodule.span F ({x} : Set (D.Idx → F)) := by
      intro hm; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
      exact hj₀_not (hc ▸ D₀.smul_mem c hxD₀)
    have hlt : finrank F (Submodule.span F ({x} : Set (D.Idx → F))) <
        finrank F (LinearMap.range mulX) := by
      have hle : Submodule.span F ({x} : Set (D.Idx → F)) ≤ LinearMap.range mulX := by
        rw [Submodule.span_le]; rintro _ rfl; exact hx_in
      by_contra hge
      have hmono := Submodule.finrank_mono hle
      have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
      exact hnot_span (heq.symm ▸ hj_in)
    rw [finrank_span_singleton hx_ne] at hlt
    omega
  have hker_eq : LinearMap.ker mulX = Submodule.span F ({ν} : Set (Fin 3 → F)) := by
    have hle : Submodule.span F ({ν} : Set (Fin 3 → F)) ≤ LinearMap.ker mulX := by
      rw [Submodule.span_le]; rintro _ rfl; exact hν_ker
    have hrn := mulX.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at hrn
    apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    rw [finrank_span_singleton hν_ne]
    have hmono := Submodule.finrank_mono hle
    rw [finrank_span_singleton hν_ne] at hmono
    omega
  have hrg_dim2 : finrank F (LinearMap.range mulX) = 2 := by
    have hrn := mulX.finrank_range_add_finrank_ker
    rw [hker_eq, finrank_span_singleton hν_ne, Module.finrank_fintype_fun_eq_card F,
      Fintype.card_fin] at hrn
    omega
  -- 5. By `recip1`, `⨆ u, colSpanMat (Cx x u) = Psub`, and every `h ∈ U_F` has `colSpanMat (H h) ≤ Psub`.
  let UF : Submodule F (C → F) :=
    { carrier := { h | ∀ i : D.Idx, i.1 ∉ S_G → D.gammaLin h i = 0 }
      zero_mem' := fun _ _ => by simp
      add_mem' := fun {h₁ h₂} h1 h2 i hi => by
        rw [map_add, Pi.add_apply, h1 i hi, h2 i hi, add_zero]
      smul_mem' := fun c h hh i hi => by
        rw [map_smul, Pi.smul_apply, hh i hi, smul_zero] }
  have hUF_col : ∀ h ∈ UF, colSpanMat (S.HMatLin h) ≤ Psub := by
    intro h hh
    -- Prove `Matrix.vecMul ν (S.HMatLin h) = 0`, so every column of `H(h)` lies in `ν⊥ = Psub`.
    have hνH : Matrix.vecMul ν (S.HMatLin h) = 0 := by
      have hsum : ∑ k : Fin 3, (Matrix.vecMul ν (S.HMatLin h) k) • (S.eX k).1 = 0 := by
        calc
          ∑ k : Fin 3, (Matrix.vecMul ν (S.HMatLin h) k) • (S.eX k).1
              = ∑ j : Fin 3, ν j • ∑ k : Fin 3, S.HMatLin h j k • (S.eX k).1 := by
                funext b
                simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                  sum_mul, mul_sum]
                rw [sum_comm]
                apply sum_congr rfl; intro j _
                apply sum_congr rfl; intro k _; ring
          _ = ∑ j : Fin 3, ν j • sliceAdj T (S.masks j) h := by
                apply sum_congr rfl; intro j _; rw [S.HMatLin_sum_eX]
          _ = 0 := by
                funext b
                simp_rw [D.sliceAdj_eq]
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, Pi.zero_apply]
                rw [sum_comm]
                apply sum_eq_zero; intro i _
                have hcomb : ∑ j : Fin 3, ν j * (f2Hom F ((D.p i.1).y b) *
                    D.wordM (S.masks j) i * D.gammaLin h i) =
                    f2Hom F ((D.p i.1).y b) * S.mWord D ν i * D.gammaLin h i := by
                  conv_rhs => rw [C1Setup.mWord]
                  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
                  apply sum_congr rfl; intro j _; ring
                rw [hcomb]
                by_cases hi : i.1 ∈ S_G
                · rw [hmWord_ν i, (hSG_iff i).mp hi, CharTwo.add_self_eq_zero, mul_zero, zero_mul]
                · rw [hh i hi, mul_zero]
      have hsub : ∑ k : Fin 3, (Matrix.vecMul ν (S.HMatLin h) k) • S.eX k = 0 :=
        Subtype.ext (by rw [Submodule.coe_sum]; exact hsum)
      funext k
      exact Fintype.linearIndependent_iff.mp S.eX.linearIndependent _ hsub k
    rintro _ ⟨v, rfl⟩ y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [dotE_smul_left]
    have h0 : dotE ν ((S.HMatLin h).mulVec v) = 0 := by
      have h1 : dotE ν ((S.HMatLin h).mulVec v) = dotE (Matrix.vecMul ν (S.HMatLin h)) v := by
        simp only [dotE, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_sum, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl; intro k _
        apply sum_congr rfl; intro j _; ring
      rw [h1, hνH, dotE_zero_left]
    change c * dotE ν ((S.HMatLin h).mulVec v) = 0
    rw [h0, mul_zero]
  have hCx_span_eq : (⨆ u : Fin 3 → F, colSpanMat (S.Cx D ⟨x, hxD⟩ u)) = Psub := by
    have horth_eq : orthE (⨆ u : Fin 3 → F, colSpanMat (S.Cx D ⟨x, hxD⟩ u)) =
        Submodule.span F ({ν} : Set (Fin 3 → F)) := by
      ext w
      simp only [mem_orthE]
      constructor
      · intro hw
        have hwC : ∀ u : Fin 3 → F, Matrix.vecMul w (S.Cx D ⟨x, hxD⟩ u) = 0 := by
          intro u; funext k
          have hcol : (fun j => S.Cx D ⟨x, hxD⟩ u j k) ∈
              ⨆ u' : Fin 3 → F, colSpanMat (S.Cx D ⟨x, hxD⟩ u') :=
            Submodule.mem_iSup_of_mem u ⟨Pi.single k 1, by
              funext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
          have h0 := hw _ hcol
          rw [dotE_comm] at h0
          exact h0
        have hCw0 : S.Cx D ⟨x, hxD⟩ w = 0 := by
          ext i k
          have h1 := congrFun (S.recip1 D ⟨x, hxD⟩ w (Pi.single i 1)) k
          have hlhs : Matrix.vecMul (Pi.single i 1) (S.Cx D ⟨x, hxD⟩ w) k =
              S.Cx D ⟨x, hxD⟩ w i k := by
            simp only [Matrix.vecMul, dotProduct]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [hji]
            · intro hnot; exact (hnot (mem_univ i)).elim
          rw [← hlhs, h1, hwC (Pi.single i 1)]; rfl
        have hh0 : S.hOf D ⟨x, hxD⟩ w = 0 := S.HMatLin_injective (by rw [map_zero]; exact hCw0)
        have hmw0 : S.mWord D w * x = 0 := by
          have h := S.gammaLin_hOf D ⟨x, hxD⟩ w
          rw [hh0, map_zero] at h; exact h.symm
        rw [← hker_eq]; exact hmw0
      · intro hw
        rw [← hker_eq] at hw
        have hh0 : S.hOf D ⟨x, hxD⟩ w = 0 := D.gammaLin_injective S.concC (by
          rw [S.gammaLin_hOf, map_zero]; exact hw)
        have hCw0 : S.Cx D ⟨x, hxD⟩ w = 0 := by simp [C1Setup.Cx, hh0]
        intro y hy
        have hle : (⨆ u : Fin 3 → F, colSpanMat (S.Cx D ⟨x, hxD⟩ u)) ≤
            orthE (Submodule.span F ({w} : Set (Fin 3 → F))) := by
          apply iSup_le; intro u
          rintro _ ⟨v, rfl⟩ z hz
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
          rw [dotE_smul_left]
          have h0 : dotE w ((S.Cx D ⟨x, hxD⟩ u).mulVec v) = 0 := by
            have h1 : dotE w ((S.Cx D ⟨x, hxD⟩ u).mulVec v) =
                dotE (Matrix.vecMul w (S.Cx D ⟨x, hxD⟩ u)) v := by
              simp only [dotE, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_sum, sum_mul]
              rw [sum_comm]; apply sum_congr rfl; intro k _; apply sum_congr rfl; intro j _; ring
            rw [h1, S.recip1 D ⟨x, hxD⟩ u w, hCw0, Matrix.vecMul_zero, dotE_zero_left]
          change c * dotE w ((S.Cx D ⟨x, hxD⟩ u).mulVec v) = 0
          rw [h0, mul_zero]
        rw [dotE_comm]
        exact hle hy w (Submodule.subset_span (Set.mem_singleton w))
    rw [← orthE_orthE (⨆ u : Fin 3 → F, colSpanMat (S.Cx D ⟨x, hxD⟩ u)), horth_eq]
  -- Binary descent of `UF`: `W_G` lifts to a basis of `UF`, and `⨆ h ∈ W_G, colSpanMat (HBin h) = Psub`!
  have hdesc := D.gamma_support_binary_descent S_G
  have hdesc_eq : UF = Submodule.span F (liftVec F '' (W_G : Set (Vec C))) := hdesc.1
  have hWG_span_Psub : (⨆ h ∈ W_G, colSpanMat (S.HBin h)) = Psub := by
    apply le_antisymm
    · apply iSup₂_le; intro h hh
      apply hUF_col (liftVec F h)
      rw [hdesc_eq]
      exact Submodule.subset_span ⟨h, hh, rfl⟩
    · rw [← hCx_span_eq]
      apply iSup_le; intro u
      have hu_mem : S.hOf D ⟨x, hxD⟩ u ∈ UF := by
        intro i hi
        rw [S.gammaLin_hOf]
        simp only [Pi.mul_apply]
        rw [hxD₀.2 i (fun hEq => hi ((hSG_iff i).mpr hEq)), mul_zero]
      have hu_bin : S.hOf D ⟨x, hxD⟩ u ∈ Submodule.span F (liftVec F '' (W_G : Set (Vec C))) := by
        rwa [← hdesc_eq]
      have hle_span : ∀ h' ∈ Submodule.span F (liftVec F '' (W_G : Set (Vec C))),
          colSpanMat (S.HMatLin h') ≤ ⨆ h ∈ W_G, colSpanMat (S.HBin h) := by
        intro h' hh'
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hh'
        · rintro _ ⟨h, hh, rfl⟩
          exact le_iSup₂_of_le h hh le_rfl
        · simp [colSpanMat]
        · intro h₁ h₂ _ _ ih1 ih2
          rintro _ ⟨v, rfl⟩
          change (S.HMatLin (h₁ + h₂)).mulVec v ∈ _
          rw [map_add, Matrix.add_mulVec]
          exact Submodule.add_mem _ (ih1 ⟨v, rfl⟩) (ih2 ⟨v, rfl⟩)
        · intro c h₁ _ ih1
          rintro _ ⟨v, rfl⟩
          change (S.HMatLin (c • h₁)).mulVec v ∈ _
          rw [map_smul, Matrix.smul_mulVec]
          exact Submodule.smul_mem _ c (ih1 ⟨v, rfl⟩)
      exact hle_span _ hu_bin
  -- 6. Deduce that `Psub` is a listed left plane (`S.isListedLeftPlane Psub`).
  have hPsub_listed : S.isListedLeftPlane Psub := by
    refine ⟨hPsub_dim, ?_⟩
    by_cases hr2 : ∃ h ∈ W_G, (S.HBin h).rank = 2
    · left
      obtain ⟨h, hh, hrank2⟩ := hr2
      refine ⟨h, hrank2, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
      · rw [← hWG_span_Psub]; exact le_iSup₂_of_le h hh le_rfl
      · rw [finrank_colSpanMat, hrank2, hPsub_dim]
    · right
      push Not at hr2
      -- Every nonzero `h ∈ W_G` has `colSpanMat (HBin h) ≤ Psub` (rank ≤ 2), `HBin h ≠ 0` (rank ≥ 1),
      -- and `rank ≠ 2`, hence `S.isRankOne h`!
      have hall_r1 : ∀ h ∈ W_G, h ≠ 0 → S.isRankOne h := by
        intro h hh hne
        have hle2 : (S.HBin h).rank ≤ 2 := by
          have hsub : colSpanMat (S.HBin h) ≤ Psub := by
            rw [← hWG_span_Psub]; exact le_iSup₂_of_le h hh le_rfl
          have hmono := Submodule.finrank_mono hsub
          rw [finrank_colSpanMat, hPsub_dim] at hmono; exact hmono
        have hne0 : S.HBin h ≠ 0 := by
          intro h0
          exact hne (liftVec_injective F (S.HMatLin_injective (by
            rw [liftVec_zero, map_zero]; exact h0)))
        have hpos : 0 < (S.HBin h).rank := by
          by_contra h0
          have hr0 : (S.HBin h).rank = 0 := by omega
          have hbot : LinearMap.range (S.HBin h).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
          apply hne0; ext i j
          have hm : (S.HBin h).mulVec (Pi.single j 1) ∈ (⊥ : Submodule F (Fin 3 → F)) := by
            rw [← hbot]; exact ⟨Pi.single j 1, rfl⟩
          rw [Submodule.mem_bot] at hm
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hm i
        have hne2 := hr2 h hh
        change (S.HBin h).rank = 1
        omega
      -- There must be two nonzero `h₁, h₂ ∈ W_G` with `pDir h₁ ≠ pDir h₂` (else sup has dim ≤ 1).
      have hWG_ne : W_G ≠ ⊥ := by
        intro hbot
        have h0 : Psub = ⊥ := by
          rw [← hWG_span_Psub, eq_bot_iff]
          apply iSup₂_le; intro h hh
          rw [hbot, Submodule.mem_bot] at hh
          simp [hh, C1Setup.HBin, liftVec_zero, colSpanMat]
        rw [h0, finrank_bot] at hPsub_dim; omega
      obtain ⟨h₁, hh₁, hh₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWG_ne
      have hr1_1 := hall_r1 h₁ hh₁ hh₁_ne
      have hex_h₂ : ∃ h₂ ∈ W_G, h₂ ≠ 0 ∧ S.pDir h₁ ≠ S.pDir h₂ := by
        by_contra hall
        push Not at hall
        have hle_p1 : Psub ≤ Submodule.span F ({S.pDir h₁} : Set (Fin 3 → F)) := by
          rw [← hWG_span_Psub]
          apply iSup₂_le; intro h hh
          by_cases h0 : h = 0
          · simp [h0, C1Setup.HBin, liftVec_zero, colSpanMat]
          · have hr1 := hall_r1 h hh h0
            have hp_eq := (hall h hh h0).symm
            rintro _ ⟨v, rfl⟩
            rw [S.HBin_eq_vecMulVec hr1, hp_eq]
            have hcol : (Matrix.vecMulVec (S.pDir h₁) (S.tDir h)).mulVec v =
                dotE (S.tDir h) v • S.pDir h₁ := by
              funext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, dotE,
                Pi.smul_apply, smul_eq_mul, sum_mul]
              apply sum_congr rfl; intro k _; ring
            change (Matrix.vecMulVec (S.pDir h₁) (S.tDir h)).mulVec v ∈ _
            rw [hcol]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        have hmono := Submodule.finrank_mono hle_p1
        have hp1_ne : S.pDir h₁ ≠ 0 := fun h0 =>
          one_ne_zero (by rw [← S.pDir_zero_eq_one hr1_1, h0]; rfl)
        rw [hPsub_dim, finrank_span_singleton hp1_ne] at hmono
        omega
      obtain ⟨h₂, hh₂, hh₂_ne, hne_p⟩ := hex_h₂
      have hr1_2 := hall_r1 h₂ hh₂ hh₂_ne
      have hcol_le : ∀ h, S.isRankOne h → h ∈ W_G → S.pDir h ∈ Psub := by
        intro h hr1 hh
        have hsub : colSpanMat (S.HBin h) ≤ Psub := by
          rw [← hWG_span_Psub]; exact le_iSup₂_of_le h hh le_rfl
        have ht_ne := S.tDir_ne_zero (S.ne_zero_of_isRankOne hr1)
        obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 3, S.tDir h k₀ ≠ 0 := by
          by_contra hall'; push Not at hall'; exact ht_ne (funext hall')
        have hm : (S.tDir h k₀ • S.pDir h) ∈ colSpanMat (S.HBin h) := by
          refine ⟨Pi.single k₀ 1, ?_⟩
          funext i
          rw [S.HBin_eq_vecMulVec hr1]
          simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply, mul_comm]
        have hsm := Psub.smul_mem (S.tDir h k₀)⁻¹ (hsub hm)
        rwa [inv_smul_smul₀ hk₀] at hsm
      have hp_li : LinearIndependent F ![S.pDir h₁, S.pDir h₂] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 := congrFun hc 0
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, S.pDir_zero_eq_one hr1_1,
          S.pDir_zero_eq_one hr1_2, mul_one, Pi.zero_apply] at h0
        have hc_eq : c 0 = c 1 := by
          simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h0
        have hdiff : c 0 • (S.pDir h₁ + S.pDir h₂) = 0 := by
          funext i
          have hi := congrFun hc i
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc_eq] at hi ⊢
          rw [← mul_add] at hi; exact hi
        have hsum_ne : S.pDir h₁ + S.pDir h₂ ≠ 0 := by
          intro h0'; apply hne_p; funext i
          have hi := congrFun h0' i
          simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left hi
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hdiff).resolve_right hsum_ne
        intro k; fin_cases k <;> [exact hc0; exact hc_eq.symm.trans hc0]
      refine ⟨h₁, h₂, hr1_1, hr1_2, hne_p, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
      · rw [Submodule.span_le]
        rintro _ (rfl | rfl)
        · exact hcol_le h₁ hr1_1 hh₁
        · exact hcol_le h₂ hr1_2 hh₂
      · have hpair : ({S.pDir h₁, S.pDir h₂} : Set (Fin 3 → F)) =
            Set.range ![S.pDir h₁, S.pDir h₂] := by
          ext v; constructor
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
          · rintro ⟨k, rfl⟩; fin_cases k <;> [exact Or.inl rfl; exact Or.inr rfl]
        rw [hpair, finrank_span_eq_card hp_li, Fintype.card_fin, hPsub_dim]
  -- 7. Apply C2's Two-Space Capacity Lemma to `Psub`: `t_G ≤ 7, δ_G ≤ 2`, forcing
  --    `δ_G = 2`, `dim E₀ = 2`, `dim D₀ = 1`, and `range mulX = E₀ = UF.map D.gammaLin`.
  have hPcap := (ev.hLeftPlaneCap Psub hPsub_listed).apply S.concC D.s D.p hs D.eq
  have hmulX_le_E₀ : LinearMap.range mulX ≤ E₀ := by
    change LinearMap.range mulX ≤ valueSlice (D.Esub S.masks) X₀ lam₀
    rw [← hmul_slice_eq lam₀]
    rintro _ ⟨u, rfl⟩
    change S.mWord D u * x ∈ D.mulM S.masks D₀
    rw [C1Setup.mWord, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h1 : (u i • D.wordM (S.masks i)) * x = u i • (D.wordM (S.masks i) * x) := by
      funext s'; simp [mul_assoc]
    rw [h1]
    exact Submodule.smul_mem _ _ (le_iSup (fun j : Fin 3 =>
      D₀.map (diagMul (D.wordM (S.masks j)))) i ⟨x, hxD₀, rfl⟩)
  have hE₀_le_UF : E₀ ≤ UF.map D.gammaLin := by
    intro v hv
    have hvN : v ∈ D.Nsub := D.mulM_conductor_le S.masks D.Nsub hv.1
    obtain ⟨h, rfl⟩ := hvN
    refine ⟨h, ?_, rfl⟩
    intro i hi
    exact hv.2 i (fun hEq => hi ((hSG_iff i).mpr hEq))
  have hUF_dim : finrank F (UF.map D.gammaLin) = finrank K W_G := by
    rw [(Submodule.equivMapOfInjective D.gammaLin (D.gammaLin_injective S.concC) UF).finrank_eq.symm]
    exact hdesc.2
  have hWG_dim2 : finrank K W_G = 2 := by
    have h1 := Submodule.finrank_mono hmulX_le_E₀
    have h2 := Submodule.finrank_mono hE₀_le_UF
    have h3 : finrank K W_G ≤ 2 := hPcap.2
    omega
  have hE₀_dim2 : finrank F E₀ = 2 := by
    have h1 := Submodule.finrank_mono hmulX_le_E₀
    have h2 := Submodule.finrank_mono hE₀_le_UF
    omega
  have hD₀_dim1 : finrank F D₀ = 1 := by
    change finrank F E₀ = finrank F D₀ + 1 at hgrow0
    omega
  have hmulX_eq_UF : LinearMap.range mulX = UF.map D.gammaLin :=
    Submodule.eq_of_le_of_finrank_eq (hmulX_le_E₀.trans hE₀_le_UF) (by rw [hrg_dim2, hUF_dim, hWG_dim2])
  -- 8. No listed point `p ∈ Psub` has `t_{G_p} = 3` (all have `δ = 0`, hence `t ≤ 2`).
  have hpt_le2 : ∀ h_p : Vec C, S.isRankOne h_p → S.pDir h_p ∈ Psub →
      (D.s.filter fun i => (D.p i).x ∈ S.pointSpace (S.pDir h_p)).card ≤ 2 := by
    intro h_p hr1_p hp_in
    let Sp := D.s.filter fun i => (D.p i).x ∈ S.pointSpace (S.pDir h_p)
    let Wp := supportedTests D.s D.p Sp
    have hcap_p := (ev.hLeftPtCap h_p hr1_p).apply S.concC D.s D.p hs D.eq
    rw [(ev.hRank1_supp h_p hr1_p).2.2] at hcap_p
    have hWp_zero : finrank K Wp = 0 := by
      by_contra hne0
      have hWp_ne : Wp ≠ ⊥ := by intro hbot; rw [hbot, finrank_bot] at hne0; exact hne0 rfl
      obtain ⟨hw, hhw, hhw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWp_ne
      let v := D.gammaLin (liftVec F hw)
      have hv_ne : v ≠ 0 := fun h0 => hhw_ne (liftVec_injective F
        (D.gammaLin_injective S.concC (by rw [liftVec_zero, map_zero]; exact h0)))
      have hv_supp : ∀ i : D.Idx, i.1 ∉ Sp → v i = 0 := by
        intro i hi
        have h0 : dot hw (D.p i.1).z = 0 := hhw i.1 (Finset.mem_sdiff.mpr ⟨i.2, hi⟩)
        rw [show v i = D.aL i * f2Hom F (dot hw (D.p i.1).z) from gammaLin_liftVec_apply D hw i,
          h0, f2Hom_zero, mul_zero]
      have hv_mul : ∀ k : Fin 3, D.wordM (S.masks k) * v = S.pDir h_p k • v := by
        intro k; funext i
        by_cases hi : i.1 ∈ Sp
        · have hmem := (Finset.mem_filter.mp hi).2
          have hpt_eq := (S.mem_pointSpace_iff (D.nz i.1 i.2).1).mp hmem
          have hwk : D.wordM (S.masks k) i = S.pDir h_p k := by
            have := congrFun hpt_eq k; exact this
          simp [hwk]
        · simp [hv_supp i hi]
      have hvD : v ∈ D.Dsub S.masks := by
        rw [Decomp.Dsub, D.mem_conductor S.masks]; intro k
        rw [hv_mul k]; exact D.Nsub.smul_mem _ ⟨liftVec F hw, rfl⟩
      have hvD₀ : v ∈ D₀ := by
        refine ⟨hvD, fun i hi => hv_supp i (fun hiSp => hi ?_)⟩
        have hle_G : S.pointSpace (S.pDir h_p) ≤ G := S.pointSpace_le_planeSpace hp_in
        exact (hSG_iff i).mp (Finset.mem_filter.mpr ⟨i.2, hle_G (Finset.mem_filter.mp hiSp).2⟩)
      have hD₀_eq : D₀ = Submodule.span F ({v} : Set (D.Idx → F)) :=
        (Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (by rintro _ rfl; exact hvD₀))
          (by rw [finrank_span_singleton hv_ne, hD₀_dim1])).symm
      have hE₀_le_D₀ : E₀ ≤ D₀ := by
        change valueSlice (D.Esub S.masks) X₀ lam₀ ≤ D₀
        rw [← hmul_slice_eq lam₀]
        change D.mulM S.masks D₀ ≤ D₀
        rw [hD₀_eq]
        apply iSup_le; intro k
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        change D.wordM (S.masks k) * (c • v) ∈ _
        have h1 : D.wordM (S.masks k) * (c • v) = (c * S.pDir h_p k) • v := by
          funext i
          have hi := congrFun (hv_mul k) i
          simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          calc D.wordM (S.masks k) i * (c * v i) = c * (D.wordM (S.masks k) i * v i) := by ring
            _ = c * (S.pDir h_p k * v i) := by rw [hi]
            _ = c * S.pDir h_p k * v i := by ring
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
      have hmono := Submodule.finrank_mono hE₀_le_D₀
      omega
    have h1 : Sp.card ≤ 3 := hcap_p.1
    have h3 : Sp.card = 3 → finrank K Wp = 1 := hcap_p.2.2
    change Sp.card ≤ 2
    omega
  -- 9. Take binary basis `h₁, h₂` of `W_G` (`dim = 2`), prove `6 ≤ finrank K (jointA T W_G)`.
  let bW := Module.finBasisOfFinrankEq K W_G hWG_dim2
  let h₁ : Vec C := (bW 0).1
  let h₂ : Vec C := (bW 1).1
  have hh₁_mem : h₁ ∈ W_G := (bW 0).2
  have hh₂_mem : h₂ ∈ W_G := (bW 1).2
  have hh₁_ne : h₁ ≠ 0 := fun h0 => (bW.ne_zero 0) (Subtype.ext h0)
  have hh₂_ne : h₂ ≠ 0 := fun h0 => (bW.ne_zero 1) (Subtype.ext h0)
  have hh₁₂_ne : h₁ + h₂ ≠ 0 := by
    intro h0
    have hlin : (1 : K) • bW 0 + (1 : K) • bW 1 = 0 := Subtype.ext (by simpa using h0)
    have hc := Fintype.linearIndependent_iff.mp bW.linearIndependent ![1, 1]
      (by simpa [Fin.sum_univ_two] using hlin) 0
    exact one_ne_zero hc
  have hWG_le_HG : W_G ≤ Hsub T G := (coupled_substitution_bounds S.concC D.s D.p D.eq G 0
    (fun _ _ => Nat.zero_le _)).1
  have hjointA_ge6 : 6 ≤ finrank K (jointA T W_G) := by
    by_cases h1r : S.isRankOne h₁
    · by_cases h2r : S.isRankOne h₂
      · -- Both `h₁, h₂` are rank-1; check `pDir h₁ ≠ pDir h₂` (since `colSpan h₁ ⊔ colSpan h₂ = Psub`).
        have hp_in : ∀ h, S.isRankOne h → h ∈ W_G → S.pDir h ∈ Psub := by
          intro h hr1 hh
          have hsub : colSpanMat (S.HBin h) ≤ Psub := by
            rw [← hWG_span_Psub]; exact le_iSup₂_of_le h hh le_rfl
          have ht_ne := S.tDir_ne_zero (S.ne_zero_of_isRankOne hr1)
          obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 3, S.tDir h k₀ ≠ 0 := by
            by_contra hall'; push Not at hall'; exact ht_ne (funext hall')
          have hm : (S.tDir h k₀ • S.pDir h) ∈ colSpanMat (S.HBin h) := by
            refine ⟨Pi.single k₀ 1, ?_⟩
            funext i; rw [S.HBin_eq_vecMulVec hr1]
            simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply, mul_comm]
          have hsm := Psub.smul_mem (S.tDir h k₀)⁻¹ (hsub hm)
          rwa [inv_smul_smul₀ hk₀] at hsm
        have hp_ne : S.pDir h₁ ≠ S.pDir h₂ := by
          intro hEq
          have hle_p1 : Psub ≤ Submodule.span F ({S.pDir h₁} : Set (Fin 3 → F)) := by
            rw [← hWG_span_Psub]
            apply iSup₂_le; intro h hh
            have hdecomp : h = bW.repr ⟨h, hh⟩ 0 • h₁ + bW.repr ⟨h, hh⟩ 1 • h₂ := by
              have hrep := congrArg Subtype.val (bW.sum_repr ⟨h, hh⟩)
              rw [Fin.sum_univ_two] at hrep; exact hrep.symm
            have hM : S.HBin h = f2Hom F (bW.repr ⟨h, hh⟩ 0) • S.HBin h₁ +
                f2Hom F (bW.repr ⟨h, hh⟩ 1) • S.HBin h₂ := by
              unfold C1Setup.HBin
              conv_lhs => rw [hdecomp]
              rw [liftVec_add, liftVec_smul, liftVec_smul, map_add, map_smul, map_smul]
            rintro _ ⟨v, rfl⟩
            rw [hM, S.HBin_eq_vecMulVec h1r, S.HBin_eq_vecMulVec h2r, ← hEq]
            have hcol : ∀ (q : Fin 3 → F), (Matrix.vecMulVec (S.pDir h₁) q).mulVec v =
                dotE q v • S.pDir h₁ := fun q => by
              funext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, dotE,
                Pi.smul_apply, smul_eq_mul, sum_mul]
              apply sum_congr rfl; intro k _; ring
            change ((f2Hom F (bW.repr ⟨h, hh⟩ 0) • Matrix.vecMulVec (S.pDir h₁) (S.tDir h₁) +
                f2Hom F (bW.repr ⟨h, hh⟩ 1) • Matrix.vecMulVec (S.pDir h₁) (S.tDir h₂)).mulVec v) ∈ _
            rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hcol, hcol]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
              (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
          have hmono := Submodule.finrank_mono hle_p1
          have hp1_ne : S.pDir h₁ ≠ 0 := fun h0 =>
            one_ne_zero (by rw [← S.pDir_zero_eq_one h1r, h0]; rfl)
          rw [hPsub_dim, finrank_span_singleton hp1_ne] at hmono; omega
        have h6 := ev.hLeftPlane_pair Psub hPsub_listed h₁ h₂ h1r h2r
          (hp_in h₁ h1r hh₁_mem) (hp_in h₂ h2r hh₂_mem) hp_ne
        have hle : outColSpan T h₁ ⊔ outColSpan T h₂ ≤ jointA T W_G :=
          sup_le (le_iSup₂_of_le h₁ hh₁_mem le_rfl) (le_iSup₂_of_le h₂ hh₂_mem le_rfl)
        exact h6.trans (Submodule.finrank_mono hle)
      · have h6 := ev.hLeftPlane_nonr1 Psub hPsub_listed h₂ (hWG_le_HG hh₂_mem) hh₂_ne h2r
        exact h6.trans (Submodule.finrank_mono (le_iSup₂_of_le h₂ hh₂_mem le_rfl))
    · have h6 := ev.hLeftPlane_nonr1 Psub hPsub_listed h₁ (hWG_le_HG hh₁_mem) hh₁_ne h1r
      exact h6.trans (Submodule.finrank_mono (le_iSup₂_of_le h₁ hh₁_mem le_rfl))
  -- 10. Write `γ(h_1) = m_{u_1} * x`, `γ(h_2) = m_{u_2} * x` and partition active coordinates
  --     `S_act` into the 3 monochromatic buckets `B10, B01, B11`.
  have hh_in_mulX : ∀ h ∈ W_G, ∃ u : Fin 3 → F, S.mWord D u * x = D.gammaLin (liftVec F h) := by
    intro h hh
    have hm : D.gammaLin (liftVec F h) ∈ LinearMap.range mulX := by
      rw [hmulX_eq_UF]
      exact ⟨liftVec F h, by rw [hdesc_eq]; exact Submodule.subset_span ⟨h, hh, rfl⟩, rfl⟩
    exact hm
  obtain ⟨u₁, hu₁⟩ := hh_in_mulX h₁ hh₁_mem
  obtain ⟨u₂, hu₂⟩ := hh_in_mulX h₂ hh₂_mem
  -- `{ν, u₁, u₂}` is linearly independent in `F³`!
  have hbasis3_li : LinearIndependent F ![ν, u₁, u₂] := by
    have hlift_li : LinearIndependent F ![liftVec F h₁, liftVec F h₂] := by
      have hK_li : LinearIndependent K ![h₁, h₂] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hlin : c 0 • bW 0 + c 1 • bW 1 = 0 := Subtype.ext (by
          simpa [Fin.sum_univ_two] using hc)
        exact Fintype.linearIndependent_iff.mp bW.linearIndependent c (by
          simpa [Fin.sum_univ_two] using hlin)
      have hlift_eq : ![liftVec F h₁, liftVec F h₂] = fun k : Fin 2 => liftVec F (![h₁, h₂] k) := by
        funext k; fin_cases k <;> rfl
      rw [hlift_eq]
      exact linearIndependent_liftVec F hK_li
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul0 : S.mWord D (c 0 • ν + c 1 • u₁ + c 2 • u₂) * x = 0 := by
      have hsum0 : c 0 • ν + c 1 • u₁ + c 2 • u₂ = 0 := by
        simpa [Fin.sum_univ_three] using hc
      rw [hsum0, show S.mWord D 0 = 0 from by simp [C1Setup.mWord], zero_mul]
    have hνx0 : S.mWord D ν * x = 0 := hν_ker
    have hgam0 : D.gammaLin (c 1 • liftVec F h₁ + c 2 • liftVec F h₂) = 0 := by
      rw [map_add, map_smul, map_smul, ← hu₁, ← hu₂]
      rw [S.mWord_add, S.mWord_add, S.mWord_smul, S.mWord_smul, S.mWord_smul,
        add_mul, add_mul] at hmul0
      have h1 : (c 0 • S.mWord D ν) * x = 0 := by
        funext i; have hi := congrFun hνx0 i; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hi ⊢; rw [mul_assoc, hi, mul_zero]
      rw [h1, zero_add] at hmul0
      convert hmul0 using 1
      funext i; simp
    have hcomb0 : c 1 • liftVec F h₁ + c 2 • liftVec F h₂ = 0 :=
      D.gammaLin_injective S.concC (by rw [map_zero]; exact hgam0)
    have hc12 := Fintype.linearIndependent_iff.mp hlift_li ![c 1, c 2]
      (by simpa [Fin.sum_univ_two] using hcomb0)
    have hc1 : c 1 = 0 := hc12 0
    have hc2 : c 2 = 0 := hc12 1
    have hc0 : c 0 = 0 := by
      have hsum0 : c 0 • ν + c 1 • u₁ + c 2 • u₂ = 0 := by simpa [Fin.sum_univ_three] using hc
      rw [hc1, hc2, zero_smul, zero_smul, add_zero, add_zero] at hsum0
      exact (smul_eq_zero.mp hsum0).resolve_right hν_ne
    intro k; fin_cases k <;> [exact hc0; exact hc1; exact hc2]
  let S_act : Finset ℕ := S_G.filter fun i => ∃ hi : i ∈ D.s, x ⟨i, hi⟩ ≠ 0
  have hSact_sub_SG : S_act ⊆ S_G := Finset.filter_subset _ _
  have hSact_sub_s : S_act ⊆ D.s := hSact_sub_SG.trans (Finset.filter_subset _ _)
  -- `W_G ≤ supportedTests D.s D.p S_act`.
  have hWG_supp_act : W_G ≤ supportedTests D.s D.p S_act := by
    have hh_supp : ∀ (h : Vec C) (u : Fin 3 → F), h ∈ W_G →
        S.mWord D u * x = D.gammaLin (liftVec F h) → h ∈ supportedTests D.s D.p S_act := by
      intro h u hh hu i hi
      rw [Finset.mem_sdiff] at hi
      by_cases hiSG : i ∈ S_G
      · have hx0 : x ⟨i, hi.1⟩ = 0 := by
          by_contra hne; exact hi.2 (Finset.mem_filter.mpr ⟨hiSG, hi.1, hne⟩)
        have hg0 : D.gammaLin (liftVec F h) ⟨i, hi.1⟩ = 0 := by
          rw [← hu]; simp [hx0]
        rw [gammaLin_liftVec_apply] at hg0
        have hf0 : f2Hom F (dot h (D.p i).z) = 0 :=
          (mul_eq_zero.mp hg0).resolve_left (D.aL_ne_zero ⟨i, hi.1⟩)
        exact (f2Hom_eq_zero_iff F).mp hf0
      · exact hh i (Finset.mem_sdiff.mpr ⟨hi.1, hiSG⟩)
    intro h hh
    have hdecomp : h = bW.repr ⟨h, hh⟩ 0 • h₁ + bW.repr ⟨h, hh⟩ 1 • h₂ := by
      have hrep := congrArg Subtype.val (bW.sum_repr ⟨h, hh⟩)
      rw [Fin.sum_univ_two] at hrep; exact hrep.symm
    rw [hdecomp]
    exact (supportedTests D.s D.p S_act).add_mem
      ((supportedTests D.s D.p S_act).smul_mem _ (hh_supp h₁ u₁ hh₁_mem hu₁))
      ((supportedTests D.s D.p S_act).smul_mem _ (hh_supp h₂ u₂ hh₂_mem hu₂))
  -- For every `i ∈ S_act`, `(dot h₁ z_i, dot h₂ z_i) ≠ (0, 0)`, and the pair uniquely determines `labelPt (D.p i).x`!
  have hact_nz : ∀ i ∈ S_act, dot h₁ (D.p i).z ≠ 0 ∨ dot h₂ (D.p i).z ≠ 0 := by
    intro i hi
    have hi_s : i ∈ D.s := hSact_sub_s hi
    have hi_SG : i ∈ S_G := hSact_sub_SG hi
    obtain ⟨_, hx_ne⟩ := (Finset.mem_filter.mp hi).2
    by_contra hboth
    push Not at hboth
    have hdot_ν : dotE ν (S.labelPt (D.p i).x) = 0 := by
      have h1 : S.mWord D ν ⟨i, hi_s⟩ = 0 := by
        rw [hmWord_ν, (hSG_iff ⟨i, hi_s⟩).mp hi_SG, CharTwo.add_self_eq_zero]
      simpa [dotE, C1Setup.mWord, C1Setup.labelPt, Decomp.wordM, Decomp.aL, Fin.sum_univ_three,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
    have hdot_u1 : dotE u₁ (S.labelPt (D.p i).x) = 0 := by
      have h1 := congrFun hu₁ ⟨i, hi_s⟩
      have hg0 : D.gammaLin (liftVec F h₁) ⟨i, hi_s⟩ = 0 := by
        rw [gammaLin_liftVec_apply, hboth.1, f2Hom_zero, mul_zero]
      rw [hg0] at h1
      have hmu0 : S.mWord D u₁ ⟨i, hi_s⟩ = 0 := (mul_eq_zero.mp h1).resolve_right hx_ne
      simpa [dotE, C1Setup.mWord, C1Setup.labelPt, Decomp.wordM, Decomp.aL, Fin.sum_univ_three,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hmu0
    have hdot_u2 : dotE u₂ (S.labelPt (D.p i).x) = 0 := by
      have h1 := congrFun hu₂ ⟨i, hi_s⟩
      have hg0 : D.gammaLin (liftVec F h₂) ⟨i, hi_s⟩ = 0 := by
        rw [gammaLin_liftVec_apply, hboth.2, f2Hom_zero, mul_zero]
      rw [hg0] at h1
      have hmu0 : S.mWord D u₂ ⟨i, hi_s⟩ = 0 := (mul_eq_zero.mp h1).resolve_right hx_ne
      simpa [dotE, C1Setup.mWord, C1Setup.labelPt, Decomp.wordM, Decomp.aL, Fin.sum_univ_three,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hmu0
    -- `{ν, u₁, u₂}` spans `F³`, so `labelPt (D.p i).x = 0`, contradicting `labelPt 0 = 1`!
    have htop : Submodule.span F (Set.range ![ν, u₁, u₂]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hbasis3_li, Fintype.card_fin,
          Module.finrank_fintype_fun_eq_card F, Fintype.card_fin])
    have horth : ∀ w : Fin 3 → F, dotE w (S.labelPt (D.p i).x) = 0 := by
      intro w
      have hw : w ∈ Submodule.span F (Set.range ![ν, u₁, u₂]) := by rw [htop]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨k, rfl⟩; fin_cases k <;> [exact hdot_ν; exact hdot_u1; exact hdot_u2]
      · exact dotE_zero_left _
      · intro a b _ _ ih1 ih2; rw [dotE_add_left, ih1, ih2, add_zero]
      · intro c a _ ih1; rw [dotE_smul_left, ih1, mul_zero]
    have h0 := congrFun (eq_zero_of_forall_dotE_eq_zero horth) 0
    rw [S.labelPt_zero (D.nz i hi_s).1] at h0
    exact one_ne_zero h0
  have hsame_pt : ∀ i ∈ S_act, ∀ j ∈ S_act,
      dot h₁ (D.p i).z = dot h₁ (D.p j).z → dot h₂ (D.p i).z = dot h₂ (D.p j).z →
      S.labelPt (D.p i).x = S.labelPt (D.p j).x := by
    intro i hi j hj hb1 hb2
    have hi_s : i ∈ D.s := hSact_sub_s hi
    have hj_s : j ∈ D.s := hSact_sub_s hj
    obtain ⟨_, hxi_ne⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨_, hxj_ne⟩ := (Finset.mem_filter.mp hj).2
    let ci : F := x ⟨i, hi_s⟩ * (D.aL ⟨i, hi_s⟩)⁻¹
    let cj : F := x ⟨j, hj_s⟩ * (D.aL ⟨j, hj_s⟩)⁻¹
    let diff : Fin 3 → F := ci • S.labelPt (D.p i).x - cj • S.labelPt (D.p j).x
    have hdot_eval : ∀ (m : ℕ) (hm : m ∈ D.s) (u : Fin 3 → F),
        dotE u (S.labelPt (D.p m).x) = S.mWord D u ⟨m, hm⟩ := fun m hm u => by
      simp only [dotE, C1Setup.mWord, C1Setup.labelPt, Decomp.wordM, Decomp.aL, Fin.sum_univ_three,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hdot_diff : ∀ w : Fin 3 → F, dotE w diff =
        ci * dotE w (S.labelPt (D.p i).x) - cj * dotE w (S.labelPt (D.p j).x) := fun w => by
      simp only [diff, dotE, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, mul_sum]
      congr 1 <;> (apply sum_congr rfl; intro k _; ring)
    have hkill_ν : dotE ν diff = 0 := by
      rw [hdot_diff, hdot_eval i hi_s, hdot_eval j hj_s, hmWord_ν, hmWord_ν,
        (hSG_iff ⟨i, hi_s⟩).mp (hSact_sub_SG hi), (hSG_iff ⟨j, hj_s⟩).mp (hSact_sub_SG hj),
        CharTwo.add_self_eq_zero, mul_zero, mul_zero, sub_self]
    have hkill_u : ∀ (u : Fin 3 → F) (h : Vec C), S.mWord D u * x = D.gammaLin (liftVec F h) →
        dot h (D.p i).z = dot h (D.p j).z → dotE u diff = 0 := by
      intro u h hu hbe
      rw [hdot_diff, hdot_eval i hi_s, hdot_eval j hj_s]
      have hmi : ci * S.mWord D u ⟨i, hi_s⟩ = f2Hom F (dot h (D.p i).z) := by
        have h1 : S.mWord D u ⟨i, hi_s⟩ * x ⟨i, hi_s⟩ = D.aL ⟨i, hi_s⟩ * f2Hom F (dot h (D.p i).z) := by
          rw [← gammaLin_liftVec_apply]; exact congrFun hu ⟨i, hi_s⟩
        calc
          ci * S.mWord D u ⟨i, hi_s⟩
              = (D.aL ⟨i, hi_s⟩)⁻¹ * (S.mWord D u ⟨i, hi_s⟩ * x ⟨i, hi_s⟩) := by simp only [ci]; ring
          _ = (D.aL ⟨i, hi_s⟩)⁻¹ * (D.aL ⟨i, hi_s⟩ * f2Hom F (dot h (D.p i).z)) := by rw [h1]
          _ = f2Hom F (dot h (D.p i).z) := inv_mul_cancel_left₀ (D.aL_ne_zero ⟨i, hi_s⟩) _
      have hmj : cj * S.mWord D u ⟨j, hj_s⟩ = f2Hom F (dot h (D.p j).z) := by
        have h1 : S.mWord D u ⟨j, hj_s⟩ * x ⟨j, hj_s⟩ = D.aL ⟨j, hj_s⟩ * f2Hom F (dot h (D.p j).z) := by
          rw [← gammaLin_liftVec_apply]; exact congrFun hu ⟨j, hj_s⟩
        calc
          cj * S.mWord D u ⟨j, hj_s⟩
              = (D.aL ⟨j, hj_s⟩)⁻¹ * (S.mWord D u ⟨j, hj_s⟩ * x ⟨j, hj_s⟩) := by simp only [cj]; ring
          _ = (D.aL ⟨j, hj_s⟩)⁻¹ * (D.aL ⟨j, hj_s⟩ * f2Hom F (dot h (D.p j).z)) := by rw [h1]
          _ = f2Hom F (dot h (D.p j).z) := inv_mul_cancel_left₀ (D.aL_ne_zero ⟨j, hj_s⟩) _
      rw [hmi, hmj, hbe, sub_self]
    have htop : Submodule.span F (Set.range ![ν, u₁, u₂]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hbasis3_li, Fintype.card_fin,
          Module.finrank_fintype_fun_eq_card F, Fintype.card_fin])
    have horth : ∀ w : Fin 3 → F, dotE w diff = 0 := by
      intro w
      have hw : w ∈ Submodule.span F (Set.range ![ν, u₁, u₂]) := by rw [htop]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨k, rfl⟩
        fin_cases k
        · exact hkill_ν
        · exact hkill_u u₁ h₁ hu₁ hb1
        · exact hkill_u u₂ h₂ hu₂ hb2
      · exact dotE_zero_left _
      · intro a b _ _ ih1 ih2; rw [dotE_add_left, ih1, ih2, add_zero]
      · intro c a _ ih1; rw [dotE_smul_left, ih1, mul_zero]
    have hdiff0 : diff = 0 := eq_zero_of_forall_dotE_eq_zero horth
    have hci_ne : ci ≠ 0 := mul_ne_zero hxi_ne (inv_ne_zero (D.aL_ne_zero ⟨i, hi_s⟩))
    have hc_eq : ci = cj := by
      have h0 := congrFun hdiff0 0
      simp only [diff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, S.labelPt_zero (D.nz i hi_s).1,
        S.labelPt_zero (D.nz j hj_s).1, mul_one, Pi.zero_apply] at h0
      exact sub_eq_zero.mp h0
    funext k
    have hk := congrFun hdiff0 k
    simp only [diff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hc_eq, Pi.zero_apply] at hk
    exact mul_left_cancel₀ hci_ne (sub_eq_zero.mp hk)
  -- Partition `S_act` into the 3 buckets `B10, B01, B11` and bound each bucket's `familySpan` dim ≤ 2!
  let B10 := S_act.filter fun i => dot h₁ (D.p i).z = 1 ∧ dot h₂ (D.p i).z = 0
  let B01 := S_act.filter fun i => dot h₁ (D.p i).z = 0 ∧ dot h₂ (D.p i).z = 1
  let B11 := S_act.filter fun i => dot h₁ (D.p i).z = 1 ∧ dot h₂ (D.p i).z = 1
  have hbucket_bound : ∀ (b1 b2 : K),
      let Bk := S_act.filter fun i => dot h₁ (D.p i).z = b1 ∧ dot h₂ (D.p i).z = b2
      finrank K (familySpan Bk (fun i => (D.p i).x)) ≤ 2 ∧
      (finrank K (familySpan Bk (fun i => (D.p i).x)) = 2 → Bk.card = 2) := by
    intro b1 b2 Bk
    by_cases hne : Bk.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hi₀_act : i₀ ∈ S_act := (Finset.mem_filter.mp hi₀).1
      have hi₀_s : i₀ ∈ D.s := hSact_sub_s hi₀_act
      let p₀ := S.labelPt (D.p i₀).x
      have hp₀_0 : p₀ 0 = 1 := S.labelPt_zero (D.nz i₀ hi₀_s).1
      have hp₀_in : p₀ ∈ Psub :=
        (S.mem_planeSpace_iff Psub (D.nz i₀ hi₀_s).1).mp (Finset.mem_filter.mp (hSact_sub_SG hi₀_act)).2
      have hBk_sub_pt : Bk ⊆ D.s.filter fun i => (D.p i).x ∈ S.pointSpace p₀ := by
        intro i hi
        have hi_act : i ∈ S_act := (Finset.mem_filter.mp hi).1
        have hi_s : i ∈ D.s := hSact_sub_s hi_act
        have hb_i := (Finset.mem_filter.mp hi).2
        have hb_0 := (Finset.mem_filter.mp hi₀).2
        have hpt := hsame_pt i hi_act i₀ hi₀_act (hb_i.1.trans hb_0.1.symm) (hb_i.2.trans hb_0.2.symm)
        exact Finset.mem_filter.mpr ⟨hi_s, (S.mem_pointSpace_iff (D.nz i hi_s).1).mpr hpt⟩
      have hspan_le : familySpan Bk (fun i => (D.p i).x) ≤ S.pointSpace p₀ := by
        rw [familySpan, Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp (hBk_sub_pt hi)).2
      by_cases hlist : S.isListedLeftPt p₀
      · obtain ⟨h_p, hr1_p, hp_eq⟩ := hlist
        have hcard_le2 : Bk.card ≤ 2 := by
          have hsub' : Bk ⊆ D.s.filter fun i => (D.p i).x ∈ S.pointSpace (S.pDir h_p) := by
            rwa [hp_eq]
          exact (Finset.card_le_card hsub').trans (hpt_le2 h_p hr1_p (hp_eq.symm ▸ hp₀_in))
        have hdim_le : finrank K (familySpan Bk (fun i => (D.p i).x)) ≤ Bk.card := familyBound Bk _
        exact ⟨hdim_le.trans hcard_le2, fun h2 => by omega⟩
      · have hdim_le1 : finrank K (familySpan Bk (fun i => (D.p i).x)) ≤ 1 :=
          (Submodule.finrank_mono hspan_le).trans (ev.hUnlisted_pt p₀ hp₀_0 hlist)
        exact ⟨by omega, fun h2 => by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : finrank K (familySpan Bk (fun i => (D.p i).x)) = 0 := by
        have hle := familyBound Bk (fun i => (D.p i).x)
        have hcard0 : Bk.card = 0 := by rw [hne, Finset.card_empty]
        omega
      exact ⟨by omega, fun h2 => by omega⟩
  have hSact_union : S_act = B10 ∪ B01 ∪ B11 := by
    ext i
    simp only [Finset.mem_union, B10, B01, B11, Finset.mem_filter]
    constructor
    · intro hi
      have hnz := hact_nz i hi
      rcases zmod2_eq_zero_or_one (dot h₁ (D.p i).z) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (dot h₂ (D.p i).z) with h2 | h2
      · exfalso; rcases hnz with ha | hb <;> [exact ha h1; exact hb h2]
      · exact Or.inl (Or.inr ⟨hi, h1, h2⟩)
      · exact Or.inl (Or.inl ⟨hi, h1, h2⟩)
      · exact Or.inr ⟨hi, h1, h2⟩
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
  have hdisj1 : Disjoint B10 B01 := Finset.disjoint_left.mpr fun i h1 h2 => by
    have a := (Finset.mem_filter.mp h1).2.1; have b := (Finset.mem_filter.mp h2).2.1
    rw [a] at b; exact one_ne_zero b
  have hdisj2 : Disjoint (B10 ∪ B01) B11 := Finset.disjoint_left.mpr fun i h1 h2 => by
    have b := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with ha | hb
    · have a := (Finset.mem_filter.mp ha).2.2; rw [a] at b; exact zero_ne_one b.2
    · have a := (Finset.mem_filter.mp hb).2.1; rw [a] at b; exact zero_ne_one b.1
  -- Combine `6 ≤ dim(jointA W_G) ≤ dim(familySpan S_act) ≤ dim B10 + dim B01 + dim B11 ≤ 6`!
  have hjointA_le_act : jointA T W_G ≤ familySpan S_act (fun i => (D.p i).x) :=
    iSup₂_le fun h hh => outColSpan_le_familySpan_of_supported D.s D.p D.eq S_act hSact_sub_s
      h (hWG_supp_act hh)
  have hspan_union : familySpan S_act (fun i => (D.p i).x) ≤
      familySpan B10 (fun i => (D.p i).x) ⊔ familySpan B01 (fun i => (D.p i).x) ⊔
      familySpan B11 (fun i => (D.p i).x) := by
    rw [familySpan, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [hSact_union] at hi
    rcases Finset.mem_union.mp hi with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left
          (Submodule.subset_span (Set.mem_image_of_mem _ h1)))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right
          (Submodule.subset_span (Set.mem_image_of_mem _ h2)))
    · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_image_of_mem _ h3))
  have hsup_le_sum : finrank K (familySpan S_act (fun i => (D.p i).x)) ≤
      finrank K (familySpan B10 (fun i => (D.p i).x)) +
      finrank K (familySpan B01 (fun i => (D.p i).x)) +
      finrank K (familySpan B11 (fun i => (D.p i).x)) := by
    have h1 := Submodule.finrank_mono hspan_union
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq
      (familySpan B10 (fun i => (D.p i).x) ⊔ familySpan B01 (fun i => (D.p i).x))
      (familySpan B11 (fun i => (D.p i).x))
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq
      (familySpan B10 (fun i => (D.p i).x)) (familySpan B01 (fun i => (D.p i).x))
    omega
  have hb10 := hbucket_bound 1 0
  have hb01 := hbucket_bound 0 1
  have hb11 := hbucket_bound 1 1
  have hb10_le : finrank K (familySpan B10 (fun i => (D.p i).x)) ≤ 2 := hb10.1
  have hb01_le : finrank K (familySpan B01 (fun i => (D.p i).x)) ≤ 2 := hb01.1
  have hb11_le : finrank K (familySpan B11 (fun i => (D.p i).x)) ≤ 2 := hb11.1
  have hact_ge6 : 6 ≤ finrank K (familySpan S_act (fun i => (D.p i).x)) :=
    hjointA_ge6.trans (Submodule.finrank_mono hjointA_le_act)
  have hB10_dim2 : finrank K (familySpan B10 (fun i => (D.p i).x)) = 2 := by omega
  have hB01_dim2 : finrank K (familySpan B01 (fun i => (D.p i).x)) = 2 := by omega
  have hB11_dim2 : finrank K (familySpan B11 (fun i => (D.p i).x)) = 2 := by omega
  have hB10_card : B10.card = 2 := hb10.2 hB10_dim2
  have hB01_card : B01.card = 2 := hb01.2 hB01_dim2
  have hB11_card : B11.card = 2 := hb11.2 hB11_dim2
  have hSact_card : S_act.card = 6 := by
    rw [hSact_union, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hB10_card, hB01_card, hB11_card]
  have hSact_indep : finrank K (familySpan S_act (fun i => (D.p i).x)) = S_act.card := by
    have hle := familyBound S_act (fun i => (D.p i).x)
    omega
  -- 11. Each of `h₁, h₂, h₁ + h₂` has weight 4 on `S_act`, hence `rank T^h ≤ 4 < 6`,
  --     so all three MUST be on C2's rank-1 list!
  have hweight_rank : ∀ h ∈ W_G, finrank K (outColSpan T h) ≤
      (S_act.filter fun i => dot h (D.p i).z ≠ 0).card := by
    intro h hh
    have hh_filt : h ∈ supportedTests D.s D.p (S_act.filter fun i => dot h (D.p i).z ≠ 0) := by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      by_cases hiA : i ∈ S_act
      · by_contra hne; exact hi.2 (Finset.mem_filter.mpr ⟨hiA, hne⟩)
      · exact hWG_supp_act hh i (Finset.mem_sdiff.mpr ⟨hi.1, hiA⟩)
    exact (Submodule.finrank_mono (outColSpan_le_familySpan_of_supported D.s D.p D.eq
      (S_act.filter fun i => dot h (D.p i).z ≠ 0)
      ((Finset.filter_subset _ _).trans hSact_sub_s) h hh_filt)).trans (familyBound _ _)
  have hr1_h1 : S.isRankOne h₁ := by
    by_contra hnot
    have h6 := ev.hLeftPlane_nonr1 Psub hPsub_listed h₁ (hWG_le_HG hh₁_mem) hh₁_ne hnot
    have hsub : S_act.filter (fun i => dot h₁ (D.p i).z ≠ 0) ⊆ B10 ∪ B11 := by
      intro i hi
      have ⟨hiA, hnz⟩ := Finset.mem_filter.mp hi
      have h1 : dot h₁ (D.p i).z = 1 := (zmod2_eq_zero_or_one _).resolve_left hnz
      rcases zmod2_eq_zero_or_one (dot h₂ (D.p i).z) with h2 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiA, h1, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiA, h1, h2⟩)
    have hle4 := (hweight_rank h₁ hh₁_mem).trans
      ((Finset.card_le_card hsub).trans (Finset.card_union_le B10 B11))
    omega
  have hr1_h2 : S.isRankOne h₂ := by
    by_contra hnot
    have h6 := ev.hLeftPlane_nonr1 Psub hPsub_listed h₂ (hWG_le_HG hh₂_mem) hh₂_ne hnot
    have hsub : S_act.filter (fun i => dot h₂ (D.p i).z ≠ 0) ⊆ B01 ∪ B11 := by
      intro i hi
      have ⟨hiA, hnz⟩ := Finset.mem_filter.mp hi
      have h2 : dot h₂ (D.p i).z = 1 := (zmod2_eq_zero_or_one _).resolve_left hnz
      rcases zmod2_eq_zero_or_one (dot h₁ (D.p i).z) with h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiA, h1, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiA, h1, h2⟩)
    have hle4 := (hweight_rank h₂ hh₂_mem).trans
      ((Finset.card_le_card hsub).trans (Finset.card_union_le B01 B11))
    omega
  have hr1_h12 : S.isRankOne (h₁ + h₂) := by
    by_contra hnot
    have hh12_mem : h₁ + h₂ ∈ W_G := W_G.add_mem hh₁_mem hh₂_mem
    have h6 := ev.hLeftPlane_nonr1 Psub hPsub_listed (h₁ + h₂) (hWG_le_HG hh12_mem) hh₁₂_ne hnot
    have hsub : S_act.filter (fun i => dot (h₁ + h₂) (D.p i).z ≠ 0) ⊆ B10 ∪ B01 := by
      intro i hi
      have ⟨hiA, hnz⟩ := Finset.mem_filter.mp hi
      have hadd : dot (h₁ + h₂) (D.p i).z = dot h₁ (D.p i).z + dot h₂ (D.p i).z := by
        simp [dot, add_mul, sum_add_distrib]
      rw [hadd] at hnz
      rcases zmod2_eq_zero_or_one (dot h₁ (D.p i).z) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (dot h₂ (D.p i).z) with h2 | h2
      · exfalso; apply hnz; rw [h1, h2]; decide
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiA, h1, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiA, h1, h2⟩)
      · exfalso; apply hnz; rw [h1, h2]; decide
    have hle4 := (hweight_rank (h₁ + h₂) hh12_mem).trans
      ((Finset.card_le_card hsub).trans (Finset.card_union_le B10 B01))
    omega
  -- 12. Since `H(h₁ + h₂) = H(h₁) + H(h₂)` has rank 1 while `pDir h₁, pDir h₂` are independent,
  --     `tDir h₁, tDir h₂` are proportional, so `outRowSpan T h₁ = outRowSpan T h₂`!
  have hp12_li : LinearIndependent F ![S.pDir h₁, S.pDir h₂] := by
    have hp_ne : S.pDir h₁ ≠ S.pDir h₂ := by
      intro hEq
      have hle_p1 : Psub ≤ Submodule.span F ({S.pDir h₁} : Set (Fin 3 → F)) := by
        rw [← hWG_span_Psub]
        apply iSup₂_le; intro h hh
        have hdecomp : h = bW.repr ⟨h, hh⟩ 0 • h₁ + bW.repr ⟨h, hh⟩ 1 • h₂ := by
          have hrep := congrArg Subtype.val (bW.sum_repr ⟨h, hh⟩)
          rw [Fin.sum_univ_two] at hrep; exact hrep.symm
        have hM : S.HBin h = f2Hom F (bW.repr ⟨h, hh⟩ 0) • S.HBin h₁ +
            f2Hom F (bW.repr ⟨h, hh⟩ 1) • S.HBin h₂ := by
          unfold C1Setup.HBin
          conv_lhs => rw [hdecomp]
          rw [liftVec_add, liftVec_smul, liftVec_smul, map_add, map_smul, map_smul]
        rintro _ ⟨v, rfl⟩
        rw [hM, S.HBin_eq_vecMulVec hr1_h1, S.HBin_eq_vecMulVec hr1_h2, ← hEq]
        have hcol : ∀ (q : Fin 3 → F), (Matrix.vecMulVec (S.pDir h₁) q).mulVec v =
            dotE q v • S.pDir h₁ := fun q => by
          funext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, dotE,
            Pi.smul_apply, smul_eq_mul, sum_mul]
          apply sum_congr rfl; intro k _; ring
        change ((f2Hom F (bW.repr ⟨h, hh⟩ 0) • Matrix.vecMulVec (S.pDir h₁) (S.tDir h₁) +
            f2Hom F (bW.repr ⟨h, hh⟩ 1) • Matrix.vecMulVec (S.pDir h₁) (S.tDir h₂)).mulVec v) ∈ _
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hcol, hcol]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
      have hmono := Submodule.finrank_mono hle_p1
      have hp1_ne : S.pDir h₁ ≠ 0 := fun h0 =>
        one_ne_zero (by rw [← S.pDir_zero_eq_one hr1_h1, h0]; rfl)
      rw [hPsub_dim, finrank_span_singleton hp1_ne] at hmono; omega
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, S.pDir_zero_eq_one hr1_h1,
      S.pDir_zero_eq_one hr1_h2, mul_one, Pi.zero_apply] at h0
    have hc_eq : c 0 = c 1 := by
      simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h0
    have hdiff : c 0 • (S.pDir h₁ + S.pDir h₂) = 0 := by
      funext i
      have hi := congrFun hc i
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc_eq] at hi ⊢
      rw [← mul_add] at hi; exact hi
    have hsum_ne : S.pDir h₁ + S.pDir h₂ ≠ 0 := by
      intro h0'; apply hp_ne; funext i
      have hi := congrFun h0' i
      simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left hi
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hdiff).resolve_right hsum_ne
    intro k; fin_cases k <;> [exact hc0; exact hc_eq.symm.trans hc0]
  have ht_dep : ¬ LinearIndependent F ![S.tDir h₁, S.tDir h₂] := by
    have hsum_r1 : (Matrix.vecMulVec (S.pDir h₁) (S.tDir h₁) +
        Matrix.vecMulVec (S.pDir h₂) (S.tDir h₂)).rank ≤ 1 := by
      rw [← S.HBin_eq_vecMulVec hr1_h1, ← S.HBin_eq_vecMulVec hr1_h2]
      have hadd : S.HBin h₁ + S.HBin h₂ = S.HBin (h₁ + h₂) := by
        simp [C1Setup.HBin, liftVec_add, map_add]
      rw [hadd, hr1_h12]
    exact (rank_add_vecMulVec_le_one hsum_r1).resolve_left (not_not.mpr hp12_li)
  have ht_span_eq : Submodule.span F ({S.tDir h₁} : Set (Fin 3 → F)) =
      Submodule.span F ({S.tDir h₂} : Set (Fin 3 → F)) := by
    rw [Fintype.linearIndependent_iff] at ht_dep; push Not at ht_dep
    obtain ⟨c, hc_sum, k₀, hk₀⟩ := ht_dep
    have hsum : c 0 • S.tDir h₁ + c 1 • S.tDir h₂ = 0 := by simpa [Fin.sum_univ_two] using hc_sum
    have ht1_ne := S.tDir_ne_zero hh₁_ne
    have ht2_ne := S.tDir_ne_zero hh₂_ne
    have hc0_ne : c 0 ≠ 0 := by
      intro h0; rw [h0, zero_smul, zero_add] at hsum
      have hc1 := (smul_eq_zero.mp hsum).resolve_right ht2_ne
      fin_cases k₀ <;> [exact hk₀ h0; exact hk₀ hc1]
    have hc1_ne : c 1 ≠ 0 := by
      intro h1; rw [h1, zero_smul, add_zero] at hsum
      have hc0 := (smul_eq_zero.mp hsum).resolve_right ht1_ne
      fin_cases k₀ <;> [exact hk₀ hc0; exact hk₀ h1]
    have ht_eq : S.tDir h₂ = ((c 1)⁻¹ * c 0) • S.tDir h₁ := by
      have h1 : c 1 • S.tDir h₂ = c 0 • S.tDir h₁ := by
        funext i; have hi := congrFun hsum i
        simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hi
      calc
        S.tDir h₂ = (c 1)⁻¹ • (c 1 • S.tDir h₂) := by rw [inv_smul_smul₀ hc1_ne]
        _ = (c 1)⁻¹ • (c 0 • S.tDir h₁) := by rw [h1]
        _ = ((c 1)⁻¹ * c 0) • S.tDir h₁ := by rw [smul_smul]
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ rfl
      have hinv : S.tDir h₁ = ((c 0)⁻¹ * c 1) • S.tDir h₂ := by
        rw [ht_eq, smul_smul]
        have h1 : (c 0)⁻¹ * c 1 * ((c 1)⁻¹ * c 0) = 1 := by
          calc (c 0)⁻¹ * c 1 * ((c 1)⁻¹ * c 0) = ((c 0)⁻¹ * c 0) * (c 1 * (c 1)⁻¹) := by ring
            _ = 1 := by rw [inv_mul_cancel₀ hc0_ne, mul_inv_cancel₀ hc1_ne, mul_one]
        rw [h1, one_smul]
      rw [hinv]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [finrank_span_singleton ht1_ne, finrank_span_singleton ht2_ne]
  have hB_eq : outRowSpan T h₁ = outRowSpan T h₂ := ev.hB_dep h₁ h₂ hr1_h1 hr1_h2 ht_span_eq
  -- 13. All 6 active right labels lie in `outRowSpan T h₁`, contradicting right point capacity `≤ 3`!
  have hall_in_B : S_act ⊆ D.s.filter fun i => (D.p i).y ∈ outRowSpan T h₁ := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨hSact_sub_s hi, ?_⟩
    rcases hact_nz i hi with h1 | h2
    · have hd1 : dot h₁ (D.p i).z = 1 := (zmod2_eq_zero_or_one _).resolve_left h1
      exact extract_right_label_of_indep D.s D.p D.eq S_act hSact_sub_s hSact_indep
        h₁ (hWG_supp_act hh₁_mem) hi hd1
    · have hd2 : dot h₂ (D.p i).z = 1 := (zmod2_eq_zero_or_one _).resolve_left h2
      rw [hB_eq]
      exact extract_right_label_of_indep D.s D.p D.eq S_act hSact_sub_s hSact_indep
        h₂ (hWG_supp_act hh₂_mem) hi hd2
  have hRcap := (ev.hRightPtCap h₁ hr1_h1).apply (conciseC_flipAB S.concC)
    D.s (fun i => ⟨(D.p i).y, (D.p i).x, (D.p i).z⟩) hs (expand_flipAB D.s D.p D.eq)
  have hcard_ge6 : 6 ≤ (D.s.filter fun i => (D.p i).y ∈ outRowSpan T h₁).card := by
    rw [← hSact_card]; exact Finset.card_le_card hall_in_B
  have hle3 : (D.s.filter fun i => (D.p i).y ∈ outRowSpan T h₁).card ≤ 3 := hRcap.1
  omega

/-- **Part C4**: Under the finite premises `ThreeMaskEvidence`, stationarity (`e = d`) with
    `3 ≤ d` and `z ≤ 2` is impossible (excluding `d = 3` via Pair Obstruction and `d ≥ 4` via
    the 16-assignment rectangle check and radius-1 Hamming ball bound). -/
theorem ThreeMaskEvidence.c4_stationary_contradiction (ev : ThreeMaskEvidence F T r)
    (D : Decomp F T (ev.c1.masks 0)) (hs : D.s.card ≤ r)
    (hd3 : 3 ≤ finrank F (D.Dsub ev.c1.masks))
    (hz2 : finrank F (D.Zsub ev.c1.masks) ≤ 2)
    (hstat : finrank F (D.Esub ev.c1.masks) = finrank F (D.Dsub ev.c1.masks)) : False := by
  let S := ev.c1
  let S₁ := D.wordM (S.masks 1)
  let S₂ := D.wordM (S.masks 2)
  have hED : D.Esub S.masks = D.Dsub S.masks :=
    (Submodule.eq_of_le_of_finrank_eq (D.le_mulM S.masks rfl _) hstat.symm).symm
  have hstab1 : ∀ v ∈ D.Dsub S.masks, S₁ * v ∈ D.Dsub S.masks := fun v hv => by
    rw [← hED]; exact Submodule.mem_iSup_of_mem 1 ⟨v, hv, rfl⟩
  have hstab2 : ∀ v ∈ D.Dsub S.masks, S₂ * v ∈ D.Dsub S.masks := fun v hv => by
    rw [← hED]; exact Submodule.mem_iSup_of_mem 2 ⟨v, hv, rfl⟩
  -- 1. Split `D` over joint values `(S₁, S₂)` via `finite_support_two`.
  have hsplit := finite_support_two (D.Dsub S.masks) S₁ S₂ hstab1 hstab2
  let vals : Finset (F × F) := Finset.univ.image fun i : D.Idx => (S₁ i, S₂ i)
  let active : Finset (F × F) := vals.filter fun q => jointSlice (D.Dsub S.masks) S₁ S₂ q ≠ ⊥
  let pt : F × F → (Fin 3 → F) := fun q => ![1, q.1, q.2]
  let S_of : F × F → Finset ℕ := fun q => D.s.filter fun i => (D.p i).x ∈ S.pointSpace (pt q)
  have hSof_iff : ∀ (q : F × F) (i : D.Idx), i.1 ∈ S_of q ↔ (S₁ i, S₂ i) = q := by
    intro q i
    simp only [S_of, Finset.mem_filter, i.2, true_and, S.mem_pointSpace_iff (D.nz i.1 i.2).1]
    constructor
    · intro h
      exact Prod.ext
        (by simpa [pt, C1Setup.labelPt, S₁, Decomp.wordM, Decomp.aL] using congrFun h 1)
        (by simpa [pt, C1Setup.labelPt, S₂, Decomp.wordM, Decomp.aL] using congrFun h 2)
    · intro h; funext k; fin_cases k
      · exact S.labelPt_zero (D.nz i.1 i.2).1
      · simpa [pt, C1Setup.labelPt, S₁, Decomp.wordM, Decomp.aL] using congrArg Prod.fst h
      · simpa [pt, C1Setup.labelPt, S₂, Decomp.wordM, Decomp.aL] using congrArg Prod.snd h
  -- 2. For every active `q ∈ active`, extract a rank-1 binary test `h_q` with `pDir h_q = pt q`,
  --    `|S_of q| = 3`, `dim D_q = 1`, and every `i ∈ S_of q` active on both `outColSpan` and `outRowSpan`.
  have hpart_data : ∀ q ∈ active, ∃ h : Vec C,
      S.isRankOne h ∧ S.pDir h = pt q ∧
      h ∈ supportedTests D.s D.p (S_of q) ∧
      (S_of q).card = 3 ∧
      finrank F (jointSlice (D.Dsub S.masks) S₁ S₂ q) = 1 ∧
      ∀ i ∈ S_of q, (D.p i).x ∈ outColSpan T h ∧ (D.p i).y ∈ outRowSpan T h := by
    intro q hq
    have hDq_ne : jointSlice (D.Dsub S.masks) S₁ S₂ q ≠ ⊥ := (Finset.mem_filter.mp hq).2
    have hDq_pos : 1 ≤ finrank F (jointSlice (D.Dsub S.masks) S₁ S₂ q) := by
      by_contra h0
      exact hDq_ne (Submodule.finrank_eq_zero.mp (by omega))
    let UFq : Submodule F (C → F) :=
      { carrier := { h | ∀ i : D.Idx, i.1 ∉ S_of q → D.gammaLin h i = 0 }
        zero_mem' := fun _ _ => by simp
        add_mem' := fun {h₁ h₂} h1 h2 i hi => by
          rw [map_add, Pi.add_apply, h1 i hi, h2 i hi, add_zero]
        smul_mem' := fun c h hh i hi => by
          rw [map_smul, Pi.smul_apply, hh i hi, smul_zero] }
    have hDq_le : jointSlice (D.Dsub S.masks) S₁ S₂ q ≤ UFq.map D.gammaLin := by
      intro v hv
      have hvN : v ∈ D.Nsub := D.conductor_le S.masks rfl D.Nsub hv.1
      obtain ⟨h, rfl⟩ := hvN
      refine ⟨h, fun i hi => hv.2 i (fun hEq => hi ((hSof_iff q i).mpr hEq)), rfl⟩
    have hdesc := D.gamma_support_binary_descent (S_of q)
    have hdesc_dim : finrank F UFq = finrank K (supportedTests D.s D.p (S_of q)) := hdesc.2
    have hWq_pos : 1 ≤ finrank K (supportedTests D.s D.p (S_of q)) := by
      have h1 := Submodule.finrank_mono hDq_le
      rw [(Submodule.equivMapOfInjective D.gammaLin (D.gammaLin_injective S.concC) UFq).finrank_eq.symm,
        hdesc_dim] at h1
      omega
    have hWq_ne : supportedTests D.s D.p (S_of q) ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hWq_pos; omega
    obtain ⟨h, hhW, hh_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWq_ne
    -- Show `S.HBin h = Matrix.vecMulVec (pt q) (S.tDir h)`, hence `S.isRankOne h` and `S.pDir h = pt q`!
    have hH_eq : S.HBin h = Matrix.vecMulVec (pt q) (S.tDir h) := by
      have hrow_eq : ∀ k : Fin 3, sliceAdj T (S.masks k) (liftVec F h) =
          pt q k • sliceAdj T (S.masks 0) (liftVec F h) := by
        intro k; funext b
        rw [D.sliceAdj_eq, D.sliceAdj_eq]
        simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
        apply sum_congr rfl; intro i _
        have h0 : D.wordM (S.masks 0) i = 1 := congrFun D.wordM_L i
        by_cases hi : i.1 ∈ S_of q
        · have hpair := (hSof_iff q i).mp hi
          have hwk : D.wordM (S.masks k) i = pt q k := by
            fin_cases k
            · simpa [pt] using h0
            · simpa [pt, S₁] using congrArg Prod.fst hpair
            · simpa [pt, S₂] using congrArg Prod.snd hpair
          rw [hwk, h0]; ring
        · have h0' : dot h (D.p i.1).z = 0 := hhW i.1 (Finset.mem_sdiff.mpr ⟨i.2, hi⟩)
          have hg0 : D.gammaLin (liftVec F h) i = 0 := by
            rw [gammaLin_liftVec_apply, h0', f2Hom_zero, mul_zero]
          simp [hg0]
      ext k j
      have hsum_k : ∑ m : Fin 3, S.HBin h k m • (S.eX m).1 =
          ∑ m : Fin 3, (pt q k * S.tDir h m) • (S.eX m).1 := by
        rw [show ∑ m : Fin 3, S.HBin h k m • (S.eX m).1 = sliceAdj T (S.masks k) (liftVec F h)
          from S.HMatLin_sum_eX (liftVec F h) k, hrow_eq k, ← S.HMatLin_sum_eX (liftVec F h) 0]
        funext b; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
        apply sum_congr rfl; intro m _; simp only [C1Setup.tDir, C1Setup.HBin]; ring
      have hsub : ∑ m : Fin 3, (S.HBin h k m - pt q k * S.tDir h m) • S.eX m = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        have hsplit : ∀ m : Fin 3, ((S.HBin h k m - pt q k * S.tDir h m) • S.eX m).1 =
            S.HBin h k m • (S.eX m).1 - (pt q k * S.tDir h m) • (S.eX m).1 :=
          fun m => sub_smul _ _ (S.eX m).1
        simp_rw [hsplit]
        rw [Finset.sum_sub_distrib, hsum_k, sub_self]; rfl
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp S.eX.linearIndependent _ hsub j)
    have hpt_ne : pt q ≠ 0 := fun h0 => (one_ne_zero : (1 : F) ≠ 0) (by simpa [pt] using congrFun h0 0)
    have hr1 : S.isRankOne h := by
      rw [C1Setup.isRankOne, hH_eq]
      exact rank_vecMulVec_eq_one hpt_ne (S.tDir_ne_zero hh_ne)
    have hp_eq : S.pDir h = pt q := (S.pDir_eq_of_vecMulVec hr1 (by simp [pt]) hH_eq).1
    -- Apply C2 rank-1 support & left point cap to pin down `|S_of q| = 3`, `δ = 1`, `dim D_q = 1`.
    have hsupp := ev.hRank1_supp h hr1
    have hcap := (ev.hLeftPtCap h hr1).apply S.concC D.s D.p hs D.eq
    rw [hsupp.2.2, hp_eq] at hcap
    have hlow := support_lower_bound S.concC D.s D.p D.eq (S_of q) (Finset.filter_subset _ _)
      (supportedTests D.s D.p (S_of q)) le_rfl
    have hcol_le : outColSpan T h ≤ jointA T (supportedTests D.s D.p (S_of q)) :=
      le_iSup₂_of_le h hhW le_rfl
    have hcol_dim3 : 3 ≤ (S_of q).card := by
      have h1 := Submodule.finrank_mono hcol_le
      rw [hsupp.1] at h1
      omega
    have hcard3 : (S_of q).card = 3 := by
      have hcap1 : (S_of q).card ≤ 3 := hcap.1
      omega
    have hδ1 : finrank K (supportedTests D.s D.p (S_of q)) = 1 := hcap.2.2 hcard3
    have hDq_dim1 : finrank F (jointSlice (D.Dsub S.masks) S₁ S₂ q) = 1 := by
      have h1 := Submodule.finrank_mono hDq_le
      rw [(Submodule.equivMapOfInjective D.gammaLin (D.gammaLin_injective S.concC) UFq).finrank_eq.symm,
        hdesc_dim, hδ1] at h1
      omega
    -- Every `i ∈ S_of q` has `dot h (D.p i).z = 1` and `(D.p i).x ∈ outColSpan T h`, `(D.p i).y ∈ outRowSpan T h`.
    have hspan_A_le : outColSpan T h ≤ familySpan (S_of q) (fun i => (D.p i).x) :=
      outColSpan_le_familySpan_of_supported D.s D.p D.eq (S_of q) (Finset.filter_subset _ _) h hhW
    have hfam_dim3 : finrank K (familySpan (S_of q) (fun i => (D.p i).x)) = (S_of q).card := by
      have h1 : 3 ≤ finrank K (familySpan (S_of q) (fun i => (D.p i).x)) :=
        hsupp.1.symm.le.trans (Submodule.finrank_mono hspan_A_le)
      have h2 : finrank K (familySpan (S_of q) (fun i => (D.p i).x)) ≤ (S_of q).card :=
        familyBound (S_of q) (fun i => (D.p i).x)
      omega
    have hall_dot1 : ∀ i ∈ S_of q, dot h (D.p i).z = 1 := by
      intro i hi
      by_contra hne1
      have h0 : dot h (D.p i).z = 0 := (zmod2_eq_zero_or_one _).resolve_right hne1
      have hh_er : h ∈ supportedTests D.s D.p ((S_of q).erase i) := by
        intro j hj
        rw [Finset.mem_sdiff] at hj
        by_cases hjeq : j = i
        · rwa [hjeq]
        · exact hhW j (Finset.mem_sdiff.mpr ⟨hj.1, fun hm => hj.2 (Finset.mem_erase.mpr ⟨hjeq, hm⟩)⟩)
      have hlow_er := support_lower_bound S.concC D.s D.p D.eq ((S_of q).erase i)
        ((Finset.erase_subset i _).trans (Finset.filter_subset _ _))
        (Submodule.span K ({h} : Set (Vec C)))
        (Submodule.span_le.mpr (by rintro _ rfl; exact hh_er))
      have hcol_er : outColSpan T h ≤ jointA T (Submodule.span K ({h} : Set (Vec C))) :=
        le_iSup₂_of_le h (Submodule.subset_span (Set.mem_singleton h)) le_rfl
      have h3le := Submodule.finrank_mono hcol_er
      rw [hsupp.1] at h3le
      have her_card : ((S_of q).erase i).card = 2 := by rw [Finset.card_erase_of_mem hi, hcard3]
      omega
    refine ⟨h, hr1, hp_eq, hhW, hcard3, hDq_dim1, fun i hi => ⟨?_, ?_⟩⟩
    · rw [hsupp.2.2, hp_eq]; exact (Finset.mem_filter.mp hi).2
    · exact extract_right_label_of_indep D.s D.p D.eq (S_of q) (Finset.filter_subset _ _)
        hfam_dim3 h hhW hi (hall_dot1 i hi)
  -- Choose `h_of q` for every `q ∈ active`.
  let h_of : F × F → Vec C := fun q =>
    if hq : q ∈ active then Classical.choose (hpart_data q hq) else 0
  have hh_spec : ∀ q (hq : q ∈ active),
      S.isRankOne (h_of q) ∧ S.pDir (h_of q) = pt q ∧
      h_of q ∈ supportedTests D.s D.p (S_of q) ∧
      (S_of q).card = 3 ∧
      finrank F (jointSlice (D.Dsub S.masks) S₁ S₂ q) = 1 ∧
      ∀ i ∈ S_of q, (D.p i).x ∈ outColSpan T (h_of q) ∧ (D.p i).y ∈ outRowSpan T (h_of q) := by
    intro q hq
    simp only [h_of, dite_eq_left hq]
    exact Classical.choose_spec (hpart_data q hq)
  -- 3. `active.card = finrank F (D.Dsub S.masks) ≥ 3`, disjoint `S_of`, distinct right dirs,
  --    and triple independence on both `pDir` and `tDir`!
  have hactive_card : active.card = finrank F (D.Dsub S.masks) := by
    rw [hsplit.2]
    have hsum_filt : ∑ q ∈ vals, finrank F (jointSlice (D.Dsub S.masks) S₁ S₂ q) =
        ∑ q ∈ active, finrank F (jointSlice (D.Dsub S.masks) S₁ S₂ q) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hnot
      have hbot : jointSlice (D.Dsub S.masks) S₁ S₂ q = ⊥ := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hq, hne⟩)
      rw [hbot, finrank_bot]
    rw [hsum_filt]
    have hsum1 : ∑ q ∈ active, finrank F (jointSlice (D.Dsub S.masks) S₁ S₂ q) =
        ∑ _q ∈ active, 1 := Finset.sum_congr rfl fun q hq => (hh_spec q hq).2.2.2.2.1
    rw [hsum1, Finset.sum_const, smul_eq_mul, mul_one]
  have hSof_disj : ∀ {q₁ q₂ : F × F}, q₁ ≠ q₂ → Disjoint (S_of q₁) (S_of q₂) := by
    intro q₁ q₂ hne
    refine Finset.disjoint_left.mpr fun i h1 h2 => hne ?_
    have hi : i ∈ D.s := (Finset.mem_filter.mp h1).1
    exact ((hSof_iff q₁ ⟨i, hi⟩).mp h1).symm.trans ((hSof_iff q₂ ⟨i, hi⟩).mp h2)
  have ht_distinct : ∀ q₁ ∈ active, ∀ q₂ ∈ active, q₁ ≠ q₂ →
      Submodule.span F ({S.tDir (h_of q₁)} : Set (Fin 3 → F)) ≠
      Submodule.span F ({S.tDir (h_of q₂)} : Set (Fin 3 → F)) := by
    intro q₁ hq₁ q₂ hq₂ hne hspan
    have hB_eq := ev.hB_dep (h_of q₁) (h_of q₂) (hh_spec q₁ hq₁).1 (hh_spec q₂ hq₂).1 hspan
    have hsub : S_of q₁ ∪ S_of q₂ ⊆ D.s.filter fun i => (D.p i).y ∈ outRowSpan T (h_of q₁) := by
      intro i hi
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, ((hh_spec q₁ hq₁).2.2.2.2.2 i h1).2⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1,
          hB_eq ▸ ((hh_spec q₂ hq₂).2.2.2.2.2 i h2).2⟩
    have hRcap := (ev.hRightPtCap (h_of q₁) (hh_spec q₁ hq₁).1).apply (conciseC_flipAB S.concC)
      D.s (fun i => ⟨(D.p i).y, (D.p i).x, (D.p i).z⟩) hs (expand_flipAB D.s D.p D.eq)
    have hcard6 : 6 ≤ (D.s.filter fun i => (D.p i).y ∈ outRowSpan T (h_of q₁)).card := by
      calc 6 = (S_of q₁).card + (S_of q₂).card := by
            rw [(hh_spec q₁ hq₁).2.2.2.1, (hh_spec q₂ hq₂).2.2.2.1]
        _ = (S_of q₁ ∪ S_of q₂).card := (Finset.card_union_of_disjoint (hSof_disj hne)).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hle3 : (D.s.filter fun i => (D.p i).y ∈ outRowSpan T (h_of q₁)).card ≤ 3 := hRcap.1
    omega
  have htriple_indep : ∀ q₀ ∈ active, ∀ q₁ ∈ active, ∀ q₂ ∈ active,
      q₀ ≠ q₁ → q₀ ≠ q₂ → q₁ ≠ q₂ →
      LinearIndependent F ![S.pDir (h_of q₀), S.pDir (h_of q₁), S.pDir (h_of q₂)] ∧
      LinearIndependent F ![S.tDir (h_of q₀), S.tDir (h_of q₁), S.tDir (h_of q₂)] := by
    intro q₀ hq₀ q₁ hq₁ q₂ hq₂ h01 h02 h12
    have hsp0 := hh_spec q₀ hq₀
    have hsp1 := hh_spec q₁ hq₁
    have hsp2 := hh_spec q₂ hq₂
    constructor
    · -- Left triple independence via left `PlaneCapCert` (`9 ≤ 7` contradiction).
      by_contra hdep
      have hp01_ne : S.pDir (h_of q₀) ≠ S.pDir (h_of q₁) := by
        rw [hsp0.2.1, hsp1.2.1]; intro hEq
        exact h01 (Prod.ext (by simpa [pt] using congrFun hEq 1)
                            (by simpa [pt] using congrFun hEq 2))
      have hp01_li : LinearIndependent F ![S.pDir (h_of q₀), S.pDir (h_of q₁)] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have h0 := congrFun hc 0
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, S.pDir_zero_eq_one hsp0.1,
          S.pDir_zero_eq_one hsp1.1, mul_one, Pi.zero_apply] at h0
        have hc_eq : c 0 = c 1 := by simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h0
        have hdiff : c 0 • (S.pDir (h_of q₀) + S.pDir (h_of q₁)) = 0 := by
          funext i; have hi := congrFun hc i
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc_eq] at hi ⊢
          rw [← mul_add] at hi; exact hi
        have hsum_ne : S.pDir (h_of q₀) + S.pDir (h_of q₁) ≠ 0 := by
          intro h0'; apply hp01_ne; funext i
          simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left (congrFun h0' i)
        have hc0 := (smul_eq_zero.mp hdiff).resolve_right hsum_ne
        intro k; fin_cases k <;> [exact hc0; exact hc_eq.symm.trans hc0]
      let Psub := Submodule.span F ({S.pDir (h_of q₀), S.pDir (h_of q₁)} : Set (Fin 3 → F))
      have hPsub_dim : finrank F Psub = 2 := by
        have hpair : ({S.pDir (h_of q₀), S.pDir (h_of q₁)} : Set (Fin 3 → F)) =
            Set.range ![S.pDir (h_of q₀), S.pDir (h_of q₁)] := by
          ext v; constructor
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
          · rintro ⟨k, rfl⟩; fin_cases k <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hPeq : Psub = Submodule.span F (Set.range ![S.pDir (h_of q₀), S.pDir (h_of q₁)]) := by
          change Submodule.span F _ = _; rw [hpair]
        rw [hPeq, finrank_span_eq_card hp01_li, Fintype.card_fin]
      have hp2_in : S.pDir (h_of q₂) ∈ Psub := by
        rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
        obtain ⟨c, hc_sum, k₀, hk₀⟩ := hdep
        have hsum : c 0 • S.pDir (h_of q₀) + c 1 • S.pDir (h_of q₁) + c 2 • S.pDir (h_of q₂) = 0 := by
          simpa [Fin.sum_univ_three] using hc_sum
        have hc2_ne : c 2 ≠ 0 := by
          intro h2; rw [h2, zero_smul, add_zero] at hsum
          have hc01 := Fintype.linearIndependent_iff.mp hp01_li ![c 0, c 1]
            (by simpa [Fin.sum_univ_two] using hsum)
          fin_cases k₀ <;> [exact hk₀ (hc01 0); exact hk₀ (hc01 1); exact hk₀ h2]
        have heq : S.pDir (h_of q₂) = ((c 2)⁻¹ * c 0) • S.pDir (h_of q₀) +
            ((c 2)⁻¹ * c 1) • S.pDir (h_of q₁) := by
          have h1 : c 2 • S.pDir (h_of q₂) = c 0 • S.pDir (h_of q₀) + c 1 • S.pDir (h_of q₁) := by
            funext i; have hi := congrFun hsum i
            simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hi
          calc
            S.pDir (h_of q₂) = (c 2)⁻¹ • (c 2 • S.pDir (h_of q₂)) := by rw [inv_smul_smul₀ hc2_ne]
            _ = (c 2)⁻¹ • (c 0 • S.pDir (h_of q₀) + c 1 • S.pDir (h_of q₁)) := by rw [h1]
            _ = ((c 2)⁻¹ * c 0) • S.pDir (h_of q₀) + ((c 2)⁻¹ * c 1) • S.pDir (h_of q₁) := by
                rw [smul_add, smul_smul, smul_smul]
        rw [heq]
        exact Psub.add_mem (Psub.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Psub.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      have hlisted : S.isListedLeftPlane Psub :=
        ⟨hPsub_dim, Or.inr ⟨h_of q₀, h_of q₁, hsp0.1, hsp1.1, hp01_ne, rfl⟩⟩
      have hPcap := (ev.hLeftPlaneCap Psub hlisted).apply S.concC D.s D.p hs D.eq
      have hsub : S_of q₀ ∪ S_of q₁ ∪ S_of q₂ ⊆ D.s.filter fun i => (D.p i).x ∈ S.planeSpace Psub := by
        intro i hi
        have hin : ∀ (q' : F × F) (hq' : q' ∈ active), S.pDir (h_of q') ∈ Psub → i ∈ S_of q' →
            i ∈ D.s.filter fun j => (D.p j).x ∈ S.planeSpace Psub := fun q' hq' hp' hi' =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi').1,
            S.pointSpace_le_planeSpace hp' (by rw [(hh_spec q' hq').2.1]; exact (Finset.mem_filter.mp hi').2)⟩
        rcases Finset.mem_union.mp hi with h12' | h3'
        · rcases Finset.mem_union.mp h12' with h1' | h2'
          · exact hin q₀ hq₀ (Submodule.subset_span (Set.mem_insert _ _)) h1'
          · exact hin q₁ hq₁ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) h2'
        · exact hin q₂ hq₂ hp2_in h3'
      have hcard9 : 9 ≤ (D.s.filter fun i => (D.p i).x ∈ S.planeSpace Psub).card := by
        have hd1 : Disjoint (S_of q₀) (S_of q₁) := hSof_disj h01
        have hd2 : Disjoint (S_of q₀ ∪ S_of q₁) (S_of q₂) :=
          Finset.disjoint_union_left.mpr ⟨hSof_disj h02, hSof_disj h12⟩
        calc 9 = (S_of q₀).card + (S_of q₁).card + (S_of q₂).card := by
              rw [hsp0.2.2.2.1, hsp1.2.2.2.1, hsp2.2.2.2.1]
          _ = (S_of q₀ ∪ S_of q₁ ∪ S_of q₂).card := by
              rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
          _ ≤ _ := Finset.card_le_card hsub
      have hle7 : (D.s.filter fun i => (D.p i).x ∈ S.planeSpace Psub).card ≤ 7 := hPcap.1
      omega
    · -- Right triple independence via right `PlaneCapCert` (`9 ≤ 7` contradiction).
      by_contra hdep
      have ht01_li : LinearIndependent F ![S.tDir (h_of q₀), S.tDir (h_of q₁)] := by
        by_contra ht01_dep
        apply ht_distinct q₀ hq₀ q₁ hq₁ h01
        rw [Fintype.linearIndependent_iff] at ht01_dep; push Not at ht01_dep
        obtain ⟨c, hc_sum, k₀, hk₀⟩ := ht01_dep
        have hsum : c 0 • S.tDir (h_of q₀) + c 1 • S.tDir (h_of q₁) = 0 := by
          simpa [Fin.sum_univ_two] using hc_sum
        have ht0_ne := S.tDir_ne_zero (S.ne_zero_of_isRankOne hsp0.1)
        have ht1_ne := S.tDir_ne_zero (S.ne_zero_of_isRankOne hsp1.1)
        have hc0_ne : c 0 ≠ 0 := by
          intro h0; rw [h0, zero_smul, zero_add] at hsum
          have hc1 := (smul_eq_zero.mp hsum).resolve_right ht1_ne
          fin_cases k₀ <;> [exact hk₀ h0; exact hk₀ hc1]
        have hc1_ne : c 1 ≠ 0 := by
          intro h1; rw [h1, zero_smul, add_zero] at hsum
          have hc0 := (smul_eq_zero.mp hsum).resolve_right ht0_ne
          fin_cases k₀ <;> [exact hk₀ hc0; exact hk₀ h1]
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_le]; rintro _ rfl
          have h1 : c 0 • S.tDir (h_of q₀) = c 1 • S.tDir (h_of q₁) := by
            funext i; simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left (congrFun hsum i)
          have heq : S.tDir (h_of q₀) = ((c 0)⁻¹ * c 1) • S.tDir (h_of q₁) := by
            calc S.tDir (h_of q₀) = (c 0)⁻¹ • (c 0 • S.tDir (h_of q₀)) := by rw [inv_smul_smul₀ hc0_ne]
              _ = (c 0)⁻¹ • (c 1 • S.tDir (h_of q₁)) := by rw [h1]
              _ = ((c 0)⁻¹ * c 1) • S.tDir (h_of q₁) := by rw [smul_smul]
          rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        · rw [finrank_span_singleton ht0_ne, finrank_span_singleton ht1_ne]
      let PR := Submodule.span F ({S.tDir (h_of q₀), S.tDir (h_of q₁)} : Set (Fin 3 → F))
      have hPR_dim : finrank F PR = 2 := by
        have hpair : ({S.tDir (h_of q₀), S.tDir (h_of q₁)} : Set (Fin 3 → F)) =
            Set.range ![S.tDir (h_of q₀), S.tDir (h_of q₁)] := by
          ext v; constructor
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
          · rintro ⟨k, rfl⟩; fin_cases k <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hPReq : PR = Submodule.span F (Set.range ![S.tDir (h_of q₀), S.tDir (h_of q₁)]) := by
          change Submodule.span F _ = _; rw [hpair]
        rw [hPReq, finrank_span_eq_card ht01_li, Fintype.card_fin]
      have ht2_in : S.tDir (h_of q₂) ∈ PR := by
        rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
        obtain ⟨c, hc_sum, k₀, hk₀⟩ := hdep
        have hsum : c 0 • S.tDir (h_of q₀) + c 1 • S.tDir (h_of q₁) + c 2 • S.tDir (h_of q₂) = 0 := by
          simpa [Fin.sum_univ_three] using hc_sum
        have hc2_ne : c 2 ≠ 0 := by
          intro h2; rw [h2, zero_smul, add_zero] at hsum
          have hc01 := Fintype.linearIndependent_iff.mp ht01_li ![c 0, c 1]
            (by simpa [Fin.sum_univ_two] using hsum)
          fin_cases k₀ <;> [exact hk₀ (hc01 0); exact hk₀ (hc01 1); exact hk₀ h2]
        have heq : S.tDir (h_of q₂) = ((c 2)⁻¹ * c 0) • S.tDir (h_of q₀) +
            ((c 2)⁻¹ * c 1) • S.tDir (h_of q₁) := by
          have h1 : c 2 • S.tDir (h_of q₂) = c 0 • S.tDir (h_of q₀) + c 1 • S.tDir (h_of q₁) := by
            funext i; simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right (congrFun hsum i)
          calc S.tDir (h_of q₂) = (c 2)⁻¹ • (c 2 • S.tDir (h_of q₂)) := by rw [inv_smul_smul₀ hc2_ne]
            _ = (c 2)⁻¹ • (c 0 • S.tDir (h_of q₀) + c 1 • S.tDir (h_of q₁)) := by rw [h1]
            _ = ((c 2)⁻¹ * c 0) • S.tDir (h_of q₀) + ((c 2)⁻¹ * c 1) • S.tDir (h_of q₁) := by
                rw [smul_add, smul_smul, smul_smul]
        rw [heq]
        exact PR.add_mem (PR.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
          (PR.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      have hlisted : S.isListedRightPlane PR :=
        ⟨hPR_dim, h_of q₀, h_of q₁, hsp0.1, hsp1.1, rfl⟩
      have hPRcap := (ev.hRightPlaneCap PR hlisted).apply (conciseC_flipAB S.concC)
        D.s (fun i => ⟨(D.p i).y, (D.p i).x, (D.p i).z⟩) hs (expand_flipAB D.s D.p D.eq)
      have hsub : S_of q₀ ∪ S_of q₁ ∪ S_of q₂ ⊆
          D.s.filter fun i => (D.p i).y ∈ S.rightPlaneSpace PR := by
        intro i hi
        have hin : ∀ (q' : F × F) (hq' : q' ∈ active), S.tDir (h_of q') ∈ PR → i ∈ S_of q' →
            i ∈ D.s.filter fun j => (D.p j).y ∈ S.rightPlaneSpace PR := fun q' hq' ht' hi' =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi').1,
            Submodule.mem_iSup_of_mem (h_of q') (Submodule.mem_iSup_of_mem ⟨(hh_spec q' hq').1, ht'⟩
              ((hh_spec q' hq').2.2.2.2.2 i hi').2)⟩
        rcases Finset.mem_union.mp hi with h12' | h3'
        · rcases Finset.mem_union.mp h12' with h1' | h2'
          · exact hin q₀ hq₀ (Submodule.subset_span (Set.mem_insert _ _)) h1'
          · exact hin q₁ hq₁ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) h2'
        · exact hin q₂ hq₂ ht2_in h3'
      have hcard9 : 9 ≤ (D.s.filter fun i => (D.p i).y ∈ S.rightPlaneSpace PR).card := by
        have hd1 : Disjoint (S_of q₀) (S_of q₁) := hSof_disj h01
        have hd2 : Disjoint (S_of q₀ ∪ S_of q₁) (S_of q₂) :=
          Finset.disjoint_union_left.mpr ⟨hSof_disj h02, hSof_disj h12⟩
        calc 9 = (S_of q₀).card + (S_of q₁).card + (S_of q₂).card := by
              rw [hsp0.2.2.2.1, hsp1.2.2.2.1, hsp2.2.2.2.1]
          _ = (S_of q₀ ∪ S_of q₁ ∪ S_of q₂).card := by
              rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
          _ ≤ _ := Finset.card_le_card hsub
      have hle7 : (D.s.filter fun i => (D.p i).y ∈ S.rightPlaneSpace PR).card ≤ 7 := hPRcap.1
      omega
  -- 4. Split on `d = 3` vs `d ≥ 4`!
  have hd3' : 3 ≤ finrank F (D.Dsub S.masks) := hd3
  have hz2' : finrank F (D.Zsub S.masks) ≤ 2 := hz2
  by_cases hd_eq3 : active.card = 3
  · -- Case `d = 3`: then `z = 2`; dual bases + `recip2` + `pair_obstruction`!
    have h3 := D.three_mask_dim_bound S.masks rfl S.concB S.concC
    have hy := S.hy
    have hr1 := S.hr1
    have hz_eq2 : finrank F (D.Zsub S.masks) = 2 := by omega
    let eqv : Fin 3 ≃ ↥active := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hd_eq3])).symm
    let qv : Fin 3 → F × F := fun i => (eqv i).1
    have hqv_mem : ∀ i : Fin 3, qv i ∈ active := fun i => (eqv i).2
    have hqv_inj : Function.Injective qv := fun i j h => eqv.injective (Subtype.ext h)
    let hv : Fin 3 → Vec C := fun i => h_of (qv i)
    let pv : Fin 3 → (Fin 3 → F) := fun i => S.pDir (hv i)
    let tv : Fin 3 → (Fin 3 → F) := fun i => S.tDir (hv i)
    have hpt_li := htriple_indep (qv 0) (hqv_mem 0) (qv 1) (hqv_mem 1) (qv 2) (hqv_mem 2)
      (fun h => by have := hqv_inj h; omega)
      (fun h => by have := hqv_inj h; omega)
      (fun h => by have := hqv_inj h; omega)
    have hpv_li : LinearIndependent F pv := by
      have heq : pv = ![S.pDir (h_of (qv 0)), S.pDir (h_of (qv 1)), S.pDir (h_of (qv 2))] := by
        funext i; fin_cases i <;> rfl
      rw [heq]; exact hpt_li.1
    have htv_li : LinearIndependent F tv := by
      have heq : tv = ![S.tDir (h_of (qv 0)), S.tDir (h_of (qv 1)), S.tDir (h_of (qv 2))] := by
        funext i; fin_cases i <;> rfl
      rw [heq]; exact hpt_li.2
    obtain ⟨u, hu_li, hu_dot⟩ := dual_basis_fin3 hpv_li
    obtain ⟨sv, hsv_li, hsv_dot⟩ := dual_basis_fin3 htv_li
    -- Each `x_i := D.gammaLin (liftVec F (hv i))` lies in `D.Dsub S.masks`, and
    -- `S.Cx D ⟨x_i, _⟩ w = dotE w (pv i) • Matrix.vecMulVec (pv i) (tv i)`.
    have hx_in_D : ∀ i : Fin 3, D.gammaLin (liftVec F (hv i)) ∈ D.Dsub S.masks := by
      intro i
      rw [Decomp.Dsub, D.mem_conductor S.masks]; intro k
      have hmul : D.wordM (S.masks k) * D.gammaLin (liftVec F (hv i)) =
          pv i k • D.gammaLin (liftVec F (hv i)) := by
        funext s'
        by_cases hs' : s'.1 ∈ S_of (qv i)
        · have hpair := (hSof_iff (qv i) s').mp hs'
          have hwk : D.wordM (S.masks k) s' = pv i k := by
            have hp_eq := (hh_spec (qv i) (hqv_mem i)).2.1
            change D.wordM (S.masks k) s' = S.pDir (h_of (qv i)) k
            rw [hp_eq]
            fin_cases k
            · simpa [pt] using congrFun D.wordM_L s'
            · simpa [pt, S₁] using congrArg Prod.fst hpair
            · simpa [pt, S₂] using congrArg Prod.snd hpair
          simp [hwk]
        · have h0 : dot (hv i) (D.p s'.1).z = 0 :=
            (hh_spec (qv i) (hqv_mem i)).2.2.1 s'.1 (Finset.mem_sdiff.mpr ⟨s'.2, hs'⟩)
          have hg0 : D.gammaLin (liftVec F (hv i)) s' = 0 := by
            rw [gammaLin_liftVec_apply, h0, f2Hom_zero, mul_zero]
          simp [hg0]
      rw [hmul]; exact D.Nsub.smul_mem _ ⟨liftVec F (hv i), rfl⟩
    have hCx_formula : ∀ (i : Fin 3) (w : Fin 3 → F),
        S.Cx D ⟨D.gammaLin (liftVec F (hv i)), hx_in_D i⟩ w =
        dotE w (pv i) • Matrix.vecMulVec (pv i) (tv i) := by
      intro i w
      have hmul : S.mWord D w * D.gammaLin (liftVec F (hv i)) =
          D.gammaLin (dotE w (pv i) • liftVec F (hv i)) := by
        rw [map_smul]; funext s'
        by_cases hs' : s'.1 ∈ S_of (qv i)
        · have hpair := (hSof_iff (qv i) s').mp hs'
          have hmw : S.mWord D w s' = dotE w (pv i) := by
            have hp_eq := (hh_spec (qv i) (hqv_mem i)).2.1
            have h0 : D.wordM (S.masks 0) s' = 1 := congrFun D.wordM_L s'
            have h1 : D.wordM (S.masks 1) s' = (qv i).1 := congrArg Prod.fst hpair
            have h2 : D.wordM (S.masks 2) s' = (qv i).2 := congrArg Prod.snd hpair
            have hp0 : pv i 0 = 1 := by simp [pv, hv, hp_eq, pt]
            have hp1 : pv i 1 = (qv i).1 := by simp [pv, hv, hp_eq, pt]
            have hp2 : pv i 2 = (qv i).2 := by simp [pv, hv, hp_eq, pt]
            simp only [C1Setup.mWord, dotE, Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, h0, h1, h2, hp0, hp1, hp2]
          simp [hmw]
        · have h0 : dot (hv i) (D.p s'.1).z = 0 :=
            (hh_spec (qv i) (hqv_mem i)).2.2.1 s'.1 (Finset.mem_sdiff.mpr ⟨s'.2, hs'⟩)
          have hg0 : D.gammaLin (liftVec F (hv i)) s' = 0 := by
            rw [gammaLin_liftVec_apply, h0, f2Hom_zero, mul_zero]
          simp [hg0]
      have hh_eq : S.hOf D ⟨D.gammaLin (liftVec F (hv i)), hx_in_D i⟩ w =
          dotE w (pv i) • liftVec F (hv i) :=
        D.gammaLin_injective S.concC (by rw [S.gammaLin_hOf, hmul])
      change S.HMatLin (S.hOf D _ w) = _
      rw [hh_eq, map_smul]
      change dotE w (pv i) • S.HBin (hv i) = _
      rw [S.HBin_eq_vecMulVec (hh_spec (qv i) (hqv_mem i)).1]
    -- By `recip2`, for `i ≠ j`, `Matrix.vecMul (tv i) (S.Bv D v (u j)) = 0`!
    have htB_zero : ∀ (v : D.Zsub S.masks) (i j : Fin 3), i ≠ j →
        Matrix.vecMul (tv i) (S.Bv D v (u j)) = 0 := by
      intro v i j hij
      have hrec := S.recip2 D ⟨D.gammaLin (liftVec F (hv i)), hx_in_D i⟩ v (u i) (u j)
      rw [hCx_formula i (u i), hCx_formula i (u j), hu_dot i i, hu_dot i j,
        ite_eq_left rfl, ite_eq_right hij, one_smul, zero_smul, Matrix.zero_mul] at hrec
      funext col
      have h0 := congrFun (congrFun hrec 0) col
      have hp0 : pv i 0 = 1 := S.pDir_zero_eq_one (hh_spec (qv i) (hqv_mem i)).1
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, hp0] using h0
    -- Thus `S.Bv D v (u j) = Matrix.vecMulVec (sv j) (f j v)` where `f j : Z →ₗ[F] (Fin 2 → F)`!
    let fMap : Fin 3 → D.Zsub S.masks →ₗ[F] (Fin 2 → F) := fun j =>
      { toFun := fun v col => dotE (tv j) (fun k => S.Bv D v (u j) k col)
        map_add' := fun v₁ v₂ => by
          funext col; simp only [S.Bv_add_left, Matrix.add_apply, Pi.add_apply]
          exact dotE_add_right _ _ _
        map_smul' := fun c v => by
          funext col; simp only [S.Bv_smul_left, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
            RingHom.id_apply]
          exact dotE_smul_right c _ _ }
    have hBv_eq : ∀ (v : D.Zsub S.masks) (j : Fin 3),
        S.Bv D v (u j) = Matrix.vecMulVec (sv j) (fMap j v) := by
      intro v j
      ext k col
      -- Expand column `col` of `Bv v (u j)` in the basis `sv` (`hsv_li`)!
      have htop : Submodule.span F (Set.range sv) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card hsv_li, Fintype.card_fin,
            Module.finrank_fintype_fun_eq_card F, Fintype.card_fin])
      have hcol_mem : (fun r' => S.Bv D v (u j) r' col) ∈ Submodule.span F (Set.range sv) := by
        rw [htop]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hcol_mem
      obtain ⟨c, hc⟩ := hcol_mem
      have hc_val : ∀ i : Fin 3, c i = dotE (tv i) (fun r' => S.Bv D v (u j) r' col) := by
        intro i
        rw [← hc]
        have hdot_sum : dotE (tv i) (∑ m : Fin 3, c m • sv m) =
            ∑ m : Fin 3, c m * dotE (sv m) (tv i) := by
          simp only [dotE, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
          rw [sum_comm]
          apply sum_congr rfl; intro m _
          apply sum_congr rfl; intro r' _; ring
        rw [hdot_sum]
        simp_rw [hsv_dot i]
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi; simp [hmi.symm]
        · intro hnot; exact (hnot (mem_univ i)).elim
      have hk := congrFun hc k
      rw [← hk]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
      rw [Finset.sum_eq_single j]
      · rw [hc_val j, mul_comm]; rfl
      · intro i _ hij
        have hci0 : c i = 0 := by
          rw [hc_val i]
          exact congrFun (htB_zero v i j hij) col
        rw [hci0, zero_mul]
      · intro hnot; exact (hnot (mem_univ j)).elim
    -- `fMap j` is injective for every `j` (since `u j ≠ 0`), hence sends basis `(v₁, v₂)` of `Z` to
    -- a linearly independent pair in `Fin 2 → F`!
    let bZ := Module.finBasisOfFinrankEq F (D.Zsub S.masks) hz_eq2
    let v₁ := bZ 0
    let v₂ := bZ 1
    have hf_li : ∀ j : Fin 3, LinearIndependent F ![fMap j v₁, fMap j v₂] := by
      intro j
      have huj_ne : u j ≠ 0 := by
        intro h0
        have := hu_dot j j
        rw [h0, dotE_zero_left, ite_eq_left rfl] at this
        exact zero_ne_one this
      have hfj_inj : Function.Injective (fMap j) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        have hB0 : S.Bv D v (u j) = 0 := by
          rw [hBv_eq v j, hv]; ext a b; simp [Matrix.vecMulVec_apply]
        exact ((S.Bv_eq_zero_iff D v (u j)).mp hB0).resolve_right huj_ne
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : fMap j (c 0 • v₁ + c 1 • v₂) = 0 := by
        rw [map_add, map_smul, map_smul]
        simpa [Fin.sum_univ_two] using hc
      have hv0 : c 0 • v₁ + c 1 • v₂ = 0 := hfj_inj (by rw [map_zero]; exact h0)
      exact Fintype.linearIndependent_iff.mp bZ.linearIndependent c (by
        simpa [Fin.sum_univ_two] using hv0)
    -- Apply `S.pair_obstruction D v₁ v₂`!
    have hbound := S.pair_obstruction D v₁ v₂ (fun h₁ h₂ hzero => by
      have hkill_sv : ∀ j : Fin 3,
          (S.HMatLin h₁).mulVec (sv j) = 0 ∧ (S.HMatLin h₂).mulVec (sv j) = 0 := by
        intro j
        have hz := hzero (u j)
        rw [hBv_eq v₁ j, hBv_eq v₂ j] at hz
        have hcol_zero : ∀ i : Fin 3,
            (S.HMatLin h₁).mulVec (sv j) i • fMap j v₁ +
            (S.HMatLin h₂).mulVec (sv j) i • fMap j v₂ = 0 := by
          intro i; funext col
          have hEntry := congrFun (congrFun hz i) col
          have hm : ∀ (M : Matrix (Fin 3) (Fin 3) F) (f : Fin 2 → F),
              (M * Matrix.vecMulVec (sv j) f) i col = M.mulVec (sv j) i * f col := fun M f => by
            simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, sum_mul]
            apply sum_congr rfl; intro k _; ring
          simpa [Matrix.add_apply, hm] using hEntry
        constructor
        · funext i
          exact Fintype.linearIndependent_iff.mp (hf_li j)
            ![(S.HMatLin h₁).mulVec (sv j) i, (S.HMatLin h₂).mulVec (sv j) i]
            (by simpa [Fin.sum_univ_two] using hcol_zero i) 0
        · funext i
          exact Fintype.linearIndependent_iff.mp (hf_li j)
            ![(S.HMatLin h₁).mulVec (sv j) i, (S.HMatLin h₂).mulVec (sv j) i]
            (by simpa [Fin.sum_univ_two] using hcol_zero i) 1
      have htop : Submodule.span F (Set.range sv) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card hsv_li, Fintype.card_fin,
            Module.finrank_fintype_fun_eq_card F, Fintype.card_fin])
      have hM_zero : ∀ M : Matrix (Fin 3) (Fin 3) F,
          (∀ j : Fin 3, M.mulVec (sv j) = 0) → M = 0 := by
        intro M hM
        have hker : LinearMap.ker M.mulVecLin = ⊤ := by
          rw [eq_top_iff, ← htop, Submodule.span_le]
          rintro _ ⟨j, rfl⟩; exact hM j
        ext i k
        have hm : Pi.single k (1 : F) ∈ LinearMap.ker M.mulVecLin := by rw [hker]; trivial
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hm i
      exact ⟨S.HMatLin_injective (by rw [map_zero]; exact hM_zero _ (fun j => (hkill_sv j).1)),
             S.HMatLin_injective (by rw [map_zero]; exact hM_zero _ (fun j => (hkill_sv j).2))⟩)
    have hr3 := S.hr3
    omega
  · -- Case `d ≥ 4`: select 4 distinct active parts and apply C4's rectangle Hamming-ball rejection!
    have hd_ge4 : 4 ≤ active.card := by omega
    obtain ⟨sub4, hsub4, hsub4_card⟩ := Finset.exists_subset_card_eq hd_ge4
    let eqv4 : Fin 4 ≃ ↥sub4 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hsub4_card])).symm
    let q4 : Fin 4 → F × F := fun k => (eqv4 k).1
    have hq4_mem : ∀ k : Fin 4, q4 k ∈ active := fun k => hsub4 (eqv4 k).2
    have hq4_inj : Function.Injective q4 := fun i j h => eqv4.injective (Subtype.ext h)
    let h4 : Fin 4 → Vec C := fun k => h_of (q4 k)
    have hadm : S.isAdmissibleQuad h4 := by
      refine ⟨fun k => (hh_spec (q4 k) (hq4_mem k)).1, ?_⟩
      intro i j k hij hik hjk
      exact htriple_indep (q4 i) (hq4_mem i) (q4 j) (hq4_mem j) (q4 k) (hq4_mem k)
        (fun h => hij (hq4_inj h)) (fun h => hik (hq4_inj h)) (fun h => hjk (hq4_inj h))
    exact rectangle_hamming_contradiction D.s D.p hs D.eq h4 (fun k => S_of (q4 k))
      (fun k => Finset.filter_subset _ _)
      (fun k => (hh_spec (q4 k) (hq4_mem k)).2.2.2.1)
      (fun i j hij => hSof_disj (fun h => hij (hq4_inj h)))
      (fun k i hi => (hh_spec (q4 k) (hq4_mem k)).2.2.2.2.2 i hi)
      (ev.hRectReject h4 hadm)

/-- **Soundness of Part C (`ThreeMaskEvidence`, Astra Rule B + C)**. -/
theorem threeMask_sound {F A B C : Type} [Field F] [CharP F 2]
    [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} {r : ℕ} (ev : ThreeMaskEvidence F T r) : Exclusion T r := by
  intro hfits
  obtain ⟨s, p, hs, hT, hnz⟩ := fits_nonzero_terms hfits
  let D : Decomp F T (ev.c1.masks 0) := ⟨s, p, hT, hnz, ev.c1.indepL⟩
  have hbasic := D.basic_dim_bounds ev.c1.masks rfl ev.c1.concB ev.c1.concC
  have ⟨hd3, hed1, hz2⟩ := ev.c1.c1_dim_conclusion D hs
  have hde : finrank F (D.Dsub ev.c1.masks) ≤ finrank F (D.Esub ev.c1.masks) := hbasic.1
  have hcases : finrank F (D.Esub ev.c1.masks) = finrank F (D.Dsub ev.c1.masks) ∨
      finrank F (D.Esub ev.c1.masks) = finrank F (D.Dsub ev.c1.masks) + 1 := by omega
  rcases hcases with hstat | hgrow
  · exact ev.c4_stationary_contradiction D hs hd3 hz2 hstat
  · exact ev.c3_no_growth_one D hs hgrow

end PartC34

/-! ### Section 6: Top-Level `OutputTransfer` Certificate and Soundness Theorem -/

/-- Complete zero-trust evidence for **SDT v2 Opcode 39 (`OutputTransfer` — Astra Rule B + C)**
    over any abstract characteristic-2 extension field `F`. -/
inductive Evidence {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (r : ℕ) : Prop where
  | ruleB (F : Type) [Field F] [CharP F 2] (ev : RuleBEvidence F T r) : Evidence T r
  | ruleBC (F : Type) [Field F] [CharP F 2] (ev : ThreeMaskEvidence F T r) : Evidence T r

/-- **Main Soundness Theorem for SDT v2 Opcode 39 (`OutputTransfer`)**. -/
theorem sound {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} {r : ℕ} (e : Evidence T r) : Exclusion T r := by
  cases e with
  | ruleB _ ev => exact ruleB_sound ev
  | ruleBC _ ev => exact threeMask_sound ev

end Sudriter.OutputTransfer
