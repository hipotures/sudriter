module
public import Sudriter.MovingSkew
public import Sudriter.OutputTransfer
public import Sudriter.Rules.Quotient
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
@[expose] public section
noncomputable section
namespace Sudriter.CoupledConductors
open Finset Module Submodule OutputTransfer
open scoped Classical Matrix

/-! # Coupled conductors (SDT v2, opcode 44)

We index blocks by `Fin (v + 1)`. The distinguished block has index zero.
The coordinates of a quotient output are pairs, so a change of basis made
by binary elimination is absorbed into the decoding map.

`Rectangle.reduce` passes from the caller's cap to the effective cap.
`Expansion.Loss` records exactly which binary subspaces need recursive
exclusions. From any expansion of the restricted block, `Expansion.feasible`
constructs a numerical row over the fraction field of the polynomial ring.
Finally `sound` contradicts the supplied proof of arithmetic closure.

The row conditions are sufficient for checking exclusions. They omit the
optional binary shadow and some inherited pruning tests. A surviving row
leaves the bound open. No part of the proof relies on a search result.
-/

section Restriction
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
variable {v n t : ℕ}

abbrev Blocks (v d : ℕ) := Fin (v + 1) × Fin d
abbrev Out (n t : ℕ) := Fin n × Fin t

def block (v n t : ℕ) : TensorF2 (Blocks v n) (Blocks v t) (Out n t) :=
  fun i j => if i.1 = j.1 then Pi.single (i.2, j.2) 1 else 0

def outputs (T : TensorF2 A B C) : Submodule K (Vec C) :=
  span K (Set.range fun ij : A × B => T ij.1 ij.2)

def errors (R : TensorF2 (Blocks v n) (Blocks v t) C) : Submodule K (Vec C) :=
  span K (Set.range fun ij : Blocks v n × Blocks v t =>
    R ij.1 ij.2 - if ij.1.1 = ij.2.1 then R (0, ij.1.2) (0, ij.2.2) else 0)

/-- All checks concern the input. The rows of `decode` are dual coordinates
of the base block modulo the errors. -/
structure Rectangle (T : TensorF2 A B C) (v n t : ℕ) where
  left : Blocks v n → Vec A
  right : Blocks v t → Vec B
  independentLeft : LinearIndependent K left
  independentRight : LinearIndependent K right
  decode : Vec C →ₗ[K] Vec (Out n t)
  identity : ∀ i j, decode (Sudriter.Quotient T left right i j) = block v n t i j
  dimension : finrank K (outputs (Sudriter.Quotient T left right)) =
    n * t + finrank K (errors (Sudriter.Quotient T left right))

variable {T : TensorF2 A B C}

def Rectangle.bonus (R : Rectangle T v n t) : ℕ :=
  finrank K (outputs T) - n * t - finrank K (errors (Sudriter.Quotient T R.left R.right))

private lemma interpolate {F X Y ι : Type} [Field F] [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [Fintype ι] {x : ι → X} (hx : LinearIndependent F x)
    (y : ι → Y) : ∃ f : X →ₗ[F] Y, ∀ i, f (x i) = y i := by
  obtain ⟨g, hg⟩ := (Fintype.linearCombination F x).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hx))
  refine ⟨(Fintype.linearCombination F y).comp g, fun i => ?_⟩
  have eq := LinearMap.congr_fun hg (Pi.single i (1 : F))
  simp [Fintype.linearCombination_apply, Pi.single_apply] at eq
  simp [eq, Fintype.linearCombination_apply, Pi.single_apply]

omit [Fintype A] [Fintype B] in
private lemma selectOutputs (s : Finset ℕ) (p : ℕ → Product A B C)
    (N : Submodule K (Vec C)) (d : Vec C →ₗ[K] Vec (Out n t)) :
    ∃ (cut : Finset ℕ) (g : Vec C →ₗ[K] Vec (Out n t)),
      cut ⊆ s ∧ finrank K (outputs (expand s p)) ≤ finrank K N + cut.card ∧
      (∀ i ∈ cut, g (p i).z = 0) ∧ ∀ z ∈ N, g z = d z := by
  let z : ↥s → Vec C := fun i => (p i).z
  obtain ⟨ι, a, ha, he, hi⟩ := exists_linearIndependent' K (N.mkQ ∘ z)
  let : Fintype ι := Fintype.ofInjective _ ha
  obtain ⟨f, hf⟩ := interpolate hi (d ∘ z ∘ a)
  let cut := univ.image (fun i => (a i).val)
  refine ⟨cut, d - f.comp N.mkQ, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact (a i).property
  · let U := outputs (expand s p)
    have hle : U.map N.mkQ ≤ span K (Set.range (N.mkQ ∘ z)) := by
      rw [Submodule.map_le_iff_le_comap]
      apply span_le.mpr
      rintro _ ⟨⟨i,j⟩, rfl⟩
      change N.mkQ (expand s p i j) ∈ span K (Set.range (N.mkQ ∘ z))
      have e : expand s p i j = ∑ h ∈ s, ((p h).x i * (p h).y j) • (p h).z := by
        funext k
        simp [expand]
      rw [e, map_sum]
      exact Submodule.sum_mem _ fun h hh => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (subset_span ⟨⟨h,hh⟩, rfl⟩)
    let L := N.mkQ.comp U.subtype
    have hr := L.finrank_range_add_finrank_ker
    have hr' : L.range = U.map N.mkQ := by
      unfold L
      rw [LinearMap.range_comp, range_subtype]
    have hk : finrank K (LinearMap.ker L) ≤ finrank K N := by
      let g : LinearMap.ker L →ₗ[K] N :=
        ((U.subtype.comp (LinearMap.ker L).subtype)).codRestrict N fun w => by
          exact (show LinearMap.ker N.mkQ ≤ N by rw [N.ker_mkQ]) w.property
      exact LinearMap.finrank_le_finrank_of_injective (f := g) fun _ _ h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : N => z.val) h))
    rw [hr'] at hr
    rw [← he] at hle
    have hm := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hi] at hm
    have hc : cut.card = Fintype.card ι :=
      (card_image_of_injective _ (Subtype.val_injective.comp ha)).trans card_univ
    change finrank K U ≤ _
    omega
  · intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact sub_eq_zero.mpr (hf i).symm
  · intro x hx
    have h0 : N.mkQ x = 0 := LinearMap.mem_ker.mp (by rw [N.ker_mkQ]; exact hx)
    simp [h0]

/-- Delete only the dimensions complementary to the *unprojected* rectangle. -/
theorem Rectangle.reduce {cap : ℕ} (R : Rectangle T v n t) (h : Fits T cap) :
    R.bonus ≤ cap ∧ Fits (block v n t) (cap - R.bonus) := by
  obtain ⟨s,p,hs,rfl⟩ := h
  let M := Sudriter.Quotient (expand s p) R.left R.right
  obtain ⟨cut, g, hsub, hdim, hk, hg⟩ := selectOutputs s p (outputs M) R.decode
  have hd : finrank K (outputs M) = n*t + finrank K (errors M) := R.dimension
  have hb : R.bonus ≤ cut.card := by
    change finrank K (outputs (expand s p)) - n * t - finrank K (errors M) ≤ _
    omega
  refine ⟨hb.trans ((card_le_card hsub).trans hs), s \ cut,
    fun i => ⟨(project R.left R.right (p i)).x, (project R.left R.right (p i)).y, g (p i).z⟩,
    ?_, ?_⟩
  · rw [card_sdiff_of_subset hsub]
    omega
  funext i j k
  have hM : g (M i j) = block v n t i j :=
    (hg _ (subset_span ⟨(i,j), rfl⟩)).trans (R.identity i j)
  let q := fun h => project R.left R.right (p h)
  have he : M i j = ∑ h ∈ s, ((q h).x i * (q h).y j) • (p h).z := by
    dsimp [M]
    rw [project_sum]
    funext l
    simp [expand, q, project]
  rw [← hM, he, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, expand, q]
  symm
  apply sum_subset sdiff_subset
  intro l hl hn
  rw [hk l (by simpa [hl] using hn)]
  simp

/-- Deleting the complementary outputs alone would exceed the caller's budget. -/
theorem Rectangle.exclude_of_lt_bonus {cap : ℕ} (R : Rectangle T v n t)
    (h : cap < R.bonus) : Exclusion T cap :=
  fun fits => h.not_ge (R.reduce fits).1

end Restriction

open scoped Pointwise
section Growth
variable {F Ω : Type} [Field F] [Fintype Ω]

private lemma mapDim {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] (P : Submodule F X) (L : X →ₗ[F] Y) :
    finrank F (P.map L) + finrank F ↥(P ⊓ L.ker : Submodule F X) = finrank F P := by
  have h := (L.comp P.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, range_subtype, LinearMap.ker_comp,
    ← finrank_map_subtype_eq, map_comap_subtype] at h
  exact h

private lemma mapInj {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] (P : Submodule F X) (L : X →ₗ[F] Y)
    (h : ∀ x ∈ P, L x = 0 → x = 0) : finrank F (P.map L) = finrank F P := by
  have hk : P ⊓ L.ker = ⊥ := eq_bot_iff.mpr fun x hx => h x hx.1 hx.2
  have he := mapDim P L
  rw [hk, finrank_bot, add_zero] at he
  exact he

private lemma nonzero {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    {P : Submodule F X} (h : 0 < finrank F P) : ∃ x ∈ P, x ≠ 0 :=
  exists_mem_ne_zero_of_ne_bot (fun e => h.ne' (Submodule.finrank_eq_zero.mpr e))

private lemma outside {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    {P : Submodule F X} (h : 1 < finrank F P) {x : X} (hx : x ∈ P) (hn : x ≠ 0) :
    ∃ y ∈ P, y ∉ F ∙ x := by
  apply IsConcreteLE.exists_of_lt
  exact lt_of_le_of_ne ((span_singleton_le_iff_mem x P).mpr hx)
    (fun e => h.ne ((finrank_span_singleton hn).symm.trans (congrArg (fun S : Submodule F X => finrank F S) e)))

/-- Right conductor in the coordinate algebra. -/
def conductor (U V : Submodule F (Ω → F)) : Submodule F (Ω → F) where
  carrier := {x | ∀ u ∈ U, u * x ∈ V}
  zero_mem' := by simp
  add_mem' hx hy u hu := by rw [mul_add]; exact V.add_mem (hx u hu) (hy u hu)
  smul_mem' a x hx u hu := by rw [mul_smul_comm]; exact V.smul_mem a (hx u hu)

def G (a z : ℕ) :=
  if a = 0 ∨ z = 0 then 0 else if z = 1 then a else if a = 1 then z else z + 2*a - 3

variable {U Z : Submodule F (Ω → F)}

/-- Puncture at one active coordinate at a time. Each step costs exactly one
dimension of the conductor and at least one dimension of the product. -/
private lemma puncture (U Z : Submodule F (Ω → F)) {k b : ℕ}
    (hk : 0 < k) (hz : k ≤ finrank F Z)
    (base : ∀ X : Submodule F (Ω → F), X ≤ Z → finrank F X = k → b ≤ finrank F ↥(U * X))
    (active : ∀ x ∈ Z, x ≠ 0 → ∃ u ∈ U, u * x ≠ 0) :
    finrank F Z + b ≤ finrank F ↥(U * Z) + k := by
  by_cases eq : finrank F Z = k
  · have := base Z le_rfl eq
    omega
  obtain ⟨x,hx,hx0⟩ := nonzero (hk.trans_le hz)
  obtain ⟨u,hu,hu0⟩ := active x hx hx0
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu0
  let L : (Ω → F) →ₗ[F] F := LinearMap.proj i
  let X := Z ⊓ L.ker
  have lt : X < Z := lt_of_le_not_ge inf_le_left fun h => hi (by
    simp [show x i = 0 from (h hx).2])
  have hd := Submodule.finrank_lt_finrank_of_lt lt
  have dim : finrank F X + 1 = finrank F Z := by
    have := mapDim Z L
    have hb := (Z.map L).finrank_le
    rw [finrank_self] at hb
    change finrank F (Z.map L) + finrank F X = _ at this
    omega
  have hl : U * X < U * Z := by
    refine lt_of_le_not_ge (Submodule.mul_le.mpr fun a ha y hy =>
      Submodule.mul_mem_mul ha (lt.le hy)) ?_
    have hker : U * X ≤ L.ker := Submodule.mul_le.mpr fun a _ y hy =>
      show a i * y i = 0 by rw [show y i = 0 from hy.2, mul_zero]
    exact fun h => hi (hker (h (Submodule.mul_mem_mul hu hx)))
  have hp := Submodule.finrank_lt_finrank_of_lt hl
  have ih := puncture U X hk (by omega) (fun Y h => base Y (h.trans lt.le))
    (fun y hy => active y (lt.le hy))
  omega
termination_by finrank F Z

/-- Each nonzero right word has a prescribed minimum left support rank. -/
theorem supportGrowth (hz : 0 < finrank F Z) {j : ℕ}
    (h : ∀ x ∈ Z, x ≠ 0 → j < finrank F (U.map (diagMul x))) :
    finrank F Z + j ≤ finrank F ↥(U * Z) := by
  have aux : ∀ x ∈ Z, x ≠ 0 → ∃ u ∈ U, u * x ≠ 0 := by
    intro x hx hn
    obtain ⟨_,⟨u,hu,rfl⟩,hne⟩ := nonzero (Nat.zero_le j |>.trans_lt (h x hx hn))
    exact ⟨u,hu, by rw [mul_comm]; exact hne⟩
  have h' := puncture U Z (k := 1) (b := j+1) (by decide) hz (by
    intro X hX he
    obtain ⟨x,hx,hn⟩ := nonzero (P := X) (by omega)
    apply (h x (hX hx) hn).trans_le
    apply Submodule.finrank_mono
    rintro _ ⟨u,hu,rfl⟩
    rw [diagMul_apply, mul_comm x]
    exact Submodule.mul_mem_mul hu hx) aux
  omega

def Regular (U Z : Submodule F (Ω → F)) : Prop :=
  ∀ a ∈ U, ∀ x ∈ Z, a * x = 0 → a = 0 ∨ x = 0

private lemma regularDim (reg : Regular U Z) {x : Ω → F} (hx : x ∈ Z) (hn : x ≠ 0) :
    finrank F (U.map (diagMul x)) = finrank F U :=
  mapInj _ _ fun u hu e => (reg u hu x hx (by rw [mul_comm]; exact e)).resolve_right hn

theorem elementaryGrowth (reg : Regular U Z) (hu : 0 < finrank F U) (hz : 0 < finrank F Z) :
    finrank F U + finrank F Z ≤ finrank F ↥(U * Z) + 1 := by
  have := supportGrowth (U := U) hz (j := finrank F U - 1) fun _ hx hn => by
    rw [regularDim reg hx hn]
    omega
  omega

/-- Polarization on the support of a conductor word. Only the implication
at a zero of both second factors is needed. -/
def Polar (U Z : Submodule F (Ω → F)) : Prop :=
  ∀ x ∈ Z, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
    a * (d * x) = c * (b * x) → ∀ i, c i = 0 → d i = 0 →
    a i • (d * x) = b i • (c * x)

private lemma intersection (reg : Regular U Z) (pol : Polar U Z)
    {x y : Ω → F} (hx : x ∈ Z) (hy : y ∈ Z) (hn : x ≠ 0) (hxy : y ∉ F ∙ x) :
    finrank F ↥(U.map (diagMul x) ⊓ U.map (diagMul y) : Submodule F (Ω → F)) ≤ 1 := by
  let P := U.map (diagMul x) ⊓ U.map (diagMul y)
  by_cases h : finrank F P = 0
  · exact h.le.trans (Nat.zero_le _)
  obtain ⟨w, hw, hw0⟩ := nonzero (Nat.pos_of_ne_zero h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
  obtain ⟨a,ha,ea⟩ := hw.1
  obtain ⟨b,hb,eb⟩ := hw.2
  rw [diagMul_apply, mul_comm] at ea eb
  have hai : a i ≠ 0 ∧ x i ≠ 0 := mul_ne_zero_iff.mp (by simpa [← ea] using hi)
  have hyi : y i ≠ 0 := fun h0 => hi (by simp [← eb,h0])
  let L : (Ω → F) →ₗ[F] F := LinearMap.proj i
  have inj : finrank F (P.map L) = finrank F P := by
    apply mapInj
    intro z hz hzi
    change z i = 0 at hzi
    obtain ⟨c,hc,ec⟩ := hz.1
    obtain ⟨d,hd,ed⟩ := hz.2
    rw [diagMul_apply, mul_comm] at ec ed
    have hci : c i = 0 := (mul_eq_zero.mp (show c i * x i = 0 from
      (congrFun ec i).trans hzi)).resolve_right hai.2
    have hdi : d i = 0 := (mul_eq_zero.mp (show d i * y i = 0 from
      (congrFun ed i).trans hzi)).resolve_right hyi
    have eq : a * (d * x) = c * (b * x) := calc
      _ = d * (a * x) := mul_left_comm _ _ _
      _ = b * (d * y) := by rw [ea, ← eb, mul_left_comm]
      _ = c * (b * x) := by rw [ed, ← ec, mul_left_comm]
    have hcd := pol x hx a ha b hb c hc d hd eq i hci hdi
    have hdc : a i • d = b i • c := by
      apply sub_eq_zero.mp
      exact (reg _ (U.sub_mem (U.smul_mem _ hd) (U.smul_mem _ hc)) _ hx (by
        rw [sub_mul, smul_mul_assoc, smul_mul_assoc, hcd, sub_self])).resolve_right hn
    by_cases hdz : d = 0
    · simp [← ed,hdz]
    apply False.elim
    apply hxy
    refine mem_span_singleton.mpr ⟨(b i)⁻¹ * a i, ?_⟩
    have hbi : b i ≠ 0 := fun h0 => hi (by simp [← eb,h0])
    apply sub_eq_zero.mp
    apply (reg d hd _ (Z.sub_mem (Z.smul_mem _ hx) hy) ?_).resolve_left hdz
    rw [mul_sub, mul_smul_comm, mul_smul, ← smul_mul_assoc, hdc, smul_mul_assoc,
      inv_smul_smul₀ hbi, ec, ed, sub_self]
  exact inj.ge.trans ((P.map L).finrank_le.trans_eq (finrank_self F))

/-- Section 2.2, including both one-dimensional cases. -/
theorem subspaceGrowth (reg : Regular U Z) (pol : Polar U Z) (U' : Submodule F (Ω → F))
    (hU : U' ≤ U) : G (finrank F U') (finrank F Z) ≤ finrank F ↥(U' * Z) := by
  have reg' : Regular U' Z := fun a ha => reg a (hU ha)
  unfold G
  split
  · exact Nat.zero_le _
  next h =>
    push Not at h
    have he := elementaryGrowth reg' (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2)
    split
    · omega
    split
    · omega
    have hbase : ∀ X : Submodule F (Ω → F), X ≤ Z → finrank F X = 2 →
        2 * finrank F U' - 1 ≤ finrank F ↥(U' * X) := by
      intro X hX hdim
      obtain ⟨x,hx,hn⟩ := nonzero (P := X) (by omega)
      obtain ⟨y,hy,hyx⟩ := outside (P := X) (by omega) hx hn
      have hy0 : y ≠ 0 := fun e => hyx (by rw [e]; exact zero_mem _)
      have hp : Polar U' Z := fun w hw a ha b hb c hc d hd =>
        pol w hw a (hU ha) b (hU hb) c (hU hc) d (hU hd)
      have hi := intersection reg' hp (hX hx) (hX hy) hn hyx
      have hs := finrank_sup_add_finrank_inf_eq (U'.map (diagMul x)) (U'.map (diagMul y))
      rw [regularDim reg' (hX hx) hn, regularDim reg' (hX hy) hy0] at hs
      have hm : ∀ w ∈ X, U'.map (diagMul w) ≤ U' * X := by
        rintro w hw _ ⟨u,hu,rfl⟩
        rw [diagMul_apply, mul_comm w]
        exact Submodule.mul_mem_mul hu hw
      have := Submodule.finrank_mono (sup_le (hm x hx) (hm y hy))
      omega
    have hp := puncture U' Z (k := 2) (by decide) (by omega) hbase fun x hx hn => by
      obtain ⟨a,ha,hne⟩ := nonzero (Nat.pos_of_ne_zero h.1)
      exact ⟨a,ha,fun e => hne ((reg' a ha x hx e).resolve_right hn)⟩
    omega

end Growth

/-! ### Ordinary partials on the rational function field

The fraction rule below adapts the localization calculation from the local
MovingProducts development. There is no dependency on that module.
-/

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
            rcases p with ⟨a₁, b₁⟩
            rcases q with ⟨a₂, b₂⟩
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
            rcases p with ⟨a₁, b₁⟩
            rcases q with ⟨a₂, b₂⟩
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

def variableAt {v : ℕ} (l : Fin v) : RatF v :=
  algebraMap (Poly v) (RatF v) (MvPolynomial.X l)

def partialAt {v : ℕ} (l : Fin v) : MovingSkew.Char2Der (RatF v) where
  toAddMonoidHom := (pderivFrac v l).toLinearMap.toAddMonoidHom
  leibniz x y := by
    change pderivFrac v l (x * y) = pderivFrac v l x * y + x * pderivFrac v l y
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm y]

lemma partial_variable {v : ℕ} (l k : Fin v) :
    partialAt l (variableAt k) = if l = k then 1 else 0 := by
  change pderivFrac v l (variableAt k) = if l = k then 1 else 0
  rw [variableAt, pderivFrac_algebraMap, MvPolynomial.pderiv_X]
  simp [Pi.single_apply, eq_comm]

/-! ### Moving evaluations and dual tests -/

abbrev Terms (v n t : ℕ) := Product (Blocks v n) (Blocks v t) (Out n t)

structure Expansion (v n t : ℕ) where
  s : Finset ℕ
  p : ℕ → Terms v n t
  exactSum : block v n t = expand s p
  nz : ∀ i ∈ s, (p i).x ≠ 0 ∧ (p i).y ≠ 0 ∧ (p i).z ≠ 0

section Coordinates
variable {F I J : Type} [Field F] [Fintype I]

def pairing (x : I → F) : (I → F) →ₗ[F] F where
  toFun := dotE x
  map_add' := dotE_add_right x
  map_smul' := fun c y => dotE_smul_right c x y

def rowMap (x : J → I → F) : (I → F) →ₗ[F] (J → F) := LinearMap.pi fun j => pairing (x j)

lemma rowMap_apply (x : J → I → F) (y : I → F) (j : J) : rowMap x y j = dotE (x j) y := rfl

lemma dot_move (a b c : I → F) : dotE (a * b) c = dotE (a * c) b := by
  simp [dotE, mul_right_comm]

lemma dot_move' (a b c : I → F) : dotE a (b * c) = dotE (a * b) c := by
  simp [dotE, mul_assoc]

lemma rows_dim [Fintype J] (x : J → I → F) :
    finrank F (rowMap x).range = finrank F (span F (Set.range x)) := by
  let M : Matrix J I F := Matrix.of x
  exact M.rank_eq_finrank_span_row

lemma dot_unit (i : I) (x : I → F) : dotE (Pi.single i 1) x = x i := by
  simp [dotE, Pi.single_apply]

omit [Fintype I] in
lemma mem_rows {x : J → I → F} (a : J) : x a ∈ span F (Set.range x) :=
  subset_span (Set.mem_range_self _)

lemma in_span_induction {V : Type} [AddCommGroup V] [Module F V] {x : J → V}
    {P : V → Prop} {u : V} (hu : u ∈ span F (Set.range x)) (h : ∀ j, P (x j))
    (h0 : P 0) (ha : ∀ a b, P a → P b → P (a+b)) (hs : ∀ c : F, ∀ a, P a → P (c • a)) :
    P u := by
  induction hu using Submodule.span_induction with
  | mem _ hv => obtain ⟨j,rfl⟩ := hv; exact h j
  | zero => exact h0
  | add _ _ _ _ h1 h2 => exact ha _ _ h1 h2
  | smul _ _ _ h1 => exact hs _ _ h1

end Coordinates

namespace Expansion
variable {v n t : ℕ} {F : Type} [Field F] [CharP F 2]

abbrev Pos (d : Expansion v n t) := ↥d.s

variable (d : Expansion v n t) (τ : Fin v → F)

def X (F : Type) [Field F] [CharP F 2] (d : Expansion v n t) (l : Fin (v+1))
    (i : Fin n) : d.Pos → F := fun h => f2Hom F ((d.p h).x (l,i))

def Y (F : Type) [Field F] [CharP F 2] (d : Expansion v n t) (l : Fin (v+1))
    (j : Fin t) : d.Pos → F := fun h => f2Hom F ((d.p h).y (l,j))

def W (F : Type) [Field F] [CharP F 2] (d : Expansion v n t) (c : Out n t) : d.Pos → F :=
  fun h => f2Hom F ((d.p h).z c)

def A (i : Fin n) : d.Pos → F := X F d 0 i + ∑ k, τ k • X F d k.succ i

def B (k : Fin v) (j : Fin t) : d.Pos → F := Y F d k.succ j + τ k • Y F d 0 j

def U := span F (Set.range (d.A τ))
def V := span F (Set.range fun kj : Fin v × Fin t => d.B τ kj.1 kj.2)
def N (F : Type) [Field F] [CharP F 2] (d : Expansion v n t) := span F (Set.range (W F d))
def Z := conductor (d.U τ) (d.V τ)
def D := conductor (d.U τ) (N F d)
def E := d.U τ * d.D τ

lemma memA (i : Fin n) : d.A τ i ∈ d.U τ := mem_rows i
lemma memB (k : Fin v) (j : Fin t) : d.B τ k j ∈ d.V τ := subset_span ⟨(k,j),rfl⟩
lemma E_le : d.E τ ≤ N F d := Submodule.mul_le.mpr fun a ha _ hx => hx a ha

lemma raw (l k : Fin (v+1)) (i : Fin n) (j : Fin t) (c : Out n t) :
    dotE (W F d c) (X F d l i * Y F d k j) =
      if l = k ∧ (i,j) = c then (1 : F) else 0 := by
  have he := congrArg (fun T : TensorF2 (Blocks v n) (Blocks v t) (Out n t) =>
    f2Hom F (T (l,i) (k,j) c)) d.exactSum.symm
  simp only [expand, map_sum, map_mul, block] at he
  rw [← Finset.sum_attach] at he
  by_cases h : l = k <;>
    simpa [dotE, W, X, Y, h, Pi.single_apply, @eq_comm _ c (i,j), mul_comm, mul_left_comm, mul_assoc] using he

lemma rawA (i : Fin n) (k : Fin (v+1)) (j : Fin t) (c : Out n t) :
    dotE (W F d c) (d.A τ i * Y F d k j) =
      (Fin.cases 1 τ k) * (if (i,j) = c then 1 else 0) := by
  rw [A, add_mul, sum_mul, dotE_add_right, raw]
  change _ + pairing (W F d c) _ = _
  rw [map_sum]
  cases k using Fin.cases with
  | zero => simp [show ⇑(pairing (W F d c)) = dotE (W F d c) from rfl, raw]
  | succ k =>
    rw [Finset.sum_eq_single k]
    · simp [show ⇑(pairing (W F d c)) = dotE (W F d c) from rfl, raw, Ne.symm (Fin.succ_ne_zero k)]
    · intro l _ hl
      simp [show ⇑(pairing (W F d c)) = dotE (W F d c) from rfl, raw, hl]
    · simp

lemma rawB (i : Fin n) (l k : Fin v) (j : Fin t) (c : Out n t) :
    dotE (W F d c) (X F d l.succ i * d.B τ k j) =
      if l = k ∧ (i,j) = c then 1 else 0 := by
  simp [B, mul_add, dotE_add_right, dotE_smul_right, raw]

lemma vanish (i : Fin n) (l : Fin v) (j : Fin t) (c : Out n t) :
    dotE (W F d c) (d.A τ i * d.B τ l j) = 0 := by
  rw [B, mul_add, mul_smul_comm, dotE_add_right, dotE_smul_right, rawA, rawA]
  simp [CharTwo.add_self_eq_zero]

/-- Test matrix of a word in the image of the dual output map. -/
def C := rowMap fun ij : Out n t => d.A τ ij.1 * Y F d 0 ij.2

/-- Coordinates in the moving second list, using any fixed row. -/
def coeff (F : Type) [Field F] [CharP F 2] (d : Expansion v n t)
    (i : Fin n) (l : Fin v) := rowMap fun j : Fin t => W F d (i,j) * X F d l.succ i

lemma C_W (c : Out n t) : d.C τ (W F d c) = Pi.single c 1 := by
  funext ij
  rw [C, rowMap_apply, dotE_comm, rawA]
  simp [Pi.single_apply, eq_comm]

lemma recover {w : d.Pos → F} (hw : w ∈ N F d) :
    ∑ c, d.C τ w c • W F d c = w := by
  refine in_span_induction (P := fun w => ∑ c, d.C τ w c • W F d c = w) hw ?_ ?_ ?_ ?_
  · intro c; simp [C_W, Pi.single_apply]
  · simp
  · intro a b h k; simp only [map_add, Pi.add_apply, add_smul, sum_add_distrib, h, k]
  · intro c a h; simp only [map_smul, Pi.smul_apply, ← Finset.smul_sum, smul_assoc, h]

lemma coeff_B (i : Fin n) (l k : Fin v) (j : Fin t) :
    coeff F d i l (d.B τ k j) = if l = k then Pi.single j 1 else 0 := by
  funext r
  rw [coeff, rowMap_apply, ← dot_move', rawB]
  by_cases h : l = k <;> simp [h, Pi.single_apply, eq_comm]

lemma recoverB (i : Fin n) {w : d.Pos → F} (hw : w ∈ d.V τ) :
    ∑ l, ∑ j, coeff F d i l w j • d.B τ l j = w := by
  refine in_span_induction (P := fun w => ∑ l, ∑ j, coeff F d i l w j • d.B τ l j = w)
    hw ?_ ?_ ?_ ?_
  · intro c
    rw [sum_eq_single c.1]
    · simp [coeff_B, Pi.single_apply]
    · intro l _ hl; simp [coeff_B, hl]
    · simp
  · simp
  · intro a b h k; simp only [map_add, Pi.add_apply, add_smul, sum_add_distrib, h, k]
  · intro c a h; simp only [map_smul, Pi.smul_apply, ← Finset.smul_sum, smul_assoc, h]

omit [CharP F 2] in
lemma pair_sum {I J : Type} [Fintype I] [Fintype J] (x : I → F) (y : J → I → F) :
    dotE x (∑ j, y j) = ∑ j, dotE x (y j) := map_sum (pairing x) y _

omit [CharP F 2] in
lemma pair_sum' {I J : Type} [Fintype I] [Fintype J] (x : J → I → F) (y : I → F) :
    dotE (∑ j, x j) y = ∑ j, dotE (x j) y := by
  rw [dotE_comm, pair_sum]
  exact sum_congr rfl fun _ _ => dotE_comm _ _

lemma orthogonal {w u b : d.Pos → F} (hw : w ∈ N F d) (hu : u ∈ d.U τ)
    (hb : b ∈ d.V τ) : dotE w (u * b) = 0 := by
  rw [← d.recover τ hw, pair_sum']
  apply sum_eq_zero
  intro c _
  rw [dotE_smul_left]
  apply mul_eq_zero_of_right
  refine in_span_induction (P := fun a => dotE (W F d c) (a * b) = 0) hu ?_ (by simp [dotE_zero_right])
    (by intros; simp_all only [add_mul, dotE_add_right, add_zero])
    (by intros; simp_all only [smul_mul_assoc, dotE_smul_right, mul_zero])
  intro i
  refine in_span_induction (P := fun a => dotE (W F d c) (d.A τ i * a) = 0) hb
    (fun p => d.vanish τ i p.1 p.2 c) (by simp [dotE_zero_right])
    (by intros; simp_all only [mul_add, dotE_add_right, add_zero])
    (by intros; simp_all only [mul_smul_comm, dotE_smul_right, mul_zero])

lemma diffA (δ : Fin v → MovingSkew.Char2Der F)
    (hδ : ∀ l k, δ l (τ k) = if l = k then 1 else 0) (l : Fin v) (i : Fin n) :
    (δ l).vec (d.A τ i) = X F d l.succ i := by
  have hx : ∀ k, (δ l).vec (X F d k i) = 0 := fun k =>
    funext fun _ => (δ l).map_f2Cast _
  rw [A, MovingSkew.Char2Der.vec_add, hx, zero_add, MovingSkew.Char2Der.vec_sum]
  simp [MovingSkew.Char2Der.vec_smul, hx, hδ, ite_smul]

/-- Reassemble a row evaluation and a moving second word from the stack of partials. -/
def unstack (h : d.Pos) : (Fin v → d.Pos → F) →ₗ[F] (d.Pos → F) :=
  ∑ l, ∑ i, ∑ j, ((pairing (W F d (i,j))).comp (LinearMap.proj l)).smulRight
    (d.A τ i h • d.B τ l j)

lemma jet (δ : Fin v → MovingSkew.Char2Der F)
    (hδ : ∀ l k, δ l (τ k) = if l = k then 1 else 0) (h : d.Pos)
    {u b : d.Pos → F} (hu : u ∈ d.U τ) (hb : b ∈ d.V τ) :
    d.unstack τ h (fun l => (δ l).vec u * b) = u h • b := by
  induction hu using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨a,rfl⟩ := ha
    refine in_span_induction (P := fun b =>
      d.unstack τ h (fun l => (δ l).vec (d.A τ a) * b) = d.A τ a h • b) hb ?_ ?_ ?_ ?_
    · rintro ⟨k,j⟩
      simp only [unstack, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, show ∀ y : d.Pos → F, ⇑(pairing y) = dotE y from fun _ => rfl,
        d.diffA τ δ hδ, rawB, Prod.mk.injEq, ite_smul, one_smul, zero_smul]
      simp [ite_and]
    · simp only [mul_zero, smul_zero]; exact map_zero _
    · intro b c hb hc
      simp only [mul_add, ← Pi.add_def, map_add, hb, hc, smul_add]
    · intro c b hb
      simp only [mul_smul_comm, ← Pi.smul_def, map_smul, hb, smul_comm c]
  | zero => simp only [MovingSkew.Char2Der.vec_zero, zero_mul, Pi.zero_apply, zero_smul]; exact map_zero _
  | add x y _ _ hx hy =>
    simp only [MovingSkew.Char2Der.vec_add, add_mul, ← Pi.add_def, map_add, hx, hy,
      Pi.add_apply, add_smul]
  | smul c a haU ha =>
    have hz : d.unstack τ h (fun l => δ l c • (a * b)) = 0 := by
      simp only [unstack, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, show ∀ y : d.Pos → F, ⇑(pairing y) = dotE y from fun _ => rfl,
        dotE_smul_right, d.orthogonal τ (mem_rows _) haU hb, mul_zero, zero_smul, sum_const_zero]
    simp only [MovingSkew.Char2Der.vec_smul, add_mul, smul_mul_assoc, ← Pi.add_def, map_add,
      hz, zero_add, ← Pi.smul_def, map_smul, ha, Pi.smul_apply, smul_assoc]

def Generic (τ : Fin v → F) := ∃ δ : Fin v → MovingSkew.Char2Der F,
  ∀ l k, δ l (τ k) = if l = k then 1 else 0

lemma rational_generic (v : ℕ) : Generic (variableAt (v := v)) :=
  ⟨partialAt, partial_variable⟩

lemma active (hg : Generic τ) (h : d.Pos) : ∃ i, d.A τ i h ≠ 0 := by
  by_contra! h0
  obtain ⟨δ,hδ⟩ := hg
  have he (l : Fin v) (i : Fin n) : X F d l.succ i h = 0 := by
    rw [← d.diffA τ δ hδ, MovingSkew.Char2Der.vec_apply, h0, MovingSkew.Char2Der.map_zero]
  apply (d.nz h h.property).1
  funext ⟨l,i⟩
  apply (f2Hom_eq_zero_iff F).mp
  cases l using Fin.cases with
  | succ k => exact he k i
  | zero =>
    have h1 := h0 i
    simp [A, Finset.sum_apply, he] at h1
    exact h1

lemma regularUV (hg : Generic τ) : Regular (d.U τ) (d.V τ) := by
  obtain ⟨δ,hδ⟩ := hg
  intro u hu b hb e
  by_cases hn : u = 0
  · exact Or.inl hn
  obtain ⟨h,hh⟩ := Function.ne_iff.mp hn
  have ez : (fun l => (δ l).vec u * b) = 0 := by
    funext l i
    have := congrFun e i
    simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero] at this
    rcases this with H | H <;> simp [H]
  have hv := d.jet τ δ hδ h hu hb
  rw [ez, map_zero] at hv
  exact Or.inr ((smul_eq_zero.mp hv.symm).resolve_left hh)

lemma regularUZ (hg : Generic τ) : Regular (d.U τ) (d.Z τ) := by
  intro a ha x hx he
  refine or_iff_not_imp_left.mpr fun hn => ?_
  funext h
  obtain ⟨i,hi⟩ := d.active τ hg h
  have hz := (d.regularUV τ hg a ha _ (hx _ (d.memA τ i))
    (by rw [mul_left_comm, he, mul_zero])).resolve_left hn
  exact (mul_eq_zero.mp (show d.A τ i h * x h = 0 from congrFun hz h)).resolve_left hi

/-- Differentiate a vanishing quadric on the support. No derivative is
applied after extension to the algebraic closure. -/
theorem polarUZ (hg : Generic τ) : Polar (d.U τ) (d.Z τ) := by
  obtain ⟨δ,hδ⟩ := hg
  intro x hx a ha b hb c hc e he eq h h0 h1
  have hid : (fun l => (δ l).vec a * (e * x)) + (fun l => (δ l).vec e * (a * x)) =
      (fun l => (δ l).vec c * (b * x)) + (fun l => (δ l).vec b * (c * x)) := by
    funext l i
    have hq : a i * (e i * x i) = c i * (b i * x i) := congrFun eq i
    by_cases hz : x i = 0
    · simp [hz]
    rw [← mul_assoc, ← mul_assoc] at hq
    have heq := congrArg (δ l) (mul_right_cancel₀ hz hq)
    rw [MovingSkew.Char2Der.leibniz, MovingSkew.Char2Der.leibniz] at heq
    simp only [Pi.add_apply, Pi.mul_apply, MovingSkew.Char2Der.vec_apply]
    linear_combination x i * heq
  have heq := congrArg (d.unstack τ h) hid
  rw [map_add, map_add, d.jet τ δ hδ h ha (hx _ he), d.jet τ δ hδ h he (hx _ ha),
    d.jet τ δ hδ h hc (hx _ hb), d.jet τ δ hδ h hb (hx _ hc), h0, h1, zero_smul,
    add_zero, zero_smul, zero_add] at heq
  exact heq

theorem growth (hg : Generic τ) (S : Submodule F (d.Pos → F)) (hs : S ≤ d.U τ) :
    G (finrank F S) (finrank F (d.Z τ)) ≤ finrank F ↥(S * d.Z τ) :=
  subspaceGrowth (d.regularUZ τ hg) (d.polarUZ τ hg) S hs

/-! ### Transfer and symmetry -/

lemma coord {w : d.Pos → F} (hw : w ∈ N F d) (i : Fin n) (l k : Fin v) (j : Fin t) :
    dotE w (X F d l.succ i * d.B τ k j) =
      if l = k then d.C τ w (i,j) else 0 := by
  conv_lhs => rw [← d.recover τ hw, pair_sum']
  simp [dotE_smul_left, rawB, ite_and]

lemma swap {x : d.Pos → F} (_hx : x ∈ d.D τ) (a i : Fin n) (j : Fin t) :
    d.C τ (d.A τ a * x) (i,j) = d.C τ (d.A τ i * x) (a,j) := by
  simp only [C, rowMap_apply, dotE, Pi.mul_apply]
  apply sum_congr rfl
  intro h _
  ring

def productRows (kij : Fin v × Out n t) : d.Pos → F :=
  d.A τ kij.2.1 * d.B τ kij.1 kij.2.2

def P := (rowMap (d.productRows τ)).range

lemma P_dim : finrank F (d.P τ) = finrank F ↥(d.U τ * d.V τ) := by
  unfold P
  rw [rows_dim]
  apply congrArg (fun S : Submodule F (d.Pos → F) => finrank F S)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨⟨k,i,j⟩,rfl⟩
    exact Submodule.mul_mem_mul (d.memA τ i) (d.memB τ k j)
  · apply Submodule.mul_le.mpr
    intro a ha b hb
    induction ha using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i,rfl⟩ := h
      induction hb using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨⟨k,j⟩,rfl⟩ := h
        exact subset_span ⟨(k,i,j),rfl⟩
      | zero => simp
      | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | zero => simp
    | add _ _ _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

def copy (k : Fin v) : (d.Pos → F) →ₗ[F] (Fin v × Out n t → F) :=
  LinearMap.pi fun p => if k = p.1 then (LinearMap.proj p.2).comp (d.C τ) else 0

lemma copy_apply (k l : Fin v) (w : d.Pos → F) (ij : Out n t) :
    d.copy τ k w (l,ij) = if k = l then d.C τ w ij else 0 := by
  by_cases h : k = l <;> simp [copy, h]

theorem transfer (k : Fin v) {w : d.Pos → F} (hw : w ∈ d.E τ) :
    d.copy τ k w ∈ d.P τ := by
  refine Submodule.mul_induction_on (C := fun a => d.copy τ k a ∈ d.P τ) hw ?_
    (by intro a b ha hb; rw [map_add]; exact add_mem ha hb)
  intro a ha x hx
  induction ha using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_mul, map_add]; exact add_mem ha hb
  | smul c _ _ h => rw [smul_mul_assoc, map_smul]; exact Submodule.smul_mem _ c h
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    refine ⟨X F d k.succ i * x, ?_⟩
    funext ⟨l,j,r⟩
    rw [rowMap_apply, copy_apply, ← d.swap τ hx j i r, ← d.coord τ (hx _ (d.memA τ j))]
    simp only [productRows, dotE, Pi.mul_apply]
    apply sum_congr rfl
    intro h _
    ring

def bundle : (Fin v → d.E τ) →ₗ[F] (Fin v × Out n t → F) :=
  ∑ k, (d.copy τ k).comp ((d.E τ).subtype.comp (LinearMap.proj k))

lemma bundle_apply (f : Fin v → d.E τ) (k : Fin v) (ij : Out n t) :
    d.bundle τ f (k,ij) = d.C τ (f k) ij := by
  simp [bundle, LinearMap.sum_apply, Finset.sum_apply, copy_apply]

lemma bundle_le : (d.bundle τ).range ≤ d.P τ := by
  rintro _ ⟨f,rfl⟩
  rw [bundle, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun k _ => d.transfer τ k (f k).property

lemma bundle_dim : finrank F (d.bundle τ).range = v * finrank F (d.E τ) := by
  have hi : Function.Injective (d.bundle τ) := by
    intro x y he
    funext k
    apply Subtype.ext
    have e : d.C τ (x k) = d.C τ (y k) := funext fun ij =>
      (d.bundle_apply τ x k ij).symm.trans ((congrFun he _).trans (d.bundle_apply τ y k ij))
    exact (d.recover τ (d.E_le τ (x k).property)).symm.trans
      (by rw [e]; exact d.recover τ (d.E_le τ (y k).property))
  rw [LinearMap.finrank_range_of_inj hi, finrank_pi_fintype]
  simp

theorem transfer_dim : v * finrank F (d.E τ) ≤ finrank F (d.P τ) :=
  (d.bundle_dim τ).ge.trans (Submodule.finrank_mono (d.bundle_le τ))

lemma contract {w b : d.Pos → F} (hw : w ∈ N F d) (hb : b ∈ d.V τ)
    (i a : Fin n) (l : Fin v) :
    dotE (fun j => d.C τ w (i,j)) (coeff F d a l b) = dotE w (X F d l.succ i * b) := by
  conv_rhs => rw [← d.recoverB τ a hb]
  simp only [mul_sum, mul_smul_comm, pair_sum, dotE_smul_right, d.coord τ hw]
  simp [dotE, mul_comm]

lemma E_induction {w : d.Pos → F} (hw : w ∈ d.E τ) (S : Submodule F (d.Pos → F))
    (h : ∀ i, ∀ x ∈ d.D τ, d.A τ i * x ∈ S) : w ∈ S := by
  refine (show d.E τ ≤ S from Submodule.mul_le.mpr ?_) hw
  intro u hu x hx
  refine in_span_induction (P := fun a => a * x ∈ S) hu (fun i => h i _ hx) (by simp)
    (fun _ _ ha hb => by rw [add_mul]; exact S.add_mem ha hb)
    (fun c _ ha => by rw [smul_mul_assoc]; exact S.smul_mem c ha)

/-- For each `y ∈ Z` and block `l`, the columns of the product
`C(w) B_y^l` satisfy the transpose identity. -/
theorem symmetry {w y : d.Pos → F} (hw : w ∈ d.E τ) (hy : y ∈ d.Z τ)
    (r : Fin n) (l : Fin v) (i j : Fin n) :
    dotE (fun b => d.C τ w (i,b)) (coeff F d r l (d.A τ j * y)) =
    dotE (fun b => d.C τ w (j,b)) (coeff F d r l (d.A τ i * y)) := by
  rw [d.contract τ (d.E_le τ hw) (hy _ (d.memA τ j)),
      d.contract τ (d.E_le τ hw) (hy _ (d.memA τ i)), dotE_comm, dotE_comm w]
  apply sub_eq_zero.mp
  refine d.E_induction τ hw (LinearMap.ker
    (pairing (X F d l.succ i * (d.A τ j * y)) - pairing (X F d l.succ j * (d.A τ i * y)))) ?_
  intro a x hx
  change dotE _ (d.A τ a * x) - dotE _ (d.A τ a * x) = 0
  rw [sub_eq_zero, dotE_comm, dotE_comm _ (d.A τ a * x),
    ← d.contract τ (hx _ (d.memA τ a)) (hy _ (d.memA τ j)) i r,
    ← d.contract τ (hx _ (d.memA τ a)) (hy _ (d.memA τ i)) j r]
  simp_rw [d.swap τ hx a i, d.swap τ hx a j]
  rw [d.contract τ (hx _ (d.memA τ i)) (hy _ (d.memA τ j)),
      d.contract τ (hx _ (d.memA τ j)) (hy _ (d.memA τ i))]
  simp only [dotE, Pi.mul_apply]
  apply sum_congr rfl
  intro h _
  ring

end Expansion

/-! ### Binary planes and recursive children -/

section Planes
variable {F I J : Type} [Field F] [Fintype I] [Fintype J]

def copies (I : Type) (S : Submodule F (J → F)) : Submodule F (I × J → F) where
  carrier := {x | ∀ i, (fun j => x (i,j)) ∈ S}
  zero_mem' _ := S.zero_mem
  add_mem' hx hy i := S.add_mem (hx i) (hy i)
  smul_mem' a _ hx i := S.smul_mem a (hx i)

lemma copies_dim (S : Submodule F (J → F)) :
    finrank F (copies I S) = Fintype.card I * finrank F S := by
  let e : copies I S ≃ₗ[F] (I → S) :=
    { toFun := fun x i => ⟨_,x.property i⟩
      invFun := fun y => ⟨fun p => (y p.1).val p.2, fun i => (y i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, finrank_pi_fintype]
  simp

def liftSpace (F : Type) [Field F] [CharP F 2]
    (S : Submodule K (Vec I)) := span F (liftVec F '' (S : Set (Vec I)))

lemma lift_dim (F : Type) [Field F] [CharP F 2] (S : Submodule K (Vec I)) :
    finrank F (liftSpace F S) = finrank K S := by
  let b := Module.finBasis K S
  let a := fun i => (b i).val
  have ha : LinearIndependent K a := b.linearIndependent.map' S.subtype S.ker_subtype
  have e : liftSpace F S = span F (Set.range fun i => liftVec F (a i)) := by
    refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
    · rintro _ ⟨x,hx,rfl⟩
      let y : S := ⟨x,hx⟩
      have hy : x = ∑ i, b.repr y i • a i := by
        have e := congrArg S.subtype (b.sum_repr y)
        simp only [map_sum, map_smul] at e
        exact e.symm
      rw [hy]
      have hsum : liftVec F (∑ i, b.repr y i • a i) =
          ∑ i, f2Hom F (b.repr y i) • liftVec F (a i) := by
        funext j
        simp [liftVec, Finset.sum_apply]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i,rfl⟩)
    · rintro _ ⟨i,rfl⟩
      exact subset_span ⟨_,(b i).property,rfl⟩
  rw [e, finrank_span_eq_card (linearIndependent_liftVec F ha), Fintype.card_fin]

lemma lift_orth (F : Type) [Field F] [CharP F 2] (S : Submodule K (Vec I)) :
    liftSpace F (orthE S) = orthE (liftSpace F S) := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    intro w hw
    rw [dotE_comm]
    suffices liftSpace F S ≤ (pairing (liftVec F u)).ker from this hw
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change dotE (liftVec F u) (liftVec F x) = 0
    rw [dotE_comm, dotE_liftVec, show dot x u = 0 from hu _ hx, map_zero]
  · have h1 := finrank_add_finrank_orthE S
    have h2 := finrank_add_finrank_orthE (liftSpace F S)
    rw [lift_dim] at h2 ⊢
    exact le_of_eq (Nat.add_left_cancel (h2.trans h1.symm))

omit [Fintype I] [Fintype J] in
lemma slice_mem {S : Submodule F (J → F)} {x : I × J → F} (h : x ∈ copies I S)
    (i : I) : (fun j => x (i,j)) ∈ S := h i

lemma rank_lift (F : Type) [Field F] [CharP F 2] (a : J → Vec I) :
    finrank F (span F (Set.range (liftVec F ∘ a))) = finrank K (span K (Set.range a)) := by
  let M : Matrix I J K := Matrix.of fun i j => a j i
  have h := (ker_map_binary F M).2
  have h1 := M.mulVecLin.finrank_range_add_finrank_ker
  have h2 := (M.map (f2Hom F)).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at h1 h2
  refine (M.map (f2Hom F)).rank_eq_finrank_span_cols.symm.trans (Eq.trans ?_
    M.rank_eq_finrank_span_cols)
  rw [h] at h2
  exact Nat.add_right_cancel (h2.trans h1.symm)

end Planes

namespace Expansion
variable {v n t : ℕ} (d : Expansion v n t)

def labels (J : Submodule K (Vec (Fin n))) := copies (Fin (v+1)) J
def region (J : Submodule K (Vec (Fin n))) := d.s.filter fun h => (d.p h).x ∈ labels (v := v) J
def tests (S : Finset ℕ) := supportedTests d.s d.p S

def columns (S : Finset ℕ) := span K (Set.range fun q : d.tests S × Fin t =>
  fun i => q.1.val (i,q.2))

lemma out_block (u : Vec (Out n t)) (l k : Fin (v+1)) (i : Fin n) (j : Fin t) :
    outMat (block v n t) u (l,i) (k,j) = if l = k then u (i,j) else 0 := by
  by_cases h : l = k <;> simp [h, outMat, block, Pi.single_apply]

lemma concise : ConciseC (block v n t) := by
  intro u hu
  funext ⟨i,j⟩
  simpa [out_block] using (show outMat (block v n t) u (0,i) (0,j) = 0 from hu _ _)

lemma col_in {J : Submodule K (Vec (Fin n))} {u : Vec (Out n t)} :
    u ∈ Hsub (block v n t) (labels J) ↔ ∀ j, (fun i => u (i,j)) ∈ J := by
  rw [mem_Hsub_iff_outColSpan_le, outColSpan, span_le]
  constructor
  · intro h j
    have hm : (fun a => outMat (block v n t) u a (0,j)) ∈ labels J :=
      h ⟨(0,j),rfl⟩
    simpa [out_block] using hm (0 : Fin (v+1))
  · rintro h _ ⟨⟨k,j⟩,rfl⟩ l
    by_cases e : l = k
    · simpa [out_block,e] using h j
    · simp only [out_block, ite_eq_right e]; exact J.zero_mem

lemma drop_dim (J : Submodule K (Vec (Fin n))) :
    finrank K (Hsub (block v n t) (labels J)) = finrank K J * t := by
  let e : Hsub (block v n t) (labels J) ≃ₗ[K] (Fin t → J) :=
    { toFun := fun u j => ⟨_,col_in.mp u.property j⟩
      invFun := fun f => ⟨fun p => (f p.2).val p.1, col_in.mpr fun j => (f j).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, finrank_pi_fintype]
  simp [mul_comm]

/-- Every binary annihilator receives a recursive exclusion. Reindexing
and compacting the child are witnessed by its input rows and output map. -/
structure Child (J : Submodule K (Vec (Fin n))) (v t lower : ℕ) where
  rows : Fin ((n - finrank K J)*(v+1)) → Vec (Blocks v n)
  kill : ∀ i, rows i ∈ orthA (labels J)
  projectOut : Vec (Out n t) →ₗ[K] Vec (Fin ((n - finrank K J)*t))
  positive : 0 < lower
  exclusion : Exclusion (fun i b => projectOut (Substitution (block v n t) rows i b)) (lower - 1)

lemma child_bound {J : Submodule K (Vec (Fin n))} {lower : ℕ} (child : Child J v t lower) :
    (d.region J).card + lower + finrank K J * t ≤ d.s.card + finrank K (d.tests (d.region J)) := by
  have h : Exclusion (Substitution (block v n t) child.rows) (lower-1) := by
    rintro ⟨s,p,hs,eq⟩
    apply child.exclusion
    refine ⟨s,fun i => ⟨(p i).x,(p i).y,child.projectOut (p i).z⟩,hs,?_⟩
    funext a b c
    rw [eq]
    have e : expand s p a b = ∑ i ∈ s, ((p i).x a * (p i).y b) • (p i).z := by
      funext j; simp [expand]
    rw [e,map_sum]
    simp [expand]
  have hb := (coupled_substitution_bounds concise d.s d.p d.exactSum (labels J) lower
    (lowerBound_of_substitution child.kill (.inr h))).2.2
  rw [drop_dim] at hb
  exact hb

def pad {I J : Type} (i : I) : Vec J →ₗ[K] Vec (I × J) where
  toFun x p := if i = p.1 then x p.2 else 0
  map_add' x y := by funext p; by_cases e : i = p.1 <;> simp [e]
  map_smul' c x := by funext p; by_cases e : i = p.1 <;> simp [e]

lemma copies_le {I J : Type} [Fintype I] {S : Submodule K (Vec J)}
    {H : Submodule K (Vec (I × J))} (h : ∀ i, ∀ x ∈ S, pad i x ∈ H) : copies I S ≤ H := by
  intro x hx
  have he : x = ∑ i : I, pad i (fun j => x (i,j)) := by
    funext p; simp [pad, Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => h i _ (hx i)

lemma labels_le {S : Finset ℕ} (hs : S ⊆ d.s) :
    labels (v := v) (d.columns S) ≤ familySpan S fun i => (d.p i).x := by
  apply copies_le
  intro l
  suffices hh : d.columns S ≤ Submodule.comap (pad l) (familySpan S fun i => (d.p i).x) from
    fun _ hx => hh hx
  apply span_le.mpr
  rintro _ ⟨⟨u,j⟩,rfl⟩
  have he : pad l (fun i => u.val (i,j)) = fun a => outMat (block v n t) u.val a (l,j) := by
    funext ⟨k,i⟩; simp [out_block, pad, eq_comm]
  apply outColSpan_le_familySpan_of_supported d.s d.p d.exactSum S hs u.val u.property
  exact subset_span ⟨(l,j),he.symm⟩

lemma supported_cols {S : Finset ℕ} (hS : S ⊆ d.s) {J : Submodule K (Vec (Fin n))}
    (h : ∀ i ∈ S, (d.p i).x ∈ labels (v := v) J) : d.columns S ≤ J := by
  have he : familySpan S (fun i => (d.p i).x) ≤ labels (v := v) J :=
    span_le.mpr (by rintro _ ⟨i,hi,rfl⟩; exact h i hi)
  intro x hx
  let L : Vec (Fin n) →ₗ[K] Vec (Blocks v n) := pad 0
  have m : L x ∈ labels (v := v) (d.columns S) := by
    intro l
    by_cases e : l = 0
    · simpa [e,L,pad] using hx
    · simp only [L,pad,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right (Ne.symm e)]
      exact zero_mem _
  simpa [L,pad] using he (d.labels_le hS m) 0

lemma tests_mono {S R : Finset ℕ} (h : S ⊆ R) : d.tests S ≤ d.tests R :=
  fun _ hu i hi => hu i (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,
    fun e => (mem_sdiff.mp hi).2 (h e)⟩)

lemma columns_mono {S R : Finset ℕ} (h : S ⊆ R) : d.columns S ≤ d.columns R := by
  apply span_le.mpr
  rintro _ ⟨⟨u,j⟩,rfl⟩
  exact subset_span ⟨(⟨u.val,d.tests_mono h u.property⟩,j),rfl⟩

def flip : Expansion v t n where
  s := d.s
  p i := ⟨(d.p i).y, (d.p i).x, fun x => (d.p i).z x.swap⟩
  exactSum := by
    funext ⟨l,i⟩ ⟨k,j⟩ ⟨a,b⟩
    have e := congrFun (congrFun (congrFun d.exactSum (k,j)) (l,i)) (b,a)
    by_cases h : k = l <;>
      simpa [block, h, Ne.symm, Pi.single_apply, expand, mul_comm, and_comm, eq_comm] using e
  nz i hi := by
    obtain ⟨ha,hb,hc⟩ := d.nz i hi
    exact ⟨hb,ha,fun h => hc (funext fun p => congrFun h p.swap)⟩

lemma flip_test {S : Finset ℕ} {u : Vec (Out n t)} (hu : u ∈ d.tests S) :
    (fun p : Out t n => u p.swap) ∈ d.flip.tests S := by
  intro i hi
  change (∑ p : Out t n, u p.swap * (d.p i).z p.swap) = 0
  exact ((Equiv.prodComm (Fin t) (Fin n)).sum_comp
    (fun p => u p * (d.p i).z p)).trans (hu i hi)

def gamma (S : Finset ℕ) : d.tests S →ₗ[K] (↥S → K) :=
  (rowMap (fun i : ↥S => (d.p i).z)).comp (d.tests S).subtype

lemma gamma_rank {S : Finset ℕ} (hs : S ⊆ d.s) :
    finrank K (d.gamma S).range = finrank K (d.tests S) := by
  let g := d.gamma S
  have hi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    apply concise (v := v) x.val
    intro a b
    change outMat (block v n t) x.val a b = 0
    have he := congrFun (outMat_expand_col d.s d.p d.exactSum S hs x.val x.property b) a
    rw [he,Finset.sum_apply]
    apply sum_eq_zero
    intro i hi
    have e : dot x.val (d.p i).z = 0 :=
      (dotE_comm x.val _).trans (congrFun hx ⟨i,hi⟩)
    simp [e]
  exact LinearMap.finrank_range_of_inj hi

variable {F : Type} [Field F] [CharP F 2] (τ : Fin v → F)

lemma activeY (hg : Generic τ) (h : d.Pos) :
    ∃ j, (Y F d 0 j + ∑ k, τ k • Y F d k.succ j) h ≠ 0 :=
  d.flip.active τ hg h

def crush (τ : Fin v → F) : (Blocks v n → F) →ₗ[F] (Fin v × Fin n → F) :=
  LinearMap.pi fun p => LinearMap.proj (p.1.succ,p.2) + τ p.1 • LinearMap.proj (0,p.2)

lemma full_right [Infinite F] (hg : Generic τ) :
    ∃ b : Fin t → F, ∀ h : d.Pos, dotE b
      (fun j => (Y F d 0 j + ∑ k, τ k • Y F d k.succ j) h) ≠ 0 := by
  let z := fun h : d.Pos => fun j => (Y F d 0 j + ∑ k, τ k • Y F d k.succ j) h
  obtain ⟨b,hb⟩ := MovingSkew.exists_notMem_biUnion_proper_subspaces
    univ (fun h => (pairing (z h)).ker) (by
      intro h _
      obtain ⟨j,hj⟩ := d.activeY τ hg h
      intro e
      have hh : dotE (z h) (Pi.single j 1) = 0 := LinearMap.mem_ker.mp (by rw [e]; trivial)
      exact hj (by simpa [dotE,Pi.single_apply,z] using hh))
  exact ⟨b,fun h => by rw [dotE_comm]; exact fun he => hb h (mem_univ _) he⟩

lemma supported_contract {S : Finset ℕ} (hs : S ⊆ d.s) (u : d.tests S)
    (l k : Fin (v+1)) (i : Fin n) (j : Fin t) :
    ∑ h : ↥S, f2Hom F (d.gamma S u h) * f2Hom F ((d.p h).y (k,j)) *
      f2Hom F ((d.p h).x (l,i)) = if l = k then f2Hom F (u.val (i,j)) else 0 := by
  have he := congrArg (f2Hom F) (congrFun
    (outMat_expand_col d.s d.p d.exactSum S hs u.val u.property (k,j)) (l,i))
  rw [out_block, Finset.sum_apply, map_sum, ← Finset.sum_attach] at he
  have eg (h : ↥S) : d.gamma S u h = dot u.val (d.p h).z := dotE_comm _ _
  simpa [eg, apply_ite (f2Hom F)] using he.symm

lemma crush_rank {S : Finset ℕ} (hs : S ⊆ d.s) (b : ↥S → F) (hb : ∀ h, b h ≠ 0) :
    v * finrank K (d.columns S) ≤
    finrank F (LinearMap.range (Fintype.linearCombination F
      (fun h : ↥S => b h • crush τ (liftVec F (d.p h).x)))) := by
  rw [Fintype.range_linearCombination]
  let M := span F (Set.range fun h : ↥S => b h • crush τ (liftVec F (d.p h).x))
  have sub : ∀ x ∈ familySpan S (fun i => (d.p i).x), crush τ (liftVec F x) ∈ M := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i,hi,rfl⟩ := h
      let h : ↥S := ⟨i,hi⟩
      exact (Submodule.smul_mem_iff M (hb h)).mp (subset_span ⟨h,rfl⟩)
    | zero => simp [liftVec_zero]
    | add _ _ _ _ hx hy => rw [liftVec_add,map_add]; exact M.add_mem hx hy
    | smul a _ _ hx => rw [liftVec_smul,map_smul]; exact M.smul_mem _ hx
  have hle : liftSpace F (copies (Fin v) (d.columns S)) ≤ M := by
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    let y : Vec (Blocks v n) := fun p => Fin.cases 0 (fun k => x (k,p.2)) p.1
    have hy : y ∈ labels (v := v) (d.columns S) := by
      intro l
      cases l using Fin.cases with
      | zero => exact (d.columns S).zero_mem
      | succ k => exact hx k
    have he : crush τ (liftVec F y) = liftVec F x := by
      funext ⟨l,i⟩; simp [crush,liftVec,y]
    rw [← he]
    exact sub _ (d.labels_le hs hy)
  have := Submodule.finrank_mono hle
  rw [lift_dim, copies_dim, Fintype.card_fin] at this
  exact this

/-- The selected support pays at least `v` times the joint column rank.
This holds even before enlarging the support to an entire binary plane. -/
theorem support_price [Infinite F] (hg : Generic τ) {S : Finset ℕ} (hs : S ⊆ d.s) :
    v * finrank K (d.columns S) + finrank K (d.tests S) ≤ S.card := by
  obtain ⟨b,hb⟩ := d.full_right τ hg
  let y (j : Fin t) (h : ↥S) : F := f2Hom F ((d.p h).y (0,j)) +
    ∑ k, τ k * f2Hom F ((d.p h).y (k.succ,j))
  let β (h : ↥S) := ∑ j, b j * y j h
  have hn : ∀ h, β h ≠ 0 := by
    intro h
    simpa [β,y,Y,dotE,Finset.sum_apply] using hb ⟨h,hs h.property⟩
  let L := Fintype.linearCombination F
    (fun h : ↥S => β h • crush τ (liftVec F (d.p h).x))
  have hk : liftSpace F (d.gamma S).range ≤ LinearMap.ker L := by
    apply span_le.mpr
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    let g (h : ↥S) := f2Hom F (d.gamma S u h)
    let X' (l : Fin (v+1)) (i : Fin n) (h : ↥S) := f2Hom F ((d.p h).x (l,i))
    have ev (l : Fin (v+1)) (i : Fin n) (j : Fin t) :
        ∑ h, g h * y j h * X' l i h = Fin.cases 1 τ l * f2Hom F (u.val (i,j)) := by
      simp only [g,y,X',mul_add,mul_sum,add_mul,sum_mul,sum_add_distrib]
      rw [d.supported_contract hs u, sum_comm]
      have hterm (k : Fin v) :
          ∑ h : ↥S, f2Hom F (d.gamma S u h) *
            (τ k * f2Hom F ((d.p h).y (k.succ,j))) * f2Hom F ((d.p h).x (l,i)) =
          τ k * (if l = k.succ then f2Hom F (u.val (i,j)) else 0) := by
        rw [← d.supported_contract hs u, mul_sum]
        apply sum_congr rfl; intros; ring
      simp_rw [hterm]
      cases l using Fin.cases <;> simp [Ne.symm (Fin.succ_ne_zero _)]
    have ev' (l : Fin (v+1)) (i : Fin n) :
        ∑ h, g h * β h * X' l i h =
          Fin.cases 1 τ l * ∑ j, b j * f2Hom F (u.val (i,j)) := by
      simp only [β, mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← mul_assoc, mul_comm _ (b j), mul_assoc, ← ev, mul_sum]
      apply sum_congr rfl; intros; ring
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext ⟨l,i⟩
    simp only [L, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ h, g h * (β h * (X' l.succ i h + τ l * X' 0 i h))) = 0
    calc
      _ = (∑ h, g h * β h * X' l.succ i h) + τ l * ∑ h, g h * β h * X' 0 i h := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl; intros; ring
      _ = 0 := by rw [ev', ev']; simp [CharTwo.add_self_eq_zero]
  have hk' := Submodule.finrank_mono hk
  rw [lift_dim, d.gamma_rank hs] at hk'
  have hr := d.crush_rank τ hs β hn
  have he := L.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_coe] at he
  exact (Nat.add_le_add hr hk').trans he.le

lemma charge_max {S : Finset ℕ} (hs : S ⊆ d.s) :
    (v+1) * finrank K (d.columns S) ≤ S.card := by
  have he := (Submodule.finrank_mono (d.labels_le hs)).trans (familyBound _ _)
  rw [labels,copies_dim,Fintype.card_fin] at he
  exact he

lemma point_charge {S : Finset ℕ} (_hs : S ⊆ d.s) (hj : finrank K (d.columns S) = 1) :
    finrank K (d.tests S) ≤ finrank K (d.flip.columns S) := by
  obtain ⟨p,hp,hp0⟩ := nonzero (P := d.columns S) (by omega)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp0
  have he : K ∙ p = d.columns S := Submodule.eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr hp) (by rw [finrank_span_singleton hp0,hj])
  let L : d.tests S →ₗ[K] d.flip.columns S :=
    { toFun := fun u => ⟨fun j => u.val (i,j),
        subset_span ⟨(⟨_, d.flip_test u.property⟩, i),rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearMap.finrank_le_finrank_of_injective (f := L)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  apply Subtype.ext
  funext ⟨a,j⟩
  have hm : (fun i => u.val (i,j)) ∈ K ∙ p := he.symm ▸
    (show (fun i => u.val (i,j)) ∈ d.columns S from subset_span ⟨(u,j),rfl⟩)
  obtain ⟨c,hc⟩ := mem_span_singleton.mp hm
  have hz : u.val (i,j) = 0 := congrFun (congrArg (fun x : d.flip.columns S => x.val) hu) j
  have h0 : c = 0 := (mul_eq_zero.mp ((congrFun hc i).trans hz)).resolve_right hi
  simpa [h0] using (congrFun hc a).symm

lemma region_rank (J : Submodule K (Vec (Fin n))) :
    d.columns (d.region J) ≤ J :=
  d.supported_cols (filter_subset _ _) fun _ h => (mem_filter.mp h).2

lemma budget [Infinite F] (hg : Generic τ) {r lower : ℕ} (hr : d.s.card ≤ r)
    {J : Submodule K (Vec (Fin n))} (h : Child J v t lower) :
    v * finrank K (d.columns (d.region J)) + lower + finrank K J * t ≤ r := by
  have hp := d.support_price τ hg (S := d.region J) (filter_subset _ _)
  have := d.child_bound h
  omega

/-- If the left price is tight at a point, the right labels there exhaust
the complete block space of a single right point. -/
theorem point_flip [Infinite F] (hg : Generic τ) (hv : 0 < v) {r left right : ℕ}
    (hr : d.s.card ≤ r) {J : Submodule K (Vec (Fin n))}
    (hj : finrank K J = 1) (hfull : J ≤ d.columns (d.region J))
    (hl : Child J v t left)
    (hright : ∀ Q : Submodule K (Vec (Fin t)), finrank K Q = 1 → Nonempty (Child Q v n right))
    (bl : r = left + t + v) (br : r < right + n + v) : False := by
  let S := d.region J
  let Q := d.flip.columns S
  have hs : S ⊆ d.s := filter_subset _ _
  have hj' : finrank K (d.columns S) = 1 := by rw [le_antisymm (d.region_rank J) hfull, hj]
  have hδ := d.point_charge hs hj'
  have hu := d.child_bound hl
  rw [hj,one_mul] at hu
  have h1 := d.charge_max hs
  rw [hj',mul_one] at h1
  have h2 : (v+1) * finrank K Q ≤ S.card := d.flip.charge_max hs
  change finrank K (d.tests S) ≤ finrank K Q at hδ
  change S.card + left + t ≤ d.s.card + finrank K (d.tests S) at hu
  have hq : finrank K Q = 1 := by
    by_contra hn
    have hq2 : 2 ≤ finrank K Q := by
      by_cases h0 : finrank K Q = 0
      · omega
      omega
    rw [add_mul,one_mul] at h2
    have := Nat.mul_le_mul_left v hq2
    omega
  have he : labels (v := v) Q = familySpan S (fun i => (d.flip.p i).x) := by
    refine Submodule.eq_of_le_of_finrank_le (d.flip.labels_le hs) ?_
    apply (familyBound _ _).trans
    rw [labels,copies_dim,Fintype.card_fin,hq,mul_one]
    omega
  have hsub : S ⊆ d.flip.region Q := by
    intro i hi
    apply mem_filter.mpr
    refine ⟨hs hi, ?_⟩
    rw [he]
    exact subset_span ⟨i,hi,rfl⟩
  have hm : Q = d.flip.columns (d.flip.region Q) :=
    le_antisymm (d.flip.columns_mono hsub) (d.flip.region_rank Q)
  obtain ⟨ch⟩ := hright Q hq
  have ha := d.flip.budget τ hg hr ch
  rw [← hm,hq,mul_one,one_mul] at ha
  omega

def dir (h : d.Pos) (i : Fin n) := d.A τ i h

def wordCols (x : d.Pos → F) := span F (Set.range fun h => x h • d.dir τ h)

lemma wordCols_dim (x : d.Pos → F) :
    finrank F (d.wordCols τ x) = finrank F ((d.U τ).map (diagMul x)) := by
  let M : Matrix (Fin n) d.Pos F := Matrix.of fun i h => x h * d.A τ i h
  rw [U, map_span, ← Set.range_comp]
  exact M.rank_eq_finrank_span_cols.symm.trans M.rank_eq_finrank_span_row

lemma supported_C {S : Finset ℕ} {w : d.Pos → F} (hw : w ∈ N F d)
    (hs : ∀ h : d.Pos, h.val ∉ S → w h = 0) (j : Fin t) :
    (fun i => d.C τ w (i,j)) ∈ liftSpace F (d.columns S) := by
  let M : Matrix (↥(d.s \ S)) (Out n t) K := Matrix.of fun h c => (d.p h).z c
  have hm : d.C τ w ∈ LinearMap.ker (M.map (f2Hom F)).mulVecLin := by
    rw [LinearMap.mem_ker]
    funext h
    let a : d.Pos := ⟨h.val, (mem_sdiff.mp h.property).1⟩
    have e := (congrFun (d.recover τ hw) a).trans (hs _ (mem_sdiff.mp h.property).2)
    simpa [Matrix.mulVec, dotProduct, M, W, Finset.sum_apply, a, mul_comm] using e
  rw [(ker_map_binary F M).1] at hm
  let L : (Out n t → F) →ₗ[F] (Fin n → F) := LinearMap.pi fun i => LinearMap.proj (i,j)
  suffices hh : span F (liftVec F '' (LinearMap.ker M.mulVecLin : Set _)) ≤
      (liftSpace F (d.columns S)).comap L from hh hm
  apply span_le.mpr
  rintro _ ⟨u,hu,rfl⟩
  have ht : u ∈ d.tests S := by
    intro i hi
    exact (dotE_comm u _).trans (congrFun (LinearMap.mem_ker.mp hu) ⟨i,hi⟩)
  exact subset_span ⟨fun i => u (i,j), subset_span ⟨(⟨u,ht⟩,j),rfl⟩,rfl⟩

lemma wordCols_le {x : d.Pos → F} (hx : x ∈ d.D τ) {S : Finset ℕ}
    (hs : ∀ h : d.Pos, h.val ∉ S → x h = 0) :
    d.wordCols τ x ≤ liftSpace F (d.columns S) := by
  apply span_le.mpr
  rintro _ ⟨h,rfl⟩
  have he : x h • d.dir τ h =
      ∑ c : Out n t, W F d c h • (fun i => d.C τ (d.A τ c.1 * x) (i,c.2)) := by
    funext i
    have e := congrFun (d.recover τ (hx _ (d.memA τ i))) h
    simp only [dir, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.mul_apply] at e ⊢
    rw [mul_comm, ← e]
    apply sum_congr rfl
    intro c _
    rw [d.swap τ hx c.1 i, mul_comm]
  change x h • d.dir τ h ∈ liftSpace F (d.columns S)
  rw [he]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _
    (d.supported_C τ (hx _ (d.memA τ c.1)) (fun k hk => by simp [hs k hk]) _)

lemma binary_dir (hg : Generic τ) (h : d.Pos) {J : Submodule K (Vec (Fin n))}
    (he : d.dir τ h ∈ liftSpace F J) : (d.p h).x ∈ labels (v := v) J := by
  obtain ⟨δ,hδ⟩ := hg
  intro l
  rw [← orthE_orthE J]
  intro y hy
  let f (k : Fin (v+1)) := dotE y (fun i => (d.p h).x (k,i))
  have hz : dotE (liftVec F y) (d.dir τ h) = 0 := by
    rw [dotE_comm]
    exact (show liftVec F y ∈ orthE (liftSpace F J) by
      rw [← lift_orth]; exact subset_span ⟨y,hy,rfl⟩) _ he
  have heq : f2Hom F (f 0) + ∑ k, τ k * f2Hom F (f k.succ) = 0 := by
    simp only [dir,A,Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      X,liftVec,dotE,mul_add,mul_sum,sum_add_distrib] at hz
    rw [sum_comm (f := fun i k => f2Hom F (y i) * (τ k * f2Hom F ((d.p h).x (k.succ,i))))] at hz
    simpa [f,dotE,map_sum,mul_sum,mul_left_comm,mul_comm,mul_assoc] using hz
  have ht (k : Fin v) : f2Hom F (f k.succ) = 0 := by
    have hh := congrArg (δ k) heq
    simpa [MovingSkew.Char2Der.map_sum, MovingSkew.Char2Der.leibniz, hδ,
      show ∀ a, δ k (f2Hom F a) = 0 from fun _ => (δ k).map_f2Cast _] using hh
  apply (f2Hom_eq_zero_iff F).mp
  cases l using Fin.cases with
  | zero => simpa [ht] using heq
  | succ k => exact ht k

lemma lift_columns_le {S : Finset ℕ} (hS : S ⊆ d.s) {x : d.Pos → F}
    (h : ∀ a : d.Pos, a.val ∈ S → x a ≠ 0) :
    liftSpace F (d.columns S) ≤ d.wordCols τ x := by
  apply span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  change liftVec F z ∈ d.wordCols τ x
  induction hz using Submodule.span_induction with
  | zero => simp [liftVec_zero]
  | add _ _ _ _ ha hb => rw [liftVec_add]; exact add_mem ha hb
  | smul a _ _ ha => rw [liftVec_smul]; exact Submodule.smul_mem _ _ ha
  | mem _ hz =>
    obtain ⟨⟨u,j⟩,rfl⟩ := hz
    let a : ↥S → d.Pos := fun i => ⟨i,hS i.property⟩
    have he : liftVec F (fun i => u.val (i,j)) =
        ∑ k : ↥S, (f2Hom F (d.gamma S u k) * Y F d 0 j (a k)) • d.dir τ (a k) := by
      funext i
      simp only [dir,A,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,mul_add,mul_sum,
        sum_add_distrib]
      have ez (l : Fin v) : ∑ k : ↥S, f2Hom F (d.gamma S u k) * Y F d 0 j (a k) *
          (τ l * X F d l.succ i (a k)) = 0 := by
        have h0 := d.supported_contract (F := F) hS u l.succ 0 i j
        rw [ite_eq_right (Fin.succ_ne_zero _)] at h0
        simp_rw [mul_left_comm _ (τ l), ← mul_sum]
        rw [show (∑ k : ↥S, f2Hom F (d.gamma S u k) * Y F d 0 j (a k) *
          X F d l.succ i (a k)) = 0 from h0, mul_zero]
      rw [sum_comm (f := fun k l => f2Hom F (d.gamma S u k) * Y F d 0 j (a k) *
          (τ l * X F d l.succ i (a k)))]
      simp_rw [ez, sum_const_zero, add_zero]
      have he := d.supported_contract (F := F) hS u 0 0 i j
      rw [ite_eq_left rfl] at he
      exact he.symm
    rw [he]
    apply Submodule.sum_mem
    intro k _
    apply Submodule.smul_mem
    exact (Submodule.smul_mem_iff _ (h (a k) k.property)).mp (subset_span ⟨a k,rfl⟩)

/-- A prefix of the child budgets, or the point-flip alternative at one.
All comparisons are written without truncated price differences. -/
def Loss (n t v r jStar : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ jStar →
    (∃ L, r < L + j*t + v*j ∧ ∀ J : Submodule K (Vec (Fin n)),
      finrank K J = j → Nonempty (Child J v t L)) ∨
    (j = 1 ∧ ∃ L R, r = L + t + v ∧ r < R + n + v ∧
      (∀ J : Submodule K (Vec (Fin n)), finrank K J = 1 → Nonempty (Child J v t L)) ∧
      (∀ J : Submodule K (Vec (Fin t)), finrank K J = 1 → Nonempty (Child J v n R)))

lemma descent (hg : Generic τ) {x : d.Pos → F} (hx : x ∈ d.D τ) :
    ∃ J : Submodule K (Vec (Fin n)), J = d.columns (d.region J) ∧
      finrank K J = finrank F ((d.U τ).map (diagMul x)) := by
  let S := d.s.filter fun h => ∃ a : d.Pos, a.val = h ∧ x a ≠ 0
  let J := d.columns S
  have hS (h : d.Pos) : h.val ∈ S ↔ x h ≠ 0 := by
    refine ⟨fun e => ?_, fun e => mem_filter.mpr ⟨h.property,h,rfl,e⟩⟩
    obtain ⟨a,ha,hn⟩ := (mem_filter.mp e).2
    exact (show a = h from Subtype.ext ha) ▸ hn
  have he : d.wordCols τ x = liftSpace F J := le_antisymm
    (d.wordCols_le τ hx (fun h hn => not_not.mp (mt (hS h).mpr hn)))
    (d.lift_columns_le τ (filter_subset _ _) fun h => (hS h).mp)
  refine ⟨J,le_antisymm (d.columns_mono ?_) (d.region_rank J), ?_⟩
  · intro h hh
    let a : d.Pos := ⟨h,(mem_filter.mp hh).1⟩
    apply mem_filter.mpr
    refine ⟨a.property, d.binary_dir τ hg a ?_⟩
    rw [← he]
    exact (Submodule.smul_mem_iff _ ((hS a).mp hh)).mp (subset_span ⟨a,rfl⟩)
  · rw [← d.wordCols_dim,he,lift_dim]

lemma word_nonzero (hg : Generic τ) {x : d.Pos → F} (hn : x ≠ 0) :
    0 < finrank F ((d.U τ).map (diagMul x)) := by
  obtain ⟨h,hh⟩ := Function.ne_iff.mp hn
  obtain ⟨i,hi⟩ := d.active τ hg h
  apply Nat.pos_of_ne_zero
  intro hz
  have hm : diagMul x (d.A τ i) ∈ (d.U τ).map (diagMul x) := ⟨_,d.memA τ i,rfl⟩
  rw [Submodule.finrank_eq_zero.mp hz, mem_bot] at hm
  exact mul_ne_zero hh hi (congrFun hm h)

theorem support [Infinite F] (hg : Generic τ) (hv : 0 < v) {r jStar : ℕ}
    (hr : d.s.card ≤ r) (loss : Loss n t v r jStar) {x : d.Pos → F}
    (hx : x ∈ d.D τ) (hn : x ≠ 0) : jStar < finrank F ((d.U τ).map (diagMul x)) := by
  obtain ⟨J,hJ,hj⟩ := d.descent τ hg hx
  have hp := d.word_nonzero τ hg hn
  rw [← hj] at hp ⊢
  by_contra! h
  rcases loss _ hp h with ⟨L,lt,ch⟩ | ⟨h1,L,R,hl,hr',ch,cr⟩
  · obtain ⟨c⟩ := ch J rfl
    have := d.budget τ hg hr c
    rw [← hJ, add_assoc, add_comm] at this
    exact lt.not_ge this
  · obtain ⟨c⟩ := ch J h1
    exact d.point_flip τ hg hv hr h1 hJ.le c cr hl hr'

theorem support_growth [Infinite F] (hg : Generic τ) (hv : 0 < v) {r jStar : ℕ}
    (hr : d.s.card ≤ r) (loss : Loss n t v r jStar) (hf : 0 < finrank F (d.D τ)) :
    finrank F (d.D τ) + jStar ≤ finrank F (d.E τ) :=
  supportGrowth hf fun _ hx hn => d.support τ hg hv hr loss hx hn

end Expansion

/-! ### Growth one

Work with normalized diagonal operators. A diagonal endomorphism sending
the larger space into the smaller one has stable image after one step.
This lets us isolate stationary points without enumerating eigenclasses.
-/

section Plane
variable {F Ω : Type} [Field F] [Fintype Ω]

lemma lineDim {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] (w : V) :
    finrank F (F ∙ w) ≤ 1 := by
  by_cases h : w = 0
  · subst w; rw [span_zero_singleton, finrank_bot]; decide
  exact (finrank_span_singleton h).le

lemma nextLine {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {Y E : Submodule F V} (h : Y ≤ E) (hd : finrank F E ≤ finrank F Y + 1)
    {w : V} (hw : w ∈ E) (hne : w ∉ Y) {y : V} (hy : y ∈ E) :
    ∃ c : F, y - c • w ∈ Y := by
  have hl : Y < Y ⊔ F ∙ w := lt_of_le_not_ge le_sup_left
    (fun e => hne (e ((show F ∙ w ≤ Y ⊔ F ∙ w from le_sup_right) (mem_span_singleton_self w))))
  have he : Y ⊔ F ∙ w = E :=
    Submodule.eq_of_le_of_finrank_le (sup_le h ((span_singleton_le_iff_mem w E).mpr hw))
      (hd.trans (Submodule.finrank_lt_finrank_of_lt hl))
  obtain ⟨a,ha,_,hb,heq⟩ := Submodule.mem_sup.mp (he.symm ▸ hy : y ∈ Y ⊔ F ∙ w)
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hb
  exact ⟨c, by rw [← heq,add_sub_cancel_right]; exact ha⟩

lemma genericWord [Infinite F] (D : Submodule F (Ω → F)) :
    ∃ x ∈ D, ∀ h, (∃ y ∈ D, y h ≠ 0) → x h ≠ 0 := by
  let I := univ.filter fun h => ∃ y ∈ D, y h ≠ 0
  obtain ⟨x,hx⟩ := MovingSkew.exists_notMem_biUnion_proper_subspaces I
    (fun h => ((LinearMap.proj h).comp D.subtype).ker) (by
      intro i hi h
      obtain ⟨y,hy,he⟩ := (mem_filter.mp hi).2
      exact he (LinearMap.mem_ker.mp (show (⟨y,hy⟩ : D) ∈
        ((LinearMap.proj i).comp D.subtype).ker by rw [h]; trivial)))
  exact ⟨x,x.property,fun h hh e => hx h (mem_filter.mpr ⟨mem_univ _,hh⟩) e⟩

def NoPoint (U Y : Submodule F (Ω → F)) : Prop :=
  ∀ x ∈ Y, x ≠ 0 → 1 < finrank F (U.map (diagMul x))

lemma invariant_zero {U Y R : Submodule F (Ω → F)} (hp : NoPoint U Y)
    (hR : R ≤ Y) (hs : U * R ≤ R) : R = ⊥ := by
  by_contra hn
  let wt (x : Ω → F) := (univ.filter fun i => x i ≠ 0).card
  have hn' : ∃ k, ∃ x ∈ R, x ≠ 0 ∧ wt x = k := by
    obtain ⟨x,hx,h0⟩ := exists_mem_ne_zero_of_ne_bot hn
    exact ⟨_,x,hx,h0,rfl⟩
  obtain ⟨x,hx,h0,he⟩ := Nat.find_spec hn'
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h0
  have hl : U.map (diagMul x) ≤ F ∙ x := by
    rintro _ ⟨u,hu,rfl⟩
    refine mem_span_singleton.mpr ⟨u i,?_⟩
    by_contra e
    let y := u i • x - x * u
    have hym : y ∈ R := R.sub_mem (R.smul_mem _ hx)
      (by rw [mul_comm]; exact hs (Submodule.mul_mem_mul hu hx))
    have hm := Nat.find_min' hn' (show ∃ z ∈ R, z ≠ 0 ∧ wt z = wt y from
      ⟨y,hym,sub_ne_zero.mpr e,rfl⟩)
    have hlt : wt y < wt x := by
      apply card_lt_card
      apply ssubset_iff_of_subset (show (univ.filter fun j => y j ≠ 0) ⊆
        univ.filter fun j => x j ≠ 0 from fun j h =>
          mem_filter.mpr ⟨mem_univ _,fun h0 => (mem_filter.mp h).2 (by simp [y,h0])⟩) |>.mpr
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,by simp [y,mul_comm]⟩
    omega
  exact (hp _ (hR hx) h0).not_ge ((Submodule.finrank_mono hl).trans (lineDim _))

lemma noReturn {U Y E : Submodule F (Ω → F)} (hp : NoPoint U Y)
    (hU : U * Y ≤ E) {r : Ω → F} (h : E.map (diagMul r) ≤ Y) (hY : Y ≤ E) :
    E.map (diagMul r) = ⊥ := by
  let R := E.map (diagMul r)
  have he : R.map (diagMul r) = R := by
    have le : R.map (diagMul r) ≤ R := Submodule.map_mono (h.trans hY)
    have hi : finrank F (R.map (diagMul r)) = finrank F R := by
      apply mapInj
      rintro _ ⟨x,hx,rfl⟩ e
      funext i
      have hh := congrFun e i
      change r i * (r i * x i) = 0 at hh
      rcases mul_eq_zero.mp hh with hi | hi
      · simp [diagMul_apply,hi]
      · exact hi
    exact Submodule.eq_of_le_of_finrank_le le hi.ge
  refine invariant_zero hp h (Submodule.mul_le.mpr ?_)
  intro u hu a ha
  obtain ⟨b,hb,rfl⟩ := (show a ∈ R.map (diagMul r) by rw [he]; exact ha)
  rw [diagMul_apply, mul_left_comm]
  exact ⟨_, hU (Submodule.mul_mem_mul hu (h hb)),rfl⟩

/-- At growth one all normalized operators lie in a two-dimensional
space on the active positions, provided points have been excluded. -/
theorem single_plane {U Y E : Submodule F (Ω → F)} (hp : NoPoint U Y)
    (hU : U * Y = E) (hY : Y ≤ E) (hd : finrank F E = finrank F Y + 1)
    (hmax : ∀ x ∈ E, (∀ a ∈ U, a * x ∈ E) → x ∈ Y) :
    ∃ b ∈ U, ∀ a ∈ U, ∃ c e : F, ∀ y ∈ E, a * y = c • y + e • (b * y) := by
  have hn : ¬ U * Y ≤ Y := fun h =>
    (by rw [hU] at h; have := Submodule.finrank_mono h; omega)
  rw [Submodule.mul_le] at hn
  push Not at hn
  obtain ⟨b,hb,x,hx,hne⟩ := hn
  have hm := Submodule.mul_le.mp hU.le
  have hw := hm b hb x hx
  refine ⟨b,hb,?_⟩
  intro a ha
  obtain ⟨e,he⟩ := nextLine hY hd.le hw hne (hm a ha x hx)
  let r := a - e • b
  have hr : r ∈ U := U.sub_mem ha (U.smul_mem _ hb)
  have hrx : r * x ∈ Y := by simpa [r,sub_mul,smul_mul_assoc] using he
  have hwb : r * (b * x) ∈ E := by rw [mul_left_comm]; exact hm b hb _ hrx
  have he' : ∀ y ∈ E, r * y ∈ E := by
    intro y hy
    obtain ⟨k,hk⟩ := nextLine hY hd.le hw hne hy
    have hh := E.add_mem (hm r hr _ hk) (E.smul_mem k hwb)
    rwa [mul_sub,mul_smul_comm,sub_add_cancel] at hh
  have hpres : ∀ y ∈ Y, r * y ∈ Y := by
    intro y hy
    apply hmax _ (hm r hr _ hy)
    intro u hu
    rw [mul_left_comm]
    exact he' _ (hm _ hu _ hy)
  obtain ⟨c,hc⟩ := nextLine hY hd.le hw hne hwb
  have hab : E.map (diagMul (r - c • (1 : Ω → F))) ≤ Y := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨k,hk⟩ := nextLine hY hd.le hw hne hy
    have hr' := Y.sub_mem (hpres _ hk) (Y.smul_mem c hk)
    have hh := Y.add_mem hr' (Y.smul_mem k hc)
    rw [diagMul_apply,sub_mul,smul_mul_assoc,one_mul]
    rw [mul_sub,mul_smul_comm,smul_sub,smul_comm c k,smul_sub] at hh
    convert hh using 1
    abel
  have hz := noReturn hp hU.le hab hY
  refine ⟨c,e,fun y hy => ?_⟩
  have zero : diagMul (r - c • (1 : Ω → F)) y = 0 :=
    (show E.map (diagMul (r - c • (1 : Ω → F))) ≤ ⊥ from hz.le) ⟨y,hy,rfl⟩
  rw [diagMul_apply,sub_mul,smul_mul_assoc,one_mul,sub_eq_zero] at zero
  unfold r at zero
  rw [sub_mul,smul_mul_assoc] at zero
  exact sub_eq_iff_eq_add.mp zero

end Plane

lemma rectDim {F I J X : Type} [Field F] [Fintype I] [Fintype J] [AddCommGroup X] [Module F X]
    (L : X →ₗ[F] (I × J → F)) (hl : Function.Injective L)
    (S : Submodule F (I → F)) (T : Submodule F (J → F))
    (hs : ∀ x j, (fun i => L x (i,j)) ∈ S) (ht : ∀ x i, (fun j => L x (i,j)) ∈ T) :
    finrank F X ≤ finrank F S * finrank F T := by
  obtain ⟨idx,hidx⟩ := SkewAugmentation.exists_surj_coords S (finrank F S) le_rfl
  let g : S →ₗ[F] (Fin (finrank F S) → F) :=
    { toFun := fun x j => x.val (idx j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective g := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_pi, Fintype.card_fin])).mpr hidx
  let R : X →ₗ[F] (Fin (finrank F S) → T) :=
    { toFun := fun x k => ⟨_,ht x (idx k)⟩
      map_add' := fun a b => by ext; simp [map_add]
      map_smul' := fun c a => by ext; simp [map_smul] }
  have hinj : Function.Injective R := by
    intro x y he
    apply hl
    funext ⟨i,j⟩
    have hh : (⟨_,hs x j⟩ : S) = ⟨_,hs y j⟩ := hi (funext fun k =>
      congrFun (congrArg (fun z : T => z.val) (congrFun he k)) j)
    exact congrFun (congrArg (fun z : S => z.val) hh) i
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [finrank_pi_fintype] using this

lemma pairDim {F X : Type} [Field F] [AddCommGroup X] [Module F X]
    [FiniteDimensional F X] (a b : X) : finrank F (span F {a,b}) ≤ 2 := by
  rw [span_insert]
  have h := finrank_sup_add_finrank_inf_eq (F ∙ a) (F ∙ b)
  have := lineDim (F := F) a
  have := lineDim (F := F) b
  omega

namespace Expansion
variable {v n t : ℕ} (d : Expansion v n t)
variable {F : Type} [Field F] [CharP F 2] (τ : Fin v → F)

lemma plane_support [Infinite F] (hg : Generic τ) (hp : NoPoint (d.U τ) (d.D τ))
    (hd : finrank F (d.E τ) = finrank F (d.D τ) + 1) :
    ∃ Q : Submodule F (Fin n → F), finrank F Q ≤ 2 ∧
      ∀ w ∈ d.E τ, ∀ j, (fun i => d.C τ w (i,j)) ∈ Q := by
  obtain ⟨L,hL,hne⟩ := genericWord (d.U τ)
  have hL0 (h : d.Pos) : L h ≠ 0 := by
    obtain ⟨i,hi⟩ := d.active τ hg h
    exact hne _ ⟨_,d.memA τ i,hi⟩
  let U' := (d.U τ).map (diagMul L⁻¹)
  let Y' := (d.D τ).map (diagMul L)
  have he (u x : d.Pos → F) : diagMul L⁻¹ u * diagMul L x = u * x := by
    funext i; simp [diagMul_apply,mul_mul_mul_comm (L i)⁻¹, hL0]
  have hy : Y' ≤ d.E τ := by
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.mul_mem_mul hL hx
  have hu : U' * Y' = d.E τ := by
    apply le_antisymm
    · apply Submodule.mul_le.mpr
      rintro _ ⟨u,hu,rfl⟩ _ ⟨x,hx,rfl⟩
      rw [he]; exact Submodule.mul_mem_mul hu hx
    · apply Submodule.mul_le.mpr
      intro u hu x hx
      rw [← he]
      exact Submodule.mul_mem_mul ⟨u,hu,rfl⟩ ⟨x,hx,rfl⟩
  have hn : NoPoint U' Y' := by
    rintro _ ⟨x,hx,rfl⟩ h
    apply (hp x hx (by rintro rfl; simp at h)).trans_le
    apply Submodule.finrank_mono
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,⟨u, hu, rfl⟩, by rw [diagMul_apply, mul_comm, he, mul_comm]; rfl⟩
  have hy' : finrank F (d.E τ) = finrank F Y' + 1 := by
    rw [hd]
    congr 1
    symm
    apply mapInj
    intro x _ h
    exact funext fun i => (mul_eq_zero.mp (congrFun h i)).resolve_left (hL0 i)
  have hmax : ∀ x ∈ d.E τ, (∀ a ∈ U', a * x ∈ d.E τ) → x ∈ Y' := by
    intro x _ h
    refine ⟨L⁻¹ * x,?_,?_⟩
    · intro u hu
      apply d.E_le τ
      rw [mul_left_comm, ← mul_assoc]
      exact h _ ⟨u,hu,rfl⟩
    · funext i; simp [diagMul_apply,hL0]
  obtain ⟨b,_,h⟩ := single_plane hn hu hy hy' hmax
  choose c e hc using fun i => h _ (show diagMul L⁻¹ (d.A τ i) ∈ U' from ⟨_,d.memA τ i,rfl⟩)
  refine ⟨_,pairDim c e,?_⟩
  intro w hw j
  have heq : (fun i => d.C τ w (i,j)) =
      dotE (Y F d 0 j) (L * w) • c + dotE (Y F d 0 j) (L * (b * w)) • e := by
    funext i
    have e1 : d.A τ i * w = c i • (L * w) + e i • (L * (b * w)) := by
      have hh := congrArg (L * ·) (hc i w hw)
      rw [mul_add,mul_smul_comm,mul_smul_comm] at hh
      rw [← hh]
      funext a
      simp only [diagMul_apply,Pi.mul_apply,Pi.inv_apply]
      field_simp [hL0 a]
    rw [C,rowMap_apply, mul_comm (d.A τ i), ← dot_move', e1, dotE_add_right,
      dotE_smul_right,dotE_smul_right]
    simp [mul_comm]
  rw [heq]
  exact mem_span_pair.mpr ⟨_,_,rfl⟩

def α := Fintype.linearCombination F (d.A τ)

lemma α_eval (u : Fin n → F) (h : d.Pos) : d.α τ u h = dotE u (d.dir τ h) := by
  simp [α, Fintype.linearCombination_apply, Finset.sum_apply, dotE,dir]

lemma α_range : (d.α τ).range = d.U τ := Fintype.range_linearCombination _ _

lemma α_inj [NeZero t] : Function.Injective (d.α τ) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  funext i
  have he : dotE (W F d (i,0)) (d.α τ u * Y F d 0 0) = 0 := by
    rw [hu,zero_mul, dotE_zero_right]
  simpa [α,Fintype.linearCombination_apply,sum_mul,pair_sum,dotE_smul_right,rawA] using he

lemma dimU [NeZero t] : finrank F (d.U τ) = n := by
  rw [← α_range,LinearMap.finrank_range_of_inj (d.α_inj τ), finrank_pi, Fintype.card_fin]

lemma dimN : finrank F (N F d) = n*t := by
  have hi : LinearIndependent F (W F d) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have := congrFun (congrArg (d.C (0 : Fin v → F)) ha) i
    simpa [map_sum,Finset.sum_apply,C_W,Pi.single_apply] using this
  rw [N,finrank_span_eq_card hi]
  simp [Out]

variable [NeZero n]

def β (F : Type) [Field F] [CharP F 2] (d : Expansion v n t) :
    (d.Pos → F) →ₗ[F] (Fin v × Fin t → F) :=
  LinearMap.pi fun p => (LinearMap.proj p.2).comp (coeff F d 0 p.1)

lemma β_inj {b : d.Pos → F} (hb : b ∈ d.V τ) (h : β F d b = 0) : b = 0 := by
  have hl (l : Fin v) : coeff F d 0 l b = 0 := funext fun j => congrFun h (l,j)
  simpa [hl] using (d.recoverB τ 0 hb).symm

def directions (Q : Submodule F (Fin n → F)) : Submodule F (Fin t → F) :=
  span F (Set.range fun p : (orthE Q) × d.Z τ × Fin v =>
    coeff F d 0 p.2.2 (d.α τ p.1.val * p.2.1.val))

lemma directions_bound [NeZero t] (hg : Generic τ) (Q : Submodule F (Fin n → F)) :
    G (n - finrank F Q) (finrank F (d.Z τ)) ≤ v * finrank F (d.directions τ Q) := by
  let S := (orthE Q).map (d.α τ)
  have hs : S ≤ d.U τ := by rw [← α_range]; exact LinearMap.map_le_range
  have hd : finrank F S = n - finrank F Q := by
    have he := finrank_add_finrank_orthE Q
    rw [Fintype.card_fin] at he
    have h := (Submodule.equivMapOfInjective _ (d.α_inj τ) (orthE Q)).finrank_eq
    exact h.symm.trans (by omega)
  rw [← hd]
  apply (d.growth τ hg S hs).trans
  have hV : S * d.Z τ ≤ d.V τ :=
    Submodule.mul_le.mpr fun _ hu _ hx => hx _ (hs hu)
  have he : (S * d.Z τ).map (β F d) ≤ copies (Fin v) (d.directions τ Q) := by
    rw [map_le_iff_le_comap]
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,hu,rfl⟩ y hy l
    exact subset_span ⟨(⟨u,hu⟩,⟨y,hy⟩,l),rfl⟩
  have h := Submodule.finrank_mono he
  rw [mapInj _ _ (fun b hb => d.β_inj τ (hV hb)), copies_dim, Fintype.card_fin] at h
  exact h

def mat (w : d.Pos → F) : Matrix (Fin n) (Fin t) F :=
  Matrix.of fun i j => d.C τ w (i,j)

omit [NeZero n] in
lemma mat_inj {w : d.Pos → F} (hw : w ∈ N F d) (he : d.mat τ w = 0) : w = 0 := by
  have h : d.C τ w = 0 := funext fun p => congrFun (congrArg
    (fun m : Matrix (Fin n) (Fin t) F => m p.1) he) p.2
  simpa [h] using (d.recover τ hw).symm

lemma symm_eval {w y : d.Pos → F} (hw : w ∈ d.E τ) (hy : y ∈ d.Z τ)
    (u : Fin n → F) (l : Fin v) (i : Fin n) :
    dotE (d.mat τ w i) (coeff F d 0 l (d.α τ u * y)) =
    dotE u (fun k => dotE (d.mat τ w k) (coeff F d 0 l (d.A τ i * y))) := by
  simp only [α,Fintype.linearCombination_apply,sum_mul,smul_mul_assoc,map_sum,map_smul,
    pair_sum,dotE_smul_right]
  exact sum_congr rfl fun j _ => congrArg (u j * ·) (d.symmetry τ hw hy 0 l i j)

lemma kills {Q : Submodule F (Fin n → F)} {w : d.Pos → F} (hw : w ∈ d.E τ)
    (hQ : ∀ j, (d.mat τ w).col j ∈ Q) (i : Fin n) :
    d.mat τ w i ∈ orthE (d.directions τ Q) := by
  intro b hb
  rw [dotE_comm]
  suffices hh : d.directions τ Q ≤ (pairing (d.mat τ w i)).ker from hh hb
  apply span_le.mpr
  rintro _ ⟨⟨u,y,l⟩,rfl⟩
  change dotE (d.mat τ w i) (coeff F d 0 l (d.α τ u.val * y.val)) = 0
  rw [d.symm_eval τ hw y.property, dotE_comm]
  apply u.property
  have he (z : Fin t → F) : (fun k => dotE (d.mat τ w k) z) ∈ Q := by
    have e : (fun k => dotE (d.mat τ w k) z) = ∑ j, z j • (d.mat τ w).col j := by
      funext k; simp [dotE,Finset.sum_apply,Matrix.col,mul_comm]
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Q.smul_mem _ (hQ _)
  exact he _

lemma width_bound (Q : Submodule F (Fin n → F))
    (hQ : ∀ w ∈ d.E τ, ∀ j, (d.mat τ w).col j ∈ Q) :
    finrank F (d.E τ) ≤ finrank F Q * finrank F (orthE (d.directions τ Q)) := by
  refine rectDim ((d.C τ).comp (d.E τ).subtype) ?_ Q (orthE (d.directions τ Q))
    (fun w => hQ _ w.property) (fun w => d.kills τ w.property (hQ _ w.property))
  intro x y he
  have h : d.C τ x.val = d.C τ y.val := he
  exact Subtype.ext ((d.recover τ (d.E_le τ x.property)).symm.trans
    (by rw [h]; exact d.recover τ (d.E_le τ y.property)))

theorem line_width [Infinite F] [NeZero t] (hg : Generic τ) (hv : 0 < v)
    (hp : NoPoint (d.U τ) (d.D τ))
    (hd : finrank F (d.E τ) = finrank F (d.D τ) + 1) :
    finrank F (d.E τ) + 2 * ((G (n-2) (finrank F (d.Z τ)) + v - 1) / v) ≤ 2 * t := by
  obtain ⟨Q,hq,hQ⟩ := d.plane_support τ hg hp hd
  have h := (d.width_bound τ Q hQ).trans (Nat.mul_le_mul_right _ hq)
  have h1 := d.directions_bound τ hg Q
  have h2 := finrank_add_finrank_orthE (d.directions τ Q)
  rw [Fintype.card_fin] at h2
  have h3 : G (n-2) (finrank F (d.Z τ)) ≤ G (n - finrank F Q) (finrank F (d.Z τ)) := by
    unfold G
    split_ifs <;> omega
  have h4 : (G (n-2) (finrank F (d.Z τ)) + v - 1) / v ≤ finrank F (d.directions τ Q) := by
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul hv, Nat.succ_mul, mul_comm _ v]
    omega
  omega

end Expansion

/-! ### Scalar extension by support descent -/

section Extension
variable {F L I : Type} [Field F] [Field L] [Algebra F L] [Fintype I]

def up (L : Type) [Field L] [Algebra F L] (x : I → F) : I → L := algebraMap F L ∘ x

def extSpace (L : Type) [Field L] [Algebra F L] (S : Submodule F (I → F)) :=
  span L (up L '' (S : Set (I → F)))

lemma functional {X : Type} [AddCommGroup X] [Module F X] {x : X} (hx : x ≠ 0) :
    ∃ φ : X →ₗ[F] F, φ x = 1 := by
  obtain ⟨f,h⟩ := interpolate (F := F)
    (show LinearIndependent F (fun _ : Unit => x) from linearIndependent_unique_iff.mpr hx)
    (fun _ => (1 : F))
  exact ⟨f,h ()⟩

omit [Fintype I] in
lemma up_mem (L : Type) [Field L] [Algebra F L] {S : Submodule F (I → F)}
    {x : I → F} (hx : x ∈ S) : up L x ∈ extSpace L S := subset_span ⟨x,hx,rfl⟩

omit [Fintype I] in
lemma component_mem {S : Submodule F (I → F)} {x : I → L} (h : x ∈ extSpace L S) :
    ∀ φ : L →ₗ[F] F, φ ∘ x ∈ S := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y,hy,rfl⟩ := h
    intro φ
    have he : φ ∘ up L y = φ 1 • y := by
      funext i
      simpa [Algebra.smul_def, up,mul_comm] using φ.map_smul (y i) (1 : L)
    rw [he]; exact S.smul_mem _ hy
  | zero => intro φ; simp only [Function.comp_def,Pi.zero_apply,map_zero]; exact S.zero_mem
  | add _ _ _ _ h1 h2 =>
    intro φ
    convert S.add_mem (h1 φ) (h2 φ) using 1; ext; simp
  | smul c _ _ h1 =>
    intro φ
    exact h1 (φ.comp ((LinearMap.mulLeft L c).restrictScalars F))

omit [Fintype I] in
lemma descent_nonzero {S : Submodule F (I → F)} {x : I → L} (h : x ∈ extSpace L S)
    (hx : x ≠ 0) : ∃ a ∈ S, a ≠ 0 ∧ ∀ i, x i = 0 → a i = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨φ,hφ⟩ := functional (F := F) (x := x i) hi
  refine ⟨_,component_mem h φ,fun e => one_ne_zero (hφ.symm.trans (congrFun e i)),?_⟩
  intro j hj; simp [hj]

omit [Fintype I] in
theorem support_descent {U Z : Submodule F (I → F)} (h : Regular U Z) :
    Regular (extSpace L U) (extSpace L Z) := by
  intro x hx y hy he
  by_contra! hne
  obtain ⟨a,ha,ha0,sa⟩ := descent_nonzero hx hne.1
  obtain ⟨b,hb,hb0,sb⟩ := descent_nonzero hy hne.2
  apply ha0
  refine (h a ha b hb ?_).resolve_right hb0
  funext i
  exact mul_eq_zero.mpr ((mul_eq_zero.mp (congrFun he i)).imp (sa i) (sb i))

lemma extDim (L : Type) [Field L] [Algebra F L] (S : Submodule F (I → F)) :
    finrank F S ≤ finrank L (extSpace L S) := by
  let b := Module.finBasis F S
  let a := fun i => up L (b i).val
  have he : LinearIndependent L a := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra h
    obtain ⟨φ,hφ⟩ := functional (F := F) h
    have hl : LinearIndependent F (fun i => (b i).val) :=
      b.linearIndependent.map' S.subtype S.ker_subtype
    apply one_ne_zero (α := F)
    refine hφ.symm.trans ((Fintype.linearIndependent_iff.mp hl) (φ ∘ c) ?_ i)
    funext j
    have e := congrArg φ (congrFun hc j)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_zero,map_sum,
      a,up,Function.comp_apply] at e ⊢
    have ha (a : L) (r : F) : φ (a * algebraMap F L r) = φ a * r := by
      simpa [Algebra.smul_def,mul_comm] using φ.map_smul r a
    simpa only [ha] using e
  have hle : span L (Set.range a) ≤ extSpace L S := span_le.mpr (by
    rintro _ ⟨i,rfl⟩; exact up_mem L (b i).property)
  have := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card he, Fintype.card_fin] at this

omit [Fintype I] in
lemma mul_ext (L : Type) [Field L] [Algebra F L] (U Z : Submodule F (I → F)) :
    extSpace L (U * Z) ≤ extSpace L U * extSpace L Z := by
  apply span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  refine Submodule.mul_induction_on (C := fun z => up L z ∈ extSpace L U * extSpace L Z) hx ?_ ?_
  · intro a ha b hb
    rw [show up L (a*b) = up L a * up L b by ext; simp [up]]
    exact Submodule.mul_mem_mul (up_mem L ha) (up_mem L hb)
  · intro a b ha hb
    rw [show up L (a+b) = up L a + up L b by ext; simp [up]]
    exact add_mem ha hb

end Extension

lemma ext_span {F L I J : Type} [Field F] [Field L] [Algebra F L] {x : J → I → F}
    {y : J → I → L} (h : ∀ j, up L (x j) = y j) :
    extSpace L (span F (Set.range x)) = span L (Set.range y) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    change up L z ∈ span L (Set.range y)
    induction hz using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨j,rfl⟩ := he
      rw [h]; exact mem_rows _
    | zero => rw [show up L (0 : I → F) = 0 by ext; simp [up]]; exact zero_mem _
    | add a b _ _ ha hb =>
      rw [show up L (a+b) = up L a + up L b by ext; simp [up]]
      exact add_mem ha hb
    | smul c a _ ha =>
      rw [show up L (c • a) = algebraMap F L c • up L a by ext; simp [up]]
      exact Submodule.smul_mem _ _ ha
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact subset_span ⟨x j,mem_rows _,h j⟩

lemma ext_conductor {F I : Type} [Field F] (L : Type) [Field L] [Algebra F L]
    (U V : Submodule F (I → F)) :
    extSpace L (conductor U V) ≤ conductor (extSpace L U) (extSpace L V) := by
  apply span_le.mpr
  rintro _ ⟨x,hx,rfl⟩ a ha
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u,hu,rfl⟩ := h
    rw [← show up L (u*x) = up L u * up L x by ext; simp [up]]
    exact up_mem L (hx u hu)
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

namespace Expansion
variable {v n t : ℕ} (d : Expansion v n t)
variable {F : Type} [Field F] [CharP F 2] (τ : Fin v → F)
variable (L : Type) [Field L] [CharP L 2] [Algebra F L]

lemma up_bit (x : K) : algebraMap F L (f2Hom F x) = f2Hom L x := by
  have he : x = 0 ∨ x = 1 := by revert x; decide
  rcases he with rfl | rfl <;> simp

lemma extU : extSpace L (d.U τ) = d.U (up L τ) := by
  apply ext_span
  intro i; funext h
  simp [up,A,Finset.sum_apply,X,up_bit,Algebra.smul_def]

lemma extV : extSpace L (d.V τ) = d.V (up L τ) := by
  apply ext_span
  intro p; funext h
  simp [up,B,Y,up_bit,Algebra.smul_def]

lemma extE : extSpace L (d.E τ) ≤ d.E (up L τ) := by
  have he : extSpace L (N F d) = N L d := by
    apply ext_span
    intro c; funext h; exact up_bit L _
  have hh := ext_conductor L (d.U τ) (N F d)
  rw [d.extU,he] at hh
  have h := mul_ext L (d.U τ) (d.D τ)
  rw [extU] at h
  exact h.trans (Submodule.mul_le.mpr (fun _ ha _ hb => Submodule.mul_mem_mul ha (hh hb)))

lemma extZ : extSpace L (d.Z τ) ≤ d.Z (up L τ) := by
  have h := ext_conductor L (d.U τ) (d.V τ)
  rwa [extU,extV] at h

lemma extRegular (hg : Generic τ) : Regular (d.U (up L τ)) (extSpace L (d.Z τ)) := by
  rw [← extU]
  exact support_descent (d.regularUZ τ hg)

def matrices : (d.Pos → F) →ₗ[F] Matrix (Fin n) (Fin t) F where
  toFun := d.mat τ
  map_add' x y := by ext; simp [mat]
  map_smul' c x := by ext; simp [mat]

def cone := (d.E τ).map (d.matrices τ)

lemma cone_dim : finrank F (d.cone τ) = finrank F (d.E τ) :=
  mapInj _ _ fun _ hw => d.mat_inj τ (d.E_le τ hw)

variable [NeZero n]

def evalB (l : Fin v) (y : d.Pos → F) (u : Fin n → F) :=
  coeff F d 0 l (d.α τ u * y)

lemma reflect {M : Matrix (Fin n) (Fin t) F} (hm : M ∈ d.cone τ)
    {y : d.Pos → F} (hy : y ∈ d.Z τ) (l : Fin v) (u : Fin n → F) (i : Fin n) :
    (M *ᵥ d.evalB τ l y u) i = dotE (Mᵀ *ᵥ u) (coeff F d 0 l (d.A τ i * y)) := by
  obtain ⟨w,hw,rfl⟩ := hm
  refine (d.symm_eval τ hw hy u l i).trans ?_
  exact Matrix.dotProduct_mulVec u (d.mat τ w) _ |>.trans
    (by rw [Matrix.mulVec_transpose]; rfl)

lemma eval_bound (S : Submodule F (Fin n → F)) (Z' : Submodule F (d.Pos → F))
    (hZ : Z' ≤ d.Z τ) (R : Submodule F (Fin t → F))
    (h : ∀ u ∈ S, ∀ y ∈ Z', ∀ l, d.evalB τ l y u ∈ R) :
    finrank F ↥(S.map (d.α τ) * Z') ≤ v * finrank F R := by
  have he : (S.map (d.α τ) * Z').map (β F d) ≤ copies (Fin v) R := by
    rw [map_le_iff_le_comap]
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,hu,rfl⟩ y hy l
    exact h u hu y hy l
  have hV : S.map (d.α τ) * Z' ≤ d.V τ := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,_,rfl⟩ y hy
    exact hZ hy _ (by rw [← α_range]; exact ⟨u,rfl⟩)
  have := Submodule.finrank_mono he
  rw [mapInj _ _ (fun b hb => d.β_inj τ (hV hb)), copies_dim, Fintype.card_fin] at this
  exact this

omit [NeZero n] in
lemma eval_lower [NeZero t] {Z' : Submodule F (d.Pos → F)}
    (reg : Regular (d.U τ) Z') (hz : 0 < finrank F Z')
    (S : Submodule F (Fin n → F)) (hs : 0 < finrank F S) :
    finrank F S + finrank F Z' ≤ finrank F ↥(S.map (d.α τ) * Z') + 1 := by
  have hi := (Submodule.equivMapOfInjective _ (d.α_inj τ) S).finrank_eq
  have he : S.map (d.α τ) ≤ d.U τ := by rw [← α_range]; exact LinearMap.map_le_range
  rw [hi] at hs ⊢
  exact elementaryGrowth (fun a ha => reg a (he ha)) hs hz

lemma singular_rank [NeZero t] {Z' : Submodule F (d.Pos → F)}
    (hZ : Z' ≤ d.Z τ) (reg : Regular (d.U τ) Z') (hz : 0 < finrank F Z')
    (gap : ∀ i, 2 ≤ i → i < n → v*(t-i) + 1 < n-i + finrank F Z')
    {M : Matrix (Fin n) (Fin t) F} (hm : M ∈ d.cone τ) (hn : M ≠ 0) (hs : M.rank < n) :
    M.rank = 1 := by
  have hk (N : Matrix (Fin n) (Fin t) F) :
      N.rank + finrank F (LinearMap.ker N.mulVecLin) = t := by
    simpa [Matrix.rank,finrank_pi] using N.mulVecLin.finrank_range_add_finrank_ker
  have ht := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
  change Mᵀ.rank + _ = _ at ht
  rw [Matrix.rank_transpose,finrank_pi,Fintype.card_fin] at ht
  have h0 : M.rank ≠ 0 := by
    intro he
    rw [Matrix.rank_eq_finrank_span_cols,Submodule.finrank_eq_zero] at he
    apply hn
    ext i j
    have hc : M.col j ∈ (⊥ : Submodule F (Fin n → F)) := he.le (mem_rows j)
    exact congrFun (show M.col j = 0 from hc) i
  have hle := d.eval_bound τ Mᵀ.mulVecLin.ker Z' hZ M.mulVecLin.ker (by
    intro u hu y hy l
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    rw [d.reflect τ hm (hZ hy), show Mᵀ *ᵥ u = 0 from hu,dotE_zero_left]
    rfl)
  have hlo := d.eval_lower τ reg hz Mᵀ.mulVecLin.ker (by omega)
  have he := hk M
  by_contra h
  have hh := gap M.rank (by omega) hs
  rw [show t-M.rank = finrank F M.mulVecLin.ker by omega] at hh
  omega

lemma rank_one_image {p : Fin n → F} {q : Fin t → F}
    (hm : Matrix.vecMulVec p q ∈ d.cone τ) (hp : p ≠ 0)
    {y : d.Pos → F} (hy : y ∈ d.Z τ) (l : Fin v) :
    (fun i => dotE q (coeff F d 0 l (d.A τ i * y))) ∈ F ∙ p := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hp
  let z := d.evalB τ l y (Pi.single j 1)
  apply (Submodule.smul_mem_iff _ (show p j ≠ 0 from hj)).mp
  refine mem_span_singleton.mpr ⟨dotE q z, ?_⟩
  funext i
  have h := d.reflect τ hm hy l (Pi.single j 1) i
  rw [Matrix.mulVec_single_one] at h
  change dotE (fun k => p i * q k) z = dotE (fun k => p j * q k) _ at h
  have he (a : F) (w : Fin t → F) : dotE (fun k => a * q k) w = a * dotE q w :=
    dotE_smul_left a q w
  rw [he,he,mul_comm (p i)] at h
  exact h

omit [CharP F 2] [NeZero n] in
lemma bijective_square {M : Matrix (Fin n) (Fin n) F} (h : n ≤ M.rank) :
    Function.Bijective M.mulVecLin := by
  have he := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + _ = _ at he
  rw [finrank_pi,Fintype.card_fin] at he
  have hi := LinearMap.ker_eq_bot.mp
    (Submodule.finrank_eq_zero.mp (show finrank F M.mulVecLin.ker = 0 by omega))
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

omit [CharP F 2] in
lemma pencil [IsAlgClosed F] {S : Submodule F (Matrix (Fin n) (Fin n) F)}
    (hd : 1 < finrank F S) {M : Matrix (Fin n) (Fin n) F}
    (hm : M ∈ S) (hn : M ≠ 0) (h : n ≤ M.rank) :
    ∃ N ∈ S, N ≠ 0 ∧ N.rank < n := by
  obtain ⟨N,hN,hne⟩ := outside hd hm hn
  let e := LinearEquiv.ofBijective M.mulVecLin (bijective_square h)
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (e.symm.toLinearMap.comp N.mulVecLin)
  obtain ⟨u,hu⟩ := hc.exists_hasEigenvector
  refine ⟨N - c • M, S.sub_mem hN (S.smul_mem c hm),
    sub_ne_zero.mpr (fun he => hne (mem_span_singleton.mpr ⟨c,he.symm⟩)), ?_⟩
  by_contra! hi
  apply hu.2
  apply (bijective_square hi).1
  have he := congrArg e hu.apply_eq_smul
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_smul] at he
  rw [map_zero,Matrix.mulVecLin_apply,Matrix.sub_mulVec,Matrix.smul_mulVec,sub_eq_zero]
  exact he

theorem closed_rank_one [IsAlgClosed F] (d : Expansion v n n)
    {Z' : Submodule F (d.Pos → F)} (hZ : Z' ≤ d.Z τ)
    (reg : Regular (d.U τ) Z') (hz : v < finrank F Z')
    (gap : ∀ i, 2 ≤ i → i < n → v*(n-i) + 1 < n-i + finrank F Z')
    (hd : 1 < finrank F (d.cone τ))
    (M : Matrix (Fin n) (Fin n) F) (hm : M ∈ d.cone τ) (hn : M ≠ 0) :
    M.rank = 1 := by
  have hz0 := (Nat.zero_le v).trans_lt hz
  by_cases hs : M.rank < n
  · exact d.singular_rank τ hZ reg hz0 gap hm hn hs
  obtain ⟨N,hN,hne,hlt⟩ := pencil hd hm hn (le_of_not_gt hs)
  obtain ⟨p,q,hp,hq,rfl⟩ := (rank_eq_one_iff_vecMulVec N).mp
    (d.singular_rank τ hZ reg hz0 gap hN hne hlt)
  obtain ⟨u,hu⟩ := (bijective_square (M := Mᵀ)
    (by rw [Matrix.rank_transpose]; omega)).2 q
  have hu0 : u ≠ 0 := by rintro rfl; rw [map_zero] at hu; exact hq hu.symm
  let R := (F ∙ p).comap M.mulVecLin
  have hr : finrank F R ≤ 1 := by
    have e := (Submodule.equivMapOfInjective M.mulVecLin
      (bijective_square (le_of_not_gt hs)).1 R).finrank_eq
    rw [e]
    exact (Submodule.finrank_mono (Submodule.map_comap_le _ _)).trans (lineDim _)
  have he := d.eval_bound τ (F ∙ u) Z' hZ R (by
    intro w hw y hy l
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
    have h1 : M *ᵥ d.evalB τ l y u ∈ F ∙ p := by
      have hh := d.rank_one_image τ hN hp (hZ hy) l
      convert hh using 1
      funext i
      rw [d.reflect τ hm (hZ hy), show Mᵀ *ᵥ u = q from hu]
    change M.mulVecLin (d.evalB τ l y (c • u)) ∈ F ∙ p
    rw [evalB,map_smul,smul_mul_assoc,map_smul,map_smul]
    exact Submodule.smul_mem _ _ h1)
  have hd' := d.eval_lower τ reg hz0 (F ∙ u) (by rw [finrank_span_singleton hu0]; decide)
  rw [finrank_span_singleton hu0] at hd'
  have := he.trans (Nat.mul_le_mul_left v hr)
  omega

omit [NeZero n] in
lemma common_left (p : Fin n → F) (h : ∀ M ∈ d.cone τ, ∃ q, M = Matrix.vecMulVec p q)
    {x : d.Pos → F} (hx : x ∈ d.D τ) :
    finrank F ((d.U τ).map (diagMul x)) ≤ 1 := by
  rw [← wordCols_dim]
  refine le_trans (Submodule.finrank_mono ?_) (lineDim p)
  apply span_le.mpr
  rintro _ ⟨a,rfl⟩
  change x a • d.dir τ a ∈ F ∙ p
  have he : x a • d.dir τ a =
      ∑ c : Out n t, W F d c a • (fun i => d.C τ (d.A τ c.1 * x) (i,c.2)) := by
    funext i
    have e := congrFun (d.recover τ (hx _ (d.memA τ i))) a
    simp only [dir, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.mul_apply] at e ⊢
    rw [mul_comm, ← e]
    apply sum_congr rfl
    intro c _
    rw [d.swap τ hx c.1 i, mul_comm]
  rw [he]
  apply Submodule.sum_mem
  intro c _
  apply Submodule.smul_mem
  obtain ⟨q,hq⟩ := h _ (show d.mat τ (d.A τ c.1 * x) ∈ d.cone τ from
    ⟨_, Submodule.mul_mem_mul (d.memA τ c.1) hx,rfl⟩)
  refine mem_span_singleton.mpr ⟨q c.2,?_⟩
  funext i
  change q c.2 * p i = d.mat τ (d.A τ c.1 * x) i c.2
  rw [hq,mul_comm]; rfl

def CommonLeft : Prop :=
  ∃ p : Fin n → F, ∀ M ∈ d.cone τ, ∃ q, M = Matrix.vecMulVec p q

lemma common_right {q : Fin t → F} (hq : q ≠ 0)
    (h : ∀ M ∈ d.cone τ, ∃ p, M = Matrix.vecMulVec p q)
    (hn : ¬d.CommonLeft τ) {Z' : Submodule F (d.Pos → F)} (hZ : Z' ≤ d.Z τ) :
    finrank F ↥(d.U τ * Z') ≤ v * (t - 1) := by
  let R := orthE (F ∙ q)
  have he : finrank F R = t - 1 := by
    have := finrank_add_finrank_orthE (F ∙ q)
    rw [finrank_span_singleton hq, Fintype.card_fin] at this
    unfold R; omega
  rw [← he, ← α_range, ← Submodule.map_top]
  apply d.eval_bound τ ⊤ Z' hZ R
  intro u _ y hy l
  let z := fun i => dotE q (coeff F d 0 l (d.A τ i * y))
  have hz : z = 0 := by
    by_contra h0
    apply hn
    refine ⟨z,fun M hm => ?_⟩
    obtain ⟨p,rfl⟩ := h M hm
    have hp : p ∈ F ∙ z := by
      by_cases he : p = 0
      · rw [he]; exact zero_mem _
      have hle : F ∙ z ≤ F ∙ p :=
        (span_singleton_le_iff_mem _ _).mpr (d.rank_one_image τ hm he (hZ hy) l)
      rw [Submodule.eq_of_le_of_finrank_le hle (by
        rw [finrank_span_singleton he,finrank_span_singleton h0])]
      exact mem_span_singleton_self _
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hp
    refine ⟨c • q,?_⟩
    ext; simp [Matrix.vecMulVec,mul_left_comm,mul_assoc]
  intro a ha
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp ha
  rw [dotE_smul_left,evalB,α,Fintype.linearCombination_apply,sum_mul]
  simp only [smul_mul_assoc,map_sum,pair_sum,map_smul,dotE_smul_right,
    show ∀ i, dotE q (coeff F d 0 l (d.A τ i * y)) = 0 from fun i => congrFun hz i]
  simp

omit [NeZero n] in
lemma no_common_left (hp : NoPoint (d.U τ) (d.D τ)) (hf : 0 < finrank F (d.D τ)) :
    ¬ d.CommonLeft (up L τ) := by
  rintro ⟨p,hp'⟩
  obtain ⟨x,hx,hn⟩ := nonzero hf
  have he : extSpace L (N F d) = N L d := by
    apply ext_span
    intro c; funext h; exact up_bit L _
  have hx' := ext_conductor L (d.U τ) (N F d) (up_mem L hx)
  rw [extU,he] at hx'
  apply (hp x hx hn).not_ge
  refine (extDim L _).trans ((Submodule.finrank_mono ?_).trans
    (d.common_left (up L τ) p hp' hx'))
  apply span_le.mpr
  rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
  refine ⟨up L a,by rw [← extU]; exact up_mem L ha,?_⟩
  funext i; simp [up,diagMul_apply]

/-- The square cone argument only uses exclusion of points. Elementary
growth is applied to an extended subspace, where the original partial
derivatives need not extend. -/
theorem rank_cone (d : Expansion v n n) (hg : Generic τ)
    (hp : NoPoint (d.U τ) (d.D τ)) (he : 2 ≤ finrank F (d.E τ))
    (hz : v < finrank F (d.Z τ))
    (hw : v * (n - 1) < G n (finrank F (d.Z τ)))
    (gap : ∀ i, 2 ≤ i → i < n → v*(n-i) + 1 < n-i + finrank F (d.Z τ)) : False := by
  let A := AlgebraicClosure F
  let _ : CharP A 2 := charP_of_injective_algebraMap (algebraMap F A).injective 2
  have hz' := extDim A (d.Z τ)
  have he' : 1 < finrank A (d.cone (up A τ)) := by
    rw [cone_dim]
    exact (he.trans (extDim A _)).trans (Submodule.finrank_mono (d.extE τ A))
  have hf : 0 < finrank F (d.D τ) := by
    by_contra! h
    have hh := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [E,hh] at he
    have hb : d.U τ * (⊥ : Submodule F (d.Pos → F)) = ⊥ := by
      apply eq_bot_iff.mpr
      exact Submodule.mul_le.mpr fun a _ b hb => by
        rw [show b = 0 from hb,mul_zero]; exact zero_mem _
    rw [hb,finrank_bot] at he; omega
  have hn := d.no_common_left τ A hp hf
  have hne : d.cone (up A τ) ≠ ⊥ := by
    intro h; rw [h,finrank_bot] at he'; omega
  have h1 := d.closed_rank_one (up A τ) (d.extZ τ A) (d.extRegular τ A hg)
    (hz.trans_le hz') (fun i hi hi' => (gap i hi hi').trans_le (Nat.add_le_add_left hz' _)) he'
  rcases rank_one_space_dichotomy _ hne h1 with ⟨p,_,h⟩ | ⟨q,hq,h⟩
  · exact hn ⟨p,h⟩
  · have hb := d.common_right (up A τ) hq h hn (d.extZ τ A)
    rw [← extU] at hb
    have h0 := d.growth τ hg (d.U τ) le_rfl
    rw [dimU] at h0
    exact hw.not_ge (h0.trans ((extDim A _).trans
      ((Submodule.finrank_mono (mul_ext A _ _)).trans hb)))

end Expansion

/-! ### Split flattening and high positions -/

section RankTools
variable {F I J X : Type} [Field F] [Fintype I] [Fintype J] [AddCommGroup X] [Module F X]
    [FiniteDimensional F X]

lemma dims_sup (A B : Submodule F X) :
    finrank F ↥(A ⊔ B : Submodule F X) ≤ finrank F A + finrank F B := by
  have := finrank_sup_add_finrank_inf_eq A B; omega

lemma sum_dims (A : I → Submodule F X) (s : Finset I) :
    finrank F ↥(⨆ i ∈ s, A i : Submodule F X) ≤ ∑ i ∈ s, finrank F (A i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.iSup_insert, Finset.sum_insert hi]
    exact (dims_sup _ _).trans (Nat.add_le_add_left ih _)

omit [FiniteDimensional F X] in
lemma span_card (x : I → X) : finrank F (span F (Set.range x)) ≤ Fintype.card I := by
  rw [← Fintype.range_linearCombination]
  exact (Fintype.linearCombination F x).finrank_range_le.trans_eq (finrank_pi F)

def box (A : Submodule F (I → F)) (B : Submodule F (J → F)) :
    Submodule F (I × J → F) where
  carrier := {z | (∀ j, (fun i => z (i,j)) ∈ A) ∧ (∀ i, (fun j => z (i,j)) ∈ B)}
  zero_mem' := ⟨fun _ => A.zero_mem,fun _ => B.zero_mem⟩
  add_mem' hx hy := ⟨fun j => A.add_mem (hx.1 j) (hy.1 j),fun i => B.add_mem (hx.2 i) (hy.2 i)⟩
  smul_mem' c _ hx := ⟨fun j => A.smul_mem c (hx.1 j),fun i => B.smul_mem c (hx.2 i)⟩

lemma box_dim (A : Submodule F (I → F)) (B : Submodule F (J → F)) :
    finrank F (box A B) ≤ finrank F A * finrank F B :=
  rectDim (box A B).subtype Subtype.val_injective A B (fun x => x.property.1) (fun x => x.property.2)

omit [Fintype I] [Fintype J] in
lemma box_mono {A A' : Submodule F (I → F)} {B B' : Submodule F (J → F)}
    (ha : A ≤ A') (hb : B ≤ B') : box A B ≤ box A' B' :=
  fun _ h => ⟨fun j => ha (h.1 j),fun i => hb (h.2 i)⟩

omit [Fintype J] in
lemma span_derivative [CharP F 2] (δ : MovingSkew.Char2Der F)
    (x : I → J → F) {z : J → F} (hz : z ∈ span F (Set.range x)) :
    ∃ c : I → F, z = ∑ i, c i • x i ∧
      δ.vec z - ∑ i, c i • δ.vec (x i) ∈ span F (Set.range x) := by
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun F).mp hz
  refine ⟨c,rfl,?_⟩
  simp only [MovingSkew.Char2Der.vec_sum, MovingSkew.Char2Der.vec_smul,
    sum_add_distrib, add_sub_cancel_right]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (mem_rows _)

end RankTools

namespace Expansion
variable {v n t : ℕ} (d : Expansion v n t)
variable {F : Type} [Field F] [CharP F 2] (τ : Fin v → F)

def rawLeft (F : Type) [Field F] [CharP F 2] (d : Expansion v n t) (h : d.Pos) :=
  liftVec F (d.p h).x

def rawRight (F : Type) [Field F] [CharP F 2] (d : Expansion v n t) (h : d.Pos)
    (k : Fin (v+1)) (j : Fin t) := Y F d k j h

def rawSpace (F : Type) [Field F] [CharP F 2] (d : Expansion v n t) (h : d.Pos) :=
  span F (Set.range (rawRight F d h))

def high (F : Type) [Field F] [CharP F 2] (d : Expansion v n t) :=
  univ.filter fun h => 2 ≤ finrank F (rawSpace F d h)

def termBox (F : Type) [Field F] [CharP F 2] (d : Expansion v n t) (h : d.Pos) :=
  box (F ∙ rawLeft F d h) (rawSpace F d h)

lemma split_full (F : Type) [Field F] [CharP F 2] (d : Expansion v n t) :
    (⨆ h, termBox F d h : Submodule F (Blocks v n × Fin t → F)) = ⊤ := by
  let B := ⨆ h, termBox F d h
  have he (p : Blocks v n × Fin t) : Pi.single p 1 ∈ B := by
    obtain ⟨⟨k,i⟩,j⟩ := p
    have eq : (Pi.single ((k,i),j) (1 : F)) = ∑ h : d.Pos, W F d (i,j) h •
        (fun a : Blocks v n × Fin t => rawLeft F d h a.1 * rawRight F d h k a.2) := by
      funext ⟨⟨l,r⟩,s⟩
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,Prod.mk.injEq]
      have h := d.raw (F := F) l k r s (i,j)
      simp only [dotE,Pi.mul_apply,Prod.mk.injEq] at h
      simp only [← and_assoc] at h
      exact h.symm
    rw [eq]
    apply Submodule.sum_mem
    intro h _
    apply Submodule.smul_mem
    apply (show termBox F d h ≤ B from le_iSup _ h)
    constructor
    · intro r
      exact mem_span_singleton.mpr ⟨rawRight F d h k r, by funext a; exact mul_comm _ _⟩
    · intro a
      exact Submodule.smul_mem _ (rawLeft F d h a) (mem_rows k)
  apply top_unique
  intro x _
  have hx : x = ∑ p, x p • Pi.single p (1 : F) := by
    funext p; simp [Finset.sum_apply,Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (he p)

lemma split_general (F : Type) [Field F] [CharP F 2] (d : Expansion v n t)
    (A : Submodule F (Blocks v n × Fin t → F))
    (ha : ∀ h ∈ high F d, termBox F d h ≤ A) :
    n*(v+1)*t + (high F d).card ≤ d.s.card + finrank F A := by
  let R := univ \ high F d
  let B := ⨆ h ∈ R, termBox F d h
  have he : B ⊔ A = ⊤ := by
    apply top_unique
    rw [← split_full F d]
    apply iSup_le
    intro h
    by_cases hh : h ∈ high F d
    · exact (ha h hh).trans le_sup_right
    exact (show termBox F d h ≤ B from le_iSup₂_of_le h (mem_sdiff.mpr ⟨mem_univ _,hh⟩)
      le_rfl).trans le_sup_left
  have hb : finrank F B ≤ R.card := by
    apply (sum_dims _ R).trans
    apply (sum_le_card_nsmul _ _ 1 ?_).trans
    · simp
    intro h hh
    apply (box_dim _ _).trans
    have hn : finrank F (rawSpace F d h) ≤ 1 := by
      have := (mem_sdiff.mp hh).2
      simp [high] at this
      omega
    exact (Nat.mul_le_mul (lineDim _) hn).trans le_rfl
  have hd := dims_sup B A
  rw [he,finrank_top,finrank_pi,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin,mul_comm (v+1) n] at hd
  have hr : R.card + (high F d).card = d.s.card := by
    rw [show R = _ from rfl, card_sdiff_add_card_eq_card (subset_univ _),card_univ,
      Fintype.card_coe]
  omega

lemma split_cost (F : Type) [Field F] [CharP F 2] (d : Expansion v n t)
    (b : ℕ) (hb : ∀ h ∈ high F d, finrank F (rawSpace F d h) ≤ b) :
    n*(v+1)*t + (high F d).card ≤ d.s.card + (high F d).card * b := by
  let A := ⨆ h ∈ high F d, termBox F d h
  apply (split_general F d A (fun h hh => le_iSup₂_of_le h hh le_rfl)).trans
  apply Nat.add_le_add_left
  apply (sum_dims _ _).trans
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun h hh => (box_dim _ _).trans
    ((Nat.mul_le_mul (lineDim _) (hb h hh)).trans (one_mul b).le)

lemma raw_count (F : Type) [Field F] [CharP F 2] (d : Expansion v n t) (h : d.Pos) :
    finrank F (rawSpace F d h) ≤ min (v+1) t := by
  exact le_min ((span_card _).trans_eq (Fintype.card_fin _))
    ((rawSpace F d h).finrank_le.trans_eq ((finrank_pi F).trans (Fintype.card_fin _)))

theorem split_count (F : Type) [Field F] [CharP F 2] (d : Expansion v n t) :
    n*(v+1)*t ≤ d.s.card + (min (v+1) t - 1) * (high F d).card := by
  have he := split_cost F d _ (fun h _ => raw_count F d h)
  rw [Nat.sub_mul,one_mul,mul_comm (min _ _)]
  omega

def highSpan := span F (Set.range fun h : high F d => d.dir τ h.val)

/-- Differentiate a basis of the moving row space on the high positions.
The basis and its first partials span all raw rows, including block zero. -/
lemma raw_left_bound (hg : Generic τ) :
    finrank F (span F (Set.range fun h : high F d => rawLeft F d h.val)) ≤
      (v+1) * finrank F (d.highSpan τ) := by
  obtain ⟨δ,hδ⟩ := hg
  let M : Matrix (Fin n) (high F d) F := Matrix.of fun i h => d.A τ i h.val
  let R : Matrix (Blocks v n) (high F d) F := Matrix.of fun p h => X F d p.1 p.2 h.val
  change finrank F (span F (Set.range R.col)) ≤ (v+1)*finrank F (span F (Set.range M.col))
  rw [← M.rank_eq_finrank_span_cols, M.rank_eq_finrank_span_row,
    ← R.rank_eq_finrank_span_cols, R.rank_eq_finrank_span_row]
  obtain ⟨ι, a, ha, he, hi⟩ := exists_linearIndependent' F M.row
  let : Fintype ι := Fintype.ofInjective _ ha
  rw [← he,finrank_span_eq_card hi]
  let b := M.row ∘ a
  let w : Fin (v+1) × ι → (high F d → F) := fun p =>
    Fin.cases (b p.2) (fun l => (δ l).vec (b p.2)) p.1
  let H := span F (Set.range w)
  have hl : span F (Set.range b) ≤ H := span_le.mpr (by
    rintro _ ⟨k,rfl⟩; exact subset_span ⟨(0,k),rfl⟩)
  have hm (i : Fin n) : M.row i ∈ span F (Set.range b) := he.ge (mem_rows _)
  have hr (l : Fin v) (i : Fin n) : R.row (l.succ,i) ∈ H := by
    obtain ⟨c,_,hc⟩ := span_derivative (δ l) b (hm i)
    have hd : (δ l).vec (M.row i) = R.row (l.succ,i) :=
      funext fun h => congrFun (d.diffA τ δ hδ l i) h.val
    rw [hd] at hc
    have hh := H.add_mem (hl hc) (Submodule.sum_mem H (t := univ) (f := fun k =>
      c k • (δ l).vec (b k)) fun k _ => Submodule.smul_mem _ _
        (subset_span ⟨(l.succ,k),rfl⟩))
    rwa [sub_add_cancel] at hh
  have hle : span F (Set.range R.row) ≤ H := by
    apply span_le.mpr
    rintro _ ⟨⟨k,i⟩,rfl⟩
    cases k using Fin.cases with
    | succ k => exact hr k i
    | zero =>
      have e : R.row (0,i) = M.row i - ∑ l, τ l • R.row (l.succ,i) := by
        funext h; simp [R,M,Matrix.row,A,Finset.sum_apply]
      change R.row (0,i) ∈ H
      rw [e]
      exact H.sub_mem (hl (hm i)) (Submodule.sum_mem _ fun l _ => H.smul_mem _ (hr l i))
  exact (Submodule.finrank_mono hle).trans ((span_card w).trans_eq (by simp))

theorem split_left (hg : Generic τ) {a : ℕ} (ha : finrank F (d.highSpan τ) ≤ a) :
    (v+1)*(n-a)*t + (high F d).card ≤ d.s.card := by
  let S := span F (Set.range fun h : high F d => rawLeft F d h.val)
  have he := split_general F d (box S ⊤) (fun h hh =>
    box_mono ((span_singleton_le_iff_mem _ _).mpr (subset_span ⟨⟨h,hh⟩,rfl⟩)) le_top)
  have hd := box_dim S (⊤ : Submodule F (Fin t → F))
  rw [finrank_top,finrank_pi,Fintype.card_fin] at hd
  have hb := hd.trans (Nat.mul_le_mul_right t
    ((d.raw_left_bound τ hg).trans (Nat.mul_le_mul_left _ ha)))
  rw [Nat.mul_sub,Nat.sub_mul,mul_comm (v+1) n]
  have hc : (high F d).card ≤ d.s.card := (card_le_univ _).trans_eq (Fintype.card_coe _)
  omega

theorem split_right (F : Type) [Field F] [CharP F 2] (d : Expansion v n t)
    (Q : Submodule F (Fin t → F)) (hq : finrank F Q ≤ 2)
    (h : ∀ a ∈ high F d, rawSpace F d a ≤ Q) :
    n*(v+1)*t ≤ d.s.card + (high F d).card ∧
    (v+1)*(t-2)*n + (high F d).card ≤ d.s.card := by
  have he := split_general F d (box ⊤ Q) (fun i hi => box_mono le_top (h _ hi))
  have hd := box_dim (⊤ : Submodule F (Blocks v n → F)) Q
  rw [finrank_top,finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    mul_comm (v+1) n] at hd
  have hb := hd.trans (Nat.mul_le_mul_left _ hq)
  have hc : (high F d).card ≤ d.s.card := (card_le_univ _).trans_eq (Fintype.card_coe _)
  have h0 := split_cost F d 2 (fun i hi => (Submodule.finrank_mono (h _ hi)).trans hq)
  rw [mul_comm _ n,← mul_assoc, Nat.mul_sub]
  omega

def movingRow (h : d.Pos) (k : Fin v) (j : Fin t) := d.B τ k j h
def rightSpan (h : d.Pos) := span F (Set.range (d.movingRow τ h))

lemma moving_eq (h : d.Pos) (k : Fin v) :
    d.movingRow τ h k = rawRight F d h k.succ + τ k • rawRight F d h 0 := rfl

lemma right_le (h : d.Pos) : d.rightSpan τ h ≤ rawSpace F d h := by
  apply span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact add_mem (mem_rows k.succ) (Submodule.smul_mem _ _ (mem_rows 0))

lemma right_eq (h : d.Pos) (h0 : rawRight F d h 0 ∈ d.rightSpan τ h) :
    rawSpace F d h ≤ d.rightSpan τ h := by
  apply span_le.mpr
  rintro _ ⟨k,rfl⟩
  cases k using Fin.cases with
  | zero => exact h0
  | succ k =>
    have hh : d.movingRow τ h k ∈ d.rightSpan τ h := mem_rows _
    rw [moving_eq] at hh
    change rawRight F d h k.succ ∈ d.rightSpan τ h
    simpa only [add_sub_cancel_right] using
      (d.rightSpan τ h).sub_mem hh ((d.rightSpan τ h).smul_mem (τ k) h0)

lemma moving_deriv (δ : Fin v → MovingSkew.Char2Der F)
    (hδ : ∀ l k, δ l (τ k) = if l = k then 1 else 0)
    (h : d.Pos) (k l : Fin v) :
    (δ l).vec (d.movingRow τ h k) = if l = k then rawRight F d h 0 else 0 := by
  have hy (a : Fin (v+1)) : (δ l).vec (rawRight F d h a) = 0 :=
    funext fun _ => (δ l).map_f2Cast _
  simp [moving_eq,MovingSkew.Char2Der.vec_add,MovingSkew.Char2Der.vec_smul,hy,hδ,ite_smul]

lemma coeff_diff (δ : Fin v → MovingSkew.Char2Der F)
    (hδ : ∀ l k, δ l (τ k) = if l = k then 1 else 0)
    (h : d.Pos) (c : Fin v → F) (l : Fin v) :
    (δ l).vec (∑ k, c k • d.movingRow τ h k) - c l • rawRight F d h 0 ∈ d.rightSpan τ h := by
  simp only [MovingSkew.Char2Der.vec_sum,MovingSkew.Char2Der.vec_smul,
    d.moving_deriv τ δ hδ, sum_add_distrib,smul_ite,smul_zero,sum_ite_eq,mem_univ,
    ite_true,add_sub_cancel_right]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (mem_rows _)

lemma compressed (hg : Generic τ) (hv : 2 ≤ v) {h : d.Pos} (hh : h ∈ high F d) :
    2 ≤ finrank F (d.rightSpan τ h) := by
  by_contra! hlt
  have hi : ¬ LinearIndependent F (d.movingRow τ h) := by
    intro hi
    unfold rightSpan at hlt
    rw [finrank_span_eq_card hi,Fintype.card_fin] at hlt
    omega
  rw [Fintype.linearIndependent_iff] at hi
  push Not at hi
  obtain ⟨c,he,l,hn⟩ := hi
  obtain ⟨δ,hδ⟩ := hg
  have hm := d.coeff_diff τ δ hδ h c l
  rw [he,MovingSkew.Char2Der.vec_zero,zero_sub,Submodule.neg_mem_iff,
    Submodule.smul_mem_iff _ hn] at hm
  exact hlt.not_ge ((mem_filter.mp hh).2.trans (Submodule.finrank_mono (d.right_eq τ h hm)))

lemma same_rows (hg : Generic τ) (h g : d.Pos) (he : d.rightSpan τ h = d.rightSpan τ g)
    (hz : rawRight F d h 0 ∉ d.rightSpan τ h) :
    ∃ c : F, ∀ k, d.movingRow τ g k = c • d.movingRow τ h k := by
  obtain ⟨δ,hδ⟩ := hg
  have hm (k : Fin v) := (mem_span_range_iff_exists_fun F).mp
    (show d.movingRow τ g k ∈ d.rightSpan τ h by rw [he]; exact mem_rows _)
  choose c hc using hm
  have hd (k l : Fin v) :
      (if l = k then rawRight F d g 0 else 0) - c k l • rawRight F d h 0 ∈ d.rightSpan τ h := by
    have hh := d.coeff_diff τ δ hδ h (c k) l
    rwa [hc,d.moving_deriv τ δ hδ] at hh
  have hoff (k l : Fin v) (hne : l ≠ k) : c k l = 0 := by
    by_contra hn
    have hh := hd k l
    rw [ite_eq_right hne,zero_sub,Submodule.neg_mem_iff,Submodule.smul_mem_iff _ hn] at hh
    exact hz hh
  by_cases hv : Nonempty (Fin v)
  · obtain ⟨i⟩ := hv
    refine ⟨c i i,fun k => ?_⟩
    have heq : c k k = c i i := by
      by_contra hn
      have hh := (d.rightSpan τ h).sub_mem (hd i i) (hd k k)
      rw [ite_eq_left rfl,ite_eq_left rfl,sub_sub_sub_cancel_left,← sub_smul,
        Submodule.smul_mem_iff _ (sub_ne_zero.mpr hn)] at hh
      exact hz hh
    rw [← hc k, sum_eq_single k,heq]
    · intro l _ hl; rw [hoff k l hl,zero_smul]
    · simp
  exact ⟨0,fun k => (hv ⟨k⟩).elim⟩

/-! Each block of the alternating defect is evaluated separately, but
all proportionality constants come from one quotient of the tuple space. -/

variable [NeZero n]

abbrev Tuple (v n t : ℕ) (F : Type) := Fin v × Out n t → F
abbrev Probe (d : Expansion v n t) (τ : Fin v → F) := Fin v × Fin v × d.Z τ

def wedge (a b : Fin n → F) (i j : Fin n) := a i * b j - a j * b i

def dualRow (q : d.Probe τ) (b : Fin v → Fin t → F) (i : Fin n) : F :=
  dotE (b q.1) (coeff F d 0 q.2.1 (d.A τ i * q.2.2.val))

def defect (q : d.Probe τ) (i j : Fin n) : Tuple v n t F →ₗ[F] F :=
  let f (i j : Fin n) : Tuple v n t F →ₗ[F] F :=
    (pairing (coeff F d 0 q.2.1 (d.A τ j * q.2.2.val))).comp
      (LinearMap.pi fun k => LinearMap.proj (q.1,i,k))
  f i j - f j i

def tupleOf (a : Fin n → F) (b : Fin v → Fin t → F) : Tuple v n t F :=
  fun p => a p.2.1 * b p.1 p.2.2

lemma defect_tuple (q : d.Probe τ) (i j : Fin n) (a : Fin n → F) (b : Fin v → Fin t → F) :
    d.defect τ q i j (tupleOf a b) = wedge a (d.dualRow τ q b) i j := by
  change dotE _ (a i • b q.1) - dotE _ (a j • b q.1) = _
  rw [dotE_comm,dotE_comm _ (a j • _),dotE_smul_left,dotE_smul_left]
  rfl

lemma defect_bundle (q : d.Probe τ) (i j : Fin n) {w : Tuple v n t F}
    (hw : w ∈ (d.bundle τ).range) : d.defect τ q i j w = 0 := by
  obtain ⟨x,rfl⟩ := hw
  change dotE _ (fun b => d.bundle τ x (q.1,i,b)) -
    dotE _ (fun b => d.bundle τ x (q.1,j,b)) = 0
  simp_rw [bundle_apply]
  rw [sub_eq_zero,dotE_comm,dotE_comm _ (fun b => d.C τ _ (j,b))]
  exact d.symmetry τ (x q.1).property q.2.2.property 0 q.2.1 i j

def generator (h : d.Pos) := tupleOf (d.dir τ h) (d.movingRow τ h)

omit [NeZero n] in
lemma gen_mem (h : d.Pos) : d.generator τ h ∈ d.P τ := by
  refine ⟨Pi.single h 1,?_⟩
  funext p
  simp [rowMap_apply,dotE,Pi.single_apply,productRows,generator,tupleOf,dir,movingRow]

omit [NeZero n] in
lemma dir_ne (hg : Generic τ) (h : d.Pos) : d.dir τ h ≠ 0 := by
  obtain ⟨i,hi⟩ := d.active τ hg h
  exact fun e => hi (congrFun e i)

omit [CharP F 2] [NeZero n] in
lemma wedge_elim {a b : Fin n → F} (ha : a ≠ 0)
    (he : ∀ i j, wedge a b i j = 0) : b ∈ F ∙ a := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at hi
  refine mem_span_singleton.mpr ⟨b i / a i,?_⟩
  funext j
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hi,mul_comm (b i),
    ← sub_eq_zero.mp (he i j),mul_comm]

lemma right_kill {Q : Submodule F (Fin n → F)} {h : d.Pos}
    (hQ : ∀ q, d.dualRow τ q (d.movingRow τ h) ∈ Q) :
    d.rightSpan τ h ≤ orthE (d.directions τ Q) := by
  apply span_le.mpr
  rintro _ ⟨k,rfl⟩
  intro b hb
  rw [dotE_comm]
  suffices hh : d.directions τ Q ≤ (pairing (d.movingRow τ h k)).ker from hh hb
  apply span_le.mpr
  rintro _ ⟨⟨u,y,l⟩,rfl⟩
  change dotE (d.movingRow τ h k) (coeff F d 0 l (d.α τ u.val * y.val)) = 0
  simp only [α,Fintype.linearCombination_apply,sum_mul,smul_mul_assoc,map_sum,map_smul,
    pair_sum,dotE_smul_right]
  exact (dotE_comm u.val _).trans (u.property _ (hQ (k,l,y)))

def Balanced (h : d.Pos) := d.generator τ h ∈ (d.bundle τ).range

lemma balanced_dual (hg : Generic τ) {h : d.Pos} (he : d.Balanced τ h) (q : d.Probe τ) :
    d.dualRow τ q (d.movingRow τ h) ∈ F ∙ d.dir τ h := by
  apply wedge_elim (d.dir_ne τ hg h)
  intro i j
  rw [← defect_tuple]
  exact d.defect_bundle τ q i j he

variable [NeZero t]

lemma right_growth (hg : Generic τ) {Q : Submodule F (Fin n → F)}
    {R : Submodule F (Fin t → F)} (hr : R ≤ orthE (d.directions τ Q)) :
    G (n - finrank F Q) (finrank F (d.Z τ)) + v * finrank F R ≤ v*t := by
  have he := finrank_add_finrank_orthE (d.directions τ Q)
  rw [Fintype.card_fin] at he
  exact (Nat.add_le_add (d.directions_bound τ hg Q)
    (Nat.mul_le_mul_left v (Submodule.finrank_mono hr))).trans_eq
    (by rw [← Nat.mul_add,he])

def AllBad (n t v z : ℕ) := v*t < G (n-1) z + v*2

lemma bad_pair (hg : Generic τ) (hv : 2 ≤ v)
    (hb : AllBad n t v (finrank F (d.Z τ)))
    {h : d.Pos} (hh : h ∈ high F d) {a : Fin n → F}
    (ha : a ≠ 0) (he : tupleOf a (d.movingRow τ h) ∈ (d.bundle τ).range) : False := by
  have he' := d.right_growth τ hg (Q := F ∙ a) (d.right_kill τ (h := h) fun q =>
    wedge_elim ha fun i j => by rw [← defect_tuple]; exact d.defect_bundle τ q i j he)
  rw [finrank_span_singleton ha] at he'
  exact hb.not_ge ((Nat.add_le_add_left (Nat.mul_le_mul_left v (d.compressed τ hg hv hh)) _).trans he')

def ZeroDefect := finrank F (d.P τ) = v * finrank F (d.E τ)
def SmallDefect := finrank F (d.P τ) ≤ v * finrank F (d.E τ) + 1

omit [NeZero n] [NeZero t] in
lemma balanced_all (h : d.ZeroDefect τ) (a : d.Pos) : d.Balanced τ a :=
  (Submodule.eq_of_le_of_finrank_le (d.bundle_le τ)
    ((show finrank F (d.P τ) = _ from h).trans (d.bundle_dim τ).symm).le).ge (d.gen_mem τ a)

theorem saturation (hg : Generic τ) (hv : 2 ≤ v)
    (hb : AllBad n t v (finrank F (d.Z τ))) (hz : d.ZeroDefect τ) :
    n*(v+1)*t ≤ d.s.card := by
  have he : high F d = ∅ := by
    apply eq_empty_of_forall_notMem
    intro h hh
    exact d.bad_pair τ hg hv hb hh (d.dir_ne τ hg h) (d.balanced_all τ hz h)
  simpa [he] using split_count F d

omit [NeZero n] [NeZero t] in
lemma two_high (hg : Generic τ) (ha : 1 < finrank F (d.highSpan τ)) :
    ∃ h ∈ high F d, ∃ k ∈ high F d, d.dir τ k ∉ F ∙ d.dir τ h := by
  have hn : (high F d).Nonempty := by
    by_contra h
    have hh := not_nonempty_iff_eq_empty.mp h
    have hl := span_card (F := F) (fun h : high F d => d.dir τ h.val)
    rw [Fintype.card_coe, show (high F d).card = 0 by rw [hh,card_empty]] at hl
    exact ha.not_ge (hl.trans (Nat.zero_le _))
  obtain ⟨h,hh⟩ := hn
  refine ⟨h,hh,?_⟩
  by_contra! h0
  have he : d.highSpan τ ≤ F ∙ d.dir τ h := span_le.mpr (by
    rintro _ ⟨k,rfl⟩; exact h0 k.val k.property)
  exact ha.not_ge ((Submodule.finrank_mono he).trans (finrank_span_singleton (d.dir_ne τ hg h)).le)

omit [NeZero n] [NeZero t] [CharP F 2] in
lemma pairdim_eq {a b : Fin n → F} (ha : a ≠ 0) (hb : b ∉ F ∙ a) :
    finrank F (span F {a,b}) = 2 := by
  have hl : F ∙ a < span F {a,b} := lt_of_le_not_ge
    ((span_singleton_le_iff_mem _ _).mpr (subset_span (by simp)))
    (fun h => hb (h (subset_span (by simp))))
  have h := Submodule.finrank_lt_finrank_of_lt hl
  rw [finrank_span_singleton ha] at h
  exact le_antisymm (pairDim _ _) h

omit [NeZero n] [NeZero t] [CharP F 2] in
lemma wedge_plane {a b x y : Fin n → F} {c : F}
    (ha : a ≠ 0) (hb : b ∉ F ∙ a)
    (he : ∀ i j, wedge a x i j = c * wedge b y i j) :
    x ∈ span F {a,b} := by
  have hn : ¬ ∀ i j, wedge a b i j = 0 := fun h => hb (wedge_elim ha h)
  push Not at hn
  obtain ⟨i,j,hij⟩ := hn
  apply (Submodule.smul_mem_iff _ hij).mp
  refine mem_span_pair.mpr ⟨b j*x i - b i*x j, c*(b i*y j - b j*y i),?_⟩
  funext k
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,wedge]
  have hi := he i k
  have hj := he j k
  unfold wedge at hi hj
  linear_combination -b j * hi + b i * hj

def Narrow (n t v z : ℕ) := v*t < G (n-2) z + v*3

lemma common_two (hg : Generic τ) (hv : 2 ≤ v) (hn : Narrow n t v (finrank F (d.Z τ)))
    {h k : d.Pos} (hh : h ∈ high F d) (hk : k ∈ high F d)
    {Q : Submodule F (Fin n → F)} (hd : finrank F Q = 2)
    (h1 : ∀ q, d.dualRow τ q (d.movingRow τ h) ∈ Q)
    (h2 : ∀ q, d.dualRow τ q (d.movingRow τ k) ∈ Q) :
    d.rightSpan τ h = d.rightSpan τ k ∧ finrank F (d.rightSpan τ h) = 2 := by
  let R := orthE (d.directions τ Q)
  have he : finrank F R ≤ 2 := by
    by_contra! h3
    have e := d.right_growth τ hg (Q := Q) (R := R) le_rfl
    rw [hd] at e
    exact hn.not_ge ((Nat.add_le_add_left (Nat.mul_le_mul_left v h3) _).trans e)
  have ha := d.compressed τ hg hv hh
  have hb := d.compressed τ hg hv hk
  have h₁ := Submodule.eq_of_le_of_finrank_le (d.right_kill τ (h := h) h1) (he.trans ha)
  have h₂ := Submodule.eq_of_le_of_finrank_le (d.right_kill τ (h := k) h2) (he.trans hb)
  exact ⟨h₁.trans h₂.symm, le_antisymm (h₁ ▸ he) ha⟩

omit [NeZero t] in
lemma dual_mono {h k : d.Pos} (hl : d.rightSpan τ k ≤ d.rightSpan τ h)
    {Q : Submodule F (Fin n → F)} (hx : ∀ q, d.dualRow τ q (d.movingRow τ h) ∈ Q)
    (q : d.Probe τ) : d.dualRow τ q (d.movingRow τ k) ∈ Q := by
  let f := rowMap fun i => coeff F d 0 q.2.1 (d.A τ i * q.2.2.val)
  have he (a : d.Pos) (l : Fin v) :
      f (d.movingRow τ a l) = d.dualRow τ (l,q.2) (d.movingRow τ a) :=
    funext fun i => dotE_comm (coeff F d 0 q.2.1 (d.A τ i * q.2.2.val)) (d.movingRow τ a l)
  rw [← show d.dualRow τ (q.1,q.2) (d.movingRow τ k) = _ from rfl, ← he]
  suffices hh : d.rightSpan τ h ≤ Q.comap f from hh (hl (mem_rows _))
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.mem_comap.mpr ((he h i).symm ▸ hx (i,q.2))

theorem one_direction (hg : Generic τ) (hv : 2 ≤ v) (hz : d.ZeroDefect τ)
    (hn : Narrow n t v (finrank F (d.Z τ)))
    (hw : v*t < G n (finrank F (d.Z τ)) + v*2) : finrank F (d.highSpan τ) ≤ 1 := by
  by_contra! ha
  obtain ⟨h,hh,k,hk,hne⟩ := d.two_high τ hg ha
  have h1 := d.balanced_dual τ hg (d.balanced_all τ hz h)
  have h2 := d.balanced_dual τ hg (d.balanced_all τ hz k)
  have he := d.common_two τ hg hv hn hh hk (pairdim_eq (d.dir_ne τ hg h) hne)
    (fun q => (span_mono (by simp : ({d.dir τ h} : Set _) ⊆ {d.dir τ h,d.dir τ k})) (h1 q))
    (fun q => (span_mono (by simp : ({d.dir τ k} : Set _) ⊆ {d.dir τ h,d.dir τ k})) (h2 q))
  have hl : d.rightSpan τ h ≤ orthE (d.directions τ ⊥) := by
    apply d.right_kill τ
    intro q
    obtain ⟨c,hc⟩ := mem_span_singleton.mp (d.dual_mono τ he.1.le h2 q)
    by_cases h0 : c = 0
    · simp [← hc,h0]
    exact (hne ((Submodule.smul_mem_iff _ h0).mp (hc.symm ▸ h1 q))).elim
  have ht := d.right_growth τ hg hl
  rw [finrank_bot,Nat.sub_zero,he.2] at ht
  exact hw.not_ge ht

lemma bad (hg : Generic τ) (hv : 2 ≤ v) (hb : AllBad n t v (finrank F (d.Z τ)))
    {h : d.Pos} (hh : h ∈ high F d) : ¬ d.Balanced τ h :=
  d.bad_pair τ hg hv hb hh (d.dir_ne τ hg h)

omit [NeZero t] [NeZero n] in
lemma residue (hr : d.SmallDefect τ) {h : d.Pos} (hh : ¬ d.Balanced τ h) (g : d.Pos) :
    ∃ c : F, d.generator τ g - c • d.generator τ h ∈ (d.bundle τ).range :=
  nextLine (d.bundle_le τ) (by rw [bundle_dim]; exact hr) (d.gen_mem τ h) hh (d.gen_mem τ g)

omit [NeZero t] in
lemma residue_dual (hg : Generic τ) (hr : d.SmallDefect τ) {h k : d.Pos}
    (hk : ¬ d.Balanced τ k) (hne : d.dir τ k ∉ F ∙ d.dir τ h)
    (q : d.Probe τ) :
    d.dualRow τ q (d.movingRow τ h) ∈ span F {d.dir τ h,d.dir τ k} := by
  obtain ⟨c,hc⟩ := d.residue τ hr hk h
  refine wedge_plane (c := c) (y := d.dualRow τ q (d.movingRow τ k)) (d.dir_ne τ hg h) hne ?_
  intro i j
  have he := d.defect_bundle τ q i j hc
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero,generator,generator,defect_tuple,defect_tuple] at he
  exact he

omit [NeZero t] [NeZero n] [CharP F 2] in
lemma independent_swap {a b : Fin n → F} (ha : a ≠ 0) (hb : b ∉ F ∙ a) : a ∉ F ∙ b := by
  intro h
  have he : span F {a,b} ≤ F ∙ b := span_le.mpr (by
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
    exact ⟨h,mem_span_singleton_self _⟩)
  have := (Submodule.finrank_mono he).trans (lineDim _)
  rw [pairdim_eq ha hb] at this
  omega

/-- All high first labels are in the support of a fixed nonzero
alternating component. We express that support using its two factors. -/
theorem one_defect_left (hg : Generic τ) (hv : 2 ≤ v)
    (hb : AllBad n t v (finrank F (d.Z τ))) (hr : d.SmallDefect τ) :
    finrank F (d.highSpan τ) ≤ 2 := by
  by_cases ha : finrank F (d.highSpan τ) ≤ 1
  · omega
  obtain ⟨h,hh,_,_,_⟩ := d.two_high τ hg (by omega)
  let a := d.dir τ h
  have hn := d.dir_ne τ hg h
  have he : ∃ q, d.dualRow τ q (d.movingRow τ h) ∉ F ∙ a := by
    by_contra! h0
    have H := d.right_growth τ hg (d.right_kill τ (h := h) h0)
    rw [finrank_span_singleton hn] at H
    exact hb.not_ge ((Nat.add_le_add_left (Nat.mul_le_mul_left v (d.compressed τ hg hv hh)) _).trans H)
  obtain ⟨q,hq⟩ := he
  let b := d.dualRow τ q (d.movingRow τ h)
  refine (Submodule.finrank_mono (show d.highSpan τ ≤ span F {a,b} from ?_)).trans (pairDim _ _)
  apply span_le.mpr
  rintro _ ⟨⟨k,hk⟩,rfl⟩
  let c := d.dir τ k
  change c ∈ span F {a,b}
  by_cases hc : c ∈ F ∙ a
  · exact (span_singleton_le_iff_mem _ _).mpr (subset_span (by simp)) hc
  have hbc : b ∈ span F {a,c} := d.residue_dual τ hg hr (d.bad τ hg hv hb hk) hc q
  have hl : span F {a,b} ≤ span F {a,c} := span_le.mpr (by
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
    exact ⟨subset_span (by simp),hbc⟩)
  rw [Submodule.eq_of_le_of_finrank_le hl ((pairDim _ _).trans (pairdim_eq hn hq).ge)]
  exact subset_span (by simp)

lemma high_pair (hg : Generic τ) (hv : 2 ≤ v)
    (hb : AllBad n t v (finrank F (d.Z τ))) (hr : d.SmallDefect τ)
    (hn : Narrow n t v (finrank F (d.Z τ)))
    {h k : d.Pos} (hh : h ∈ high F d) (hk : k ∈ high F d) (hne : d.dir τ k ∉ F ∙ d.dir τ h) :
    d.rightSpan τ h = d.rightSpan τ k ∧ finrank F (d.rightSpan τ h) = 2 ∧
    rawSpace F d h ≤ d.rightSpan τ h := by
  obtain ⟨he,hd⟩ := d.common_two τ hg hv hn hh hk (pairdim_eq (d.dir_ne τ hg h) hne)
    (d.residue_dual τ hg hr (d.bad τ hg hv hb hk) hne)
    (by
      rw [Set.pair_comm]
      exact d.residue_dual τ hg hr (d.bad τ hg hv hb hh)
        (independent_swap (d.dir_ne τ hg h) hne))
  refine ⟨he,hd,d.right_eq τ h ?_⟩
  by_contra h0
  obtain ⟨c,hc⟩ := d.same_rows τ hg h k he h0
  obtain ⟨e,he'⟩ := d.residue τ hr (d.bad τ hg hv hb hh) k
  have hc0 : c ≠ 0 := by
    intro hz
    apply d.bad τ hg hv hb hk
    have heq : d.generator τ k = 0 := by
      funext p; simp [generator,tupleOf,hc,hz]
    unfold Balanced
    rw [heq]; exact zero_mem _
  have hx : c • d.dir τ k - e • d.dir τ h ≠ 0 := by
    intro h1
    apply hne
    exact (Submodule.smul_mem_iff _ hc0).mp (mem_span_singleton.mpr ⟨e,(sub_eq_zero.mp h1).symm⟩)
  apply d.bad_pair τ hg hv hb hh hx
  convert he' using 1
  funext p
  simp only [tupleOf, generator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,hc]
  ring

/-- A common two-space is forced on the right, or all moving left
directions already coincide. The derivative comparison actually works
for any number of blocks with compressed rank two. -/
theorem one_defect_right (hg : Generic τ) (hv : 2 ≤ v)
    (hb : AllBad n t v (finrank F (d.Z τ))) (hr : d.SmallDefect τ)
    (hn : Narrow n t v (finrank F (d.Z τ))) :
    finrank F (d.highSpan τ) ≤ 1 ∨
    (n*(v+1)*t ≤ d.s.card + (high F d).card ∧
      (v+1)*(t-2)*n + (high F d).card ≤ d.s.card) := by
  refine or_iff_not_imp_left.mpr fun ha => ?_
  obtain ⟨h,hh,k,hk,hne⟩ := d.two_high τ hg (lt_of_not_ge ha)
  have H := d.high_pair τ hg hv hb hr hn hh hk hne
  apply split_right F d _ H.2.1.le
  intro g hgg
  by_cases h0 : d.dir τ h ∈ F ∙ d.dir τ g
  · have h1 : d.dir τ k ∉ F ∙ d.dir τ g := by
      have he := Submodule.eq_of_le_of_finrank_le
        ((span_singleton_le_iff_mem _ _).mpr h0)
        ((lineDim _).trans (finrank_span_singleton (d.dir_ne τ hg h)).ge)
      rwa [← he]
    have H' := d.high_pair τ hg hv hb hr hn hgg hk h1
    exact H'.2.2.trans (H'.1.trans H.1.symm).le
  have H' := d.high_pair τ hg hv hb hr hn hgg hh h0
  exact H'.2.2.trans H'.1.le

end Expansion

/-! ## The inherited skew estimate

Filter the two products along the same flag in U. When a new direction b
is added to A, the map h ↦ bh mod AH kills AV. On the first plane there
is additional overlap, measured by the conductor of H. This computes the
skew lower bound by rank-nullity without choosing alternating coordinates.
-/

section Flag
variable {F I : Type} [Field F] [Fintype I]
variable {A U V H : Submodule F (I → F)}

omit [Fintype I] in
lemma grow_le (h : A ≤ U) : A * V ≤ U * V :=
  Submodule.mul_le.mpr fun _ ha _ hv => mul_mem_mul (h ha) hv

omit [Fintype I] in
lemma piece_le {b : I → F} (hb : b ∈ U) (V : Submodule F (I → F)) :
    V.map (diagMul b) ≤ U * V := by
  rintro _ ⟨x,hx,rfl⟩
  exact mul_mem_mul hb hx

omit [Fintype I] in
lemma singleton_mul (b : I → F) (V : Submodule F (I → F)) :
    (F ∙ b) * V = V.map (diagMul b) := by
  rw [span_singleton_mul]
  rfl

lemma quotient_dim (h : A ≤ U) :
    finrank F (U.map A.mkQ) + finrank F A = finrank F U := by
  have he := mapDim U A.mkQ
  rwa [ker_mkQ,inf_eq_right.mpr h] at he

lemma mod_dim (A U : Submodule F (I → F)) :
    finrank F (U.map A.mkQ) + finrank F A = finrank F ↥(A ⊔ U) := by
  have he := quotient_dim (show A ≤ A ⊔ U from le_sup_left)
  have hz : A.map A.mkQ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero A).mpr hx
  rwa [Submodule.map_sup,hz,bot_sup_eq] at he

omit [Fintype I] in
lemma conductor_step (A V : Submodule F (I → F)) (b : I → F) :
    conductor (A ⊔ F ∙ b) V = conductor A V ⊓ V.comap (diagMul b) := by
  ext x
  constructor
  · intro hx
    exact ⟨fun a ha => hx a (mem_sup_left ha), hx b (mem_sup_right (mem_span_singleton_self _))⟩
  · rintro ⟨h,hb⟩ a ha
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
    rw [add_mul,smul_mul_assoc]
    exact V.add_mem (h u hu) (V.smul_mem _ hb)

lemma plane_count (V : Submodule F (I → F)) {L : I → F} (hl : ∀ i, L i ≠ 0) (u : I → F) :
    finrank F ↥(((F ∙ L) ⊔ F ∙ u) * V) + finrank F (conductor (F ∙ L ⊔ F ∙ u) V) =
      2 * finrank F V := by
  let J := V.map (diagMul L)
  let T := J.mkQ.comp (diagMul u)
  have hd : finrank F J = finrank F V := by
    apply mapInj
    intro x _ h
    exact funext fun i => (mul_eq_zero.mp (show L i * x i = 0 from congrFun h i)).resolve_left (hl i)
  have hs : (conductor (F ∙ L ⊔ F ∙ u) V).map (diagMul L) = V ⊓ T.ker := by
    ext x
    rw [conductor_step]
    constructor
    · rintro ⟨w,⟨hw,hu⟩,rfl⟩
      refine ⟨hw L (mem_span_singleton_self _), (Submodule.Quotient.mk_eq_zero J).mpr ?_⟩
      exact ⟨u*w,hu,show L * (u*w) = u * (L*w) by ac_rfl⟩
    · rintro ⟨hx,hT⟩
      obtain ⟨y,hy,he⟩ := (Submodule.Quotient.mk_eq_zero J).mp
        (show J.mkQ (u*x) = 0 from hT)
      let w := fun i => x i / L i
      have hw : L*w = x := funext fun i => mul_div_cancel₀ _ (hl i)
      refine ⟨w,⟨?_,?_⟩,hw⟩
      · intro a ha
        obtain ⟨c,rfl⟩ := mem_span_singleton.mp ha
        rw [smul_mul_assoc,hw]
        exact V.smul_mem _ hx
      · have : u*w = y := by
          apply funext
          intro i
          apply mul_left_cancel₀ (hl i)
          exact congrFun (show L * (u*w) = L*y by
            rw [show L*y = u*x from he,← hw]; ac_rfl) i
        change u*w ∈ V
        rwa [this]
  have hi : finrank F ↥(V ⊓ T.ker) = finrank F (conductor (F ∙ L ⊔ F ∙ u) V) := by
    rw [← hs]
    apply mapInj
    intro x _ h
    exact funext fun i => (mul_eq_zero.mp (show L i * x i = 0 from congrFun h i)).resolve_left (hl i)
  have he := mod_dim J (V.map (diagMul u))
  rw [← Submodule.map_comp,hd] at he
  rw [Submodule.sup_mul,singleton_mul,singleton_mul]
  have h := mapDim V T
  rw [hi] at h
  change finrank F ↥(J ⊔ V.map (diagMul u)) + _ = _
  unfold T at h
  omega

lemma conductor_cost (incl : U * V ≤ H) (ha : A ≤ U) {l : ℕ}
    (hl : finrank F A + l = finrank F U) :
    finrank F (conductor A V) + l * finrank F V ≤
      finrank F (conductor U V) + l * finrank F (conductor A H) := by
  induction l generalizing A with
  | zero =>
    rw [Submodule.eq_of_le_of_finrank_le ha (by omega)]
    simp
  | succ l ih =>
    obtain ⟨b,hb,hb'⟩ := IsConcreteLE.exists_of_lt
      (lt_of_le_of_ne ha (by intro h; rw [h] at hl; omega))
    let B := A ⊔ F ∙ b
    have hB : B ≤ U := sup_le ha ((span_singleton_le_iff_mem _ _).mpr hb)
    have hAB : A ≤ B := le_sup_left
    have hc : conductor B H ≤ conductor A H := fun _ hx a ha => hx a (hAB ha)
    have hh := ih hB (by unfold B; rw [finrank_sup_span_singleton hb']; omega)
    have hh' := Nat.mul_le_mul_left l (Submodule.finrank_mono hc)
    have hv : V ≤ conductor A H := fun _ hx _ hy => incl (mul_mem_mul (ha hy) hx)
    have hi : (conductor A V).map (diagMul b) ≤ conductor A H := by
      rintro _ ⟨x,hx,rfl⟩ a hu
      change a * (b*x) ∈ H
      rw [mul_left_comm]
      exact incl (mul_mem_mul hb (hx a hu))
    have hm := Submodule.finrank_mono (map_mono (f := V.mkQ) hi)
    have he := mapDim (conductor A V) (V.mkQ.comp (diagMul b))
    rw [LinearMap.ker_comp,ker_mkQ,← conductor_step,Submodule.map_comp] at he
    have hd := quotient_dim hv
    rw [Nat.succ_mul,Nat.succ_mul]
    unfold B at *
    omega

def jump (A V : Submodule F (I → F)) (b : I → F) :=
  finrank F ((V.map (diagMul b)).map (A*V).mkQ)

lemma jump_eq (A V : Submodule F (I → F)) (b : I → F) :
    jump A V b + finrank F ↥(A*V) = finrank F ↥((A ⊔ F ∙ b)*V) := by
  rw [Submodule.sup_mul,singleton_mul]
  exact mod_dim _ _

lemma large_jump (ha : A ≤ U) (V : Submodule F (I → F)) {l : ℕ}
    (hl : finrank F A + (l+1) = finrank F U) :
    ∃ b ∈ U, b ∉ A ∧ finrank F ↥(U*V) ≤ finrank F ↥(A*V) + (l+1) * jump A V b := by
  let P := fun i => ∃ b ∈ U, b ∉ A ∧ jump A V b = i
  have bound (b : I → F) : jump A V b ≤ finrank F V :=
    (finrank_map_le _ _).trans (finrank_map_le _ _)
  obtain ⟨x,hx,hx'⟩ := IsConcreteLE.exists_of_lt
    (lt_of_le_of_ne ha (by intro h; rw [h] at hl; omega))
  obtain ⟨b,hb,hb',he⟩ := Nat.findGreatest_spec (P := P) (bound x) ⟨x,hx,hx',rfl⟩
  refine ⟨b,hb,hb',?_⟩
  suffices ∀ (k : ℕ) (B : Submodule F (I → F)), A ≤ B → B ≤ U →
      finrank F B + k = finrank F U →
      finrank F ↥(U*V) ≤ finrank F ↥(B*V) + k * jump A V b from this _ _ le_rfl ha hl
  intro k
  induction k with
  | zero =>
    intro B _ hB hd
    rw [Submodule.eq_of_le_of_finrank_le hB (by omega)]
    simp
  | succ k ih =>
    intro B hA hB hd
    obtain ⟨y,hy,hy'⟩ := IsConcreteLE.exists_of_lt
      (lt_of_le_of_ne hB (by intro h; rw [h] at hd; omega))
    have hj : jump A V y ≤ jump A V b := he.symm ▸
      Nat.le_findGreatest (P := P) (bound y) ⟨y,hy,fun h => hy' (hA h),rfl⟩
    have hj' : jump B V y ≤ jump A V y := by
      have h := mapDim (V.map (diagMul y)) (A*V).mkQ
      have h' := mapDim (V.map (diagMul y)) (B*V).mkQ
      rw [ker_mkQ] at h h'
      have hi := Submodule.finrank_mono (inf_le_inf_left (V.map (diagMul y)) (grow_le (V := V) hA))
      unfold jump
      omega
    have := ih (B ⊔ F ∙ y) (le_sup_of_le_left hA) (sup_le hB
      ((span_singleton_le_iff_mem _ _).mpr hy)) (by rw [finrank_sup_span_singleton hy']; omega)
    rw [← jump_eq] at this
    rw [Nat.succ_mul]
    omega

lemma flag_bound (incl : U * V ≤ H) (ha : A ≤ U) {l : ℕ}
    (hl : finrank F A + l = finrank F U) :
    2 * finrank F ↥(U*H) + l * (finrank F ↥(A*V) + finrank F ↥(U*V)) + finrank F ↥(A*V) ≤
    2 * finrank F ↥(A*H) + 2*l * finrank F H + finrank F ↥(U*V) := by
  induction l generalizing A with
  | zero =>
    rw [Submodule.eq_of_le_of_finrank_le ha (by omega)]
    simp
  | succ l ih =>
    obtain ⟨b,hb,hb',hj⟩ := large_jump ha V hl
    have h := ih (A := A ⊔ F ∙ b) (sup_le ha ((span_singleton_le_iff_mem _ _).mpr hb))
      (by rw [finrank_sup_span_singleton hb']; omega)
    have hi : A*V ≤ H ⊓ ((A*H).mkQ.comp (diagMul b)).ker := by
      refine le_inf ((grow_le ha).trans incl) ?_
      apply Submodule.mul_le.mpr
      intro a ha x hx
      apply (Submodule.Quotient.mk_eq_zero (A*H)).mpr
      change b * (a*x) ∈ A * H
      rw [mul_left_comm]
      exact mul_mem_mul ha (incl (mul_mem_mul hb hx))
    have he := mapDim H ((A*H).mkQ.comp (diagMul b))
    rw [Submodule.map_comp] at he
    have hc : jump A H b + finrank F ↥(A*V) ≤ finrank F H :=
      (Nat.add_le_add_left (Submodule.finrank_mono hi) _).trans_eq he
    rw [← jump_eq,← jump_eq] at h
    linarith

end Flag

/-! ## Pair ranks by shortening

The coordinates used to shorten V are chosen on the kernel of a tangent
projection. The remaining n-dimensional subspace thus retains all the
selected tangent coordinates. -/

section Shortening
variable {F I : Type} [Field F] [Fintype I] {U V : Submodule F (I → F)} {a b k : ℕ}

lemma shorten (V : Submodule F (I → F)) (π : (I → F) →ₗ[F] (Fin a → F))
    (hπ : V.map π = ⊤) :
    ∃ (g : Fin (finrank F V - a) → I) (S : Submodule F (I → F)),
      (∀ y : Fin (finrank F V - a) → F, ∃ x ∈ V, ∀ i, x (g i) = y i) ∧ S ≤ V ∧ finrank F S = a ∧
      (∀ x ∈ S, ∀ i, x (g i) = 0) ∧ (∀ x ∈ S, π x = 0 → x = 0) := by
  let J := V ⊓ π.ker
  have hi := mapDim V π
  rw [hπ,finrank_top,finrank_pi,Fintype.card_fin] at hi
  have hj : finrank F V - a = finrank F J := by unfold J; omega
  obtain ⟨g,hg⟩ := SkewAugmentation.exists_surj_coords J _ hj.le
  let R := LinearMap.funLeft F F g
  let S := V ⊓ R.ker
  have hs : ∀ y, ∃ x ∈ J, R x = y := by
    intro y
    obtain ⟨x,hx⟩ := hg y
    exact ⟨x,x.property,hx⟩
  have top : V.map R = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,hx,e⟩ := hs y
    exact ⟨x,hx.1,e⟩
  have hd : finrank F S = a := by
    have h := mapDim V R
    rw [top,finrank_top,finrank_pi,Fintype.card_fin] at h
    unfold S
    omega
  refine ⟨g,S,?_,inf_le_left,hd,fun x hx i => congrFun (show R x = 0 from hx.2) i,?_⟩
  · intro y
    obtain ⟨x,hx,e⟩ := hs y
    exact ⟨x,hx.1,congrFun e⟩
  · intro x hx hx'
    have hk : J.map R = ⊤ := top_unique fun y _ => hs y
    have hr := mapDim J R
    rw [hk,finrank_top,finrank_pi,Fintype.card_fin] at hr
    have h0 : J ⊓ R.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have h : x ∈ J ⊓ R.ker := ⟨⟨hx.1,hx'⟩,hx.2⟩
    rwa [h0,mem_bot] at h

lemma full_eval {g : Fin b → I} (hg : ∀ y : Fin b → F, ∃ x ∈ V, ∀ i, x (g i) = y i)
    {L : I → F} (hL : ∀ i, L i ≠ 0) {P : Submodule F (I → F)}
    (hp : V.map (diagMul L) ≤ P) :
    b + finrank F ↥(P ⊓ (LinearMap.funLeft F F g).ker) = finrank F P := by
  let R := LinearMap.funLeft F F g
  have ht : P.map R = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,hx,e⟩ := hg (fun i => y i / L (g i))
    refine ⟨L*x,hp ⟨x,hx,rfl⟩,funext fun i => ?_⟩
    change L (g i) * x (g i) = y i
    rw [e,mul_div_cancel₀ _ (hL _)]
  have he := mapDim P R
  rwa [ht,finrank_top,finrank_pi,Fintype.card_fin] at he

/-- If all generic pairs have minimal rank, shortening on b ≥ k
independent coordinates costs b dimensions in the whole product. -/
lemma pair_short [Infinite F] (reg : Regular U V)
    (act : ∀ i, ∃ x ∈ U, x i ≠ 0) (hk : k < finrank F U)
    {g : Fin b → I} (hg : ∀ y : Fin b → F, ∃ x ∈ V, ∀ i, x (g i) = y i)
    (hb : k ≤ b) {S : Submodule F (I → F)} (hs : S ≤ V)
    (hS : ∀ x ∈ S, ∀ i, x (g i) = 0)
    (upper : ∀ L ∈ U, (∀ i, L i ≠ 0) → ∀ u ∈ U,
      finrank F ↥((F ∙ L ⊔ F ∙ u)*V) ≤ finrank F V + k) :
    b + finrank F ↥(U*S) ≤ finrank F V + k ∧
    ∃ L ∈ U, (∀ i, L i ≠ 0) ∧ ∃ u ∈ U, finrank F V + k ≤ finrank F ↥((F ∙ L ⊔ F ∙ u)*V) := by
  let j := Fin.castLE hb
  let R := LinearMap.funLeft F F (g ∘ j)
  have hj : ∀ y : Fin k → F, ∃ x ∈ V, ∀ i, x ((g ∘ j) i) = y i := by
    intro y
    obtain ⟨x,hx,e⟩ := hg (Function.extend j y 0)
    exact ⟨x,hx,fun i => (e (j i)).trans ((Fin.castLE_injective hb).extend_apply y 0 i)⟩
  have hd := mapDim U R
  have hr := (U.map R).finrank_le
  rw [finrank_pi,Fintype.card_fin] at hr
  obtain ⟨u,⟨hu,hu'⟩,hne⟩ := nonzero (P := U ⊓ R.ker) (by omega)
  let Y := V.map (diagMul u)
  have hy : finrank F Y = finrank F V :=
    mapInj _ _ fun x hx e => (reg u hu x hx e).resolve_left hne
  let P := fun L => V.map (diagMul L) ⊔ Y
  have hp (L) (hl : L ∈ U) (hn : ∀ i, L i ≠ 0) : finrank F (P L) ≤ finrank F V + k := by
    have hd' := upper L hl hn u hu
    rw [Submodule.sup_mul,singleton_mul,singleton_mul] at hd'
    exact hd'
  have killed (L) : Y ≤ P L ⊓ R.ker := by
    refine le_inf le_sup_right ?_
    rintro _ ⟨y,_,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change u (g (j i)) * y (g (j i)) = 0
    rw [show u (g (j i)) = 0 from congrFun (show R u = 0 from hu') i,zero_mul]
  have hinc : U*S ≤ Y := by
    apply Submodule.mul_le.mpr
    intro w hw x hx
    let D := (Y.comap (diagMul x)).comap U.subtype
    have ht : D = ⊤ := by
      apply MovingSkew.subspace_eq_top_of_avoiding_subspaces univ
        (fun i => ((LinearMap.proj i).comp U.subtype).ker)
      · intro i _ h
        obtain ⟨z,hz,hz'⟩ := act i
        exact hz' (LinearMap.mem_ker.mp (show (⟨z,hz⟩ : U) ∈
          ((LinearMap.proj i).comp U.subtype).ker by rw [h]; trivial))
      · intro L hL
        have hn : ∀ i, L.val i ≠ 0 := fun i => hL i (mem_univ i)
        have hc := full_eval hj hn (P := P L) le_sup_left
        have he : Y = P L ⊓ R.ker := by
          apply Submodule.eq_of_le_of_finrank_le
          · exact killed L
          · have := hp L L.property hn
            change k + finrank F ↥(P L ⊓ R.ker) = _ at hc
            omega
        change x * L.val ∈ Y
        rw [mul_comm,he]
        refine ⟨mem_sup_left ⟨x,hs hx,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
        funext i
        change L.val (g (j i)) * x (g (j i)) = 0
        rw [hS x hx,mul_zero]
    rw [mul_comm]
    exact (show (⟨w,hw⟩ : U) ∈ D by rw [ht]; trivial)
  obtain ⟨L,hL,hneL⟩ := genericWord U
  have hn := fun i => hneL i (act i)
  have h := full_eval hg hn (P := P L) le_sup_left
  have hi : U * S ≤ P L ⊓ (LinearMap.funLeft F F g).ker := by
    refine le_inf (le_sup_of_le_right hinc) (Submodule.mul_le.mpr ?_)
    intro a _ x hx
    apply LinearMap.mem_ker.mpr
    funext i
    change a (g i) * x (g i) = 0
    rw [hS x hx,mul_zero]
  refine ⟨(Nat.add_le_add_left (Submodule.finrank_mono hi) _).trans (h.le.trans (hp L hL hn)),
    L,hL,hn,u,hu,?_⟩
  have hc := full_eval hj hn (P := P L) le_sup_left
  have hi' := killed L
  rw [Submodule.sup_mul,singleton_mul,singleton_mul,add_comm,← hy]
  exact (Nat.add_le_add_left (Submodule.finrank_mono hi') k).trans_eq hc

end Shortening

lemma unit_independent {F X I : Type} [Field F] [AddCommGroup X] [Module F X]
    [Fintype I] [DecidableEq I] {x : I → X} {g : X →ₗ[F] (I → F)}
    (h : ∀ i, g (x i) = Pi.single i 1) : LinearIndependent F x := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hh := congrFun (congrArg g ha) i
  simpa [map_sum,Finset.sum_apply,h,Pi.single_apply] using hh

lemma unit_full {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    {S : Submodule F (I → F)} (h : ∀ i, Pi.single i 1 ∈ S) : S = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun F I).span_eq]
  exact span_le.mpr (by rintro _ ⟨i,rfl⟩; rw [Pi.basisFun_apply]; exact h i)

namespace Expansion
variable {v n t : ℕ} (d : Expansion v n t) {F : Type} [Field F] [CharP F 2] (τ : Fin v → F)

lemma dimV [NeZero n] : finrank F (d.V τ) = v*t := by
  have hi : LinearIndependent F (fun p : Fin v × Fin t => d.B τ p.1 p.2) := by
    apply unit_independent (g := β F d)
    rintro ⟨l,j⟩
    funext ⟨k,i⟩
    change coeff F d 0 k (d.B τ l j) i = _
    rw [coeff_B]
    by_cases h : k = l <;> simp [h,Pi.single_apply]
  rw [V,finrank_span_eq_card hi]
  simp

lemma inside : d.U τ * d.V τ ≤ orthE (N F d) :=
  Submodule.mul_le.mpr fun _ hu _ hv _ hw => d.orthogonal τ hw hu hv

lemma dual_dim : finrank F ↥(d.U τ * orthE (N F d)) + finrank F (d.D τ) = d.s.card := by
  have he : d.D τ = orthE (d.U τ * orthE (N F d)) := by
    ext x
    constructor
    · intro hx
      have hh : d.U τ * orthE (N F d) ≤ (pairing x).ker := by
        apply Submodule.mul_le.mpr
        intro a ha b hb
        change dotE x (a*b) = 0
        rw [dot_move',mul_comm x]
        exact hb _ (hx a ha)
      intro w hw
      rw [dotE_comm]
      exact hh hw
    · intro hx a ha
      rw [← orthE_orthE (N F d)]
      intro b hb
      rw [dotE_comm,dot_move]
      exact hx _ (mul_mem_mul ha hb)
  rw [he,finrank_add_finrank_orthE,Fintype.card_coe]

lemma sliceX (i p : Fin n) (l : Fin v) (q : Fin t)
    {x : d.Pos → F} (hx : x ∈ d.V τ) :
    dotE (W F d (p,q)) (X F d l.succ i * x) =
      if p = i then coeff F d p l x q else 0 := by
  by_cases h : p = i
  · rw [ite_eq_left h,h,coeff,rowMap_apply,dot_move']
  · rw [ite_eq_right h,← d.recoverB τ i hx,mul_sum,pair_sum]
    apply sum_eq_zero
    intro k _
    rw [mul_sum,pair_sum]
    apply sum_eq_zero
    intro j _
    rw [mul_smul_comm,dotE_smul_right,rawB]
    simp [Ne.symm h]

lemma coeff_eq (p i : Fin n) (l : Fin v) {x : d.Pos → F} (hx : x ∈ d.V τ) :
    coeff F d p l x = coeff F d i l x := by
  rw [← d.recoverB τ i hx]
  simp only [map_sum,map_smul,coeff_B]

/-- The gap form of the moving-equivalence theorem, with the two
lists interchanged so the derivative falls on the first input. -/
lemma tangent_gap {I J : Type} [Fintype I] [Fintype J] [Infinite F] (hn : 4 ≤ n)
    (U V : Submodule F (I → F)) (hu : finrank F U = n) (hv : finrank F V = n)
    (reg : Regular U V) (au : ∀ i, ∃ u ∈ U, u i ≠ 0) (av : ∀ i, ∃ x ∈ V, x i ≠ 0)
    (δ : MovingSkew.Char2Der F) (w : (I → F) →ₗ[F] (J → F))
    (der : ∀ x, δ.vec (w x) = w (δ.vec x)) (kill : ∀ a ∈ U, ∀ b ∈ V, w (a*b) = 0)
    (u x : Fin n → I → F) (su : span F (Set.range u) = U) (sx : span F (Set.range x) = V)
    (hi : LinearIndependent F (fun p : Fin n × Fin n => w (x p.1 * δ.vec (u p.2)))) :
    2*n ≤ finrank F ↥(U*V) := by
  by_contra! h
  let C : MovingSkew.TangentCtx F I n := {
    hm := hn
    U := V
    V := U
    hdimU := hv
    hdimV := hu
    hno_zd := fun b hb a ha e => (reg a ha b hb ((mul_comm _ _).trans e)).symm
    hactU := av
    hactV := au
    hleft_gen := fun _ hb _ _ hc => lt_of_le_of_lt (Submodule.finrank_mono
      (sup_le (piece_le hb U) (piece_le hc U))) (by rw [mul_comm]; exact h)
    hright_gen := fun _ ha _ _ hc => lt_of_le_of_lt (Submodule.finrank_mono
      (sup_le (piece_le ha V) (piece_le hc V))) h
    der := δ
    C_sp := J
    W_Ω := w
    hW_der := der
    hW_kill := fun b hb a ha => by rw [mul_comm]; exact kill _ ha _ hb
    uBase := x
    vBase := u
    huBase_mem := fun j => sx ▸ mem_rows j
    hvBase_mem := fun i => su ▸ mem_rows i
    huBase_span := sx
    hvBase_span := su
    D := n*n
    hD := by rw [finrank_span_eq_card hi]; simp
    hgap := by omega }
  have hm := C.moving_tangent_dim_bound
  have he : span F {z : I → F | ∃ b ∈ V, ∃ a ∈ U, z = b*a} ≤ U*V := by
    apply span_le.mpr
    rintro z ⟨b,hb,a,ha,rfl⟩
    change b*a ∈ U*V
    rw [mul_comm b a]
    exact Submodule.mul_mem_mul ha hb
  have hh : n + n.choose 2 ≤ finrank F ↥(U*V) + (n*n - n*n) :=
    hm.trans (Nat.add_le_add_right (Submodule.finrank_mono he) _)
  rw [Nat.choose_two_right] at hh
  have := Nat.mul_le_mul_left n (show 2 ≤ n-1 by omega)
  omega

variable [NeZero n] [NeZero t]

def projRight (F : Type) [Field F] [CharP F 2] (d : Expansion v n t)
    (l : Fin v) (ht : n ≤ t) := (LinearMap.funLeft F F (Fin.castLE ht)).comp (coeff F d 0 l)

omit [NeZero t] in
lemma proj_full (l : Fin v) (ht : n ≤ t) : (d.V τ).map (projRight F d l ht) = ⊤ := by
  apply unit_full
  intro i
  refine ⟨_,d.memB τ l (Fin.castLE ht i),?_⟩
  funext j
  change coeff F d 0 l (d.B τ l (Fin.castLE ht i)) (Fin.castLE ht j) = _
  simp [coeff_B,Pi.single_apply,(Fin.castLE_injective ht).eq_iff]

lemma tangent_short [Infinite F] (hg : Generic τ) (hn : 4 ≤ n) (l : Fin v) (ht : n ≤ t)
    {S : Submodule F (d.Pos → F)} (hs : S ≤ d.V τ) (hd : finrank F S = n)
    (hinj : ∀ x ∈ S, projRight F d l ht x = 0 → x = 0) :
    2*n ≤ finrank F ↥(d.U τ * S) := by
  obtain ⟨δ,hδ⟩ := hg
  have hg : Generic τ := ⟨δ,hδ⟩
  let π := projRight F d l ht
  have htπ : S.map π = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [mapInj S π hinj,hd,finrank_top,finrank_pi,Fintype.card_fin]
  have hunit (j : Fin n) : ∃ x ∈ S, π x = Pi.single j 1 := by
    show Pi.single j (1 : F) ∈ S.map π
    rw [htπ]; trivial
  choose x hx hπ using hunit
  have sx : span F (Set.range x) = S := by
    apply Submodule.eq_of_le_of_finrank_le (span_le.mpr (Set.range_subset_iff.mpr hx))
    rw [finrank_span_eq_card (unit_independent hπ),hd,Fintype.card_fin]
  let act := fun i => ∃ a ∈ S, a i ≠ 0
  let R := LinearMap.funLeft F F (Subtype.val : Subtype act → d.Pos)
  let w := rowMap fun c => R (W F d c)
  have extend {a b} (hb : b ∈ S) : w (R a * R b) = rowMap (W F d) (a*b) := by
    funext c
    let f := fun i => W F d c i * (a i * b i)
    change ∑ i : Subtype act, f i.val = ∑ i, f i
    rw [← Finset.sum_subtype (univ.filter act) (fun i => by simp [act]) f]
    apply sum_subset (filter_subset _ _)
    intro i hi hh
    have hz : b i = 0 := by
      by_contra he
      exact hh (mem_filter.mpr ⟨hi,b,hb,he⟩)
    simp [f,hz]
  have reg : Regular (d.U τ) S := fun a ha b hb => d.regularUV τ hg a ha b (hs hb)
  have reg' {a b} (ha : a ∈ d.U τ) (hb : b ∈ S) (he : R a * R b = 0) : a = 0 ∨ b = 0 := by
    apply reg a ha b hb
    funext i
    by_cases h : b i = 0
    · simp [h]
    exact congrFun he ⟨i,b,hb,h⟩
  have hu : finrank F ((d.U τ).map R) = n := by
    refine Eq.trans ?_ (d.dimU τ)
    apply mapInj
    intro a ha he
    obtain ⟨b,hb,hne⟩ := nonzero (P := S) (by omega)
    exact (reg' ha hb (by rw [he,zero_mul])).resolve_right hne
  have hv : finrank F (S.map R) = n := by
    refine Eq.trans ?_ hd
    apply mapInj
    intro b hb he
    funext i
    by_contra h
    exact h (congrFun he ⟨i,b,hb,h⟩)
  have inc : (d.U τ).map R * S.map R ≤ (d.U τ * S).map R := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨a*b,mul_mem_mul ha hb,rfl⟩
  refine le_trans (tangent_gap hn _ _ hu hv ?_ ?_ ?_ (δ l) w ?_ ?_
    (R ∘ d.A τ) (R ∘ x) ?_ ?_ ?_) ((Submodule.finrank_mono inc).trans (finrank_map_le _ _))
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ he
    rcases reg' ha hb he with h|h
    · left; rw [h,map_zero]
    · right; rw [h,map_zero]
  · intro i
    obtain ⟨a,h⟩ := d.active τ hg i
    exact ⟨_,⟨_,d.memA τ a,rfl⟩,h⟩
  · intro i
    obtain ⟨b,hb,h⟩ := i.property
    exact ⟨_,⟨_,hb,rfl⟩,h⟩
  · intro a
    funext c
    change δ l (∑ i, R (W F d c) i * a i) = ∑ i, R (W F d c) i * δ l (a i)
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [MovingSkew.Char2Der.leibniz,show δ l (R (W F d c) i) = 0 from (δ l).map_f2Cast _,
      zero_mul,zero_add]
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw [extend hb]
    exact funext fun c => d.orthogonal τ (mem_rows c) ha (hs hb)
  · rw [U,Submodule.map_span,Set.range_comp]
  · rw [← sx,Submodule.map_span,Set.range_comp]
  · apply unit_independent (g := LinearMap.funLeft F F
      (fun p : Fin n × Fin n => (p.2,Fin.castLE ht p.1)))
    rintro ⟨j,i⟩
    change LinearMap.funLeft F F _ (w (R (x j) * R ((δ l).vec (d.A τ i)))) = _
    rw [d.diffA τ δ hδ,mul_comm,extend (hx j)]
    funext ⟨b,a⟩
    change dotE (W F d (a,Fin.castLE ht b)) (X F d l.succ i * x j) = _
    rw [d.sliceX τ _ _ _ _ (hs (hx j)),d.coeff_eq τ _ 0 _ (hs (hx j)),
      show coeff F d 0 l (x j) (Fin.castLE ht b) = _ from congrFun (hπ j) b]
    by_cases h : a = i <;> simp [h,Pi.single_apply]

def Strict (v n t : ℕ) := 2 ≤ v ∧ 4 ≤ n ∧ n ≤ t

theorem pair_rank [Infinite F] (hg : Generic τ) (hm : n ≤ v*t) :
    ∃ L ∈ d.U τ, (∀ i, L i ≠ 0) ∧ ∃ u ∈ d.U τ,
      v*t + (n-1) ≤ finrank F ↥((F ∙ L ⊔ F ∙ u)*d.V τ) ∧
      (Strict v n t → v*t+n ≤ finrank F ↥((F ∙ L ⊔ F ∙ u)*d.V τ)) := by
  have act (i) : ∃ a ∈ d.U τ, a i ≠ 0 := by
    obtain ⟨j,hj⟩ := d.active τ hg i
    exact ⟨_,d.memA τ j,hj⟩
  have hk : n-1 < finrank F (d.U τ) := by
    rw [dimU]; exact Nat.sub_lt (NeZero.pos n) Nat.one_pos
  by_cases upper : ∀ L ∈ d.U τ, (∀ i, L i ≠ 0) → ∀ u ∈ d.U τ,
      finrank F ↥((F ∙ L ⊔ F ∙ u)*d.V τ) ≤ finrank F (d.V τ) + (n-1)
  · have hn : ¬ Strict v n t := by
      rintro ⟨hv,hn,ht⟩
      let l : Fin v := ⟨0,by omega⟩
      obtain ⟨g,S,he,hs,hd,hz,hi⟩ := shorten _ _ (d.proj_full τ l ht)
      have hw : n-1 ≤ finrank F (d.V τ) - n := by
        rw [dimV]
        have := Nat.mul_le_mul_right t hv
        omega
      have h := (pair_short (d.regularUV τ hg) act hk he hw hs hz upper).1
      have h' := d.tangent_short τ hg hn l ht hs hd hi
      omega
    obtain ⟨g,hg'⟩ := SkewAugmentation.exists_surj_coords (d.V τ) (n-1) (by rw [dimV]; omega)
    have he (y : Fin (n-1) → F) : ∃ x ∈ d.V τ, ∀ i, x (g i) = y i := by
      obtain ⟨x,hx⟩ := hg' y
      exact ⟨x,x.property,congrFun hx⟩
    obtain ⟨L,hL,hne,u,hu,h⟩ := (pair_short (d.regularUV τ hg) act hk he le_rfl
      (S := ⊥) bot_le (by rintro x hx i; rw [show x = 0 from hx]; rfl) upper).2
    rw [dimV] at h
    exact ⟨L,hL,hne,u,hu,h,fun he => (hn he).elim⟩
  · push Not at upper
    obtain ⟨L,hL,hne,u,hu,h⟩ := upper
    rw [dimV] at h
    exact ⟨L,hL,hne,u,hu,by omega,by omega⟩

end Expansion

/-! ## Arithmetic interface

All inequalities use naturals, keeping potentially negative budgets on
opposite sides of a comparison. Only the lower bound on p is needed.
Eliminating p in this way leaves five independent row indices. -/

/-- Extra overlap on the initial plane, rounded up to a whole dimension. -/
def kernelCost (n m ρ z : ℕ) := ((m - ρ - z) + (n-2) - 1) / (n-2)

def skewCost (n m q ρ z : ℕ) :=
  (n-2)*ρ + ((n-3)*(q-ρ)+1)/2 + kernelCost n m ρ z

lemma flag_arithmetic {n m d r s q ρ z f H T A B C : ℕ}
    (hn : 3 ≤ n) (hr : s ≤ r) (hh : d + H = s) (hV : m + q ≤ H) (hρ : ρ ≤ q)
    (ht : T + f = s) (ha : m + ρ + A = 2*m) (hb : B + C = 2*H) (hc : m ≤ C)
    (hs : A + (n-2)*m ≤ z + (n-2)*C)
    (hf : 2*T + (n-2)*(m+ρ+(m+q)) + (m+ρ) ≤ 2*B + 2*(n-2)*H + (m+q)) :
    d + skewCost n m q ρ z ≤ f + (n-1)*(r-d-m) := by
  have he : kernelCost n m ρ z + m ≤ C := by
    apply Nat.le_sub_iff_add_le hc |>.mp
    apply Nat.lt_succ_iff.mp
    rw [kernelCost,Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul,Nat.sub_mul]
    have := Nat.mul_le_mul_right (n-2) hc
    rw [mul_comm C,mul_comm m] at *
    omega
  have h : H ≤ (r-d-m) + m := by omega
  have hh' := Nat.mul_le_mul_left (n-1) h
  have hj : (n-3)*(q-ρ) = (n-3)*q - (n-3)*ρ := Nat.mul_sub _ _ _
  have hx : (n-3)*(q-ρ) + (n-3)*ρ = (n-3)*q := by
    have := Nat.mul_le_mul_left (n-3) hρ
    omega
  have hl : 2*(d + (n-2)*ρ + kernelCost n m ρ z) + (n-3)*(q-ρ) ≤
      2*(f + (n-1)*(r-d-m)) := by
    rw [show n-1 = (n-3)+2 by omega] at hh' ⊢
    rw [show n-2 = (n-3)+1 by omega] at hf ⊢
    linarith only [hf,hx,he,ht,hh,hb,hh']
  unfold skewCost
  omega

namespace Expansion
variable {v n t : ℕ} (d : Expansion v n t) {F : Type} [Field F] [CharP F 2] (τ : Fin v → F)
  [NeZero n] [NeZero t]

/-- At fixed first coordinate, the kernel of evaluation consists of
matrices with rows in a space of dimension at most one. A second
evaluation provided by growth detects every row in that space. -/
theorem width (hg : Generic τ) (hz : v*(t-2) < finrank F (d.Z τ))
    (hw : v*(t-1) < G n (finrank F (d.Z τ))) : finrank F (d.E τ) ≤ t + 1 := by
  let row : (d.Pos → F) →ₗ[F] (Fin t → F) :=
    (LinearMap.funLeft F F (fun j => (0,j))).comp (d.C τ)
  let Y := d.E τ ⊓ row.ker
  have he := mapDim (d.E τ) row
  have hl := ((d.E τ).map row).finrank_le
  rw [finrank_pi,Fintype.card_fin] at hl
  suffices finrank F Y ≤ 1 by unfold Y at this; omega
  let Q : Submodule F (Fin n → F) := orthE (F ∙ Pi.single 0 1)
  let R := orthE (d.directions τ Q)
  have hq : n - finrank F Q = 1 := by
    have := finrank_add_finrank_orthE (F ∙ (Pi.single (0 : Fin n) (1 : F)))
    rw [Fintype.card_fin,finrank_span_singleton (by simp)] at this
    unfold Q
    omega
  have hr : finrank F R ≤ 1 := by
    have hd := d.directions_bound τ hg Q
    rw [hq,show ∀ z, G 1 z = z by intro z; simp [G]; split_ifs <;> omega] at hd
    have ht := finrank_add_finrank_orthE (d.directions τ Q)
    rw [Fintype.card_fin] at ht
    have := lt_of_mul_lt_mul_left (hz.trans_le hd) (Nat.zero_le v)
    unfold R
    omega
  have rows (w) (h : w ∈ Y) (i) : d.mat τ w i ∈ R := by
    apply d.kills τ h.1 _ i
    intro j x hx
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hx
    have hz' : d.mat τ w 0 j = 0 := congrFun (show row w = 0 from h.2) j
    rw [dotE_smul_left]
    simp [dotE,Pi.single_apply,hz']
  have trivialY (h : ∀ w ∈ Y, ∀ i, d.mat τ w i = 0) : finrank F Y ≤ 1 := by
    have h0 : Y = ⊥ := eq_bot_iff.mpr fun w hw =>
      d.mat_inj τ (d.E_le τ hw.1) (Matrix.ext fun i j => congrFun (h w hw i) j)
    rw [h0,finrank_bot]; omega
  by_cases hr0 : R = ⊥
  · exact trivialY fun w hw i => hr0.le (rows w hw i)
  obtain ⟨q,hq',hq0⟩ := exists_mem_ne_zero_of_ne_bot hr0
  have hqR : R = F ∙ q := (Submodule.eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem q R).mpr hq') (by rw [finrank_span_singleton hq0]; exact hr)).symm
  have hall : ∃ (y : d.Pos → F), y ∈ d.Z τ ∧
      ∃ (l : Fin v) (u : Fin n → F), dotE q (d.evalB τ l y u) ≠ 0 := by
    by_contra! h
    have hd := d.eval_bound τ ⊤ _ le_rfl (orthE (F ∙ q)) (by
      intro u _ y hy l a ha
      obtain ⟨c,rfl⟩ := mem_span_singleton.mp ha
      rw [dotE_smul_left,h y hy l u,mul_zero])
    rw [Submodule.map_top,α_range] at hd
    have he' := finrank_add_finrank_orthE (F ∙ q)
    rw [Fintype.card_fin,finrank_span_singleton hq0] at he'
    have h' := (d.growth τ hg _ le_rfl).trans hd
    rw [dimU] at h'
    exact hw.not_ge (h'.trans (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨y,hy,l,u,hne⟩ := hall
  let g : (d.Pos → F) →ₗ[F] (Fin t → F) :=
    LinearMap.pi fun j => (pairing u).comp
      ((LinearMap.funLeft F F (fun i => (i,j))).comp (d.C τ))
  have hgR : Y.map g ≤ R := by
    rintro _ ⟨w,hw,rfl⟩
    have h : g w = ∑ i, u i • d.mat τ w i := by
      funext j
      change dotE u (fun i => d.mat τ w i j) = _
      simp [dotE,Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun _ _ => R.smul_mem _ (rows w hw _)
  refine le_trans (le_of_eq (mapInj Y g ?_).symm) ((Submodule.finrank_mono hgR).trans hr)
  intro w hw h
  apply d.mat_inj τ (d.E_le τ hw.1)
  have h' : (d.mat τ w)ᵀ *ᵥ u = 0 := by
    funext j
    rw [Matrix.mulVec, dotProduct_comm]
    exact congrFun h j
  have hm : d.mat τ w ∈ d.cone τ := ⟨_,hw.1,rfl⟩
  ext i j
  obtain ⟨c,hc⟩ := mem_span_singleton.mp (hqR.le (rows w hw i))
  have h0 := d.reflect τ hm hy l u i
  rw [h',dotE_zero_left] at h0
  change dotE (d.mat τ w i) _ = 0 at h0
  rw [← hc,dotE_smul_left] at h0
  have hc0 := (mul_eq_zero.mp h0).resolve_right hne
  rw [hc0,zero_smul] at hc
  exact congrFun hc.symm j

end Expansion

structure Skew (n t v r q ρ z f : ℕ) : Prop where
  lower : n-1 ≤ ρ
  strict : Expansion.Strict v n t → n ≤ ρ
  pair : ρ ≤ q
  budget : n*t + v*t + q ≤ r
  kernel : ρ + z ≤ v*t
  second : n = 3 → q + 2*z + (if 4 ≤ z then 3 else min z 2) ≤ 2*(v*t)
  dual : n*t + skewCost n (v*t) q ρ z ≤ f + (n-1)*(r-n*t-v*t)

namespace Expansion

variable {v n t : ℕ} (d : Expansion v n t) {F : Type} [Field F] [CharP F 2] (τ : Fin v → F)
  [NeZero n] [NeZero t]

omit [NeZero n] in
/-- Reapply the flag estimate one conductor earlier. In three rows the
flag has a single step and the two plane counts cancel. -/
theorem second_conductor (hg : Generic τ) (hn : n = 3)
    {A : Submodule F (d.Pos → F)} (ha : A ≤ d.U τ) (hA : finrank F A = 2)
    {L u : d.Pos → F} (hL : L ∈ d.U τ) (hl : ∀ i, L i ≠ 0) (plane : A = F ∙ L ⊔ F ∙ u) :
    let m := finrank F (d.V τ)
    let z := finrank F (d.Z τ)
    finrank F ↥(d.U τ * d.V τ) + 2*z + (if 4 ≤ z then 3 else min z 2) ≤ 3*m := by
  intro m z
  let Z₂ := conductor (d.U τ) (d.Z τ)
  let Y := Z₂.map (diagMul L)
  have hy : Y ≤ d.Z τ := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx _ hL
  have hY : finrank F Y = finrank F Z₂ := by
    apply mapInj
    intro x _ h
    exact funext fun i => (mul_eq_zero.mp (show L i * x i = 0 from congrFun h i)).resolve_left (hl i)
  have hi : d.U τ * Y ≤ (d.Z τ).map (diagMul L) := by
    apply Submodule.mul_le.mpr
    rintro a hu _ ⟨x,hx,rfl⟩
    exact ⟨a*x,hx a hu,show L*(a*x) = a*(L*x) by ac_rfl⟩
  have reg : Regular (d.U τ) Y := fun a ha x hx => d.regularUZ τ hg a ha x (hy hx)
  have pol : Polar (d.U τ) Y := fun x hx => d.polarUZ τ hg x (hy hx)
  have grow := (subspaceGrowth reg pol _ le_rfl).trans
    ((Submodule.finrank_mono hi).trans (finrank_map_le _ _))
  rw [hY,dimU] at grow
  conv_lhs at grow => lhs; rw [hn]
  have cost : finrank F Z₂ + (if 4 ≤ z then 3 else min z 2) ≤ z := by
    change G 3 (finrank F Z₂) ≤ z at grow
    exact (show ∀ x y, G 3 x ≤ y → x + (if 4 ≤ y then 3 else min y 2) ≤ y by
      intro x y he
      norm_num [G] at he
      split_ifs at he ⊢ <;> omega) _ _ grow
  have incl : d.U τ * d.Z τ ≤ d.V τ := Submodule.mul_le.mpr fun a hx _ hy => hy a hx
  have step : finrank F A + 1 = finrank F (d.U τ) := by rw [hA,dimU,hn]
  have h₁ := flag_bound incl ha step
  have h₂ := conductor_cost incl ha step
  have h₃ := plane_count (d.V τ) hl u
  have h₄ := plane_count (d.Z τ) hl u
  rw [← plane] at h₃ h₄
  change _ ≤ finrank F Z₂ + _ at h₂
  unfold m z at *
  omega

theorem skew [Infinite F] (hg : Generic τ) (hn : 3 ≤ n) (hm : n ≤ v*t)
    {r : ℕ} (hr : d.s.card ≤ r) :
    ∃ q ρ, finrank F (d.P τ) = v*t + q ∧
      Skew n t v r q ρ (finrank F (d.Z τ)) (finrank F (d.D τ)) := by
  obtain ⟨L,hL,hne,u,hu,low,strong⟩ := d.pair_rank τ hg hm
  let A := F ∙ L ⊔ F ∙ u
  let H := orthE (N F d)
  have incl : d.U τ * d.V τ ≤ H := d.inside τ
  have ha : A ≤ d.U τ := sup_le ((span_singleton_le_iff_mem _ _).mpr hL)
    ((span_singleton_le_iff_mem _ _).mpr hu)
  have ht : u ∉ F ∙ L := by
    intro h
    rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h),singleton_mul] at low
    have h' := finrank_map_le (diagMul L) (d.V τ)
    rw [dimV] at h'
    omega
  have hL0 : L ≠ 0 := by
    intro h
    rw [h] at low
    rw [span_zero_singleton,bot_sup_eq,singleton_mul] at low
    have h' := finrank_map_le (diagMul u) (d.V τ)
    rw [dimV] at h'
    omega
  have hA : finrank F A + (n-2) = finrank F (d.U τ) := by
    rw [dimU]
    unfold A
    rw [finrank_sup_span_singleton ht,finrank_span_singleton hL0]
    omega
  change v*t + (n-1) ≤ finrank F ↥(A * d.V τ) at low
  obtain ⟨ρ,hρ⟩ := Nat.exists_eq_add_of_le (show v*t ≤ finrank F ↥(A * d.V τ) by omega)
  have hi := Submodule.finrank_mono (grow_le (V := d.V τ) ha)
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show v*t ≤ finrank F ↥(d.U τ * d.V τ) by omega)
  have hq' := Submodule.finrank_mono incl
  have hd : n*t + finrank F H = d.s.card := by
    have h := finrank_add_finrank_orthE (N F d)
    rwa [dimN,Fintype.card_coe] at h
  have h1 := plane_count (d.V τ) hne u
  have h2 := plane_count H hne u
  change finrank F ↥(A * d.V τ) + finrank F (conductor A (d.V τ)) = _ at h1
  rw [hρ,dimV] at h1
  have hz : d.Z τ ≤ conductor A (d.V τ) := fun _ hx a ha' => hx a (ha ha')
  have hz' := Submodule.finrank_mono hz
  refine ⟨q,ρ,(d.P_dim τ).trans hq,?_⟩
  constructor
  · omega
  · intro h
    have hc : v*t+n ≤ finrank F ↥(A * d.V τ) := strong h
    omega
  · omega
  · omega
  · omega
  · intro hn'
    have := d.dimU τ
    have h := d.second_conductor τ hg hn' ha (by omega) hL hne (u := u) rfl
    dsimp only at h
    rw [hq,dimV] at h
    omega
  · have hc : d.V τ ≤ conductor A H := fun _ hx _ hy => incl (mul_mem_mul (ha hy) hx)
    have h3 := Submodule.finrank_mono hc
    rw [dimV] at h3
    have h4 := conductor_cost incl ha hA
    rw [dimV] at h4
    have h5 := flag_bound incl ha hA
    rw [hρ,hq] at h5
    exact flag_arithmetic hn hr hd (by omega) (by omega) (d.dual_dim τ) h1 h2 h3 h4 h5

end Expansion

def canSplit (n t v r a : ℕ) : Prop :=
  let cost := (v+1)*(n-a)*t
  cost ≤ r ∧ n*(v+1)*t ≤ r + (min (v+1) t - 1) * (r - cost)

open Expansion in
structure High (n t v r z ℓ e : ℕ) : Prop where
  saturation : ℓ = v*e → AllBad n t v z → n*(v+1)*t ≤ r
  direction : ℓ = v*e → Narrow n t v z → v*t < G n z + v*2 → canSplit n t v r 1
  left : ℓ ≤ v*e + 1 → AllBad n t v z → canSplit n t v r 2
  right : ℓ ≤ v*e + 1 → AllBad n t v z → Narrow n t v z →
    canSplit n t v r 1 ∨ n*(v+1)*t + (v+1)*(t-2)*n ≤ 2*r

structure Feasible (n t v r jStar q ρ z f e : ℕ) : Prop where
  skew : Skew n t v r q ρ z f
  growth : G n z ≤ v*t
  ambient : e ≤ n*t
  transfer : v*e ≤ v*t + q
  empty : f = 0 → e = 0
  support : 0 < f → f + jStar ≤ e
  width : v*(t-2) < z → v*(t-1) < G n z → e ≤ t + 1
  line : 1 ≤ jStar → e = f + 1 → e + 2*((G (n-2) z + v - 1)/v) ≤ 2*t
  cone : n = t → 1 ≤ jStar → 2 ≤ e → v < z → v*(n-1) < G n z →
    (∀ i, 2 ≤ i → i < n → v*(n-i) + 1 < n-i + z) → False
  split : 2 ≤ v → High n t v r z (v*t+q) e

namespace Expansion
variable {v n t r jStar : ℕ} (d : Expansion v n t)
  {F : Type} [Field F] [CharP F 2] (τ : Fin v → F) [NeZero n] [NeZero t]

omit [NeZero n] [NeZero t] in
lemma can_split (hg : Generic τ) (hr : d.s.card ≤ r) {a : ℕ}
    (ha : finrank F (d.highSpan τ) ≤ a) : canSplit n t v r a := by
  have hc := (d.split_left τ hg ha).trans hr
  have hi : (high F d).card ≤ r - (v+1)*(n-a)*t := by omega
  exact ⟨by omega,(split_count F d).trans (Nat.add_le_add hr (Nat.mul_le_mul_left _ hi))⟩

lemma high_bound (hg : Generic τ) (hr : d.s.card ≤ r) (hv : 2 ≤ v) :
    High n t v r (finrank F (d.Z τ)) (finrank F (d.P τ)) (finrank F (d.E τ)) where
  saturation hz hb := (d.saturation τ hg hv hb hz).trans hr
  direction hz hn hw := d.can_split τ hg hr (d.one_direction τ hg hv hz hn hw)
  left hz hb := d.can_split τ hg hr (d.one_defect_left τ hg hv hb hz)
  right hz hb hn := by
    rcases d.one_defect_right τ hg hv hb hz hn with h | ⟨h,h'⟩
    · exact Or.inl (d.can_split τ hg hr h)
    · exact Or.inr (by omega)

theorem feasible [Infinite F] (hg : Generic τ) (hn : 3 ≤ n) (hv : 0 < v) (hm : n ≤ v*t)
    (hr : d.s.card ≤ r) (loss : Loss n t v r jStar) :
    ∃ q ρ z f e, Feasible n t v r jStar q ρ z f e := by
  obtain ⟨q,ρ,hq,hs⟩ := d.skew τ hg hn hm hr
  have hp (hj : 1 ≤ jStar) : NoPoint (d.U τ) (d.D τ) :=
    fun _ hx hx' => hj.trans_lt (d.support τ hg hv hr loss hx hx')
  refine ⟨q,ρ,finrank F (d.Z τ),finrank F (d.D τ),finrank F (d.E τ),hs,?_,?_,?_,?_,
    d.support_growth τ hg hv hr loss,d.width τ hg,fun hj => d.line_width τ hg hv (hp hj),?_,?_⟩
  · have hi : d.U τ * d.Z τ ≤ d.V τ := Submodule.mul_le.mpr fun a ha _ hx => hx a ha
    have hg' := (d.growth τ hg _ le_rfl).trans (Submodule.finrank_mono hi)
    rwa [dimU,dimV] at hg'
  · exact (Submodule.finrank_mono (d.E_le τ)).trans_eq (d.dimN (F := F))
  · exact (d.transfer_dim τ).trans_eq hq
  · intro hf
    apply Submodule.finrank_eq_zero.mpr
    rw [E,Submodule.finrank_eq_zero.mp hf]
    apply eq_bot_iff.mpr
    exact Submodule.mul_le.mpr fun _ _ b hb => by
      rw [show b = 0 from hb,mul_zero]; exact zero_mem _
  · intro h hj
    subst t
    exact rank_cone τ d hg (hp hj)
  · intro hv'
    rw [← hq]
    exact d.high_bound τ hg hr hv'

end Expansion

/-- The caller may use any arithmetic proof that this finite region is empty. -/
def Closed (n t v r jStar : ℕ) : Prop :=
  ∀ q ρ z f e, ¬ Feasible n t v r jStar q ρ z f e

section Soundness
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
variable {v n t r jStar : ℕ} {T : TensorF2 A B C}

theorem block_exclusion (hn : 3 ≤ n) (hv : 0 < v) (hm : n ≤ v*t)
    (loss : Expansion.Loss n t v r jStar) (closed : Closed n t v r jStar) :
    Exclusion (block v n t) r := by
  intro fits
  obtain ⟨s,p,hr,he,hp⟩ := fits_nonzero_terms fits
  let d : Expansion v n t := ⟨s,p,he,hp⟩
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero t := ⟨by intro h; rw [h,mul_zero] at hm; omega⟩
  let _ : NeZero v := ⟨hv.ne'⟩
  obtain ⟨q,ρ,z,f,e,h⟩ := d.feasible variableAt (Expansion.rational_generic v) hn hv hm hr loss
  exact closed q ρ z f e h

/-- The immediate branch only needs the checked rectangle. In the other
branch each lower bound used in the loss is backed by child exclusions.
The arithmetic checker sees only natural numbers. -/
structure Evidence (T : TensorF2 A B C) (cap : ℕ) where
  v : ℕ
  n : ℕ
  t : ℕ
  rectangle : Rectangle T v n t
  certificate : rectangle.bonus ≤ cap →
    3 ≤ n ∧ 0 < v ∧ n ≤ v*t ∧
    ∃ jStar, Expansion.Loss n t v (cap-rectangle.bonus) jStar ∧
      Closed n t v (cap-rectangle.bonus) jStar

theorem sound (e : Evidence T r) : Exclusion T r := by
  intro fits
  obtain ⟨h,hs⟩ := e.rectangle.reduce fits
  obtain ⟨hn,hv,hm,_,hl,hc⟩ := e.certificate h
  exact block_exclusion hn hv hm hl hc hs

end Soundness
end Sudriter.CoupledConductors
