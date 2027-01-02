module
public import Sudriter.Core
public import Mathlib.LinearAlgebra.Quotient.Basic
@[expose] public section

/-!
# Simultaneous Lifts (SDT v2 Opcode 37 — Astra Rule A)

This module formalizes:
1. The **Finite Support Lemma** over an arbitrary field `F`: any subspace of `ι → F`
   (for finite `ι`) stable under two coordinatewise diagonal multiplications `S, U`
   splits over the joint value classes of `(S i, U i)` without any spectral machinery.
2. **Rule A (`SimultaneousLifts.sound`)**: two-rank simultaneous lifts over an arbitrary
   characteristic-2 field extension `F` (`[Field F] [CharP F 2]`), together with the
   optional binary-label **separation obstruction** (`separation ∧ p < m → q < 2p`).
-/
noncomputable section
namespace Sudriter.SimultaneousLifts
open Finset Module Submodule
open scoped Classical

/-! ### Part 1: Finite Support Lemma over an Arbitrary Field -/

section FiniteSupport
variable {F : Type*} [Field F] {ι : Type*}

/-- Coordinatewise diagonal multiplication by a word `d : ι → F`. -/
def diagMul (d : ι → F) : (ι → F) →ₗ[F] (ι → F) where
  toFun v i := d i * v i
  map_add' u v := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp [mul_left_comm]

@[simp]
lemma diagMul_apply (d v : ι → F) (i : ι) : diagMul d v i = d i * v i := rfl

lemma diagMul_comm (d₁ d₂ : ι → F) (v : ι → F) :
    diagMul d₁ (diagMul d₂ v) = diagMul d₂ (diagMul d₁ v) := by
  ext i
  simp [diagMul, mul_left_comm]

/-- Projection of a vector onto the coordinates where `(S i, U i) = c`. -/
def projClass (S U : ι → F) (c : F × F) (v : ι → F) : ι → F :=
  fun i => if (S i, U i) = c then v i else 0

/-- Single-class isolation step: for `d ≠ c`, build a linear combination of `S, U, id`
    that acts as `1` on class `c`, as `0` on class `d`, and preserves any `(S, U)`-stable subspace. -/
private lemma isolate_step (S U : ι → F) {V : Submodule F (ι → F)}
    (hS : ∀ v ∈ V, diagMul S v ∈ V)
    (hU : ∀ v ∈ V, diagMul U v ∈ V)
    (c d : F × F) (hdc : d ≠ c) (w : ι → F) (hw : w ∈ V) :
    ∃ w' ∈ V,
      (∀ i, (S i, U i) = c → w' i = w i) ∧
      (∀ i, (S i, U i) = d → w' i = 0) ∧
      (∀ i, w i = 0 → w' i = 0) := by
  by_cases h1 : d.1 ≠ c.1
  · have hne : c.1 - d.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    let w' : ι → F := (c.1 - d.1)⁻¹ • (diagMul S w - d.1 • w)
    refine ⟨w', ?_, ?_, ?_, ?_⟩
    · exact V.smul_mem _ (V.sub_mem (hS w hw) (V.smul_mem _ hw))
    · intro i hi
      have hSi : S i = c.1 := congrArg Prod.fst hi
      simp only [w', Pi.smul_apply, Pi.sub_apply, diagMul_apply, smul_eq_mul, hSi]
      rw [← sub_mul, inv_mul_cancel_left₀ hne]
    · intro i hi
      have hSi : S i = d.1 := congrArg Prod.fst hi
      simp [w', hSi]
    · intro i hi
      simp [w', hi]
  · push Not at h1
    have h2 : d.2 ≠ c.2 := by
      intro heq
      exact hdc (Prod.ext h1 heq)
    have hne : c.2 - d.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
    let w' : ι → F := (c.2 - d.2)⁻¹ • (diagMul U w - d.2 • w)
    refine ⟨w', ?_, ?_, ?_, ?_⟩
    · exact V.smul_mem _ (V.sub_mem (hU w hw) (V.smul_mem _ hw))
    · intro i hi
      have hUi : U i = c.2 := congrArg Prod.snd hi
      simp only [w', Pi.smul_apply, Pi.sub_apply, diagMul_apply, smul_eq_mul, hUi]
      rw [← sub_mul, inv_mul_cancel_left₀ hne]
    · intro i hi
      have hUi : U i = d.2 := congrArg Prod.snd hi
      simp [w', hUi]
    · intro i hi
      simp [w', hi]

variable [Fintype ι]

/-- **Finite Support Lemma (class projection)**: if a subspace `V ≤ (ι → F)` is stable under
    diagonal multiplication by `S` and `U`, then for every `v ∈ V` and every value pair `c`,
    the class restriction `projClass S U c v` lies in `V`. -/
theorem finite_support_proj_mem (S U : ι → F) {V : Submodule F (ι → F)}
    (hS : ∀ v ∈ V, diagMul S v ∈ V)
    (hU : ∀ v ∈ V, diagMul U v ∈ V)
    (c : F × F) {v : ι → F} (hv : v ∈ V) :
    projClass S U c v ∈ V := by
  have haux : ∀ (t : Finset (F × F)), c ∉ t →
      ∃ w ∈ V,
        (∀ i, (S i, U i) = c → w i = v i) ∧
        (∀ i, (S i, U i) ∈ t → w i = 0) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨v, hv, fun _ _ => rfl, fun _ hi => (notMem_empty _ hi).elim⟩
    | @insert d s hds ih =>
      intro hc
      have hdc : d ≠ c := fun h => hc (by rw [h]; exact mem_insert_self _ _)
      have hcs : c ∉ s := fun h => hc (mem_insert_of_mem h)
      obtain ⟨w, hwV, hwc, hws⟩ := ih hcs
      obtain ⟨w', hw'V, hw'c, hw'd, hw'0⟩ := isolate_step S U hS hU c d hdc w hwV
      refine ⟨w', hw'V, ?_, ?_⟩
      · intro i hi
        rw [hw'c i hi, hwc i hi]
      · intro i hi
        rcases mem_insert.mp hi with hid | his
        · exact hw'd i hid
        · exact hw'0 i (hws i his)
  let others : Finset (F × F) := (Finset.univ.image (fun i : ι => (S i, U i))).erase c
  obtain ⟨w, hwV, hwc, hwo⟩ := haux others (notMem_erase c _)
  have heq : w = projClass S U c v := by
    ext i
    unfold projClass
    by_cases hi : (S i, U i) = c
    · simp [hi, hwc i hi]
    · simp only [hi, ↓reduceIte]
      apply hwo i
      exact mem_erase.mpr ⟨hi, mem_image_of_mem _ (mem_univ i)⟩
  rwa [← heq]

/-- **Finite Support Lemma (splitting)**: every `v ∈ V` is the sum of its class projections,
    each lying in `V`. -/
theorem finite_support_split (S U : ι → F) {V : Submodule F (ι → F)}
    (hS : ∀ v ∈ V, diagMul S v ∈ V)
    (hU : ∀ v ∈ V, diagMul U v ∈ V)
    {v : ι → F} (hv : v ∈ V) :
    (∀ c, projClass S U c v ∈ V) ∧
      v = ∑ c ∈ Finset.univ.image (fun i : ι => (S i, U i)), projClass S U c v := by
  refine ⟨fun c => finite_support_proj_mem S U hS hU c hv, ?_⟩
  ext i
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single (S i, U i)]
  · simp [projClass]
  · intro c _ hne
    simp [projClass, Ne.symm hne]
  · intro hnot
    exact (hnot (mem_image_of_mem _ (mem_univ i))).elim

/-- **Finite Support Lemma (single-class nonzero vector)**: any nonzero vector in an
    `(S, U)`-stable subspace yields a nonzero vector in `V` supported on a single joint
    value class of `(S, U)`. -/
theorem finite_support_exists_single_class (S U : ι → F) {V : Submodule F (ι → F)}
    (hS : ∀ v ∈ V, diagMul S v ∈ V)
    (hU : ∀ v ∈ V, diagMul U v ∈ V)
    {v : ι → F} (hv : v ∈ V) (hv0 : v ≠ 0) :
    ∃ (i₀ : ι) (w : ι → F), w ∈ V ∧ w ≠ 0 ∧ ∀ i, w i ≠ 0 → (S i, U i) = (S i₀, U i₀) := by
  have hex : ∃ i₀ : ι, v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv0 (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, projClass S U (S i₀, U i₀) v,
    finite_support_proj_mem S U hS hU (S i₀, U i₀) hv, ?_, ?_⟩
  · intro hzero
    have h0 := congrFun hzero i₀
    simp [projClass] at h0
    exact hi₀ h0
  · intro i hi
    unfold projClass at hi
    by_contra hne
    simp [hne] at hi

/-- **One-word Finite Support Lemma**: specializing `U = S` isolates single value classes of `S`. -/
theorem finite_support_one_word (S : ι → F) {V : Submodule F (ι → F)}
    (hS : ∀ v ∈ V, diagMul S v ∈ V)
    (c : F) {v : ι → F} (hv : v ∈ V) :
    (fun i => if S i = c then v i else 0) ∈ V := by
  have h := finite_support_proj_mem S S hS hS (c, c) hv
  have heq : projClass S S (c, c) v = fun i => if S i = c then v i else 0 := by
    ext i
    simp [projClass]
  rwa [heq] at h

end FiniteSupport

/-! ### Part 2: Auxiliary Characteristic-2 Arithmetic and Linear Algebra Helpers -/

section Helpers

private lemma char2_two_eq_zero (F : Type*) [Field F] [CharP F 2] : ((2 : ℕ) : F) = 0 :=
  CharP.cast_eq_zero F 2

private lemma char2_add_self {F : Type*} [Field F] [CharP F 2] (x : F) : x + x = 0 := by
  have h2 : ((2 : ℕ) : F) = 0 := char2_two_eq_zero F
  calc
    x + x = ((2 : ℕ) : F) * x := by push_cast; ring
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

private lemma char2_mod_add_self {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] (v : V) : v + v = 0 := by
  have h2 : ((2 : ℕ) : F) = 0 := char2_two_eq_zero F
  have h := congrArg (fun c : F => c • v) h2
  simpa [two_smul] using h

private lemma char2_eq_add_of_eq_add {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] {a b c : V} (h : a = b + c) : b = a + c := by
  calc
    b = b + (c + c) := by rw [char2_mod_add_self (F := F), add_zero]
    _ = (b + c) + c := by rw [add_assoc]
    _ = a + c := by rw [← h]

/-- Canonical ring homomorphism `ZMod 2 →+* F` for any field `F` of characteristic `2`. -/
def f2Cast (F : Type*) [Field F] [CharP F 2] : ZMod 2 →+* F :=
  ZMod.castHom (dvd_refl 2) F

/-- Lift a binary vector `u : Vec A` into `A → F`. -/
def f2Vec (F : Type*) [Field F] [CharP F 2] {A : Type} (u : Vec A) : A → F :=
  fun a => f2Cast F (u a)

/-- Evaluate a binary label `a : Vec A` on an `F`-mask `u : A → F`. -/
def evalMask (F : Type*) [Field F] [CharP F 2] {A : Type} [Fintype A]
    (a : Vec A) (u : A → F) : F :=
  ∑ i : A, f2Cast F (a i) * u i

private lemma evalMask_f2Vec {F : Type*} [Field F] [CharP F 2] {A : Type} [Fintype A]
    (a u : Vec A) : evalMask F a (f2Vec F u) = f2Cast F (dot u a) := by
  simp only [evalMask, f2Vec, dot, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma finrank_sup_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (M N : Submodule F V) :
    finrank F (M ⊔ N : Submodule F V) ≤ finrank F M + finrank F N := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq M N
  omega

private lemma finrank_range_add_le {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (f g : U →ₗ[F] V) :
    finrank F (LinearMap.range (f + g)) ≤
      finrank F (LinearMap.range f) + finrank F (LinearMap.range g) := by
  have hle : LinearMap.range (f + g) ≤ LinearMap.range f ⊔ LinearMap.range g := by
    rintro _ ⟨u, rfl⟩
    exact Submodule.add_mem_sup ⟨u, rfl⟩ ⟨u, rfl⟩
  exact (Submodule.finrank_mono hle).trans (finrank_sup_le _ _)

private lemma finrank_prod_submodule {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (M : Submodule F U) (N : Submodule F V) :
    finrank F (M.prod N) = finrank F M + finrank F N := by
  let e : (M.prod N) ≃ₗ[F] (M × N) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

private lemma finrank_pi_univ_submodule {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    [∀ i, FiniteDimensional F (V i)]
    (M : ∀ i, Submodule F (V i)) :
    finrank F (Submodule.pi Set.univ M) = ∑ i : ι, finrank F (M i) := by
  let e : (Submodule.pi Set.univ M) ≃ₗ[F] ((i : ι) → M i) :=
    { toFun := fun x i => ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
      invFun := fun g => ⟨fun i => (g i).1, fun i _ => (g i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

private lemma finrank_iSup_le {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ι : Type*} [Fintype ι] (M : ι → Submodule F V) :
    finrank F (⨆ i : ι, M i : Submodule F V) ≤ ∑ i : ι, finrank F (M i) := by
  have haux : ∀ s : Finset ι,
      finrank F (⨆ i ∈ s, M i : Submodule F V) ≤ ∑ i ∈ s, finrank F (M i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has]
      have hsup : (⨆ i ∈ insert a s, M i : Submodule F V) = M a ⊔ (⨆ i ∈ s, M i) := by
        rw [Finset.iSup_insert]
      rw [hsup]
      exact (finrank_sup_le _ _).trans (Nat.add_le_add_left ih _)
  have huniv : (⨆ i : ι, M i : Submodule F V) = ⨆ i ∈ (Finset.univ : Finset ι), M i := by
    simp
  rw [huniv]
  exact haux Finset.univ

end Helpers

/-! ### Part 3: Rule A Definitions, Evidence Structure, and Soundness Theorem -/

section RuleA
variable (F : Type) [Field F] [CharP F 2]
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- Extended slice map `T_u : (B → F) →ₗ[F] (C → F)` for a mask `u : A → F`. -/
def sliceMap (T : TensorF2 A B C) (u : A → F) : (B → F) →ₗ[F] (C → F) where
  toFun y c := ∑ a : A, ∑ b : B, u a * f2Cast F (T a b c) * y b
  map_add' y₁ y₂ := by
    ext c
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r y := by
    ext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

/-- The `C`-mode span `span_F T(A, B) ≤ (C → F)` of a binary tensor `T`. -/
def cSpan (T : TensorF2 A B C) : Submodule F (C → F) :=
  Submodule.span F (Set.range fun ab : A × B => fun c => f2Cast F (T ab.1 ab.2 c))

/-- Dimension `d = dim span_F T(A, B)`. -/
def cRank (T : TensorF2 A B C) : ℕ :=
  finrank F (cSpan F T)

/-- Output subspace `V_j = T_{Z_j}(Y) ≤ (C → F)` for the `j`-th lift mask `Z_j`. -/
def liftImage (T : TensorF2 A B C) (Y : Submodule F (B → F)) (Zj : A → F) :
    Submodule F (C → F) :=
  Y.map (sliceMap F T Zj)

/-- Combined output subspace `V = ∑_j V_j ≤ (C → F)`. -/
def liftImageSum (T : TensorF2 A B C) (Y : Submodule F (B → F)) {l : ℕ}
    (Z : Fin l → (A → F)) : Submodule F (C → F) :=
  ⨆ j : Fin l, liftImage F T Y (Z j)

/-- First simultaneous-lift array map:
    `(u, v) ↦ (T_P (X_j u) + T_Q (X_j v) mod V_j)_j`. -/
def arrayMapG (T : TensorF2 A B C) (P Q : A → F) (Y : Submodule F (B → F)) {l : ℕ}
    (Z : Fin l → (A → F)) (X : Fin l → (Y →ₗ[F] (B → F))) :
    (Y × Y) →ₗ[F] ((j : Fin l) → ((C → F) ⧸ liftImage F T Y (Z j))) where
  toFun uv j :=
    (liftImage F T Y (Z j)).mkQ (sliceMap F T P (X j uv.1) + sliceMap F T Q (X j uv.2))
  map_add' uv₁ uv₂ := by
    ext j
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' r uv := by
    ext j
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply]
    rw [← smul_add, map_smul]

/-- Rank `g` of the first simultaneous-lift array. -/
def rankG (T : TensorF2 A B C) (P Q : A → F) (Y : Submodule F (B → F)) {l : ℕ}
    (Z : Fin l → (A → F)) (X : Fin l → (Y →ₗ[F] (B → F))) : ℕ :=
  finrank F (LinearMap.range (arrayMapG F T P Q Y Z X))

/-- Second simultaneous-lift array map:
    `(y_j)_j ↦ (∑_j T_P (X_j y_j), ∑_j T_Q (X_j y_j)) mod (V × V)`. -/
def arrayMapG' (T : TensorF2 A B C) (P Q : A → F) (Y : Submodule F (B → F)) {l : ℕ}
    (Z : Fin l → (A → F)) (X : Fin l → (Y →ₗ[F] (B → F))) :
    (Fin l → Y) →ₗ[F] (((C → F) ⧸ liftImageSum F T Y Z) × ((C → F) ⧸ liftImageSum F T Y Z)) where
  toFun ys :=
    ((liftImageSum F T Y Z).mkQ (∑ j : Fin l, sliceMap F T P (X j (ys j))),
     (liftImageSum F T Y Z).mkQ (∑ j : Fin l, sliceMap F T Q (X j (ys j))))
  map_add' ys₁ ys₂ := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r ys := by
    ext <;>
      (simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply]
       rw [← Finset.smul_sum, map_smul])

/-- Rank `g'` of the second simultaneous-lift array. -/
def rankG' (T : TensorF2 A B C) (P Q : A → F) (Y : Submodule F (B → F)) {l : ℕ}
    (Z : Fin l → (A → F)) (X : Fin l → (Y →ₗ[F] (B → F))) : ℕ :=
  finrank F (LinearMap.range (arrayMapG' F T P Q Y Z X))

/-- Ratio pair `(a(P) / a(L), a(Q) / a(L))` for a binary label `a : Vec A`. -/
def ratioPair (L P Q : A → F) (a : Vec A) : F × F :=
  (evalMask F a P / evalMask F a L, evalMask F a Q / evalMask F a L)

/-- Separation property for `(L, P, Q)` on `Y`: for every nonempty binary label class `G`
    (determined by a representative `a₀ ≠ 0`), the binary slices in `(span G)^⊥` have
    trivial joint kernel on `Y`. -/
def Separated (T : TensorF2 A B C) (L P Q : A → F) (Y : Submodule F (B → F)) : Prop :=
  ∀ a₀ : Vec A, a₀ ≠ 0 →
    ∀ y ∈ Y,
      (∀ u : Vec A,
        (∀ a : Vec A, a ≠ 0 → ratioPair F L P Q a = ratioPair F L P Q a₀ → dot u a = 0) →
        sliceMap F T (f2Vec F u) y = 0) →
      y = 0

/-- Arithmetic feasibility predicate for Rule A's nonnegative integer parameters `(h, p, q)`. -/
def Feasible (m l g g' : ℕ) (sep : Bool) (h p q : ℕ) : Prop :=
  p ≤ m ∧
  p ≤ 2 * h ∧
  q ≤ h ∧
  q ≤ 2 * p ∧
  p ≤ 2 * q ∧
  g ≤ q + l * (2 * h - p) ∧
  g' ≤ h + l * p ∧
  (sep = true → p < m → q < 2 * p)

/-- Antitonicity of `Feasible` in the array ranks `g, g'`. -/
lemma Feasible.mono_ranks {m l g₀ g₁ g'₀ g'₁ : ℕ} {sep : Bool} {h p q : ℕ}
    (hg : g₀ ≤ g₁) (hg' : g'₀ ≤ g'₁) (hf : Feasible m l g₁ g'₁ sep h p q) :
    Feasible m l g₀ g'₀ sep h p q := by
  rcases hf with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨h1, h2, h3, h4, h5, hg.trans h6, hg'.trans h7, h8⟩

/-- Complete zero-trust evidence for **Rule A (`SimultaneousLifts`, Opcode 37)** on `T : TensorF2 A B C`. -/
structure Evidence (T : TensorF2 A B C) (r : ℕ) where
  L : A → F
  P : A → F
  Q : A → F
  l : ℕ
  Z : Fin l → (A → F)
  Y : Submodule F (B → F)
  X : Fin l → (Y →ₗ[F] (B → F))
  sep : Bool
  L_indep : ∀ a : Vec A, a ≠ 0 → evalMask F a L ≠ 0
  vanish_L : ∀ y ∈ Y, sliceMap F T L y = 0
  vanish_P : ∀ y ∈ Y, sliceMap F T P y = 0
  vanish_Q : ∀ y ∈ Y, sliceMap F T Q y = 0
  inj_Y : ∀ y ∈ Y, (∀ a : A, sliceMap F T (Pi.single a 1) y = 0) → y = 0
  lift_eq : ∀ (j : Fin l) (y : Y), sliceMap F T L (X j y) = sliceMap F T (Z j) y.1
  sep_valid : sep = true → Separated F T L P Q Y
  refute : ∀ h p q : ℕ,
    Feasible (finrank F Y) l (rankG F T P Q Y Z X) (rankG' F T P Q Y Z X) sep h p q →
    r < cRank F T + finrank F Y + h

variable {F}

/-- **Soundness of Rule A (`SimultaneousLifts`, Opcode 37)**:
    If every `(h, p, q)` satisfying Rule A's dimension, array-rank, and (optional) separation
    constraints has `d + m + h > r`, then `Exclusion T r`. -/
theorem sound {T : TensorF2 A B C} {r : ℕ} (e : Evidence F T r) : Exclusion T r := by
  rintro ⟨s, p, hs_card, hT_eq⟩
  -- Step 1: Drop terms with zero A-label so every remaining term has `(p i).x ≠ 0`.
  let s' : Finset ℕ := s.filter (fun i => (p i).x ≠ 0)
  have hs'_card : s'.card ≤ r := (Finset.card_filter_le s _).trans hs_card
  have hT_s' : T = expand s' p := by
    rw [hT_eq]
    funext a b c
    simp only [expand, s']
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hnot
    have hx0 : (p i).x = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hi, hne⟩)
    simp [hx0]
  -- Index active terms by the finite type `I = { i // i ∈ s' }`.
  let I := { i : ℕ // i ∈ s' }
  have hcardI : Fintype.card I = s'.card := Fintype.card_coe s'
  have haL_ne : ∀ i : I, evalMask F (p i.1).x e.L ≠ 0 := by
    intro i
    exact e.L_indep (p i.1).x (Finset.mem_filter.mp i.2).2
  -- Define `aL`, `m(u)`, `β`, and `W`.
  let aL : I → F := fun i => evalMask F (p i.1).x e.L
  let mWord : (A → F) → (I → F) := fun u i => evalMask F (p i.1).x u / aL i
  let β : (B → F) →ₗ[F] (I → F) :=
    { toFun := fun x i => evalMask F (p i.1).y x
      map_add' := fun x₁ x₂ => by
        ext i
        simp only [Pi.add_apply, evalMask, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, evalMask, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring }
  let W : (I → F) →ₗ[F] (C → F) :=
    { toFun := fun v c => ∑ i : I, aL i * f2Cast F ((p i.1).z c) * v i
      map_add' := fun v₁ v₂ => by
        ext c
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  -- Fundamental factorization: `T_u x = W (diagMul (m u) (β x))`.
  have hslice_fac : ∀ (u : A → F) (x : B → F),
      sliceMap F T u x = W (diagMul (mWord u) (β x)) := by
    intro u x
    ext c
    simp only [sliceMap, LinearMap.coe_mk, AddHom.coe_mk, W, diagMul_apply, mWord, β, hT_s',
      expand, map_sum, map_mul]
    have hrhs :
        (∑ i : I, aL i * f2Cast F ((p i.1).z c) *
          (evalMask F (p i.1).x u / aL i * evalMask F (p i.1).y x)) =
        ∑ i ∈ s', evalMask F (p i).x u * evalMask F (p i).y x * f2Cast F ((p i).z c) := by
      rw [← Finset.sum_coe_sort s']
      apply Finset.sum_congr rfl
      intro i _
      have hne : aL i ≠ 0 := haL_ne i
      have hcancel : aL i * (evalMask F (p i.1).x u / aL i) = evalMask F (p i.1).x u :=
        mul_div_cancel₀ _ hne
      calc
        aL i * f2Cast F ((p i.1).z c) *
            (evalMask F (p i.1).x u / aL i * evalMask F (p i.1).y x)
            = (aL i * (evalMask F (p i.1).x u / aL i)) *
                evalMask F (p i.1).y x * f2Cast F ((p i.1).z c) := by ring
        _ = evalMask F (p i.1).x u * evalMask F (p i.1).y x * f2Cast F ((p i.1).z c) := by
              rw [hcancel]
    rw [hrhs]
    -- Expand `evalMask` on RHS and swap finite sums to match LHS.
    simp only [evalMask, Finset.sum_mul, Finset.mul_sum]
    have hswap1 :
        (∑ a : A, ∑ b : B, ∑ i ∈ s',
          u a * (f2Cast F ((p i).x a) * f2Cast F ((p i).y b) * f2Cast F ((p i).z c)) * x b) =
        ∑ i ∈ s', ∑ b : B, ∑ a : A,
          f2Cast F ((p i).x a) * u a * (f2Cast F ((p i).y b) * x b) * f2Cast F ((p i).z c) := by
      have hinner : ∀ a : A,
          (∑ b : B, ∑ i ∈ s',
            u a * (f2Cast F ((p i).x a) * f2Cast F ((p i).y b) * f2Cast F ((p i).z c)) * x b) =
          ∑ i ∈ s', ∑ b : B,
            u a * (f2Cast F ((p i).x a) * f2Cast F ((p i).y b) * f2Cast F ((p i).z c)) * x b :=
        fun _ => Finset.sum_comm
      simp_rw [hinner]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      ring
    exact hswap1
  -- Special case `u = L`: `mWord L = 1`, hence `T_L x = W (β x)`.
  have hmL : mWord e.L = fun _ => 1 := by
    ext i
    exact div_self (haL_ne i)
  have hslice_L : ∀ x : B → F, sliceMap F T e.L x = W (β x) := by
    intro x
    rw [hslice_fac e.L x, hmL]
    congr 1
    ext i
    simp [diagMul_apply]
  -- Step 2: `cSpan F T ≤ range W`, so `d ≤ finrank (range W)`.
  have hcSpan_le : cSpan F T ≤ LinearMap.range W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, b⟩, rfl⟩
    refine ⟨diagMul (mWord (Pi.single a 1)) (β (Pi.single b 1)), ?_⟩
    rw [← hslice_fac]
    ext c
    simp only [sliceMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [Pi.single_eq_of_ne hb']
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · intro a' _ ha'
      apply Finset.sum_eq_zero
      intro b' _
      simp [Pi.single_eq_of_ne ha']
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hd_le : cRank F T ≤ finrank F (LinearMap.range W) := Submodule.finrank_mono hcSpan_le
  -- Step 3: `H = ker W`, `J = β(Y) ≤ H`, `dim J = m`, `D = H / J`, `h = dim D`.
  let H : Submodule F (I → F) := LinearMap.ker W
  let J : Submodule F (I → F) := e.Y.map β
  have hJH : J ≤ H := by
    rintro _ ⟨y, hy, rfl⟩
    rw [LinearMap.mem_ker, ← hslice_L]
    exact e.vanish_L y hy
  have hβ_inj : Function.Injective (β.domRestrict e.Y) := by
    intro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
    have hdiff : β (y₁ - y₂) = 0 := by
      have h1 : β y₁ = β y₂ := heq
      rw [map_sub, h1, sub_self]
    have hy_sub : y₁ - y₂ ∈ e.Y := e.Y.sub_mem hy₁ hy₂
    have hzero : y₁ - y₂ = 0 := by
      apply e.inj_Y (y₁ - y₂) hy_sub
      intro a
      rw [hslice_fac, hdiff]
      have hd0 : diagMul (mWord (Pi.single a 1)) (0 : I → F) = 0 := map_zero _
      rw [hd0, map_zero]
    exact Subtype.ext (sub_eq_zero.mp hzero)
  let m : ℕ := finrank F e.Y
  have hdimJ : finrank F J = m := by
    have hker : LinearMap.ker (β.domRestrict e.Y) = ⊥ :=
      LinearMap.ker_eq_bot.mpr hβ_inj
    have hrange : LinearMap.range (β.domRestrict e.Y) = J := by
      ext v
      simp [J, Submodule.mem_map]
    have hrn := (β.domRestrict e.Y).finrank_range_add_finrank_ker
    rw [hrange, hker, finrank_bot, add_zero] at hrn
    exact hrn
  let JinH : Submodule F H := J.comap H.subtype
  have hdimJinH : finrank F JinH = m := by
    have hmap : JinH.map H.subtype = J := Submodule.map_comap_eq_of_le (by simpa using hJH)
    have heq := (Submodule.equivMapOfInjective H.subtype Subtype.val_injective JinH).finrank_eq
    rw [hmap, hdimJ] at heq
    exact heq
  let D := H ⧸ JinH
  let h : ℕ := finrank F D
  have hdimH : h + m = finrank F H := by
    have hq := Submodule.finrank_quotient_add_finrank JinH
    rw [hdimJinH] at hq
    exact hq
  have hdmh_le_r : cRank F T + m + h ≤ r := by
    have hrnW := W.finrank_range_add_finrank_ker
    have hfinI : finrank F (I → F) = s'.card := by
      rw [Module.finrank_fintype_fun_eq_card, hcardI]
    change finrank F (LinearMap.range W) + finrank F H = finrank F (I → F) at hrnW
    omega
  -- Step 4: Diagonal words `S = m(P)`, `U = m(Q)` and induced maps `σ, τ : J →ₗ[F] D`.
  let S : I → F := mWord e.P
  let U : I → F := mWord e.Q
  have hS_J_mem_H : ∀ v : J, diagMul S v.1 ∈ H := by
    rintro ⟨v, y, hy, rfl⟩
    rw [LinearMap.mem_ker, ← hslice_fac]
    exact e.vanish_P y hy
  have hU_J_mem_H : ∀ v : J, diagMul U v.1 ∈ H := by
    rintro ⟨v, y, hy, rfl⟩
    rw [LinearMap.mem_ker, ← hslice_fac]
    exact e.vanish_Q y hy
  let mulSJ : J →ₗ[F] H :=
    { toFun := fun v => ⟨diagMul S v.1, hS_J_mem_H v⟩
      map_add' := fun v₁ v₂ => Subtype.ext (map_add (diagMul S) v₁.1 v₂.1)
      map_smul' := fun c v => Subtype.ext (map_smul (diagMul S) c v.1) }
  let mulUJ : J →ₗ[F] H :=
    { toFun := fun v => ⟨diagMul U v.1, hU_J_mem_H v⟩
      map_add' := fun v₁ v₂ => Subtype.ext (map_add (diagMul U) v₁.1 v₂.1)
      map_smul' := fun c v => Subtype.ext (map_smul (diagMul U) c v.1) }
  let σ : J →ₗ[F] D := JinH.mkQ ∘ₗ mulSJ
  let τ : J →ₗ[F] D := JinH.mkQ ∘ₗ mulUJ
  -- Vertical stack `v ↦ (σ v, τ v)` of rank `p`, horizontal concatenation `(v₁, v₂) ↦ σ v₁ + τ v₂` of rank `q`.
  let vertMap : J →ₗ[F] (D × D) := σ.prod τ
  let horizMap : (J × J) →ₗ[F] D := σ.coprod τ
  let pRk : ℕ := finrank F (LinearMap.range vertMap)
  let qRk : ℕ := finrank F (LinearMap.range horizMap)
  -- Elementary bounds on `pRk` and `qRk`.
  have hp_le_m : pRk ≤ m := by
    have hrn := vertMap.finrank_range_add_finrank_ker
    rw [hdimJ] at hrn
    omega
  have hp_le_2h : pRk ≤ 2 * h := by
    have hle : finrank F (LinearMap.range vertMap) ≤ finrank F (D × D) := Submodule.finrank_le _
    rw [Module.finrank_prod] at hle
    omega
  have hq_le_h : qRk ≤ h := Submodule.finrank_le _
  have hq_le_2p : qRk ≤ 2 * pRk := by
    have hr_eq : LinearMap.range horizMap = LinearMap.range σ ⊔ LinearMap.range τ :=
      LinearMap.range_coprod σ τ
    have hσ_le : finrank F (LinearMap.range σ) ≤ pRk := by
      have hsub : LinearMap.range σ ≤ (LinearMap.range vertMap).map (LinearMap.fst F D D) := by
        rintro _ ⟨v, rfl⟩
        exact ⟨vertMap v, ⟨v, rfl⟩, rfl⟩
      exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
    have hτ_le : finrank F (LinearMap.range τ) ≤ pRk := by
      have hsub : LinearMap.range τ ≤ (LinearMap.range vertMap).map (LinearMap.snd F D D) := by
        rintro _ ⟨v, rfl⟩
        exact ⟨vertMap v, ⟨v, rfl⟩, rfl⟩
      exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
    calc
      qRk = finrank F (LinearMap.range σ ⊔ LinearMap.range τ : Submodule F D) := by rw [← hr_eq]
      _ ≤ finrank F (LinearMap.range σ) + finrank F (LinearMap.range τ) := finrank_sup_le _ _
      _ ≤ pRk + pRk := Nat.add_le_add hσ_le hτ_le
      _ = 2 * pRk := by omega
  have hp_le_2q : pRk ≤ 2 * qRk := by
    have hle : LinearMap.range vertMap ≤
        (LinearMap.range horizMap).prod (LinearMap.range horizMap) := by
      rintro _ ⟨v, rfl⟩
      exact ⟨⟨(v, 0), by simp [horizMap, vertMap]⟩, ⟨(0, v), by simp [horizMap, vertMap]⟩⟩
    calc
      pRk ≤ finrank F ((LinearMap.range horizMap).prod (LinearMap.range horizMap)) :=
        Submodule.finrank_mono hle
      _ = qRk + qRk := finrank_prod_submodule _ _
      _ = 2 * qRk := by omega
  -- Step 5: Well-defined maps `R_S, R_U : D →ₗ[F] (C → F)` and `rank (R_S, R_U) ≤ 2h - p`.
  let WSH : H →ₗ[F] (C → F) := W ∘ₗ diagMul S ∘ₗ H.subtype
  let WUH : H →ₗ[F] (C → F) := W ∘ₗ diagMul U ∘ₗ H.subtype
  have hker_WSH : JinH ≤ LinearMap.ker WSH := by
    rintro ⟨v, hvH⟩ hvJ
    obtain ⟨y, hy, rfl⟩ := hvJ
    rw [LinearMap.mem_ker]
    change W (diagMul S (β y)) = 0
    rw [← hslice_fac]
    exact e.vanish_P y hy
  have hker_WUH : JinH ≤ LinearMap.ker WUH := by
    rintro ⟨v, hvH⟩ hvJ
    obtain ⟨y, hy, rfl⟩ := hvJ
    rw [LinearMap.mem_ker]
    change W (diagMul U (β y)) = 0
    rw [← hslice_fac]
    exact e.vanish_Q y hy
  let RS : D →ₗ[F] (C → F) := JinH.liftQ WSH hker_WSH
  let RU : D →ₗ[F] (C → F) := JinH.liftQ WUH hker_WUH
  let Rpair : (D × D) →ₗ[F] (C → F) := RS.coprod RU
  have hRS_mkQ : ∀ v : H, RS (JinH.mkQ v) = W (diagMul S v.1) := fun _ => rfl
  have hRU_mkQ : ∀ v : H, RU (JinH.mkQ v) = W (diagMul U v.1) := fun _ => rfl
  let swapVert : J →ₗ[F] (D × D) := (LinearEquiv.prodComm F D D : (D × D) →ₗ[F] (D × D)) ∘ₗ vertMap
  have hswapVert_rk : finrank F (LinearMap.range swapVert) = pRk := by
    have hr : LinearMap.range swapVert =
        (LinearMap.range vertMap).map (LinearEquiv.prodComm F D D : (D × D) →ₗ[F] (D × D)) :=
      LinearMap.range_comp _ _
    rw [hr]
    exact (Submodule.equivMapOfInjective _ (LinearEquiv.prodComm F D D).injective _).finrank_eq.symm
  have hswapVert_le_ker : LinearMap.range swapVert ≤ LinearMap.ker Rpair := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    change RS (τ v) + RU (σ v) = 0
    change RS (JinH.mkQ (mulUJ v)) + RU (JinH.mkQ (mulSJ v)) = 0
    rw [hRS_mkQ, hRU_mkQ, ← map_add]
    change W (diagMul S (diagMul U v.1) + diagMul U (diagMul S v.1)) = 0
    have h0 : diagMul S (diagMul U v.1) + diagMul U (diagMul S v.1) = 0 := by
      rw [diagMul_comm U S v.1]
      exact char2_mod_add_self (F := F) _
    rw [h0, map_zero]
  have hRpair_rk : finrank F (LinearMap.range Rpair) ≤ 2 * h - pRk := by
    have hrn := Rpair.finrank_range_add_finrank_ker
    have hdimDD : finrank F (D × D) = 2 * h := by
      rw [Module.finrank_prod]; omega
    have hker_ge : pRk ≤ finrank F (LinearMap.ker Rpair) := by
      rw [← hswapVert_rk]
      exact Submodule.finrank_mono hswapVert_le_ker
    omega
  -- Step 6: Lift quotients `ξ_j : Y →ₗ[F] D` and residual maps `F_j : D →ₗ[F] ((C → F) ⧸ V_j)`.
  let βY : e.Y →ₗ[F] J :=
    { toFun := fun y => ⟨β y.1, ⟨y.1, y.2, rfl⟩⟩
      map_add' := fun y₁ y₂ => Subtype.ext (map_add β y₁.1 y₂.1)
      map_smul' := fun c y => Subtype.ext (map_smul β c y.1) }
  have hξ_mem_H : ∀ (j : Fin e.l) (y : e.Y),
      β (e.X j y) + diagMul (mWord (e.Z j)) (β y.1) ∈ H := by
    intro j y
    rw [LinearMap.mem_ker, map_add, ← hslice_L, ← hslice_fac, e.lift_eq j y]
    exact char2_mod_add_self (F := F) _
  let ξH : Fin e.l → (e.Y →ₗ[F] H) := fun j =>
    { toFun := fun y => ⟨β (e.X j y) + diagMul (mWord (e.Z j)) (β y.1), hξ_mem_H j y⟩
      map_add' := fun y₁ y₂ => by
        apply Subtype.ext
        simp only [Submodule.coe_add, map_add]
        abel
      map_smul' := fun c y => by
        apply Subtype.ext
        simp only [SetLike.val_smul, map_smul, smul_add, RingHom.id_apply] }
  let ξ : Fin e.l → (e.Y →ₗ[F] D) := fun j => JinH.mkQ ∘ₗ ξH j
  let Vj : Fin e.l → Submodule F (C → F) := fun j => liftImage F T e.Y (e.Z j)
  let V : Submodule F (C → F) := liftImageSum F T e.Y e.Z
  let FZH : (j : Fin e.l) → (H →ₗ[F] ((C → F) ⧸ Vj j)) := fun j =>
    (Vj j).mkQ ∘ₗ W ∘ₗ diagMul (mWord (e.Z j)) ∘ₗ H.subtype
  have hker_FZH : ∀ j : Fin e.l, JinH ≤ LinearMap.ker (FZH j) := by
    intro j
    rintro ⟨v, hvH⟩ hvJ
    obtain ⟨y, hy, rfl⟩ := hvJ
    rw [LinearMap.mem_ker]
    change (Vj j).mkQ (W (diagMul (mWord (e.Z j)) (β y))) = 0
    rw [← hslice_fac, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨y, hy, rfl⟩
  let Fj : (j : Fin e.l) → (D →ₗ[F] ((C → F) ⧸ Vj j)) := fun j =>
    JinH.liftQ (FZH j) (hker_FZH j)
  have hFj_mkQ : ∀ (j : Fin e.l) (v : H),
      Fj j (JinH.mkQ v) = (Vj j).mkQ (W (diagMul (mWord (e.Z j)) v.1)) := fun _ _ => rfl
  -- Core modulo-`V_j` identities for `T_P (X_j y)` and `T_Q (X_j y)`.
  have hmod_P : ∀ (j : Fin e.l) (y : e.Y),
      (Vj j).mkQ (sliceMap F T e.P (e.X j y)) =
        (Vj j).mkQ (RS (ξ j y)) + Fj j (σ (βY y)) := by
    intro j y
    have h1 : RS (ξ j y) =
        sliceMap F T e.P (e.X j y) + W (diagMul (mWord (e.Z j)) (diagMul S (β y.1))) := by
      change RS (JinH.mkQ (ξH j y)) = _
      rw [hRS_mkQ]
      change W (diagMul S (β (e.X j y) + diagMul (mWord (e.Z j)) (β y.1))) = _
      rw [map_add, map_add, ← hslice_fac, diagMul_comm S (mWord (e.Z j))]
    have h2 := congrArg (Vj j).mkQ h1
    rw [map_add] at h2
    have h3 : (Vj j).mkQ (W (diagMul (mWord (e.Z j)) (diagMul S (β y.1)))) = Fj j (σ (βY y)) :=
      (hFj_mkQ j (mulSJ (βY y))).symm
    rw [h3] at h2
    exact char2_eq_add_of_eq_add (F := F) h2
  have hmod_Q : ∀ (j : Fin e.l) (y : e.Y),
      (Vj j).mkQ (sliceMap F T e.Q (e.X j y)) =
        (Vj j).mkQ (RU (ξ j y)) + Fj j (τ (βY y)) := by
    intro j y
    have h1 : RU (ξ j y) =
        sliceMap F T e.Q (e.X j y) + W (diagMul (mWord (e.Z j)) (diagMul U (β y.1))) := by
      change RU (JinH.mkQ (ξH j y)) = _
      rw [hRU_mkQ]
      change W (diagMul U (β (e.X j y) + diagMul (mWord (e.Z j)) (β y.1))) = _
      rw [map_add, map_add, ← hslice_fac, diagMul_comm U (mWord (e.Z j))]
    have h2 := congrArg (Vj j).mkQ h1
    rw [map_add] at h2
    have h3 : (Vj j).mkQ (W (diagMul (mWord (e.Z j)) (diagMul U (β y.1)))) = Fj j (τ (βY y)) :=
      (hFj_mkQ j (mulUJ (βY y))).symm
    rw [h3] at h2
    exact char2_eq_add_of_eq_add (F := F) h2
  -- Step 7: Bound `g = rankG ≤ q + l * (2h - p)`.
  let mapG_R : (e.Y × e.Y) →ₗ[F] ((j : Fin e.l) → ((C → F) ⧸ Vj j)) :=
    { toFun := fun uv j => (Vj j).mkQ (Rpair (ξ j uv.1, ξ j uv.2))
      map_add' := fun uv₁ uv₂ => by
        funext j
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add]
        change (Vj j).mkQ (Rpair ((ξ j uv₁.1, ξ j uv₁.2) + (ξ j uv₂.1, ξ j uv₂.2))) = _
        rw [map_add, map_add]
      map_smul' := fun c uv => by
        funext j
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply]
        change (Vj j).mkQ (Rpair (c • (ξ j uv.1, ξ j uv.2))) = _
        rw [map_smul, map_smul] }
  let evalF : D →ₗ[F] ((j : Fin e.l) → ((C → F) ⧸ Vj j)) :=
    { toFun := fun d j => Fj j d
      map_add' := fun d₁ d₂ => by ext j; simp
      map_smul' := fun c d => by ext j; simp }
  let mapG_F : (e.Y × e.Y) →ₗ[F] ((j : Fin e.l) → ((C → F) ⧸ Vj j)) :=
    evalF ∘ₗ horizMap ∘ₗ βY.prodMap βY
  have hmapG_eq : arrayMapG F T e.P e.Q e.Y e.Z e.X = mapG_R + mapG_F := by
    apply LinearMap.ext
    rintro ⟨u, v⟩
    funext j
    simp only [arrayMapG, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      mapG_R, mapG_F, LinearMap.comp_apply, LinearMap.prodMap_apply, evalF, map_add]
    rw [hmod_P j u, hmod_Q j v]
    have hR : Rpair (ξ j u, ξ j v) = RS (ξ j u) + RU (ξ j v) := rfl
    have hH : horizMap (βY u, βY v) = σ (βY u) + τ (βY v) := rfl
    rw [hR, hH, map_add, map_add]
    abel
  have hmapG_F_rk : finrank F (LinearMap.range mapG_F) ≤ qRk := by
    have hsub : LinearMap.range mapG_F ≤ (LinearMap.range horizMap).map evalF := by
      rintro _ ⟨uv, rfl⟩
      exact ⟨horizMap (βY.prodMap βY uv), ⟨βY.prodMap βY uv, rfl⟩, rfl⟩
    exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
  have hmapG_R_rk : finrank F (LinearMap.range mapG_R) ≤ e.l * (2 * h - pRk) := by
    let target : Submodule F ((j : Fin e.l) → ((C → F) ⧸ Vj j)) :=
      Submodule.pi Set.univ (fun j => (LinearMap.range Rpair).map (Vj j).mkQ)
    have hsub : LinearMap.range mapG_R ≤ target := by
      rintro _ ⟨uv, rfl⟩ j _
      exact ⟨Rpair (ξ j uv.1, ξ j uv.2), ⟨(ξ j uv.1, ξ j uv.2), rfl⟩, rfl⟩
    calc
      finrank F (LinearMap.range mapG_R) ≤ finrank F target := Submodule.finrank_mono hsub
      _ = ∑ j : Fin e.l, finrank F ((LinearMap.range Rpair).map (Vj j).mkQ) :=
            finrank_pi_univ_submodule _
      _ ≤ ∑ _j : Fin e.l, (2 * h - pRk) :=
            Finset.sum_le_sum fun j _ => (Submodule.finrank_map_le _ _).trans hRpair_rk
      _ = e.l * (2 * h - pRk) := by simp
  have hg_le : rankG F T e.P e.Q e.Y e.Z e.X ≤ qRk + e.l * (2 * h - pRk) := by
    unfold rankG
    rw [hmapG_eq]
    calc
      finrank F (LinearMap.range (mapG_R + mapG_F))
          ≤ finrank F (LinearMap.range mapG_R) + finrank F (LinearMap.range mapG_F) :=
            finrank_range_add_le mapG_R mapG_F
      _ ≤ e.l * (2 * h - pRk) + qRk := Nat.add_le_add hmapG_R_rk hmapG_F_rk
      _ = qRk + e.l * (2 * h - pRk) := Nat.add_comm _ _
  -- Step 8: Bound `g' = rankG' ≤ h + l * p`.
  let projV : (j : Fin e.l) → (((C → F) ⧸ Vj j) →ₗ[F] ((C → F) ⧸ V)) := fun j =>
    Submodule.mapQ (Vj j) V LinearMap.id (le_iSup Vj j)
  have hprojV_mkQ : ∀ (j : Fin e.l) (c : C → F), projV j ((Vj j).mkQ c) = V.mkQ c :=
    fun _ _ => rfl
  let FjV : Fin e.l → (D →ₗ[F] ((C → F) ⧸ V)) := fun j => projV j ∘ₗ Fj j
  let evalR : D →ₗ[F] (((C → F) ⧸ V) × ((C → F) ⧸ V)) :=
    (V.mkQ ∘ₗ RS).prod (V.mkQ ∘ₗ RU)
  let sumξ : (Fin e.l → e.Y) →ₗ[F] D :=
    { toFun := fun ys => ∑ j : Fin e.l, ξ j (ys j)
      map_add' := fun ys₁ ys₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c ys => by
        simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
  let mapG'_R : (Fin e.l → e.Y) →ₗ[F] (((C → F) ⧸ V) × ((C → F) ⧸ V)) := evalR ∘ₗ sumξ
  let pairF : Fin e.l → ((D × D) →ₗ[F] (((C → F) ⧸ V) × ((C → F) ⧸ V))) := fun j =>
    (FjV j).prodMap (FjV j)
  let mapG'_F : (Fin e.l → e.Y) →ₗ[F] (((C → F) ⧸ V) × ((C → F) ⧸ V)) :=
    { toFun := fun ys => ∑ j : Fin e.l, pairF j (vertMap (βY (ys j)))
      map_add' := fun ys₁ ys₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c ys => by
        simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
  have hmapG'_eq : arrayMapG' F T e.P e.Q e.Y e.Z e.X = mapG'_R + mapG'_F := by
    apply LinearMap.ext
    intro ys
    apply Prod.ext
    · simp only [arrayMapG', LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add,
        mapG'_R, mapG'_F, LinearMap.comp_apply, evalR, sumξ, LinearMap.prod_apply, pairF,
        LinearMap.prodMap_apply, map_sum, Prod.fst_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have h := congrArg (projV j) (hmod_P j (ys j))
      rw [map_add, hprojV_mkQ, hprojV_mkQ] at h
      exact h
    · simp only [arrayMapG', LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.snd_add,
        mapG'_R, mapG'_F, LinearMap.comp_apply, evalR, sumξ, LinearMap.prod_apply, pairF,
        LinearMap.prodMap_apply, map_sum, Prod.snd_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have h := congrArg (projV j) (hmod_Q j (ys j))
      rw [map_add, hprojV_mkQ, hprojV_mkQ] at h
      exact h
  have hmapG'_R_rk : finrank F (LinearMap.range mapG'_R) ≤ h := by
    have hsub : LinearMap.range mapG'_R ≤ LinearMap.range evalR := by
      rintro _ ⟨ys, rfl⟩
      exact ⟨sumξ ys, rfl⟩
    have hrn := evalR.finrank_range_add_finrank_ker
    have hle := Submodule.finrank_mono hsub
    omega
  have hmapG'_F_rk : finrank F (LinearMap.range mapG'_F) ≤ e.l * pRk := by
    let target : Submodule F (((C → F) ⧸ V) × ((C → F) ⧸ V)) :=
      ⨆ j : Fin e.l, (LinearMap.range vertMap).map (pairF j)
    have hsub : LinearMap.range mapG'_F ≤ target := by
      rintro _ ⟨ys, rfl⟩
      change ∑ j : Fin e.l, pairF j (vertMap (βY (ys j))) ∈ target
      apply Submodule.sum_mem
      intro j _
      exact Submodule.mem_iSup_of_mem j ⟨vertMap (βY (ys j)), ⟨βY (ys j), rfl⟩, rfl⟩
    calc
      finrank F (LinearMap.range mapG'_F)
          ≤ finrank F target := Submodule.finrank_mono hsub
      _ ≤ ∑ j : Fin e.l, finrank F ((LinearMap.range vertMap).map (pairF j)) :=
            finrank_iSup_le _
      _ ≤ ∑ _j : Fin e.l, pRk :=
            Finset.sum_le_sum fun j _ => Submodule.finrank_map_le _ _
      _ = e.l * pRk := by simp
  have hg'_le : rankG' F T e.P e.Q e.Y e.Z e.X ≤ h + e.l * pRk := by
    unfold rankG'
    rw [hmapG'_eq]
    calc
      finrank F (LinearMap.range (mapG'_R + mapG'_F))
          ≤ finrank F (LinearMap.range mapG'_R) + finrank F (LinearMap.range mapG'_F) :=
            finrank_range_add_le mapG'_R mapG'_F
      _ ≤ h + e.l * pRk := Nat.add_le_add hmapG'_R_rk hmapG'_F_rk
  -- Step 9: Optional separation obstruction: `sep = true ∧ p < m → q < 2p`.
  have hsep_obs : e.sep = true → pRk < m → qRk < 2 * pRk := by
    intro hsep hp_lt
    by_contra hnot_lt
    have hq_eq : qRk = 2 * pRk := by omega
    let Fsub : Submodule F J := LinearMap.ker vertMap
    have hFsub_dim : finrank F Fsub = m - pRk := by
      have hrn := vertMap.finrank_range_add_finrank_ker
      change pRk + finrank F Fsub = finrank F J at hrn
      rw [hdimJ] at hrn
      omega
    have hFprod_le : Fsub.prod Fsub ≤ LinearMap.ker horizMap := by
      rintro ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩
      change v₁ ∈ LinearMap.ker vertMap at hv₁
      change v₂ ∈ LinearMap.ker vertMap at hv₂
      rw [LinearMap.mem_ker] at hv₁ hv₂ ⊢
      have hσ₁ : σ v₁ = 0 := congrArg Prod.fst hv₁
      have hτ₂ : τ v₂ = 0 := congrArg Prod.snd hv₂
      change σ v₁ + τ v₂ = 0
      rw [hσ₁, hτ₂, add_zero]
    have hFprod_dim : finrank F (Fsub.prod Fsub) = finrank F (LinearMap.ker horizMap) := by
      have hrn := horizMap.finrank_range_add_finrank_ker
      have hdimJJ : finrank F (J × J) = 2 * m := by
        rw [Module.finrank_prod, hdimJ]; omega
      rw [finrank_prod_submodule, hFsub_dim]
      omega
    have hFprod_eq : Fsub.prod Fsub = LinearMap.ker horizMap :=
      Submodule.eq_of_le_of_finrank_eq hFprod_le hFprod_dim
    -- Ambient subspace `Famb = Fsub.map J.subtype ≤ (I → F)` is stable under `S` and `U`.
    let Famb : Submodule F (I → F) := Fsub.map J.subtype
    have hFamb_stable :
        (∀ v ∈ Famb, diagMul S v ∈ Famb) ∧ (∀ v ∈ Famb, diagMul U v ∈ Famb) := by
      have hboth : ∀ v ∈ Fsub, diagMul S v.1 ∈ Famb ∧ diagMul U v.1 ∈ Famb := by
        intro v hv
        rw [LinearMap.mem_ker] at hv
        have hσv : σ v = 0 := congrArg Prod.fst hv
        have hτv : τ v = 0 := congrArg Prod.snd hv
        have hvS_memJ : diagMul S v.1 ∈ J := by
          have : mulSJ v ∈ JinH := (Submodule.Quotient.mk_eq_zero JinH).mp hσv
          exact this
        have hvU_memJ : diagMul U v.1 ∈ J := by
          have : mulUJ v ∈ JinH := (Submodule.Quotient.mk_eq_zero JinH).mp hτv
          exact this
        let vS : J := ⟨diagMul S v.1, hvS_memJ⟩
        let vU : J := ⟨diagMul U v.1, hvU_memJ⟩
        have hpair_ker : (vU, vS) ∈ LinearMap.ker horizMap := by
          rw [LinearMap.mem_ker]
          change JinH.mkQ (mulSJ vU) + JinH.mkQ (mulUJ vS) = 0
          rw [← map_add]
          have h0 : mulSJ vU + mulUJ vS = 0 := by
            apply Subtype.ext
            change diagMul S (diagMul U v.1) + diagMul U (diagMul S v.1) = 0
            rw [diagMul_comm U S v.1]
            exact char2_mod_add_self (F := F) _
          rw [h0, map_zero]
        rw [← hFprod_eq] at hpair_ker
        exact ⟨⟨vS, hpair_ker.2, rfl⟩, ⟨vU, hpair_ker.1, rfl⟩⟩
      refine ⟨?_, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩; exact (hboth v hv).1
      · rintro _ ⟨v, hv, rfl⟩; exact (hboth v hv).2
    -- Since `p < m`, `Fsub` (hence `Famb`) contains a nonzero vector.
    have hFamb_dim : finrank F Famb = finrank F Fsub :=
      (Submodule.equivMapOfInjective J.subtype Subtype.val_injective Fsub).finrank_eq.symm
    have hFamb_pos : 0 < finrank F Famb := by omega
    have hFamb_ne_bot : Famb ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hFamb_pos
      omega
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFamb_ne_bot
    -- Apply the Finite Support Lemma to obtain a nonzero single-class vector `w ∈ Famb`.
    obtain ⟨i₀, w, hw_mem, hw_ne, hw_supp⟩ :=
      finite_support_exists_single_class S U hFamb_stable.1 hFamb_stable.2 hv₀_mem hv₀_ne
    have hw_J : w ∈ J := by
      obtain ⟨v, _, rfl⟩ := hw_mem
      exact v.2
    obtain ⟨y, hy_Y, hy_eq⟩ := hw_J
    have hy_ne : y ≠ 0 := by
      intro hy0
      rw [hy0, map_zero] at hy_eq
      exact hw_ne hy_eq.symm
    -- Every binary slice annihilating the class of `i₀` kills `y`, contradicting separation.
    have ha₀_ne : (p i₀.1).x ≠ 0 := (Finset.mem_filter.mp i₀.2).2
    have hcontra : y = 0 := by
      apply e.sep_valid hsep (p i₀.1).x ha₀_ne y hy_Y
      intro u hu
      rw [hslice_fac]
      have hdiag0 : diagMul (mWord (f2Vec F u)) (β y) = 0 := by
        ext i
        rw [diagMul_apply, Pi.zero_apply]
        by_cases hwi : w i = 0
        · rw [hy_eq, hwi, mul_zero]
        · have hpair : (S i, U i) = (S i₀, U i₀) := hw_supp i hwi
          have hdot0 : dot u (p i.1).x = 0 :=
            hu (p i.1).x (Finset.mem_filter.mp i.2).2 hpair
          have hm0 : mWord (f2Vec F u) i = 0 := by
            simp only [mWord, evalMask_f2Vec, hdot0, map_zero, zero_div]
          rw [hm0, zero_mul]
      rw [hdiag0, map_zero]
    exact hy_ne hcontra
  -- Step 10: Assemble feasibility of `(h, pRk, qRk)` and derive the contradiction with `e.refute`.
  have hfeas :
      Feasible m e.l (rankG F T e.P e.Q e.Y e.Z e.X)
        (rankG' F T e.P e.Q e.Y e.Z e.X) e.sep h pRk qRk :=
    ⟨hp_le_m, hp_le_2h, hq_le_h, hq_le_2p, hp_le_2q, hg_le, hg'_le, hsep_obs⟩
  have hgt : r < cRank F T + m + h := e.refute h pRk qRk hfeas
  omega

end RuleA
end Sudriter.SimultaneousLifts
