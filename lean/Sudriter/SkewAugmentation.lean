module
public import Sudriter.SimultaneousLifts
@[expose] public section

/-!
# Universal Skew-Augmentation Lower Bound (SDT v2 Opcode 40)

This module formalizes the universal finite-field skew-augmentation lower bound over an
arbitrary characteristic-2 field `F` (`[Field F] [CharP F 2]`):

1. **Growth Lemma (`growth_lemma`)**: for any nonzero subspace `U ≤ (ι → F)` on which every
   nonzero multiplier in `span{1, S_0, ..., S_{k-1}}` acts injectively,
   `dim(M U) ≥ dim U + k`.
2. **Coordinate Surjectivity (`exists_surj_coords`)**: any subspace `J ≤ (ι → F)` of
   dimension `≥ n` admits `n` coordinate evaluations jointly surjective onto `Fin n → F`.
3. **Three-Displacement Skew Rank Bound (`skew_bound_k3`)**: congruence on symmetric
   zero-diagonal `3 × 3` arrays in characteristic 2 yields `2 p ≥ 3 ρ + q` whenever a
   nonzero linear combination of the three displacement maps has rank `ρ`.
4. **Main Soundness Theorem (`SkewAugmentation.exists_feasible` and `SkewAugmentation.sound`)**:
   any binary decomposition of length `s` yields `(h, q, p)` satisfying
   - `d + m + h ≤ s`,
   - `k ≤ q ∧ q ≤ min h (k * m)`,
   - `g + p ≤ q + k * h`,
   - for `k = 2`: `p ≤ min m (2 * q) ∧ q + min 2 (m - p) ≤ 2 * p`,
   - for `k = 3`: `9 + q ≤ 2 * p`.
-/
noncomputable section
namespace Sudriter.SkewAugmentation
open Finset Module Submodule Sudriter.SimultaneousLifts
open scoped Classical

/-! ### Part 1: Characteristic-2 and Finite-Dimensional Helpers -/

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

private lemma finrank_map_mkQ_add {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {P Q : Submodule F V} (hPQ : P ≤ Q) :
    finrank F (Q.map P.mkQ) + finrank F P = finrank F Q := by
  let f : Q →ₗ[F] (V ⧸ P) := P.mkQ.domRestrict Q
  have hrange : LinearMap.range f = Q.map P.mkQ := by
    ext x
    simp [f, Submodule.mem_map]
  have hker : (LinearMap.ker f).map Q.subtype = P := by
    ext x
    constructor
    · rintro ⟨⟨y, hyQ⟩, hyker, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero P).mp hyker
    · intro hxP
      exact ⟨⟨x, hPQ hxP⟩, (Submodule.Quotient.mk_eq_zero P).mpr hxP, rfl⟩
  have hker_dim : finrank F (LinearMap.ker f) = finrank F P := by
    have heq := (Submodule.equivMapOfInjective Q.subtype Subtype.val_injective (LinearMap.ker f)).finrank_eq
    rw [hker] at heq
    exact heq
  have hrn := f.finrank_range_add_finrank_ker
  rw [hrange, hker_dim] at hrn
  exact hrn

private lemma finrank_fun_fin {F D : Type*} [Field F]
    [AddCommGroup D] [Module F D] [FiniteDimensional F D] (k : ℕ) :
    finrank F (Fin k → D) = k * finrank F D := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Given a finite-dimensional field `F` of characteristic `2` (in fact any field of char `2`),
    any nonzero element admits a `ZMod 2`-linear functional sending it to a nonzero value. -/
private lemma exists_f2_functional_ne_zero {F : Type*} [Field F] [CharP F 2]
    {z₀ : F} (hz₀ : z₀ ≠ 0) :
    let : Module (ZMod 2) F := Module.compHom F (f2Cast F)
    ∃ φ : F →ₗ[ZMod 2] ZMod 2, φ z₀ ≠ 0 := by
  let : Module (ZMod 2) F := Module.compHom F (f2Cast F)
  let b := Module.Basis.ofVectorSpace (ZMod 2) F
  have hrepr : b.repr z₀ ≠ 0 := by
    intro h0
    exact hz₀ (b.repr.injective (by rw [h0, map_zero]))
  have hex : ∃ idx, b.repr z₀ idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr (Finsupp.ext hall)
  obtain ⟨idx, hidx⟩ := hex
  exact ⟨b.coord idx, hidx⟩

end Helpers

/-! ### Part 2: Growth Lemma and Coordinate Surjectivity -/

section GrowthAndCoords
variable {F : Type*} [Field F]

/-- **Growth Lemma**: for any finite linearly ordered index type `ι`, diagonal words
    `S : Fin k → (ι → F)`, and nonzero subspace `U ≤ (ι → F)` on which every nonzero
    multiplier in `span{1, S_0, ..., S_{k-1}}` acts injectively,
    `finrank F U + k ≤ finrank F (U ⊔ ⨆ i : Fin k, U.map (diagMul (S i)))`. -/
theorem growth_lemma {ι : Type*} [Fintype ι] [LinearOrder ι]
    {k : ℕ} (S : Fin k → (ι → F)) {U : Submodule F (ι → F)}
    (hU_ne : U ≠ ⊥)
    (hmult_inj : ∀ v ∈ U, v ≠ 0 →
      ∀ (c₀ : F) (c : Fin k → F),
        diagMul (c₀ • (fun _ => (1 : F)) + ∑ i : Fin k, c i • S i) v = 0 →
        c₀ = 0 ∧ ∀ i : Fin k, c i = 0) :
    finrank F U + k ≤ finrank F (U ⊔ ⨆ i : Fin k, U.map (diagMul (S i)) : Submodule F (ι → F)) := by
  -- Helper: every nonzero vector has a largest nonzero index.
  have exists_last : ∀ w : ι → F, w ≠ 0 → ∃ j : ι, w j ≠ 0 ∧ ∀ i : ι, j < i → w i = 0 := by
    intro w hw
    let supp : Finset ι := Finset.univ.filter (fun i => w i ≠ 0)
    have hne : supp.Nonempty := by
      have hex : ∃ i : ι, w i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hw (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    refine ⟨supp.max' hne, (Finset.mem_filter.mp (Finset.max'_mem supp hne)).2, ?_⟩
    intro i hi
    by_contra hwi
    have hmem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩
    exact (not_le_of_gt hi) (Finset.le_max' supp i hmem)
  -- Minimize the last nonzero coordinate index over all nonzero vectors in `U`.
  let Tset : Finset ι :=
    Finset.univ.filter (fun i₀ : ι => ∃ v ∈ U, v ≠ 0 ∧ ∀ i : ι, i₀ < i → v i = 0)
  have hTset_ne : Tset.Nonempty := by
    obtain ⟨v₀, hv₀U, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
    obtain ⟨j, _, hj⟩ := exists_last v₀ hv₀ne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, v₀, hv₀U, hv₀ne, hj⟩⟩
  let iStar : ι := Tset.min' hTset_ne
  obtain ⟨v, hvU, hvne, hv_after⟩ := (Finset.mem_filter.mp (Finset.min'_mem Tset hTset_ne)).2
  -- Any `w ∈ U` vanishing at all `i ≥ iStar` must be `0`.
  have hmin : ∀ w ∈ U, (∀ i : ι, iStar ≤ i → w i = 0) → w = 0 := by
    intro w hwU hw_ge
    by_contra hwne
    obtain ⟨j, hwj, hj_after⟩ := exists_last w hwne
    have hlt : j < iStar := by
      by_contra hge
      exact hwj (hw_ge j (le_of_not_gt hge))
    have hj_mem : j ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ j, w, hwU, hwne, hj_after⟩
    exact (not_le_of_gt hlt) (Finset.min'_le Tset j hj_mem)
  -- Multiplier map `Φv (c₀, c) = diagMul (c₀ • 1 + ∑ c_i S_i) v`.
  let Φv : (F × (Fin k → F)) →ₗ[F] (ι → F) :=
    { toFun := fun cc => diagMul (cc.1 • (fun _ => (1 : F)) + ∑ i : Fin k, cc.2 i • S i) v
      map_add' := fun cc₁ cc₂ => by
        ext i
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_apply, diagMul_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r cc => by
        ext i
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          Finset.sum_apply, diagMul_apply, RingHom.id_apply, add_mul, Finset.sum_mul]
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro j _
          ring }
  have hΦv_inj : Function.Injective Φv := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨c₀, c⟩ hker
    rw [LinearMap.mem_ker] at hker
    obtain ⟨hc₀, hc⟩ := hmult_inj v hvU hvne c₀ c hker
    exact Prod.ext hc₀ (funext hc)
  have hΦv_dim : finrank F (LinearMap.range Φv) = 1 + k := by
    have hrn := Φv.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr hΦv_inj, finrank_bot, add_zero, Module.finrank_prod,
      Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    exact hrn
  -- `U ⊓ range Φv = span {v}`, so it has dimension `1`.
  have hinf_eq : U ⊓ LinearMap.range Φv = Submodule.span F {v} := by
    apply le_antisymm
    · rintro w ⟨hwU, ⟨⟨c₀, c⟩, rfl⟩⟩
      let μ : ι → F := c₀ • (fun _ => (1 : F)) + ∑ i : Fin k, c i • S i
      let w' : ι → F := diagMul μ v - μ iStar • v
      have hw'U : w' ∈ U := U.sub_mem hwU (U.smul_mem _ hvU)
      have hw'0 : w' = 0 := by
        apply hmin w' hw'U
        intro i hi
        simp only [w', Pi.sub_apply, diagMul_apply, Pi.smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le hi with rfl | hlt
        · exact sub_self _
        · rw [hv_after i hlt, mul_zero, mul_zero, sub_zero]
      have hweq : diagMul μ v = μ iStar • v := sub_eq_zero.mp hw'0
      change diagMul μ v ∈ Submodule.span F {v}
      rw [hweq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨hvU, ⟨(1, 0), ?_⟩⟩
      ext i
      simp [Φv, diagMul_apply]
  have hinf_dim : finrank F (U ⊓ LinearMap.range Φv : Submodule F (ι → F)) = 1 := by
    rw [hinf_eq, finrank_span_singleton hvne]
  -- `U ⊔ range Φv ≤ U ⊔ ⨆ i, U.map (diagMul (S i))`.
  have hsup_le : U ⊔ LinearMap.range Φv ≤ U ⊔ ⨆ i : Fin k, U.map (diagMul (S i)) := by
    apply sup_le le_sup_left
    rintro _ ⟨⟨c₀, c⟩, rfl⟩
    have hsplit : Φv (c₀, c) = c₀ • v + ∑ i : Fin k, c i • diagMul (S i) v := by
      ext j
      simp [Φv, diagMul_apply, Finset.sum_apply, add_mul, Finset.sum_mul, mul_assoc]
    rw [hsplit]
    apply Submodule.add_mem_sup (U.smul_mem c₀ hvU)
    apply Submodule.sum_mem
    intro i _
    exact Submodule.mem_iSup_of_mem i ⟨c i • v, U.smul_mem (c i) hvU, map_smul _ _ _⟩
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.range Φv)
  have hmono := Submodule.finrank_mono hsup_le
  omega

/-- Any subspace `J ≤ (ι → F)` of dimension `≥ n` admits `n` coordinates whose joint evaluation
    map `J →ₗ[F] (Fin n → F)` is surjective. -/
theorem exists_surj_coords {ι : Type*} [Fintype ι] (J : Submodule F (ι → F)) :
    ∀ n : ℕ, n ≤ finrank F J →
      ∃ idx : Fin n → ι,
        Function.Surjective
          ({ toFun := fun (v : J) (t : Fin n) => v.1 (idx t)
             map_add' := fun _ _ => rfl
             map_smul' := fun _ _ => rfl } : J →ₗ[F] (Fin n → F)) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun y => ⟨0, funext fun t => Fin.elim0 t⟩⟩
  | succ n ih =>
    intro hn
    obtain ⟨idx, hsurj⟩ := ih (Nat.le_of_succ_le hn)
    let ev : J →ₗ[F] (Fin n → F) :=
      { toFun := fun v t => v.1 (idx t)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrange_ev : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hdim_range : finrank F (LinearMap.range ev) = n := by
      rw [hrange_ev, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hker_pos : 0 < finrank F (LinearMap.ker ev) := by
      have hrn := ev.finrank_range_add_finrank_ker
      omega
    have hker_ne : LinearMap.ker ev ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      omega
    obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hw_val_ne : w.1 ≠ 0 := fun h => hw_ne (Subtype.ext h)
    have hex_coord : ∃ i₀ : ι, w.1 i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw_val_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_coord
    refine ⟨Fin.snoc idx i₀, ?_⟩
    intro y
    obtain ⟨v, hv⟩ := hsurj (fun t : Fin n => y t.castSucc)
    let α : F := (y (Fin.last n) - v.1 i₀) * (w.1 i₀)⁻¹
    refine ⟨v + α • w, ?_⟩
    ext t
    refine Fin.lastCases ?_ ?_ t
    · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Fin.snoc_last]
      simp only [Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, α]
      rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one, add_sub_cancel]
    · intro j
      have hvj : v.1 (idx j) = y j.castSucc := congrFun hv j
      have hwj : w.1 (idx j) = 0 := congrFun (LinearMap.mem_ker.mp hw_ker) j
      simp [Fin.snoc_castSucc, hvj, hwj]

end GrowthAndCoords

/-! ### Part 3: Symmetric Zero-Diagonal Skew Map and `k = 3` Bound -/

section SkewMap

/-- Ordered pairs `(i, j)` in `Fin k` with `i < j`. -/
abbrev Pairs (k : ℕ) := { p : Fin k × Fin k // p.1 < p.2 }

/-- Single-pair contribution to the skew map: for `e = (a, b)` with `a < b`,
    sends `u ∈ J` to `F_b u` in coordinate `a` and `F_a u` in coordinate `b`. -/
def pairSkew {F J D : Type*} [Field F] [AddCommGroup J] [Module F J]
    [AddCommGroup D] [Module F D] {k : ℕ}
    (Fmaps : Fin k → (J →ₗ[F] D)) (e : Pairs k) : J →ₗ[F] (Fin k → D) where
  toFun u i :=
    (if i = e.1.1 then Fmaps e.1.2 u else 0) + (if i = e.1.2 then Fmaps e.1.1 u else 0)
  map_add' u₁ u₂ := by
    ext i
    simp only [Pi.add_apply, map_add]
    split_ifs <;> abel
  map_smul' c u := by
    ext i
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    split_ifs <;> simp [smul_add]

@[simp]
private lemma pairSkew_apply {F J D : Type*} [Field F] [AddCommGroup J] [Module F J]
    [AddCommGroup D] [Module F D] {k : ℕ}
    (Fmaps : Fin k → (J →ₗ[F] D)) (e : Pairs k) (u : J) (i : Fin k) :
    pairSkew Fmaps e u i =
      (if i = e.1.1 then Fmaps e.1.2 u else 0) + (if i = e.1.2 then Fmaps e.1.1 u else 0) := rfl

/-- Skew map on symmetric zero-diagonal `k × k` arrays with entries in `J`,
    sending `v : Pairs k → J` to `(∑_j F_j v_{ij})_i : Fin k → D`. -/
def skewMap {F J D : Type*} [Field F] [AddCommGroup J] [Module F J]
    [AddCommGroup D] [Module F D] {k : ℕ}
    (Fmaps : Fin k → (J →ₗ[F] D)) : (Pairs k → J) →ₗ[F] (Fin k → D) where
  toFun v := ∑ e : Pairs k, pairSkew Fmaps e (v e)
  map_add' v₁ v₂ := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

private lemma sum_pairs2 {M : Type*} [AddCommMonoid M] (g : Pairs 2 → M) :
    ∑ e : Pairs 2, g e = g ⟨(0, 1), by decide⟩ := by
  have huniv : (Finset.univ : Finset (Pairs 2)) = {⟨(0, 1), by decide⟩} := by
    ext ⟨⟨a, b⟩, h⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq, true_iff]
    fin_cases a <;> fin_cases b <;> simp_all
  rw [huniv, Finset.sum_singleton]

private lemma sum_pairs3 {M : Type*} [AddCommMonoid M] (g : Pairs 3 → M) :
    ∑ e : Pairs 3, g e =
      g ⟨(0, 1), by decide⟩ + g ⟨(0, 2), by decide⟩ + g ⟨(1, 2), by decide⟩ := by
  have huniv : (Finset.univ : Finset (Pairs 3)) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by
    ext ⟨⟨a, b⟩, h⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      Prod.mk.injEq, true_iff]
    fin_cases a <;> fin_cases b <;> simp_all
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- Explicit completion of a nonzero `c : Fin 3 → F` (char 2) to an invertible `3 × 3` matrix. -/
private lemma exists_invertible_row0_char2 {F : Type*} [Field F] [CharP F 2]
    (c : Fin 3 → F) (hc : c ≠ 0) :
    ∃ (A Ainv : Fin 3 → Fin 3 → F),
      (∀ j : Fin 3, A 0 j = c j) ∧
      (∀ i k : Fin 3, ∑ j : Fin 3, A i j * Ainv j k = if i = k then 1 else 0) ∧
      (∀ i k : Fin 3, ∑ j : Fin 3, Ainv i j * A j k = if i = k then 1 else 0) := by
  by_cases h0 : c 0 ≠ 0
  · let A : Fin 3 → Fin 3 → F :=
      ![c, ![0, 1, 0], ![0, 0, 1]]
    let Ainv : Fin 3 → Fin 3 → F :=
      ![![(c 0)⁻¹, (c 0)⁻¹ * c 1, (c 0)⁻¹ * c 2], ![0, 1, 0], ![0, 0, 1]]
    refine ⟨A, Ainv, fun j => rfl, ?_, ?_⟩
    · intro i k
      fin_cases i <;> fin_cases k <;>
        simp [A, Ainv, Fin.sum_univ_three, h0, mul_inv_cancel₀, ← mul_assoc, char2_add_self]
    · intro i k
      fin_cases i <;> fin_cases k <;>
        simp [A, Ainv, Fin.sum_univ_three, h0, char2_add_self]
  · push Not at h0
    by_cases h1 : c 1 ≠ 0
    · let A : Fin 3 → Fin 3 → F :=
        ![c, ![1, 0, 0], ![0, 0, 1]]
      let Ainv : Fin 3 → Fin 3 → F :=
        ![![0, 1, 0], ![(c 1)⁻¹, (c 1)⁻¹ * c 0, (c 1)⁻¹ * c 2], ![0, 0, 1]]
      refine ⟨A, Ainv, fun j => rfl, ?_, ?_⟩
      · intro i k
        fin_cases i <;> fin_cases k <;>
          simp [A, Ainv, Fin.sum_univ_three, h0, h1, mul_inv_cancel₀, ← mul_assoc, char2_add_self]
      · intro i k
        fin_cases i <;> fin_cases k <;>
          simp [A, Ainv, Fin.sum_univ_three, h0, h1, char2_add_self]
    · push Not at h1
      have h2 : c 2 ≠ 0 := by
        intro h2
        apply hc
        ext j
        fin_cases j <;> simp [h0, h1, h2]
      let A : Fin 3 → Fin 3 → F :=
        ![c, ![1, 0, 0], ![0, 1, 0]]
      let Ainv : Fin 3 → Fin 3 → F :=
        ![![0, 1, 0], ![0, 0, 1], ![(c 2)⁻¹, (c 2)⁻¹ * c 0, (c 2)⁻¹ * c 1]]
      refine ⟨A, Ainv, fun j => rfl, ?_, ?_⟩
      · intro i k
        fin_cases i <;> fin_cases k <;>
          simp [A, Ainv, Fin.sum_univ_three, h0, h1, h2, mul_inv_cancel₀, char2_add_self]
      · intro i k
        fin_cases i <;> fin_cases k <;>
          simp [A, Ainv, Fin.sum_univ_three, h0, h1, h2, char2_add_self]

/-- **Three-Displacement Skew Rank Bound (`k = 3`)**:
    Over a characteristic-2 field, if `G : Fin 3 → (J →ₗ[F] D)` and `c ≠ 0`, then
    `3 * rank(∑ c_j G_j) + rank(⨆_i im G_i) ≤ 2 * rank(skewMap G)`. -/
theorem skew_bound_k3 {F J D : Type*} [Field F] [CharP F 2]
    [AddCommGroup J] [Module F J] [FiniteDimensional F J]
    [AddCommGroup D] [Module F D] [FiniteDimensional F D]
    (G : Fin 3 → (J →ₗ[F] D)) (c : Fin 3 → F) (hc : c ≠ 0) :
    3 * finrank F (LinearMap.range (∑ j : Fin 3, c j • G j)) +
      finrank F (⨆ i : Fin 3, LinearMap.range (G i) : Submodule F D) ≤
    2 * finrank F (LinearMap.range (skewMap G)) := by
  obtain ⟨A, Ainv, hA0, hAAinv, hAinvA⟩ := exists_invertible_row0_char2 c hc
  -- Transformed displacement maps `G' i = ∑_j A i j • G j`.
  let G' : Fin 3 → (J →ₗ[F] D) := fun i => ∑ j : Fin 3, A i j • G j
  have hG'0 : G' 0 = ∑ j : Fin 3, c j • G j := by
    simp only [G', hA0]
  -- Combined horizontal image is preserved under the invertible row transform `A`.
  have hsup_eq : (⨆ i : Fin 3, LinearMap.range (G' i)) = ⨆ i : Fin 3, LinearMap.range (G i) := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      rintro _ ⟨u, rfl⟩
      change (∑ j : Fin 3, A i j • G j u) ∈ ⨆ j : Fin 3, LinearMap.range (G j)
      apply Submodule.sum_mem
      intro j _
      exact Submodule.mem_iSup_of_mem j ⟨A i j • u, map_smul (G j) (A i j) u⟩
    · refine iSup_le fun j => ?_
      rintro _ ⟨u, rfl⟩
      have hrec : G j u = ∑ i : Fin 3, Ainv j i • G' i u := by
        calc
          G j u = ∑ k : Fin 3, (if j = k then (1 : F) else 0) • G k u := by simp
          _ = ∑ k : Fin 3, (∑ i : Fin 3, Ainv j i * A i k) • G k u := by
                simp_rw [hAinvA]
          _ = ∑ k : Fin 3, ∑ i : Fin 3, (Ainv j i * A i k) • G k u := by
                simp_rw [Finset.sum_smul]
          _ = ∑ i : Fin 3, ∑ k : Fin 3, Ainv j i • (A i k • G k u) := by
                rw [Finset.sum_comm]
                simp_rw [mul_smul]
          _ = ∑ i : Fin 3, Ainv j i • (∑ k : Fin 3, A i k • G k u) := by
                simp_rw [Finset.smul_sum]
          _ = ∑ i : Fin 3, Ainv j i • G' i u := by
                simp [G']
      rw [hrec]
      apply Submodule.sum_mem
      intro i _
      exact Submodule.mem_iSup_of_mem i ⟨Ainv j i • u, map_smul (G' i) (Ainv j i) u⟩
  -- Congruence on symmetric zero-diagonal `3 × 3` arrays: `AT ∘ₗ skewMap G' = skewMap G ∘ₗ cong`.
  let AT : (Fin 3 → D) →ₗ[F] (Fin 3 → D) :=
    { toFun := fun d r => ∑ a : Fin 3, A a r • d a
      map_add' := fun d₁ d₂ => by ext r; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun s d => by
        ext r; simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply, smul_comm s] }
  let AinvT : (Fin 3 → D) →ₗ[F] (Fin 3 → D) :=
    { toFun := fun d r => ∑ a : Fin 3, Ainv a r • d a
      map_add' := fun d₁ d₂ => by ext r; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun s d => by
        ext r; simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply, smul_comm s] }
  have hAT_inj : Function.Injective AT := by
    intro d₁ d₂ hEq
    have hleft : ∀ d : Fin 3 → D, AinvT (AT d) = d := by
      intro d
      ext r
      calc
        AinvT (AT d) r = ∑ a : Fin 3, Ainv a r • ∑ b : Fin 3, A b a • d b := rfl
        _ = ∑ a : Fin 3, ∑ b : Fin 3, (A b a * Ainv a r) • d b := by
              simp_rw [Finset.smul_sum, smul_smul, mul_comm (Ainv _ _)]
        _ = ∑ b : Fin 3, (∑ a : Fin 3, A b a * Ainv a r) • d b := by
              rw [Finset.sum_comm]
              simp_rw [Finset.sum_smul]
        _ = ∑ b : Fin 3, (if b = r then (1 : F) else 0) • d b := by
              simp_rw [hAAinv]
        _ = d r := by simp
    rw [← hleft d₁, ← hleft d₂, hEq]
  let congPair : Pairs 3 → (J →ₗ[F] (Pairs 3 → J)) := fun f =>
    { toFun := fun u e =>
        (A f.1.1 e.1.1 * A f.1.2 e.1.2 + A f.1.2 e.1.1 * A f.1.1 e.1.2) • u
      map_add' := fun u₁ u₂ => by ext e; simp [smul_add]
      map_smul' := fun s u => by ext e; simp [smul_comm s] }
  let cong : (Pairs 3 → J) →ₗ[F] (Pairs 3 → J) :=
    { toFun := fun v => ∑ f : Pairs 3, congPair f (v f)
      map_add' := fun v₁ v₂ => by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun s v => by simp [map_smul, Finset.smul_sum] }
  have hcong_pair : ∀ (f : Pairs 3) (u : J),
      AT (pairSkew G' f u) = skewMap G (congPair f u) := by
    intro f u
    ext r
    have ha_ne_b : f.1.1 ≠ f.1.2 := ne_of_lt f.2
    -- Simplify LHS: `AT (pairSkew G' f u) r = ∑ l, (A a r * A b l + A b r * A a l) • G l u`.
    have hlhs : AT (pairSkew G' f u) r =
        ∑ l : Fin 3, (A f.1.1 r * A f.1.2 l + A f.1.2 r * A f.1.1 l) • G l u := by
      change ∑ a : Fin 3, A a r •
        ((if a = f.1.1 then G' f.1.2 u else 0) + (if a = f.1.2 then G' f.1.1 u else 0)) = _
      simp only [smul_add, Finset.sum_add_distrib, smul_ite, smul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      simp only [G', LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul,
        ← Finset.sum_add_distrib, ← add_smul]
    -- Simplify RHS by expanding the sum over the 3 elements of `Pairs 3`.
    rw [hlhs]
    change ∑ l : Fin 3, (A f.1.1 r * A f.1.2 l + A f.1.2 r * A f.1.1 l) • G l u =
      (∑ e : Pairs 3, pairSkew G e (congPair f u e)) r
    rw [Finset.sum_apply, sum_pairs3, Fin.sum_univ_three]
    have hdiag : ∀ x : Fin 3, A f.1.1 x * A f.1.2 x + A f.1.2 x * A f.1.1 x = 0 := by
      intro x
      rw [mul_comm (A f.1.2 x) (A f.1.1 x)]
      exact char2_add_self _
    fin_cases r
    · change (A f.1.1 0 * A f.1.2 0 + A f.1.2 0 * A f.1.1 0) • G 0 u +
        (A f.1.1 0 * A f.1.2 1 + A f.1.2 0 * A f.1.1 1) • G 1 u +
        (A f.1.1 0 * A f.1.2 2 + A f.1.2 0 * A f.1.1 2) • G 2 u =
        pairSkew G ⟨(0, 1), by decide⟩ (congPair f u ⟨(0, 1), by decide⟩) 0 +
        pairSkew G ⟨(0, 2), by decide⟩ (congPair f u ⟨(0, 2), by decide⟩) 0 +
        pairSkew G ⟨(1, 2), by decide⟩ (congPair f u ⟨(1, 2), by decide⟩) 0
      rw [hdiag 0, zero_smul, zero_add]
      simp [pairSkew_apply, congPair, map_smul]
    · change (A f.1.1 1 * A f.1.2 0 + A f.1.2 1 * A f.1.1 0) • G 0 u +
        (A f.1.1 1 * A f.1.2 1 + A f.1.2 1 * A f.1.1 1) • G 1 u +
        (A f.1.1 1 * A f.1.2 2 + A f.1.2 1 * A f.1.1 2) • G 2 u =
        pairSkew G ⟨(0, 1), by decide⟩ (congPair f u ⟨(0, 1), by decide⟩) 1 +
        pairSkew G ⟨(0, 2), by decide⟩ (congPair f u ⟨(0, 2), by decide⟩) 1 +
        pairSkew G ⟨(1, 2), by decide⟩ (congPair f u ⟨(1, 2), by decide⟩) 1
      rw [hdiag 1, zero_smul, add_zero]
      simp only [pairSkew_apply, congPair, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte,
        zero_add, add_zero]
      congr 1
      congr 1
      ring
    · change (A f.1.1 2 * A f.1.2 0 + A f.1.2 2 * A f.1.1 0) • G 0 u +
        (A f.1.1 2 * A f.1.2 1 + A f.1.2 2 * A f.1.1 1) • G 1 u +
        (A f.1.1 2 * A f.1.2 2 + A f.1.2 2 * A f.1.1 2) • G 2 u =
        pairSkew G ⟨(0, 1), by decide⟩ (congPair f u ⟨(0, 1), by decide⟩) 2 +
        pairSkew G ⟨(0, 2), by decide⟩ (congPair f u ⟨(0, 2), by decide⟩) 2 +
        pairSkew G ⟨(1, 2), by decide⟩ (congPair f u ⟨(1, 2), by decide⟩) 2
      rw [hdiag 2, zero_smul, add_zero]
      simp only [pairSkew_apply, congPair, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
        zero_add, add_zero]
      congr 1 <;> congr 1 <;> ring
  have hcong_eq : AT ∘ₗ skewMap G' = skewMap G ∘ₗ cong := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, skewMap, cong, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    apply Finset.sum_congr rfl
    intro f _
    exact hcong_pair f (v f)
  have hp'_le_p :
      finrank F (LinearMap.range (skewMap G')) ≤ finrank F (LinearMap.range (skewMap G)) := by
    have h1 : finrank F (LinearMap.range (AT ∘ₗ skewMap G')) =
        finrank F (LinearMap.range (skewMap G')) := by
      rw [LinearMap.range_comp]
      exact (Submodule.equivMapOfInjective AT hAT_inj _).finrank_eq.symm
    have h2 : LinearMap.range (AT ∘ₗ skewMap G') ≤ LinearMap.range (skewMap G) := by
      rw [hcong_eq]
      exact LinearMap.range_comp_le_range _ _
    rw [← h1]
    exact Submodule.finrank_mono h2
  -- Step 3: Project `skewMap G'` onto outputs 1 and 2 (`Φ : (J × J × J) →ₗ[F] (D × D)`).
  let π12 : (Fin 3 → D) →ₗ[F] (D × D) :=
    { toFun := fun d => (d 1, d 2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Φ : (Pairs 3 → J) →ₗ[F] (D × D) := π12 ∘ₗ skewMap G'
  have hΦ_apply : ∀ v : Pairs 3 → J,
      Φ v = (G' 0 (v ⟨(0, 1), by decide⟩) + G' 2 (v ⟨(1, 2), by decide⟩),
             G' 0 (v ⟨(0, 2), by decide⟩) + G' 1 (v ⟨(1, 2), by decide⟩)) := by
    intro v
    apply Prod.ext
    · change (∑ e : Pairs 3, pairSkew G' e (v e)) 1 = _
      rw [Finset.sum_apply, sum_pairs3]
      simp [pairSkew]
    · change (∑ e : Pairs 3, pairSkew G' e (v e)) 2 = _
      rw [Finset.sum_apply, sum_pairs3]
      simp [pairSkew]
  let I₀ : Submodule F D := LinearMap.range (G' 0)
  let R : Submodule F (D × D) := LinearMap.range Φ
  have hR_le_p' : finrank F R ≤ finrank F (LinearMap.range (skewMap G')) := by
    rw [show R = (LinearMap.range (skewMap G')).map π12 from LinearMap.range_comp _ _]
    exact Submodule.finrank_map_le _ _
  -- Slots `(0, 1)` and `(0, 2)` contribute `I₀ × I₀ ≤ R`, of dimension `2 * ρ`.
  have hI0_prod_le : I₀.prod I₀ ≤ R := by
    rintro ⟨d₁, d₂⟩ ⟨⟨u₁, rfl⟩, ⟨u₂, rfl⟩⟩
    let v : Pairs 3 → J := fun e =>
      if e = ⟨(0, 1), by decide⟩ then u₁
      else if e = ⟨(0, 2), by decide⟩ then u₂
      else 0
    refine ⟨v, ?_⟩
    rw [hΦ_apply v]
    simp [v]
  -- Quotient `R` by `I₀ × I₀` via `Q = I₀.mkQ × I₀.mkQ`.
  let Q : (D × D) →ₗ[F] ((D ⧸ I₀) × (D ⧸ I₀)) := I₀.mkQ.prodMap I₀.mkQ
  have hkerQ : LinearMap.ker Q = I₀.prod I₀ := by
    ext ⟨d₁, d₂⟩
    simp [Q, Submodule.mem_prod]
  have hdimR : finrank F (R.map Q) + 2 * finrank F I₀ = finrank F R := by
    let Q_R : R →ₗ[F] ((D ⧸ I₀) × (D ⧸ I₀)) := Q.domRestrict R
    have hrangeQR : LinearMap.range Q_R = R.map Q := by
      ext x; simp [Q_R, Submodule.mem_map]
    have hkerQR : (LinearMap.ker Q_R).map R.subtype = I₀.prod I₀ := by
      ext x
      constructor
      · rintro ⟨⟨y, hyR⟩, hyker, rfl⟩
        rw [← hkerQ]
        exact hyker
      · intro hx
        refine ⟨⟨x, hI0_prod_le hx⟩, ?_, rfl⟩
        change Q x = 0
        rw [← LinearMap.mem_ker, hkerQ]
        exact hx
    have hkerQR_dim : finrank F (LinearMap.ker Q_R) = 2 * finrank F I₀ := by
      have heq := (Submodule.equivMapOfInjective R.subtype Subtype.val_injective (LinearMap.ker Q_R)).finrank_eq
      rw [hkerQR, finrank_prod_submodule] at heq
      omega
    have hrn := Q_R.finrank_range_add_finrank_ker
    rw [hrangeQR, hkerQR_dim] at hrn
    exact hrn
  -- Slot `(1, 2)` produces `R.map Q = range (H₂.prod H₁)` modulo `I₀`.
  let H₁ : J →ₗ[F] (D ⧸ I₀) := I₀.mkQ ∘ₗ G' 1
  let H₂ : J →ₗ[F] (D ⧸ I₀) := I₀.mkQ ∘ₗ G' 2
  have hRQ_eq : R.map Q = LinearMap.range (H₂.prod H₁) := by
    ext ⟨x₁, x₂⟩
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, hq⟩
      refine ⟨v ⟨(1, 2), by decide⟩, ?_⟩
      rw [← hq, hΦ_apply v]
      have h0a : I₀.mkQ (G' 0 (v ⟨(0, 1), by decide⟩)) = 0 :=
        (Submodule.Quotient.mk_eq_zero I₀).mpr ⟨_, rfl⟩
      have h0b : I₀.mkQ (G' 0 (v ⟨(0, 2), by decide⟩)) = 0 :=
        (Submodule.Quotient.mk_eq_zero I₀).mpr ⟨_, rfl⟩
      simp [Q, H₁, H₂, map_add, h0a, h0b]
    · rintro ⟨u, hu⟩
      let v : Pairs 3 → J := fun e => if e = ⟨(1, 2), by decide⟩ then u else 0
      refine ⟨Φ v, ⟨v, rfl⟩, ?_⟩
      rw [hΦ_apply v]
      simpa [Q, H₁, H₂, v] using hu
  let s : ℕ := finrank F (LinearMap.range (H₂.prod H₁))
  have hH2_le : finrank F (LinearMap.range H₂) ≤ s := by
    have hsub : LinearMap.range H₂ ≤
        (LinearMap.range (H₂.prod H₁)).map (LinearMap.fst F (D ⧸ I₀) (D ⧸ I₀)) := by
      rintro _ ⟨u, rfl⟩
      exact ⟨(H₂ u, H₁ u), ⟨u, rfl⟩, rfl⟩
    exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
  have hH1_le : finrank F (LinearMap.range H₁) ≤ s := by
    have hsub : LinearMap.range H₁ ≤
        (LinearMap.range (H₂.prod H₁)).map (LinearMap.snd F (D ⧸ I₀) (D ⧸ I₀)) := by
      rintro _ ⟨u, rfl⟩
      exact ⟨(H₂ u, H₁ u), ⟨u, rfl⟩, rfl⟩
    exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
  -- Compare `q = finrank (⨆_i range (G' i))` with `ρ + finrank (range H₁ ⊔ range H₂)`.
  let Wsup : Submodule F D := ⨆ i : Fin 3, LinearMap.range (G' i)
  have hI0_le_Wsup : I₀ ≤ Wsup := le_iSup (fun i : Fin 3 => LinearMap.range (G' i)) 0
  have hWsup_map : Wsup.map I₀.mkQ = LinearMap.range H₁ ⊔ LinearMap.range H₂ := by
    apply le_antisymm
    · rintro _ ⟨d, hd, rfl⟩
      have hd' : d ∈ I₀ ⊔ LinearMap.range (G' 1) ⊔ LinearMap.range (G' 2) := by
        have heq : Wsup = I₀ ⊔ LinearMap.range (G' 1) ⊔ LinearMap.range (G' 2) := by
          simp only [Wsup, I₀]
          apply le_antisymm
          · refine iSup_le fun i => ?_
            fin_cases i
            · exact le_sup_of_le_left le_sup_left
            · exact le_sup_of_le_left le_sup_right
            · exact le_sup_right
          · refine sup_le (sup_le ?_ ?_) ?_
            · exact le_iSup (fun i : Fin 3 => LinearMap.range (G' i)) 0
            · exact le_iSup (fun i : Fin 3 => LinearMap.range (G' i)) 1
            · exact le_iSup (fun i : Fin 3 => LinearMap.range (G' i)) 2
        rwa [← heq]
      rcases Submodule.mem_sup.mp hd' with ⟨d01, hd01, d2, ⟨u2, rfl⟩, rfl⟩
      rcases Submodule.mem_sup.mp hd01 with ⟨d0, hd0, d1, ⟨u1, rfl⟩, rfl⟩
      have h0 : I₀.mkQ d0 = 0 := (Submodule.Quotient.mk_eq_zero I₀).mpr hd0
      rw [map_add, map_add, h0, zero_add]
      exact Submodule.add_mem_sup ⟨u1, rfl⟩ ⟨u2, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨u, rfl⟩
        exact ⟨G' 1 u, Submodule.mem_iSup_of_mem 1 ⟨u, rfl⟩, rfl⟩
      · rintro _ ⟨u, rfl⟩
        exact ⟨G' 2 u, Submodule.mem_iSup_of_mem 2 ⟨u, rfl⟩, rfl⟩
  have hq_eq : finrank F (LinearMap.range H₁ ⊔ LinearMap.range H₂ : Submodule F (D ⧸ I₀)) +
      finrank F I₀ = finrank F Wsup := by
    rw [← hWsup_map]
    exact finrank_map_mkQ_add hI0_le_Wsup
  have hHsup_le : finrank F (LinearMap.range H₁ ⊔ LinearMap.range H₂ : Submodule F (D ⧸ I₀)) ≤ 2 * s := by
    have h := finrank_sup_le (LinearMap.range H₁) (LinearMap.range H₂)
    omega
  rw [← hG'0, ← hsup_eq]
  rw [hRQ_eq] at hdimR
  change 3 * finrank F I₀ + finrank F Wsup ≤ 2 * finrank F (LinearMap.range (skewMap G))
  omega

end SkewMap

/-! ### Part 4: Universal Skew-Augmentation Definitions, Evidence, and Soundness -/

section SkewRule
variable (F : Type) [Field F] [CharP F 2]
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- Binary injectivity (`free_word`): for every nonzero binary vector `x : Vec B`,
    the `k + 1` slice outputs `T_L x, T_{P_0} x, ..., T_{P_{k-1}} x` are `F`-linearly
    independent in `C → F`. -/
def FreeWord (T : TensorF2 A B C) (L : A → F) {k : ℕ} (P : Fin k → (A → F)) : Prop :=
  ∀ (x : Vec B), x ≠ 0 →
    ∀ (c₀ : F) (c : Fin k → F),
      c₀ • sliceMap F T L (f2Vec F x) +
        ∑ i : Fin k, c i • sliceMap F T (P i) (f2Vec F x) = 0 →
      c₀ = 0 ∧ ∀ i : Fin k, c i = 0

/-- Output subspace `V = im(T_Z Y) ≤ (C → F)`. -/
def liftImageY (T : TensorF2 A B C) (Z : A → F) {m : ℕ}
    (Y : (Fin m → F) →ₗ[F] (B → F)) : Submodule F (C → F) :=
  LinearMap.range (sliceMap F T Z ∘ₗ Y)

/-- Horizontal concatenation map `[T_{P_i} X]_i mod im(T_Z Y)`. -/
def concatMap (T : TensorF2 A B C) {k m : ℕ} (P : Fin k → (A → F)) (Z : A → F)
    (Y X : (Fin m → F) →ₗ[F] (B → F)) :
    (Fin k → (Fin m → F)) →ₗ[F] ((C → F) ⧸ liftImageY F T Z Y) where
  toFun u := (liftImageY F T Z Y).mkQ (∑ i : Fin k, sliceMap F T (P i) (X (u i)))
  map_add' u₁ u₂ := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    rw [← Finset.smul_sum, map_smul]

/-- Rank `g = rank([T_{P_i} X]_i mod im(T_Z Y))`. -/
def rankG (T : TensorF2 A B C) {k m : ℕ} (P : Fin k → (A → F)) (Z : A → F)
    (Y X : (Fin m → F) →ₗ[F] (B → F)) : ℕ :=
  finrank F (LinearMap.range (concatMap F T P Z Y X))

/-- Equivalence with the dimension-difference characterization
    `g = dim(im(T_Z Y) + ∑_i im(T_{P_i} X)) - dim(im(T_Z Y))`. -/
theorem rankG_eq_finrank_sup_sub (T : TensorF2 A B C) {k m : ℕ}
    (P : Fin k → (A → F)) (Z : A → F) (Y X : (Fin m → F) →ₗ[F] (B → F)) :
    rankG F T P Z Y X =
      finrank F (liftImageY F T Z Y ⊔
          ⨆ i : Fin k, LinearMap.range (sliceMap F T (P i) ∘ₗ X) : Submodule F (C → F)) -
        finrank F (liftImageY F T Z Y) := by
  let V := liftImageY F T Z Y
  let W := ⨆ i : Fin k, LinearMap.range (sliceMap F T (P i) ∘ₗ X)
  have hrange : LinearMap.range (concatMap F T P Z Y X) = (V ⊔ W).map V.mkQ := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      refine ⟨∑ i : Fin k, sliceMap F T (P i) (X (u i)), ?_, rfl⟩
      apply Submodule.mem_sup_right
      apply Submodule.sum_mem
      intro i _
      exact Submodule.mem_iSup_of_mem i ⟨u i, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      rcases Submodule.mem_sup.mp hz with ⟨v, hv, w, hw, rfl⟩
      have hv0 : V.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hv
      rw [map_add, hv0, zero_add]
      have hW_mem : ∀ w' ∈ W, ∃ u : Fin k → (Fin m → F),
          w' = ∑ i : Fin k, sliceMap F T (P i) (X (u i)) := by
        intro w' hw'
        induction hw' using Submodule.iSup_induction' with
        | mem i y hy =>
          obtain ⟨xi, rfl⟩ := hy
          refine ⟨fun j => if j = i then xi else 0, ?_⟩
          have hsingle : ∀ j : Fin k,
              sliceMap F T (P j) (X (if j = i then xi else 0)) =
                if j = i then sliceMap F T (P i) (X xi) else 0 := by
            intro j
            by_cases h : j = i
            · subst h; simp
            · simp [h]
          simp [hsingle]
        | zero =>
          exact ⟨0, by simp⟩
        | add x y _ _ ihx ihy =>
          obtain ⟨ux, rfl⟩ := ihx
          obtain ⟨uy, rfl⟩ := ihy
          refine ⟨ux + uy, ?_⟩
          simp [map_add, Finset.sum_add_distrib]
      obtain ⟨u, rfl⟩ := hW_mem w hw
      exact ⟨u, rfl⟩
  have hadd := finrank_map_mkQ_add (P := V) (Q := V ⊔ W) le_sup_left
  unfold rankG
  rw [hrange]
  change finrank F ((V ⊔ W).map V.mkQ) = finrank F (V ⊔ W : Submodule F (C → F)) - finrank F V
  omega

/-- Arithmetic feasibility predicate for **SkewAugmentation (Opcode 40)** parameters `(h, q, p)`. -/
def Feasible (m k g h q p : ℕ) : Prop :=
  k ≤ q ∧
  q ≤ min h (k * m) ∧
  g + p ≤ q + k * h ∧
  (k = 2 → p ≤ min m (2 * q) ∧ q + min 2 (m - p) ≤ 2 * p) ∧
  (k = 3 → 9 + q ≤ 2 * p)

/-- Antitonicity of `Feasible` in the rank `g`. -/
lemma Feasible.mono_g {m k g₀ g₁ h q p : ℕ} (hg : g₀ ≤ g₁) (hf : Feasible m k g₁ h q p) :
    Feasible m k g₀ h q p := by
  rcases hf with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, by omega, h4, h5⟩

/-- Skew-augmentation witness data on `T : TensorF2 A B C` (independent of target cap `r`). -/
structure Witness (T : TensorF2 A B C) where
  k : ℕ
  m : ℕ
  hk : k = 2 ∨ k = 3
  hm : k ≤ m
  L : A → F
  P : Fin k → (A → F)
  Z : A → F
  Y : (Fin m → F) →ₗ[F] (B → F)
  X : (Fin m → F) →ₗ[F] (B → F)
  L_indep : ∀ a : Vec A, a ≠ 0 → evalMask F a L ≠ 0
  Y_inj : Function.Injective Y
  vanish_L : ∀ u : Fin m → F, sliceMap F T L (Y u) = 0
  vanish_P : ∀ (i : Fin k) (u : Fin m → F), sliceMap F T (P i) (Y u) = 0
  lift_eq : ∀ u : Fin m → F, sliceMap F T L (X u) = sliceMap F T Z (Y u)
  free_word : FreeWord F T L P

/-- Complete zero-trust evidence for **SkewAugmentation (SDT v2 Opcode 40)** on `T : TensorF2 A B C`. -/
structure Evidence (T : TensorF2 A B C) (r : ℕ) extends Witness F T where
  refute : ∀ h q p : ℕ,
    Feasible m k (rankG F T P Z Y X) h q p →
    r < cRank F T + m + h

variable {F}

/-- **Core Feasibility Theorem**: Given a valid skew-augmentation witness on `T`, any binary
    decomposition of `T` of length `≤ s` yields natural numbers `h, q, p` with
    `cRank F T + w.m + h ≤ s` and `Feasible w.m w.k (rankG F T w.P w.Z w.Y w.X) h q p`. -/
theorem exists_feasible {T : TensorF2 A B C} {s : ℕ} (w : Witness F T) (hfits : Fits T s) :
    ∃ h q p : ℕ,
      cRank F T + w.m + h ≤ s ∧
      Feasible w.m w.k (rankG F T w.P w.Z w.Y w.X) h q p := by
  rcases w with ⟨k, m, hk, hm, L, P, Z, Y, X, hL_indep, hY_inj, hvanish_L, hvanish_P,
    hlift_eq, hfree_word⟩
  rcases hfits with ⟨sSet, pTerm, hs_card, hT_eq⟩
  -- Step 1: Drop terms with zero A-label so every active term has `a_i(L) ≠ 0`.
  let s' : Finset ℕ := sSet.filter (fun i => (pTerm i).x ≠ 0)
  have hs'_card : s'.card ≤ s := (Finset.card_filter_le sSet _).trans hs_card
  have hT_s' : T = expand s' pTerm := by
    rw [hT_eq]
    funext a b c
    simp only [expand, s']
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hnot
    have hx0 : (pTerm i).x = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hi, hne⟩)
    simp [hx0]
  let I := { i : ℕ // i ∈ s' }
  have hcardI : Fintype.card I = s'.card := Fintype.card_coe s'
  have haL_ne : ∀ i : I, evalMask F (pTerm i.1).x L ≠ 0 := fun i =>
    hL_indep (pTerm i.1).x (Finset.mem_filter.mp i.2).2
  -- Define `aL`, `mWord`, `β`, `W`, `S`, `DZ`.
  let aL : I → F := fun i => evalMask F (pTerm i.1).x L
  let mWord : (A → F) → (I → F) := fun u i => evalMask F (pTerm i.1).x u / aL i
  let β : (B → F) →ₗ[F] (I → F) :=
    { toFun := fun x i => evalMask F (pTerm i.1).y x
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
    { toFun := fun v c => ∑ i : I, aL i * f2Cast F ((pTerm i.1).z c) * v i
      map_add' := fun v₁ v₂ => by
        ext c
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  -- Fundamental slice factorization: `T_u x = W (diagMul (mWord u) (β x))`.
  have hslice_fac : ∀ (u : A → F) (x : B → F),
      sliceMap F T u x = W (diagMul (mWord u) (β x)) := by
    intro u x
    ext c
    simp only [sliceMap, LinearMap.coe_mk, AddHom.coe_mk, W, diagMul_apply, mWord, β, hT_s',
      expand, map_sum, map_mul]
    have hrhs :
        (∑ i : I, aL i * f2Cast F ((pTerm i.1).z c) *
          (evalMask F (pTerm i.1).x u / aL i * evalMask F (pTerm i.1).y x)) =
        ∑ i ∈ s', evalMask F (pTerm i).x u * evalMask F (pTerm i).y x * f2Cast F ((pTerm i).z c) := by
      rw [← Finset.sum_coe_sort s']
      apply Finset.sum_congr rfl
      intro i _
      have hcancel : aL i * (evalMask F (pTerm i.1).x u / aL i) = evalMask F (pTerm i.1).x u :=
        mul_div_cancel₀ _ (haL_ne i)
      calc
        aL i * f2Cast F ((pTerm i.1).z c) *
            (evalMask F (pTerm i.1).x u / aL i * evalMask F (pTerm i.1).y x)
            = (aL i * (evalMask F (pTerm i.1).x u / aL i)) *
                evalMask F (pTerm i.1).y x * f2Cast F ((pTerm i.1).z c) := by ring
        _ = evalMask F (pTerm i.1).x u * evalMask F (pTerm i.1).y x * f2Cast F ((pTerm i.1).z c) := by
              rw [hcancel]
    rw [hrhs]
    simp only [evalMask, Finset.sum_mul, Finset.mul_sum]
    have hinner : ∀ a : A,
        (∑ b : B, ∑ i ∈ s',
          u a * (f2Cast F ((pTerm i).x a) * f2Cast F ((pTerm i).y b) * f2Cast F ((pTerm i).z c)) * x b) =
        ∑ i ∈ s', ∑ b : B,
          u a * (f2Cast F ((pTerm i).x a) * f2Cast F ((pTerm i).y b) * f2Cast F ((pTerm i).z c)) * x b :=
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
  have hmL : mWord L = fun _ => 1 := by
    ext i
    exact div_self (haL_ne i)
  have hslice_L : ∀ x : B → F, sliceMap F T L x = W (β x) := by
    intro x
    rw [hslice_fac L x, hmL]
    congr 1
    ext i
    simp [diagMul_apply]
  -- Step 2: `cSpan F T ≤ range W`, hence `d ≤ rank W`.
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
  -- Step 3: Multiplier words `S j = mWord (P j)` and `DZ = mWord Z`.
  let S : Fin k → (I → F) := fun j => mWord (P j)
  let DZ : I → F := mWord Z
  -- Key consequence of `free_word`: every nonzero multiplier `c₀ • 1 + ∑ c_j S_j` is injective on `β(B → F)`.
  have hmult_beta : ∀ (x : B → F), x ≠ 0 →
      ∀ (c₀ : F) (c : Fin k → F),
        diagMul (c₀ • (fun _ => (1 : F)) + ∑ j : Fin k, c j • S j) (β x) = 0 →
        c₀ = 0 ∧ ∀ j : Fin k, c j = 0 := by
    intro x hx c₀ c hkill
    have hex_b : ∃ b₀ : B, x b₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨b₀, hb₀⟩ := hex_b
    let : Module (ZMod 2) F := Module.compHom F (f2Cast F)
    obtain ⟨φ, hφb₀⟩ := exists_f2_functional_ne_zero hb₀
    let xbin : Vec B := fun b => φ (x b)
    have hxbin_ne : xbin ≠ 0 := by
      intro h0
      exact hφb₀ (congrFun h0 b₀)
    -- For every `i : I`, `β (f2Vec F xbin) i = f2Cast F (φ (β x i))`.
    have hbeta_bin : ∀ i : I, β (f2Vec F xbin) i = f2Cast F (φ (β x i)) := by
      intro i
      have hφ_eval : φ (β x i) = ∑ b : B, (pTerm i.1).y b * xbin b := by
        change φ (∑ b : B, ((pTerm i.1).y b) • x b) = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro b _
        exact φ.map_smul ((pTerm i.1).y b) (x b)
      rw [hφ_eval, map_sum]
      simp only [β, LinearMap.coe_mk, AddHom.coe_mk, evalMask, f2Vec, map_mul]
    -- Hence `diagMul μ (β (f2Vec F xbin)) = 0` as well.
    let μ : I → F := c₀ • (fun _ => (1 : F)) + ∑ j : Fin k, c j • S j
    have hkill_bin : diagMul μ (β (f2Vec F xbin)) = 0 := by
      ext i
      rw [diagMul_apply, Pi.zero_apply]
      have hi0 : μ i * β x i = 0 := congrFun hkill i
      rcases mul_eq_zero.mp hi0 with hμ0 | hβ0
      · rw [hμ0, zero_mul]
      · rw [hbeta_bin i, hβ0, map_zero, map_zero, mul_zero]
    -- Apply `W` to obtain a linear dependence of `T_L xbin, T_{P_j} xbin`, contradicting `free_word`.
    have hW0 : c₀ • sliceMap F T L (f2Vec F xbin) +
        ∑ j : Fin k, c j • sliceMap F T (P j) (f2Vec F xbin) = 0 := by
      have hW_expand : W (diagMul μ (β (f2Vec F xbin))) =
          c₀ • sliceMap F T L (f2Vec F xbin) +
            ∑ j : Fin k, c j • sliceMap F T (P j) (f2Vec F xbin) := by
        have hdiag_split : diagMul μ (β (f2Vec F xbin)) =
            c₀ • β (f2Vec F xbin) + ∑ j : Fin k, c j • diagMul (S j) (β (f2Vec F xbin)) := by
          ext i
          simp [μ, diagMul_apply, Finset.sum_apply, add_mul, Finset.sum_mul, mul_assoc]
        rw [hdiag_split, map_add, map_smul, map_sum, hslice_L]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul, ← hslice_fac]
      rw [← hW_expand, hkill_bin, map_zero]
    exact hfree_word xbin hxbin_ne c₀ c hW0
  -- Consequence: `β` is injective on `B → F`.
  have hβ_inj : Function.Injective β := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hxne
    have hkill : diagMul ((1 : F) • (fun _ => (1 : F)) + ∑ j : Fin k, (0 : F) • S j) (β x) = 0 := by
      ext i
      have hx0 : β x i = 0 := congrFun (LinearMap.mem_ker.mp hx) i
      simp [diagMul_apply, hx0]
    have h10 := (hmult_beta x hxne 1 0 hkill).1
    exact one_ne_zero h10
  -- Step 4: `H = ker W`, `J = im(β ∘ Y) ≤ H`, `dim J = m`, `D = H / J`, `h = dim D`.
  let H : Submodule F (I → F) := LinearMap.ker W
  let J : Submodule F (I → F) := LinearMap.range (β ∘ₗ Y)
  have hJH : J ≤ H := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    change W (β (Y u)) = 0
    rw [← hslice_L]
    exact hvanish_L u
  have hβY_inj : Function.Injective (β ∘ₗ Y) := hβ_inj.comp hY_inj
  have hdimJ : finrank F J = m := by
    have hrn := (β ∘ₗ Y).finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr hβY_inj, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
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
  have hdmh_le_s : cRank F T + m + h ≤ s := by
    have hrnW := W.finrank_range_add_finrank_ker
    have hfinI : finrank F (I → F) = s'.card := by
      rw [Module.finrank_fintype_fun_eq_card, hcardI]
    change finrank F (LinearMap.range W) + finrank F H = finrank F (I → F) at hrnW
    omega
  -- Multiplier injectivity on any nonzero `v ∈ J`.
  have hmult_J : ∀ v ∈ J, v ≠ 0 →
      ∀ (c₀ : F) (c : Fin k → F),
        diagMul (c₀ • (fun _ => (1 : F)) + ∑ j : Fin k, c j • S j) v = 0 →
        c₀ = 0 ∧ ∀ j : Fin k, c j = 0 := by
    rintro _ ⟨u, rfl⟩ hvne c₀ c hkill
    have hYu_ne : Y u ≠ 0 := by
      intro h0
      exact hvne (by simp [h0])
    exact hmult_beta (Y u) hYu_ne c₀ c hkill
  -- Step 5: Displacement maps `Fmaps j : J →ₗ[F] D`, horizontal rank `q`, skew rank `p`.
  have hS_J_mem_H : ∀ (j : Fin k) (v : J), diagMul (S j) v.1 ∈ H := by
    intro j v
    obtain ⟨u, hu⟩ := v.2
    rw [LinearMap.mem_ker, ← hu]
    change W (diagMul (mWord (P j)) (β (Y u))) = 0
    rw [← hslice_fac]
    exact hvanish_P j u
  let mulSJ : Fin k → (J →ₗ[F] H) := fun j =>
    { toFun := fun v => ⟨diagMul (S j) v.1, hS_J_mem_H j v⟩
      map_add' := fun v₁ v₂ => Subtype.ext (map_add (diagMul (S j)) v₁.1 v₂.1)
      map_smul' := fun c v => Subtype.ext (map_smul (diagMul (S j)) c v.1) }
  let Fmaps : Fin k → (J →ₗ[F] D) := fun j => JinH.mkQ ∘ₗ mulSJ j
  let horizMap : (Fin k → J) →ₗ[F] D :=
    { toFun := fun vs => ∑ j : Fin k, Fmaps j (vs j)
      map_add' := fun v₁ v₂ => by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun c vs => by simp [map_smul, Finset.smul_sum] }
  let q : ℕ := finrank F (LinearMap.range horizMap)
  let p : ℕ := finrank F (LinearMap.range (skewMap Fmaps))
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
      have hsingle : ∀ i : Fin k, Fmaps i (if i = j then v else 0) = if i = j then Fmaps j v else 0 := by
        intro i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      simp [hsingle]
  -- Step 6: Bounds on `q`: `k ≤ q ≤ min h (k * m)`.
  have hq_le_h : q ≤ h := Submodule.finrank_le _
  have hq_le_km : q ≤ k * m := by
    have hrn := horizMap.finrank_range_add_finrank_ker
    have hdom : finrank F (Fin k → J) = k * m := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, hdimJ]
    omega
  have hk_le_q : k ≤ q := by
    have hJ_ne : J ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdimJ
      omega
    let MJ : Submodule F (I → F) := J ⊔ ⨆ j : Fin k, J.map (diagMul (S j))
    have hgrowth : m + k ≤ finrank F MJ := by
      rw [← hdimJ]
      exact growth_lemma S hJ_ne hmult_J
    have hMJ_le_H : MJ ≤ H := by
      refine sup_le hJH (iSup_le fun j => ?_)
      rintro _ ⟨v, hvJ, rfl⟩
      exact hS_J_mem_H j ⟨v, hvJ⟩
    let MJinH : Submodule F H := MJ.comap H.subtype
    have hdimMJinH : finrank F MJinH = finrank F MJ := by
      have hmap : MJinH.map H.subtype = MJ := Submodule.map_comap_eq_of_le (by simpa using hMJ_le_H)
      have heq := (Submodule.equivMapOfInjective H.subtype Subtype.val_injective MJinH).finrank_eq
      rwa [hmap] at heq
    have hJinH_le_MJinH : JinH ≤ MJinH := Submodule.comap_mono le_sup_left
    have hMJ_map : MJinH.map JinH.mkQ = LinearMap.range horizMap := by
      rw [hhoriz_range]
      apply le_antisymm
      · rintro _ ⟨⟨v, hvH⟩, hvMJ, rfl⟩
        rcases Submodule.mem_sup.mp hvMJ with ⟨v0, hv0J, v1, hv1, rfl⟩
        have hv0H : v0 ∈ H := hJH hv0J
        have hv1H : v1 ∈ H := by
          have hsub : (⨆ j : Fin k, J.map (diagMul (S j))) ≤ H :=
            iSup_le fun j => by rintro _ ⟨w, hwJ, rfl⟩; exact hS_J_mem_H j ⟨w, hwJ⟩
          exact hsub hv1
        have hsplit : (⟨v0 + v1, hvH⟩ : H) = ⟨v0, hv0H⟩ + ⟨v1, hv1H⟩ := rfl
        rw [hsplit, map_add]
        have h0 : JinH.mkQ ⟨v0, hv0H⟩ = 0 := (Submodule.Quotient.mk_eq_zero JinH).mpr hv0J
        rw [h0, zero_add]
        have hind : ∀ w ∈ (⨆ j : Fin k, J.map (diagMul (S j))),
            ∀ hwH : w ∈ H, JinH.mkQ ⟨w, hwH⟩ ∈ ⨆ j : Fin k, LinearMap.range (Fmaps j) := by
          intro w hw
          induction hw using Submodule.iSup_induction' with
          | mem j y hy =>
            intro hyH
            obtain ⟨u, huJ, rfl⟩ := hy
            exact Submodule.mem_iSup_of_mem j ⟨⟨u, huJ⟩, rfl⟩
          | zero =>
            intro h0H
            have hz : (⟨0, h0H⟩ : H) = 0 := rfl
            rw [hz, map_zero]
            exact Submodule.zero_mem _
          | add x y hx hy ihx ihy =>
            intro hxyH
            have hxH : x ∈ H := by
              have hsub : (⨆ j : Fin k, J.map (diagMul (S j))) ≤ H :=
                iSup_le fun j => by rintro _ ⟨w, hwJ, rfl⟩; exact hS_J_mem_H j ⟨w, hwJ⟩
              exact hsub hx
            have hyH : y ∈ H := by
              have hsub : (⨆ j : Fin k, J.map (diagMul (S j))) ≤ H :=
                iSup_le fun j => by rintro _ ⟨w, hwJ, rfl⟩; exact hS_J_mem_H j ⟨w, hwJ⟩
              exact hsub hy
            have hsp : (⟨x + y, hxyH⟩ : H) = ⟨x, hxH⟩ + ⟨y, hyH⟩ := rfl
            rw [hsp, map_add]
            exact Submodule.add_mem _ (ihx hxH) (ihy hyH)
        exact hind v1 hv1 hv1H
      · refine iSup_le fun j => ?_
        rintro _ ⟨v, rfl⟩
        refine ⟨mulSJ j v, ?_, rfl⟩
        exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j ⟨v.1, v.2, rfl⟩)
    have hq_add := finrank_map_mkQ_add hJinH_le_MJinH
    rw [hMJ_map, hdimJinH, hdimMJinH] at hq_add
    change q + m = finrank F MJ at hq_add
    omega
  -- Step 7: Induced maps `R_j : D →ₗ[F] (C → F)`, `Rall : (Fin k → D) →ₗ[F] (C → F)` kills `range (skewMap Fmaps)`.
  let WSH : Fin k → (H →ₗ[F] (C → F)) := fun j => W ∘ₗ diagMul (S j) ∘ₗ H.subtype
  have hker_WSH : ∀ j : Fin k, JinH ≤ LinearMap.ker (WSH j) := by
    intro j
    rintro ⟨v, hvH⟩ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    change W (diagMul (S j) (β (Y u))) = 0
    rw [← hslice_fac]
    exact hvanish_P j u
  let Rmaps : Fin k → (D →ₗ[F] (C → F)) := fun j => JinH.liftQ (WSH j) (hker_WSH j)
  have hRmaps_mkQ : ∀ (j : Fin k) (v : H), Rmaps j (JinH.mkQ v) = W (diagMul (S j) v.1) :=
    fun _ _ => rfl
  let Rall : (Fin k → D) →ₗ[F] (C → F) :=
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
    change W (diagMul (S e.1.1) (diagMul (S e.1.2) (v e).1) +
      diagMul (S e.1.2) (diagMul (S e.1.1) (v e).1)) = 0
    rw [diagMul_comm (S e.1.2) (S e.1.1), char2_mod_add_self (F := F), map_zero]
  have hRall_rk : finrank F (LinearMap.range Rall) + p ≤ k * h := by
    have hrn := Rall.finrank_range_add_finrank_ker
    have hdimD : finrank F (Fin k → D) = k * h := finrank_fun_fin k
    have hker_ge : p ≤ finrank F (LinearMap.ker Rall) := Submodule.finrank_mono hskew_le_ker
    omega
  -- Step 8: Lift inequality `g + p ≤ q + k * h`.
  let βY : (Fin m → F) →ₗ[F] J :=
    { toFun := fun u => ⟨β (Y u), ⟨u, rfl⟩⟩
      map_add' := fun u₁ u₂ => Subtype.ext (by simp [map_add])
      map_smul' := fun c u => Subtype.ext (by simp [map_smul]) }
  have hξ_mem_H : ∀ u : Fin m → F, β (X u) + diagMul DZ (β (Y u)) ∈ H := by
    intro u
    rw [LinearMap.mem_ker, map_add, ← hslice_L, ← hslice_fac, hlift_eq u]
    exact char2_mod_add_self (F := F) _
  let ξH : (Fin m → F) →ₗ[F] H :=
    { toFun := fun u => ⟨β (X u) + diagMul DZ (β (Y u)), hξ_mem_H u⟩
      map_add' := fun u₁ u₂ => by
        apply Subtype.ext
        simp only [Submodule.coe_add, map_add]
        abel
      map_smul' := fun c u => by
        apply Subtype.ext
        simp only [SetLike.val_smul, map_smul, smul_add, RingHom.id_apply] }
  let ξ : (Fin m → F) →ₗ[F] D := JinH.mkQ ∘ₗ ξH
  let V : Submodule F (C → F) := liftImageY F T Z Y
  let FZH : H →ₗ[F] ((C → F) ⧸ V) := V.mkQ ∘ₗ W ∘ₗ diagMul DZ ∘ₗ H.subtype
  have hker_FZH : JinH ≤ LinearMap.ker FZH := by
    rintro ⟨v, hvH⟩ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    change V.mkQ (W (diagMul DZ (β (Y u)))) = 0
    rw [← hslice_fac, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨u, rfl⟩
  let FZ : D →ₗ[F] ((C → F) ⧸ V) := JinH.liftQ FZH hker_FZH
  have hFZ_mkQ : ∀ v : H, FZ (JinH.mkQ v) = V.mkQ (W (diagMul DZ v.1)) := fun _ => rfl
  have hmod_P : ∀ (j : Fin k) (u : Fin m → F),
      V.mkQ (sliceMap F T (P j) (X u)) = V.mkQ (Rmaps j (ξ u)) + FZ (Fmaps j (βY u)) := by
    intro j u
    have h1 : Rmaps j (ξ u) =
        sliceMap F T (P j) (X u) + W (diagMul DZ (diagMul (S j) (β (Y u)))) := by
      change Rmaps j (JinH.mkQ (ξH u)) = _
      rw [hRmaps_mkQ]
      change W (diagMul (S j) (β (X u) + diagMul DZ (β (Y u)))) = _
      rw [map_add, map_add, ← hslice_fac, diagMul_comm (S j) DZ]
    have h2 := congrArg V.mkQ h1
    rw [map_add] at h2
    have h3 : V.mkQ (W (diagMul DZ (diagMul (S j) (β (Y u))))) = FZ (Fmaps j (βY u)) :=
      (hFZ_mkQ (mulSJ j (βY u))).symm
    rw [h3] at h2
    exact char2_eq_add_of_eq_add (F := F) h2
  let map_R : (Fin k → (Fin m → F)) →ₗ[F] ((C → F) ⧸ V) :=
    { toFun := fun us => V.mkQ (Rall (fun j => ξ (us j)))
      map_add' := fun u₁ u₂ => by
        simp only [Pi.add_apply, map_add]
        change V.mkQ (Rall ((fun j => ξ (u₁ j)) + (fun j => ξ (u₂ j)))) = _
        rw [map_add, map_add]
      map_smul' := fun c us => by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
        change V.mkQ (Rall (c • fun j => ξ (us j))) = _
        rw [map_smul, map_smul] }
  let map_F : (Fin k → (Fin m → F)) →ₗ[F] ((C → F) ⧸ V) :=
    { toFun := fun us => FZ (horizMap (fun j => βY (us j)))
      map_add' := fun u₁ u₂ => by
        simp only [Pi.add_apply, map_add]
        change FZ (horizMap ((fun j => βY (u₁ j)) + (fun j => βY (u₂ j)))) = _
        rw [map_add, map_add]
      map_smul' := fun c us => by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
        change FZ (horizMap (c • fun j => βY (us j))) = _
        rw [map_smul, map_smul] }
  have hconcat_eq : concatMap F T P Z Y X = map_R + map_F := by
    apply LinearMap.ext
    intro us
    simp only [concatMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_R, map_F,
      map_sum, Rall, horizMap]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact hmod_P j (us j)
  have hmap_R_rk : finrank F (LinearMap.range map_R) ≤ finrank F (LinearMap.range Rall) := by
    have hsub : LinearMap.range map_R ≤ (LinearMap.range Rall).map V.mkQ := by
      rintro _ ⟨us, rfl⟩
      exact ⟨Rall (fun j => ξ (us j)), ⟨fun j => ξ (us j), rfl⟩, rfl⟩
    exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
  have hmap_F_rk : finrank F (LinearMap.range map_F) ≤ q := by
    have hsub : LinearMap.range map_F ≤ (LinearMap.range horizMap).map FZ := by
      rintro _ ⟨us, rfl⟩
      exact ⟨horizMap (fun j => βY (us j)), ⟨fun j => βY (us j), rfl⟩, rfl⟩
    exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
  have hgp_le : rankG F T P Z Y X + p ≤ q + k * h := by
    have hgr : rankG F T P Z Y X ≤ finrank F (LinearMap.range Rall) + q := by
      unfold rankG
      rw [hconcat_eq]
      calc
        finrank F (LinearMap.range (map_R + map_F))
            ≤ finrank F (LinearMap.range map_R) + finrank F (LinearMap.range map_F) :=
              finrank_range_add_le map_R map_F
        _ ≤ finrank F (LinearMap.range Rall) + q := Nat.add_le_add hmap_R_rk hmap_F_rk
    omega
  -- Step 9: Case `k = 2`: `p ≤ min m (2 * q)` and `q + min 2 (m - p) ≤ 2 * p`.
  have hk2_bound : k = 2 → p ≤ min m (2 * q) ∧ q + min 2 (m - p) ≤ 2 * p := by
    intro hk2
    subst hk2
    let F0 : J →ₗ[F] D := Fmaps 0
    let F1 : J →ₗ[F] D := Fmaps 1
    let vert : J →ₗ[F] (D × D) := F1.prod F0
    let horiz2 : (J × J) →ₗ[F] D := F0.coprod F1
    -- Identify `p = finrank (range vert)` and `q = finrank (range horiz2)`.
    have hp_eq : p = finrank F (LinearMap.range vert) := by
      let eD : (Fin 2 → D) ≃ₗ[F] (D × D) :=
        { toFun := fun d => (d 0, d 1)
          invFun := fun p => ![p.1, p.2]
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
            rw [Finset.sum_apply, sum_pairs2]
            simp [pairSkew, F1]
          have h1 : skewMap Fmaps v 1 = F0 (v ⟨(0, 1), by decide⟩) := by
            change (∑ e : Pairs 2, pairSkew Fmaps e (v e)) 1 = _
            rw [Finset.sum_apply, sum_pairs2]
            simp [pairSkew, F0]
          rw [h0, h1] at hv'
          exact hv'
        · rintro ⟨u, hu⟩
          refine ⟨fun _ => u, ?_⟩
          change (skewMap Fmaps (fun _ => u) 0, skewMap Fmaps (fun _ => u) 1) = (d0, d1)
          have h0 : skewMap Fmaps (fun _ => u) 0 = F1 u := by
            change (∑ e : Pairs 2, pairSkew Fmaps e u) 0 = _
            rw [Finset.sum_apply, sum_pairs2]
            simp [pairSkew, F1]
          have h1 : skewMap Fmaps (fun _ => u) 1 = F0 u := by
            change (∑ e : Pairs 2, pairSkew Fmaps e u) 1 = _
            rw [Finset.sum_apply, sum_pairs2]
            simp [pairSkew, F0]
          rw [h0, h1]
          exact hu
      have heq := (Submodule.equivMapOfInjective eD.toLinearMap eD.injective
        (LinearMap.range (skewMap Fmaps))).finrank_eq
      rw [← LinearMap.range_comp, hcomp] at heq
      exact heq
    have hq_eq : q = finrank F (LinearMap.range horiz2) := by
      have hr : LinearMap.range horiz2 = LinearMap.range horizMap := by
        rw [hhoriz_range, LinearMap.range_coprod]
        apply le_antisymm
        · exact sup_le (le_iSup (fun i : Fin 2 => LinearMap.range (Fmaps i)) 0)
            (le_iSup (fun i : Fin 2 => LinearMap.range (Fmaps i)) 1)
        · refine iSup_le fun i => ?_
          fin_cases i
          · exact le_sup_left
          · exact le_sup_right
      rw [hr]
    have hp_le_m : p ≤ m := by
      rw [hp_eq]
      have hrn := vert.finrank_range_add_finrank_ker
      rw [hdimJ] at hrn
      omega
    have hp_le_2q : p ≤ 2 * q := by
      rw [hp_eq, hq_eq]
      have hle : LinearMap.range vert ≤
          (LinearMap.range horiz2).prod (LinearMap.range horiz2) := by
        rintro _ ⟨v, rfl⟩
        exact ⟨⟨(0, v), by simp [horiz2, vert, F1]⟩, ⟨(v, 0), by simp [horiz2, vert, F0]⟩⟩
      calc
        finrank F (LinearMap.range vert)
            ≤ finrank F ((LinearMap.range horiz2).prod (LinearMap.range horiz2)) :=
              Submodule.finrank_mono hle
        _ = 2 * finrank F (LinearMap.range horiz2) := by
              rw [finrank_prod_submodule]; omega
    -- `N = ker F0 ⊓ ker F1 = ker vert`, of dimension `m - p`.
    let N : Submodule F J := LinearMap.ker vert
    have hdimN : finrank F N + p = m := by
      rw [hp_eq]
      have hrn := vert.finrank_range_add_finrank_ker
      change finrank F (LinearMap.range vert) + finrank F N = finrank F J at hrn
      rw [hdimJ] at hrn
      omega
    have hN_S0 : ∀ v : N, diagMul (S 0) v.1.1 ∈ J := by
      intro v
      have hF0 : F0 v.1 = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp v.2)
      exact (Submodule.Quotient.mk_eq_zero JinH).mp hF0
    have hN_S1 : ∀ v : N, diagMul (S 1) v.1.1 ∈ J := by
      intro v
      have hF1 : F1 v.1 = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp v.2)
      exact (Submodule.Quotient.mk_eq_zero JinH).mp hF1
    let S0N : N →ₗ[F] J :=
      { toFun := fun v => ⟨diagMul (S 0) v.1.1, hN_S0 v⟩
        map_add' := fun v₁ v₂ => Subtype.ext (map_add (diagMul (S 0)) v₁.1.1 v₂.1.1)
        map_smul' := fun c v => Subtype.ext (map_smul (diagMul (S 0)) c v.1.1) }
    let S1N : N →ₗ[F] J :=
      { toFun := fun v => ⟨diagMul (S 1) v.1.1, hN_S1 v⟩
        map_add' := fun v₁ v₂ => Subtype.ext (map_add (diagMul (S 1)) v₁.1.1 v₂.1.1)
        map_smul' := fun c v => Subtype.ext (map_smul (diagMul (S 1)) c v.1.1) }
    let KH : Submodule F (J × J) := LinearMap.ker horiz2
    have hdimKH : q + finrank F KH = 2 * m := by
      rw [hq_eq]
      have hrn := horiz2.finrank_range_add_finrank_ker
      change finrank F (LinearMap.range horiz2) + finrank F KH = finrank F (J × J) at hrn
      rw [Module.finrank_prod, hdimJ] at hrn
      omega
    have hψ_mem : ∀ v : N, (S1N v, S0N v) ∈ KH := by
      intro v
      rw [LinearMap.mem_ker]
      change JinH.mkQ (mulSJ 0 (S1N v)) + JinH.mkQ (mulSJ 1 (S0N v)) = 0
      rw [← map_add]
      have h0 : mulSJ 0 (S1N v) + mulSJ 1 (S0N v) = 0 := by
        apply Subtype.ext
        change diagMul (S 0) (diagMul (S 1) v.1.1) + diagMul (S 1) (diagMul (S 0) v.1.1) = 0
        rw [diagMul_comm (S 1) (S 0), char2_mod_add_self (F := F)]
      rw [h0, map_zero]
    -- Work in ambient `(I → F) × (I → F)` so quotients by `Namb × Namb` require no nested submodules.
    let Namb : Submodule F (I → F) := N.map J.subtype
    have hNamb_dim : finrank F Namb = finrank F N :=
      (Submodule.equivMapOfInjective J.subtype Subtype.val_injective N).finrank_eq.symm
    let KHamb : Submodule F ((I → F) × (I → F)) := KH.map (J.subtype.prodMap J.subtype)
    have hKHamb_dim : finrank F KHamb = finrank F KH := by
      have hinj : Function.Injective (J.subtype.prodMap J.subtype) := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        have h1 : a₁.1 = a₂.1 := congrArg Prod.fst h
        have h2 : b₁.1 = b₂.1 := congrArg Prod.snd h
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      exact (Submodule.equivMapOfInjective _ hinj KH).finrank_eq.symm
    let N2amb : Submodule F ((I → F) × (I → F)) := Namb.prod Namb
    have hN2amb_dim : finrank F N2amb = 2 * finrank F N := by
      rw [finrank_prod_submodule, hNamb_dim]; omega
    have hN2amb_le_KHamb : N2amb ≤ KHamb := by
      rintro ⟨x₁, x₂⟩ ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, rfl⟩⟩
      refine ⟨(v₁, v₂), ?_, rfl⟩
      change (v₁, v₂) ∈ LinearMap.ker horiz2
      rw [LinearMap.mem_ker]
      have h0 : F0 v₁ = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hv₁)
      have h1 : F1 v₂ = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hv₂)
      change F0 v₁ + F1 v₂ = 0
      rw [h0, h1, add_zero]
    have hquot_dim : finrank F (KHamb.map N2amb.mkQ) + q = 2 * p := by
      have hadd := finrank_map_mkQ_add hN2amb_le_KHamb
      rw [hN2amb_dim, hKHamb_dim] at hadd
      omega
    -- Map `φ : Namb →ₗ[F] (((I → F) × (I → F)) ⧸ N2amb)` via `v ↦ (S₁ v, S₀ v) mod N2amb`.
    let φ : Namb →ₗ[F] (((I → F) × (I → F)) ⧸ N2amb) :=
      N2amb.mkQ ∘ₗ ((diagMul (S 1)).prod (diagMul (S 0))) ∘ₗ Namb.subtype
    have hφ_range_le : LinearMap.range φ ≤ KHamb.map N2amb.mkQ := by
      rintro _ ⟨⟨x, v, hvN, rfl⟩, rfl⟩
      refine ⟨((S1N ⟨v, hvN⟩).1, (S0N ⟨v, hvN⟩).1),
        ⟨(S1N ⟨v, hvN⟩, S0N ⟨v, hvN⟩), hψ_mem ⟨v, hvN⟩, rfl⟩, rfl⟩
    let U_N : Submodule F Namb := LinearMap.ker φ
    have hφ_rn : finrank F (LinearMap.range φ) + finrank F U_N = finrank F Namb :=
      φ.finrank_range_add_finrank_ker
    have hφ_le : finrank F (LinearMap.range φ) ≤ finrank F (KHamb.map N2amb.mkQ) :=
      Submodule.finrank_mono hφ_range_le
    -- Either `U_N = ⊥` (so `m - p ≤ 2p - q`) or `U_N ≠ ⊥` (growth costs `≥ 2`, so `2 ≤ 2p - q`).
    have hbound2 : q + min 2 (m - p) ≤ 2 * p := by
      by_cases hU0 : U_N = ⊥
      · rw [hU0, finrank_bot, add_zero] at hφ_rn
        omega
      · let Uamb : Submodule F (I → F) := U_N.map Namb.subtype
        have hUamb_dim : finrank F Uamb = finrank F U_N :=
          (Submodule.equivMapOfInjective Namb.subtype Subtype.val_injective _).finrank_eq.symm
        have hUamb_ne : Uamb ≠ ⊥ := by
          obtain ⟨u, huU, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
          intro hbot
          have hmem : u.1 ∈ (⊥ : Submodule F (I → F)) := by
            rw [← hbot]
            exact ⟨u, huU, rfl⟩
          exact hune (Subtype.ext hmem)
        have hUamb_le_J : Uamb ≤ J := by
          rintro _ ⟨u, _, rfl⟩
          obtain ⟨v, _, hv⟩ := u.2
          change u.1 ∈ J
          rw [← hv]
          exact v.2
        have hMU_le_Namb : (Uamb ⊔ ⨆ i : Fin 2, Uamb.map (diagMul (S i))) ≤ Namb := by
          refine sup_le ?_ (iSup_le fun i => ?_)
          · rintro _ ⟨u, _, rfl⟩
            exact u.2
          · rintro _ ⟨_, ⟨u, huU, rfl⟩, rfl⟩
            have hker : (diagMul (S 1) u.1, diagMul (S 0) u.1) ∈ N2amb :=
              (Submodule.Quotient.mk_eq_zero N2amb).mp (LinearMap.mem_ker.mp huU)
            fin_cases i
            · exact hker.2
            · exact hker.1
        have hmult_U : ∀ v ∈ Uamb, v ≠ 0 →
            ∀ (c₀ : F) (c : Fin 2 → F),
              diagMul (c₀ • (fun _ => (1 : F)) + ∑ i : Fin 2, c i • S i) v = 0 →
              c₀ = 0 ∧ ∀ i : Fin 2, c i = 0 := fun v hv => hmult_J v (hUamb_le_J hv)
        have hgrowthU := growth_lemma S hUamb_ne hmult_U
        have hmonoU := Submodule.finrank_mono hMU_le_Namb
        rw [hUamb_dim] at hgrowthU
        rw [hNamb_dim] at hmonoU
        omega
    exact ⟨by omega, hbound2⟩
  -- Step 10: Case `k = 3`: `9 + q ≤ 2 * p`.
  have hk3_bound : k = 3 → 9 + q ≤ 2 * p := by
    intro hk3
    subst hk3
    -- Pick 3 coordinate evaluations jointly surjective on `J` (using `m ≥ 3`).
    obtain ⟨idx, hsurj⟩ := exists_surj_coords J 3 (by rw [hdimJ]; exact hm)
    let ev3 : J →ₗ[F] (Fin 3 → F) :=
      { toFun := fun v t => v.1 (idx t)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker_ev3_dim : finrank F (LinearMap.ker ev3) + 3 = m := by
      have hrn := ev3.finrank_range_add_finrank_ker
      have hr : finrank F (LinearMap.range ev3) = 3 := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      rw [hr, hdimJ] at hrn
      omega
    -- Find a nonzero multiplier `μ = c₀ • 1 + ∑ c_j S_j` vanishing at `idx 0, idx 1, idx 2`.
    let evalMult : (F × (Fin 3 → F)) →ₗ[F] (Fin 3 → F) :=
      { toFun := fun cc t => cc.1 + ∑ j : Fin 3, cc.2 j * S j (idx t)
        map_add' := fun cc₁ cc₂ => by
          ext t
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          ring
        map_smul' := fun r cc => by
          ext t
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            mul_add, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          ring }
    have hker_evalMult_ne : LinearMap.ker evalMult ≠ ⊥ := by
      intro hbot
      have hrn := evalMult.finrank_range_add_finrank_ker
      rw [hbot, finrank_bot, add_zero, Module.finrank_prod, Module.finrank_self,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
      have hle : finrank F (LinearMap.range evalMult) ≤ 3 := by
        have h := Submodule.finrank_le (LinearMap.range evalMult)
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
        exact h
      omega
    obtain ⟨⟨c₀, c⟩, hcc_ker, hcc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_evalMult_ne
    let μ : I → F := c₀ • (fun _ => (1 : F)) + ∑ j : Fin 3, c j • S j
    have hμ_zero : ∀ t : Fin 3, μ (idx t) = 0 := by
      intro t
      have ht : evalMult (c₀, c) t = 0 := congrFun (LinearMap.mem_ker.mp hcc_ker) t
      simpa [μ, evalMult, Finset.sum_apply] using ht
    -- Show `Fc = ∑ c_j Fmaps j` has rank `≥ 3` by injecting `ker Fc` into `ker ev3`.
    let Fc : J →ₗ[F] D := ∑ j : Fin 3, c j • Fmaps j
    have hFc_ker_memJ : ∀ v ∈ LinearMap.ker Fc, diagMul μ v.1 ∈ J := by
      intro v hv
      have hFc0 : Fc v = 0 := LinearMap.mem_ker.mp hv
      have hsum_mem : (∑ j : Fin 3, c j • mulSJ j v) ∈ JinH := by
        have hmk0 : JinH.mkQ (∑ j : Fin 3, c j • mulSJ j v) = 0 := by
          rw [map_sum]
          simp_rw [map_smul]
          exact hFc0
        exact (Submodule.Quotient.mk_eq_zero JinH).mp hmk0
      have hsum_eq : (∑ j : Fin 3, c j • mulSJ j v).1 =
          diagMul (∑ j : Fin 3, c j • S j) v.1 := by
        ext i
        simp [mulSJ, diagMul_apply, Finset.sum_apply, Finset.sum_mul, mul_assoc]
      have hSsum_mem : diagMul (∑ j : Fin 3, c j • S j) v.1 ∈ J := by
        rw [← hsum_eq]
        exact hsum_mem
      have hμ_split : diagMul μ v.1 = c₀ • v.1 + diagMul (∑ j : Fin 3, c j • S j) v.1 := by
        ext i
        simp [μ, diagMul_apply, add_mul]
      rw [hμ_split]
      exact J.add_mem (J.smul_mem c₀ v.2) hSsum_mem
    -- Compare dimensions in ambient `I → F`: `diagMul μ` injects `(ker Fc).map J.subtype` into `(ker ev3).map J.subtype`.
    let KFcAmb : Submodule F (I → F) := (LinearMap.ker Fc).map J.subtype
    let Kev3Amb : Submodule F (I → F) := (LinearMap.ker ev3).map J.subtype
    have hKFc_dim : finrank F KFcAmb = finrank F (LinearMap.ker Fc) :=
      (Submodule.equivMapOfInjective J.subtype Subtype.val_injective _).finrank_eq.symm
    have hKev3_dim : finrank F Kev3Amb = finrank F (LinearMap.ker ev3) :=
      (Submodule.equivMapOfInjective J.subtype Subtype.val_injective _).finrank_eq.symm
    have hmap_le : KFcAmb.map (diagMul μ) ≤ Kev3Amb := by
      rintro _ ⟨_, ⟨v, hvFc, rfl⟩, rfl⟩
      refine ⟨⟨diagMul μ v.1, hFc_ker_memJ v hvFc⟩, ?_, rfl⟩
      change (⟨diagMul μ v.1, hFc_ker_memJ v hvFc⟩ : J) ∈ LinearMap.ker ev3
      rw [LinearMap.mem_ker]
      ext t
      simp [ev3, diagMul_apply, hμ_zero t]
    let μRestr : KFcAmb →ₗ[F] (I → F) := (diagMul μ).domRestrict KFcAmb
    have hμRestr_inj : Function.Injective μRestr := by
      intro x₁ x₂ heq
      have hdiff : diagMul μ (x₁.1 - x₂.1) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr heq
      have hmemJ : x₁.1 - x₂.1 ∈ J := by
        have hsub : KFcAmb ≤ J := by rintro _ ⟨v, _, rfl⟩; exact v.2
        exact hsub (KFcAmb.sub_mem x₁.2 x₂.2)
      have hsub0 : x₁.1 - x₂.1 = 0 := by
        by_contra hne
        obtain ⟨hc₀0, hc0⟩ := hmult_J (x₁.1 - x₂.1) hmemJ hne c₀ c hdiff
        exact hcc_ne (Prod.ext hc₀0 (funext hc0))
      exact Subtype.ext (sub_eq_zero.mp hsub0)
    have hmap_dim : finrank F (KFcAmb.map (diagMul μ)) = finrank F KFcAmb := by
      have hrange : LinearMap.range μRestr = KFcAmb.map (diagMul μ) := by
        ext y; simp [μRestr, Submodule.mem_map]
      have hrn := μRestr.finrank_range_add_finrank_ker
      rw [hrange, LinearMap.ker_eq_bot.mpr hμRestr_inj, finrank_bot, add_zero] at hrn
      exact hrn
    have hkerFc_le : finrank F (LinearMap.ker Fc) ≤ finrank F (LinearMap.ker ev3) := by
      rw [← hKFc_dim, ← hKev3_dim, ← hmap_dim]
      exact Submodule.finrank_mono hmap_le
    have hρ_ge3 : 3 ≤ finrank F (LinearMap.range Fc) := by
      have hrn := Fc.finrank_range_add_finrank_ker
      rw [hdimJ] at hrn
      omega
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hFc0 : Fc = 0 := by simp [Fc, hc0]
      rw [hFc0, LinearMap.range_zero, finrank_bot] at hρ_ge3
      omega
    have hbound3 := skew_bound_k3 Fmaps c hc_ne
    rw [← hhoriz_range] at hbound3
    change 3 * finrank F (LinearMap.range Fc) + q ≤ 2 * p at hbound3
    omega
  exact ⟨h, q, p, hdmh_le_s, ⟨hk_le_q, le_min hq_le_h hq_le_km, hgp_le, hk2_bound, hk3_bound⟩⟩

/-- **Soundness of SkewAugmentation (SDT v2 Opcode 40)**:
    If every `(h, q, p)` satisfying `Feasible` has `d + m + h > r`, then `Exclusion T r`. -/
theorem sound {T : TensorF2 A B C} {r : ℕ} (e : Evidence F T r) : Exclusion T r := by
  intro hfits
  obtain ⟨h, q, p, hle, hfeas⟩ := exists_feasible e.toWitness hfits
  have hgt := e.refute h q p hfeas
  omega

end SkewRule
end Sudriter.SkewAugmentation
