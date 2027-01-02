module
public import Sudriter.PencilDual
public import Sudriter.RadialCharge
@[expose] public section

/-!
Finite-𝔽₂ Bochner–MacWilliams & Cut-Parity Tensor Geometry Lower Bound
(`AnisotropicKrawtchouk`, SDT v2 Opcode 43).

This module formalizes:
1. **Theorem 1 (`bochner_macwilliams_eq`, `anisotropic_krawtchouk_nonneg`)**:
   For any rank-`r` binary decomposition `T = ∑_{i=1}^r u_i ⊗ y_i ⊗ z_i`, every
   `v ∈ 𝔽₂^A`, and every `j ∈ ℕ`:
   `B_j(v) := ∑_{h ∈ 𝔽₂^A} (-1)^⟨h, v⟩ K_j(|W_h|; r) = 2^|A| · #{S ⊆ [r] : |S| = j, ∑_{i∈S} u_i = v} ≥ 0`.
2. **Theorem 2 (`cut_parity_bound`, `cut_parity_sound`)** — `ASTRA_ETG_F2` Rule A:
   Using the global parity functional `λ = ∑_{i∈s} u_i` (`|W_h| mod 2 = ⟨h, λ⟩`),
   for any score `f : ℕ → ℤ` with nonnegative Krawtchouk dual `F_j ≥ 0` (`0 < j ≤ r`):
   `2 · 2^|A| · F_0 ≤ 2^r · (2 f_0 + ∑_{h≠0} (G_0 + G_1)(d_h) + max_λ ∑_{h≠0} (-1)^⟨h,λ⟩ (G_0 - G_1)(d_h))`.
3. **Theorem 3 (`anisotropic_dual_sound`)**:
   Unified dual certificate combining arbitrary nonnegative Bochner–MacWilliams multipliers
   `μ(v, j) ≥ 0`, nonnegative weights on valid 2-slice idempotent pencil lower bounds
   (`|W_{u0}| + |W_{u1}| + |W_{u0+u1}| ≥ 2 · D_pencil`), and parity-aware (or unconditional)
   upper envelopes on the induced per-mask score `c(h, w)`.
-/
noncomputable section
namespace Sudriter.AnisotropicKrawtchouk
open Finset Module Submodule
open scoped Classical

/-! ### Part 1: Slice Ranks, Binary Characters, and Binary Krawtchouk Polynomials -/

/-- Rank of the contraction slice `T_h = Contraction T h`. -/
def sliceRank {A B C : Type} [Fintype A] [Fintype B]
    (T : TensorF2 A B C) (h : Vec A) : ℕ :=
  finrank K (colSpan (Contraction T h))

theorem sliceRank_eq_matrix_rank {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (h : Vec A) :
    sliceRank T h = (Matrix.of (Contraction T h)).rank := by
  rw [Matrix.rank_eq_finrank_span_cols]
  rfl

/-- Every active-support weight `w_h = |W_h|` dominates `rank(T_h)`. -/
theorem rank_slice_le_weight {A B C : Type} [Fintype A] [Fintype B]
    (s : Finset ℕ) (p : ℕ → Product A B C) (h : Vec A) :
    sliceRank (expand s p) h ≤ (active s p h).card :=
  contraction s p h

theorem active_zero {A B C : Type} [Fintype A]
    (s : Finset ℕ) (p : ℕ → Product A B C) :
    active s p 0 = ∅ := by
  ext i
  simp [active, dot]

/-- Multiplicative sign character on `K = ZMod 2`: `0 ↦ 1`, `1 ↦ -1`. -/
def f2Sign (x : K) : ℤ := if x = 0 then 1 else -1

lemma f2Sign_zero : f2Sign 0 = 1 := rfl

lemma f2Sign_one : f2Sign 1 = -1 := by decide

lemma f2Sign_add (a b : K) : f2Sign (a + b) = f2Sign a * f2Sign b := by
  revert a b; decide

lemma f2Sign_sum {ι : Type*} (s : Finset ι) (f : ι → K) :
    f2Sign (∑ i ∈ s, f i) = ∏ i ∈ s, f2Sign (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [f2Sign_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, f2Sign_add, ih]

/-- Binary additive character `(-1)^⟨h, v⟩` on `Vec A = A → ZMod 2`. -/
def chi {A : Type} [Fintype A] (h v : Vec A) : ℤ := f2Sign (dot h v)

lemma chi_comm {A : Type} [Fintype A] (h v : Vec A) : chi h v = chi v h := by
  unfold chi dot
  congr 1
  apply sum_congr rfl
  intro a _
  exact mul_comm _ _

lemma chi_zero_left {A : Type} [Fintype A] (v : Vec A) : chi 0 v = 1 := by
  simp [chi, dot, f2Sign_zero]

lemma chi_zero_right {A : Type} [Fintype A] (h : Vec A) : chi h 0 = 1 := by
  simp [chi, dot, f2Sign_zero]

lemma chi_add_left {A : Type} [Fintype A] (h₁ h₂ v : Vec A) :
    chi (h₁ + h₂) v = chi h₁ v * chi h₂ v := by
  have hdot : dot (h₁ + h₂) v = dot h₁ v + dot h₂ v := by
    simp [dot, add_mul, sum_add_distrib]
  simp only [chi, hdot, f2Sign_add]

lemma chi_add_right {A : Type} [Fintype A] (h v₁ v₂ : Vec A) :
    chi h (v₁ + v₂) = chi h v₁ * chi h v₂ := by
  rw [chi_comm, chi_add_left, chi_comm v₁ h, chi_comm v₂ h]

lemma chi_sum_right {A : Type} [Fintype A] {ι : Type*}
    (h : Vec A) (S : Finset ι) (f : ι → Vec A) :
    chi h (∑ i ∈ S, f i) = ∏ i ∈ S, chi h (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [chi_zero_right]
  | @insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha, chi_add_right, ih]

private lemma f2_add_self (c : K) : c + c = 0 := by
  revert c; decide

private lemma vec_add_eq_zero_iff {A : Type} (v y : Vec A) : v + y = 0 ↔ y = v := by
  constructor
  · intro h
    funext a
    have ha := congrFun h a
    simp only [Pi.add_apply, Pi.zero_apply] at ha
    calc
      y a = (v a + v a) + y a := by rw [f2_add_self, zero_add]
      _ = v a + (v a + y a) := by rw [add_assoc]
      _ = v a := by rw [ha, add_zero]
  · rintro rfl
    funext a
    exact f2_add_self _

/-- Character orthogonality on `𝔽₂^A`: `∑_h (-1)^⟨h, v⟩ = 2^|A|` if `v = 0`, else `0`. -/
theorem sum_chi_eq {A : Type} [Fintype A] (v : Vec A) :
    (∑ h : Vec A, chi h v) = if v = 0 then (2 : ℤ) ^ Fintype.card A else 0 := by
  by_cases hv : v = 0
  · subst hv
    simp [chi_zero_right, Vec, K, ZMod.card]
  · rw [ite_eq_right hv]
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hv
    simp only [Pi.zero_apply] at ha₀
    let e : Vec A := fun a => if a = a₀ then 1 else 0
    have hev : dot e v = v a₀ := by
      unfold dot e
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha
        simp [ha]
      · intro h
        exact (h (mem_univ a₀)).elim
    have hchie : chi e v = -1 := by
      simp [chi, hev, f2Sign, ha₀]
    refine Finset.sum_involution (fun h _ => h + e) ?_ ?_ ?_ ?_
    · intro h _
      rw [chi_add_left, hchie]
      ring
    · intro h _ _ heq
      have h0 := congrFun heq a₀
      simp [e] at h0
    · intro h _
      exact mem_univ _
    · intro h _
      funext a
      simp only [Pi.add_apply]
      rw [add_assoc, f2_add_self, add_zero]

/-- Binary Krawtchouk polynomial `K_j(w; r) = ∑_{t=0}^j (-1)^t C(w, t) C(r - w, j - t)`. -/
def krawtchouk (r j w : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (j + 1),
    (-1 : ℤ) ^ t * (w.choose t : ℤ) * ((r - w).choose (j - t) : ℤ)

lemma krawtchouk_zero_left (r w : ℕ) : krawtchouk r 0 w = 1 := by
  simp [krawtchouk]

/-- Combinatorial expansion of the binary Krawtchouk polynomial over `j`-subsets of `u`:
    `K_j(|W|; |u|) = ∑_{|S| = j, S ⊆ u} (-1)^{|S ∩ W|}`. -/
theorem krawtchouk_eq_sum_powersetCard {u W : Finset ℕ} (hWu : W ⊆ u) (j : ℕ) :
    krawtchouk u.card j W.card =
      ∑ S ∈ u.powersetCard j, (-1 : ℤ) ^ (S ∩ W).card := by
  unfold krawtchouk
  have hcard_sdiff : u.card - W.card = (u \ W).card := (card_sdiff_of_subset hWu).symm
  rw [hcard_sdiff]
  have hrhs_sigma :
      (∑ t ∈ Finset.range (j + 1),
        (-1 : ℤ) ^ t * (W.card.choose t : ℤ) * ((u \ W).card.choose (j - t) : ℤ)) =
      ∑ x ∈ (Finset.range (j + 1)).sigma
        (fun t => W.powersetCard t ×ˢ (u \ W).powersetCard (j - t)),
        (-1 : ℤ) ^ x.1 := by
    rw [Finset.sum_sigma]
    apply sum_congr rfl
    intro t _
    simp only
    rw [sum_const, card_product, card_powersetCard, card_powersetCard, nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [hrhs_sigma]
  refine Finset.sum_bij'
    (fun x _ => x.2.1 ∪ x.2.2)
    (fun S _ => ⟨(S ∩ W).card, (S ∩ W, S \ W)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rcases mem_sigma.mp hx with ⟨ht, hp⟩
    rcases mem_product.mp hp with ⟨hA, hB⟩
    rcases mem_powersetCard.mp hA with ⟨hAW, hAc⟩
    rcases mem_powersetCard.mp hB with ⟨hBuW, hBc⟩
    have ht_le : x.1 ≤ j := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have hdisj : Disjoint x.2.1 x.2.2 := by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact (mem_sdiff.mp (hBuW hb)).2 (hAW ha)
    refine mem_powersetCard.mpr ⟨union_subset (hAW.trans hWu) (hBuW.trans sdiff_subset), ?_⟩
    rw [card_union_of_disjoint hdisj, hAc, hBc]
    omega
  · intro S hS
    rcases mem_powersetCard.mp hS with ⟨hSu, hSc⟩
    have hle : (S ∩ W).card ≤ j := by
      rw [← hSc]
      exact card_le_card inter_subset_left
    refine mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), mem_product.mpr ⟨?_, ?_⟩⟩
    · exact mem_powersetCard.mpr ⟨inter_subset_right, rfl⟩
    · refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro a ha
        rcases mem_sdiff.mp ha with ⟨haS, haW⟩
        exact mem_sdiff.mpr ⟨hSu haS, haW⟩
      · have hpart := card_sdiff_add_card_inter S W
        dsimp only
        omega
  · intro x hx
    rcases mem_sigma.mp hx with ⟨_, hp⟩
    rcases mem_product.mp hp with ⟨hA, hB⟩
    rcases mem_powersetCard.mp hA with ⟨hAW, hAc⟩
    rcases mem_powersetCard.mp hB with ⟨hBuW, _⟩
    have h1 : (x.2.1 ∪ x.2.2) ∩ W = x.2.1 := by
      ext a
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨ha | hb, haW⟩
        · exact ha
        · exact ((mem_sdiff.mp (hBuW hb)).2 haW).elim
      · intro ha
        exact ⟨Or.inl ha, hAW ha⟩
    have h2 : (x.2.1 ∪ x.2.2) \ W = x.2.2 := by
      ext a
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨ha | hb, haW⟩
        · exact (haW (hAW ha)).elim
        · exact hb
      · intro hb
        exact ⟨Or.inr hb, (mem_sdiff.mp (hBuW hb)).2⟩
    have hcard : ((x.2.1 ∪ x.2.2) ∩ W).card = x.1 := by rw [h1, hAc]
    cases x with
    | mk t p =>
      cases p with
      | mk A B =>
        simp only at h1 h2 hcard ⊢
        subst hcard
        simp [h1, h2]
  · intro S _
    ext a
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · intro x hx
    rcases mem_sigma.mp hx with ⟨_, hp⟩
    rcases mem_product.mp hp with ⟨hA, hB⟩
    rcases mem_powersetCard.mp hA with ⟨hAW, hAc⟩
    rcases mem_powersetCard.mp hB with ⟨hBuW, _⟩
    have h1 : (x.2.1 ∪ x.2.2) ∩ W = x.2.1 := by
      ext a
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨ha | hb, haW⟩
        · exact ha
        · exact ((mem_sdiff.mp (hBuW hb)).2 haW).elim
      · intro ha
        exact ⟨Or.inl ha, hAW ha⟩
    rw [h1, hAc]

/-- Krawtchouk dual `F_j = ∑_{w=0}^r f_w K_w(j; r)`. -/
def krawtchoukDual (f : ℕ → ℤ) (r j : ℕ) : ℤ :=
  ∑ w ∈ Finset.range (r + 1), f w * krawtchouk r w j

private lemma sum_powerset_eq_sum_powersetCard {α : Type*} (u : Finset α) (g : Finset α → ℤ) :
    ∑ X ∈ u.powerset, g X =
      ∑ m ∈ Finset.range (u.card + 1), ∑ X ∈ u.powersetCard m, g X := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := u.powerset)
    (t := Finset.range (u.card + 1)) (g := Finset.card) (f := g)
    (fun X hX => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hX))))
  rw [← hfib]
  apply sum_congr rfl
  intro m _
  apply sum_congr _ (fun _ _ => rfl)
  ext X
  simp [mem_filter, mem_powerset, mem_powersetCard]

/-- Binary Krawtchouk Fourier inversion:
    `∑_{j=0}^r F_j K_j(w; r) = 2^r · f_w` for every `w ≤ r`. -/
theorem krawtchouk_inversion (f : ℕ → ℤ) (r w : ℕ) (hw : w ≤ r) :
    ∑ j ∈ Finset.range (r + 1), krawtchoukDual f r j * krawtchouk r j w =
      (2 : ℤ) ^ r * f w := by
  let u : Finset ℕ := Finset.range r
  let W : Finset ℕ := Finset.range w
  have hu : u.card = r := card_range r
  have hW : W.card = w := card_range w
  have hWu : W ⊆ u := Finset.range_mono hw
  have hdual : ∀ S ∈ u.powerset,
      krawtchoukDual f r S.card = ∑ X ∈ u.powerset, WeightDual.sign S X * f X.card := by
    intro S hS
    rw [sum_powerset_eq_sum_powersetCard u]
    unfold krawtchoukDual
    rw [hu]
    apply sum_congr rfl
    intro m _
    have hK := krawtchouk_eq_sum_powersetCard (mem_powerset.mp hS) m
    rw [hu] at hK
    rw [hK, mul_sum]
    apply sum_congr rfl
    intro X hX
    have hXm : X.card = m := (mem_powersetCard.mp hX).2
    rw [hXm, WeightDual.sign_comm]
    unfold WeightDual.sign
    ring
  have hstep1 :
      (∑ j ∈ Finset.range (r + 1), krawtchoukDual f r j * krawtchouk r j w) =
      ∑ S ∈ u.powerset, krawtchoukDual f r S.card * WeightDual.sign S W := by
    rw [sum_powerset_eq_sum_powersetCard u, hu]
    apply sum_congr rfl
    intro j _
    have hK := krawtchouk_eq_sum_powersetCard hWu j
    rw [hu, hW] at hK
    rw [hK, mul_sum]
    apply sum_congr rfl
    intro S hS
    have hSj : S.card = j := (mem_powersetCard.mp hS).2
    rw [hSj]
    rfl
  rw [hstep1]
  calc
    (∑ S ∈ u.powerset, krawtchoukDual f r S.card * WeightDual.sign S W)
        = ∑ S ∈ u.powerset,
            (∑ X ∈ u.powerset, WeightDual.sign S X * f X.card) * WeightDual.sign S W := by
          apply sum_congr rfl
          intro S hS
          rw [hdual S hS]
    _ = ∑ X ∈ u.powerset,
            f X.card * (∑ S ∈ u.powerset, WeightDual.sign S X * WeightDual.sign S W) := by
          simp_rw [sum_mul]
          rw [sum_comm]
          apply sum_congr rfl
          intro X _
          rw [mul_sum]
          apply sum_congr rfl
          intro S _
          ring
    _ = ∑ X ∈ u.powerset, f X.card * (if X = W then (2 : ℤ) ^ u.card else 0) := by
          apply sum_congr rfl
          intro X hX
          rw [WeightDual.orthogonal u X W (mem_powerset.mp hX) hWu]
    _ = f W.card * (2 : ℤ) ^ u.card := by
          rw [Finset.sum_eq_single_of_mem W (mem_powerset.mpr hWu)]
          · simp
          · intro X _ hne
            simp [hne]
    _ = (2 : ℤ) ^ r * f w := by
          rw [hu, hW, mul_comm]

/-! ### Part 2: Theorem 1 — Finite-𝔽₂ Bochner–MacWilliams Identity -/

/-- Exact Finite-𝔽₂ Bochner–MacWilliams identity:
    `∑_h (-1)^⟨h, v⟩ K_j(|W_h|; |u|) = 2^|A| · #{S ⊆ u : |S| = j ∧ ∑_{i ∈ S} x_i = v}`. -/
theorem bochner_macwilliams_eq {A : Type} [Fintype A]
    (u : Finset ℕ) (x : ℕ → Vec A) (j : ℕ) (v : Vec A) :
    (∑ h : Vec A, chi h v * krawtchouk u.card j (u.filter (fun i => dot h (x i) ≠ 0)).card) =
      (2 : ℤ) ^ Fintype.card A *
        (((u.powersetCard j).filter (fun S => ∑ i ∈ S, x i = v)).card : ℤ) := by
  have hchar : ∀ (h : Vec A) (S : Finset ℕ), S ⊆ u →
      (-1 : ℤ) ^ (S ∩ u.filter (fun i => dot h (x i) ≠ 0)).card =
        chi h (∑ i ∈ S, x i) := by
    intro h S hSu
    rw [chi_sum_right]
    have hsub : S.filter (fun i => dot h (x i) ≠ 0) =
        S ∩ u.filter (fun i => dot h (x i) ≠ 0) := by
      ext i
      simp only [mem_filter, mem_inter]
      exact ⟨fun ⟨hi, hne⟩ => ⟨hi, hSu hi, hne⟩, fun ⟨hi, _, hne⟩ => ⟨hi, hne⟩⟩
    rw [← hsub, ← Finset.prod_filter_mul_prod_filter_not S (fun i => dot h (x i) ≠ 0)]
    have h1 : ∏ i ∈ S.filter (fun i => dot h (x i) ≠ 0), chi h (x i) =
        (-1 : ℤ) ^ (S.filter (fun i => dot h (x i) ≠ 0)).card := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      simp [chi, f2Sign, (mem_filter.mp hi).2]
    have h2 : ∏ i ∈ S.filter (fun i => ¬ dot h (x i) ≠ 0), chi h (x i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have h0 : dot h (x i) = 0 := not_not.mp (mem_filter.mp hi).2
      simp [chi, f2Sign, h0]
    rw [h1, h2, mul_one]
  calc
    (∑ h : Vec A, chi h v * krawtchouk u.card j (u.filter (fun i => dot h (x i) ≠ 0)).card)
        = ∑ h : Vec A, chi h v *
            ∑ S ∈ u.powersetCard j, chi h (∑ i ∈ S, x i) := by
          apply sum_congr rfl
          intro h _
          rw [krawtchouk_eq_sum_powersetCard (filter_subset _ _) j]
          congr 1
          apply sum_congr rfl
          intro S hS
          exact hchar h S (mem_powersetCard.mp hS).1
    _ = ∑ S ∈ u.powersetCard j, ∑ h : Vec A, chi h (v + ∑ i ∈ S, x i) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          apply sum_congr rfl
          intro S _
          apply sum_congr rfl
          intro h _
          rw [← chi_add_right]
    _ = ∑ S ∈ u.powersetCard j,
          if v + ∑ i ∈ S, x i = 0 then (2 : ℤ) ^ Fintype.card A else 0 := by
          apply sum_congr rfl
          intro S _
          exact sum_chi_eq _
    _ = ∑ S ∈ u.powersetCard j,
          if ∑ i ∈ S, x i = v then (2 : ℤ) ^ Fintype.card A else 0 := by
          apply sum_congr rfl
          intro S _
          simp only [vec_add_eq_zero_iff]
    _ = (2 : ℤ) ^ Fintype.card A *
          (((u.powersetCard j).filter (fun S => ∑ i ∈ S, x i = v)).card : ℤ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- **Theorem 1 (`anisotropic_krawtchouk_nonneg` — Finite-𝔽₂ Bochner–MacWilliams nonnegativity)**:
    For every decomposition `(s, p)` with `s.card ≤ r`, every `v : Vec A`, and every `j : ℕ`:
    `B_j(v) := ∑_{h ∈ 𝔽₂^A} (-1)^⟨h, v⟩ K_j(|W_h|; r) ≥ 0`. -/
theorem anisotropic_krawtchouk_nonneg {A B C : Type} [Fintype A]
    (s : Finset ℕ) (p : ℕ → Product A B C) {r : ℕ} (hs : s.card ≤ r)
    (j : ℕ) (v : Vec A) :
    0 ≤ ∑ h : Vec A, chi h v * krawtchouk r j (active s p h).card := by
  obtain ⟨u, hsu, hucard⟩ := Infinite.exists_superset_card_eq s r hs
  let x : ℕ → Vec A := fun i => if i ∈ s then (p i).x else 0
  have hfilt : ∀ h : Vec A, u.filter (fun i => dot h (x i) ≠ 0) = active s p h := by
    intro h
    ext i
    simp only [mem_filter, active, x]
    by_cases his : i ∈ s
    · simp [his, hsu his]
    · simp [his, dot]
  have heq := bochner_macwilliams_eq u x j v
  rw [hucard] at heq
  simp_rw [hfilt] at heq
  rw [heq]
  positivity

/-- `Fin r`-indexed form of Theorem 1:
    for any `u : Fin r → Vec A`, `j : ℕ`, `v : Vec A`, `B_j(v) ≥ 0`. -/
theorem anisotropic_krawtchouk_nonneg_fin {A : Type} [Fintype A] {r : ℕ}
    (u : Fin r → Vec A) (j : ℕ) (v : Vec A) :
    0 ≤ ∑ h : Vec A,
      chi h v * krawtchouk r j (Finset.univ.filter (fun i : Fin r => dot h (u i) ≠ 0)).card := by
  let x : ℕ → Vec A := fun i => if hi : i < r then u ⟨i, hi⟩ else 0
  have hcard : ∀ h : Vec A,
      (Finset.univ.filter (fun i : Fin r => dot h (u i) ≠ 0)).card =
      ((Finset.range r).filter (fun i => dot h (x i) ≠ 0)).card := by
    intro h
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_range, mem_univ, true_and, x] at hi ⊢
      exact ⟨i.isLt, by simpa [i.isLt] using hi⟩
    · intro i₁ _ i₂ _ hval
      exact Fin.ext hval
    · intro n hn
      simp only [mem_filter, mem_range, x] at hn
      refine ⟨⟨n, hn.1⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      simpa [hn.1] using hn.2
  simp_rw [hcard]
  have heq := bochner_macwilliams_eq (Finset.range r) x j v
  rw [card_range] at heq
  rw [heq]
  positivity

theorem bochner_zero_zero {A B C : Type} [Fintype A]
    (s : Finset ℕ) (p : ℕ → Product A B C) (r : ℕ) :
    (∑ h : Vec A, chi h 0 * krawtchouk r 0 (active s p h).card) =
      (2 : ℤ) ^ Fintype.card A := by
  simp [chi_zero_right, krawtchouk_zero_left, Vec, K, ZMod.card]

/-! ### Part 3: Theorem 2 — `ASTRA_ETG_F2` Rule A (Cut Parity) -/

/-- Global cut-parity identity: for `λ = ∑_{i ∈ s} (p i).x`,
    `(-1)^⟨h, λ⟩ = (-1)^|W_h|` for every mask `h : Vec A`. -/
theorem active_card_parity {A B C : Type} [Fintype A]
    (s : Finset ℕ) (p : ℕ → Product A B C) (h : Vec A) :
    chi h (∑ i ∈ s, (p i).x) = (-1 : ℤ) ^ (active s p h).card := by
  rw [chi_sum_right, ← Finset.prod_filter_mul_prod_filter_not s (fun i => dot h (p i).x ≠ 0)]
  have h1 : ∏ i ∈ s.filter (fun i => dot h (p i).x ≠ 0), chi h (p i).x =
      (-1 : ℤ) ^ (active s p h).card := by
    change ∏ i ∈ active s p h, chi h (p i).x = (-1 : ℤ) ^ (active s p h).card
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    simp [chi, f2Sign, (mem_filter.mp hi).2]
  have h2 : ∏ i ∈ s.filter (fun i => ¬ dot h (p i).x ≠ 0), chi h (p i).x = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have h0 : dot h (p i).x = 0 := not_not.mp (mem_filter.mp hi).2
    simp [chi, f2Sign, h0]
  rw [h1, h2, mul_one]

/-- Scalar Delsarte / Lemma R inequality (holding without any conciseness assumption):
    `2^|A| · F_0 ≤ 2^r · ∑_h f(|W_h|)` whenever `F_j ≥ 0` for all `0 < j ≤ r`. -/
theorem krawtchouk_scalar_bound {A B C : Type} [Fintype A]
    (s : Finset ℕ) (p : ℕ → Product A B C) {r : ℕ} (hs : s.card ≤ r)
    (f : ℕ → ℤ) (hF : ∀ j, 0 < j → j ≤ r → 0 ≤ krawtchoukDual f r j) :
    (2 : ℤ) ^ Fintype.card A * krawtchoukDual f r 0 ≤
      (2 : ℤ) ^ r * ∑ h : Vec A, f (active s p h).card := by
  have hexp :
      (2 : ℤ) ^ r * ∑ h : Vec A, f (active s p h).card =
      ∑ j ∈ Finset.range (r + 1),
        krawtchoukDual f r j *
          ∑ h : Vec A, chi h 0 * krawtchouk r j (active s p h).card := by
    rw [mul_sum]
    calc
      (∑ h : Vec A, (2 : ℤ) ^ r * f (active s p h).card)
          = ∑ h : Vec A, ∑ j ∈ Finset.range (r + 1),
              krawtchoukDual f r j * krawtchouk r j (active s p h).card := by
            apply sum_congr rfl
            intro h _
            have hw : (active s p h).card ≤ r :=
              (card_le_card (filter_subset _ _)).trans hs
            exact (krawtchouk_inversion f r (active s p h).card hw).symm
      _ = ∑ j ∈ Finset.range (r + 1),
            krawtchoukDual f r j *
              ∑ h : Vec A, chi h 0 * krawtchouk r j (active s p h).card := by
            rw [sum_comm]
            apply sum_congr rfl
            intro j _
            rw [mul_sum]
            apply sum_congr rfl
            intro h _
            rw [chi_zero_right, one_mul]
  rw [hexp, ← Finset.add_sum_erase _ _ (mem_range.mpr (Nat.zero_lt_succ r))]
  rw [bochner_zero_zero s p r, mul_comm (krawtchoukDual f r 0)]
  have htail :
      0 ≤ ∑ j ∈ (Finset.range (r + 1)).erase 0,
        krawtchoukDual f r j *
          ∑ h : Vec A, chi h 0 * krawtchouk r j (active s p h).card := by
    apply sum_nonneg
    intro j hj
    rcases mem_erase.mp hj with ⟨hj0, hjr⟩
    have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hjr)
    exact mul_nonneg (hF j hj_pos hj_le) (anisotropic_krawtchouk_nonneg s p hs j 0)
  linarith

/-- Candidate weights `w ∈ [d, r]` with parity `w % 2 = p`. -/
def parityRange (r p d : ℕ) : Finset ℕ :=
  (Finset.range (r + 1)).filter (fun w => d ≤ w ∧ w % 2 = p)

/-- Parity-restricted maximum `G_p(d) = max_{d ≤ w ≤ r, w ≡ p (2)} f_w` (0 if empty). -/
def parityMax (f : ℕ → ℤ) (r p d : ℕ) : ℤ :=
  if h : (parityRange r p d).Nonempty then
    ((parityRange r p d).image f).max' (h.image f)
  else 0

lemma le_parityMax {f : ℕ → ℤ} {r p d w : ℕ}
    (hdw : d ≤ w) (hwr : w ≤ r) (hw : w % 2 = p) :
    f w ≤ parityMax f r p d := by
  have hmem : w ∈ parityRange r p d :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hwr), hdw, hw⟩
  have hne : (parityRange r p d).Nonempty := ⟨w, hmem⟩
  simp only [parityMax, hne, ↓reduceDIte]
  exact Finset.le_max' _ _ (mem_image_of_mem f hmem)

/-- Maximum Walsh-parity shift `max_{λ ∈ 𝔽₂^A} ∑_{h ≠ 0} (-1)^⟨h, λ⟩ delta(h)`. -/
def maxParityShift {A : Type} [Fintype A] (delta : Vec A → ℤ) : ℤ :=
  (Finset.univ.image (fun lam : Vec A =>
    ∑ h ∈ Finset.univ.erase (0 : Vec A), chi h lam * delta h)).max'
    ((Finset.univ_nonempty (α := Vec A)).image _)

lemma le_maxParityShift {A : Type} [Fintype A] (delta : Vec A → ℤ) (lam : Vec A) :
    (∑ h ∈ Finset.univ.erase (0 : Vec A), chi h lam * delta h) ≤ maxParityShift delta := by
  unfold maxParityShift
  exact Finset.le_max' _ _
    (mem_image_of_mem
      (fun l : Vec A => ∑ h ∈ Finset.univ.erase (0 : Vec A), chi h l * delta h)
      (mem_univ lam))

lemma maxParityShift_zero {A : Type} [Fintype A] :
    maxParityShift (fun _ : Vec A => (0 : ℤ)) = 0 := by
  apply le_antisymm
  · unfold maxParityShift
    apply Finset.max'_le
    intro z hz
    rcases mem_image.mp hz with ⟨_, _, rfl⟩
    simp
  · have h := le_maxParityShift (fun _ : Vec A => (0 : ℤ)) 0
    simpa using h

/-- General parity-aware upper-envelope inequality for any per-mask score `c(h, w)`:
    `2 · ∑_h c(h, |W_h|) ≤ 2 c(0, 0) + ∑_{h ≠ 0} (U₀(h) + U₁(h)) + max_λ ∑_{h ≠ 0} (-1)^⟨h, λ⟩ (U₀(h) - U₁(h))`. -/
theorem parity_envelope_sum_le {A B C : Type} [Fintype A] [Fintype B]
    (s : Finset ℕ) (p : ℕ → Product A B C) {r : ℕ} (hs : s.card ≤ r)
    (c : Vec A → ℕ → ℤ) (U0 U1 : Vec A → ℤ)
    (h0 : ∀ h : Vec A, h ≠ 0 → ∀ w,
      sliceRank (expand s p) h ≤ w → w ≤ r → w % 2 = 0 → c h w ≤ U0 h)
    (h1 : ∀ h : Vec A, h ≠ 0 → ∀ w,
      sliceRank (expand s p) h ≤ w → w ≤ r → w % 2 = 1 → c h w ≤ U1 h) :
    2 * ∑ h : Vec A, c h (active s p h).card ≤
      2 * c 0 0 +
        ∑ h ∈ Finset.univ.erase (0 : Vec A), (U0 h + U1 h) +
        maxParityShift (fun h => U0 h - U1 h) := by
  let lam : Vec A := ∑ i ∈ s, (p i).x
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Vec A))]
  have hzero : (active s p 0).card = 0 := by rw [active_zero, card_empty]
  rw [hzero, mul_add]
  have hterm : ∀ h ∈ Finset.univ.erase (0 : Vec A),
      2 * c h (active s p h).card ≤
        (U0 h + U1 h) + chi h lam * (U0 h - U1 h) := by
    intro h hh
    have hne : h ≠ 0 := (mem_erase.mp hh).1
    have hlo : sliceRank (expand s p) h ≤ (active s p h).card :=
      rank_slice_le_weight s p h
    have hhi : (active s p h).card ≤ r :=
      (card_le_card (filter_subset _ _)).trans hs
    have hpar : chi h lam = (-1 : ℤ) ^ (active s p h).card := active_card_parity s p h
    rcases Nat.mod_two_eq_zero_or_one (active s p h).card with hev | hod
    · have hchi1 : chi h lam = 1 := by
        rw [hpar, (Nat.even_iff.mpr hev).neg_one_pow]
      have hle := h0 h hne (active s p h).card hlo hhi hev
      rw [hchi1]
      linarith
    · have hchi1 : chi h lam = -1 := by
        rw [hpar, (Nat.odd_iff.mpr hod).neg_one_pow]
      have hle := h1 h hne (active s p h).card hlo hhi hod
      rw [hchi1]
      linarith
  have hsum :
      2 * ∑ h ∈ Finset.univ.erase (0 : Vec A), c h (active s p h).card ≤
        ∑ h ∈ Finset.univ.erase (0 : Vec A), (U0 h + U1 h) +
          ∑ h ∈ Finset.univ.erase (0 : Vec A), chi h lam * (U0 h - U1 h) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum hterm
  have hmax := le_maxParityShift (fun h => U0 h - U1 h) lam
  linarith

/-- Envelope form of Theorem 2 (`ASTRA_ETG_F2` Rule A). -/
theorem cut_parity_envelope_bound {A B C : Type} [Fintype A] [Fintype B]
    (s : Finset ℕ) (p : ℕ → Product A B C) {r : ℕ} (hs : s.card ≤ r)
    (f : ℕ → ℤ) (U0 U1 : Vec A → ℤ)
    (hF : ∀ j, 0 < j → j ≤ r → 0 ≤ krawtchoukDual f r j)
    (h0 : ∀ h : Vec A, h ≠ 0 → ∀ w,
      sliceRank (expand s p) h ≤ w → w ≤ r → w % 2 = 0 → f w ≤ U0 h)
    (h1 : ∀ h : Vec A, h ≠ 0 → ∀ w,
      sliceRank (expand s p) h ≤ w → w ≤ r → w % 2 = 1 → f w ≤ U1 h) :
    2 * (2 : ℤ) ^ Fintype.card A * krawtchoukDual f r 0 ≤
      (2 : ℤ) ^ r *
        (2 * f 0 +
          ∑ h ∈ Finset.univ.erase (0 : Vec A), (U0 h + U1 h) +
          maxParityShift (fun h => U0 h - U1 h)) := by
  have hsc := krawtchouk_scalar_bound s p hs f hF
  have henv := parity_envelope_sum_le s p hs (fun _ w => f w) U0 U1 h0 h1
  have hpow : (0 : ℤ) ≤ (2 : ℤ) ^ r := by positivity
  calc
    2 * (2 : ℤ) ^ Fintype.card A * krawtchoukDual f r 0
        = 2 * ((2 : ℤ) ^ Fintype.card A * krawtchoukDual f r 0) := by ring
    _ ≤ 2 * ((2 : ℤ) ^ r * ∑ h : Vec A, f (active s p h).card) := by linarith
    _ = (2 : ℤ) ^ r * (2 * ∑ h : Vec A, f (active s p h).card) := by ring
    _ ≤ (2 : ℤ) ^ r *
          (2 * f 0 +
            ∑ h ∈ Finset.univ.erase (0 : Vec A), (U0 h + U1 h) +
            maxParityShift (fun h => U0 h - U1 h)) :=
        mul_le_mul_of_nonneg_left henv hpow

/-- **Theorem 2 (`cut_parity_bound` — `ASTRA_ETG_F2` Rule A)**:
    For any rank-`r` decomposition `(s, p)` of `T` and any score `f : ℕ → ℤ` with
    nonnegative Krawtchouk dual `F_j ≥ 0` (`0 < j ≤ r`), writing `d_h = sliceRank T h`
    and `G_p(d) = max_{d ≤ w ≤ r, w ≡ p (2)} f_w`:
    `2 · 2^|A| · F_0 ≤ 2^r · (2 f_0 + ∑_{h ≠ 0} (G_0 + G_1)(d_h) + max_λ ∑_{h ≠ 0} (-1)^⟨h, λ⟩ (G_0 - G_1)(d_h))`. -/
theorem cut_parity_bound {A B C : Type} [Fintype A] [Fintype B]
    (s : Finset ℕ) (p : ℕ → Product A B C) {r : ℕ} (hs : s.card ≤ r)
    (f : ℕ → ℤ) (hF : ∀ j, 0 < j → j ≤ r → 0 ≤ krawtchoukDual f r j) :
    2 * (2 : ℤ) ^ Fintype.card A * krawtchoukDual f r 0 ≤
      (2 : ℤ) ^ r *
        (2 * f 0 +
          ∑ h ∈ Finset.univ.erase (0 : Vec A),
            (parityMax f r 0 (sliceRank (expand s p) h) +
             parityMax f r 1 (sliceRank (expand s p) h)) +
          maxParityShift (fun h =>
            parityMax f r 0 (sliceRank (expand s p) h) -
            parityMax f r 1 (sliceRank (expand s p) h))) :=
  cut_parity_envelope_bound s p hs f
    (fun h => parityMax f r 0 (sliceRank (expand s p) h))
    (fun h => parityMax f r 1 (sliceRank (expand s p) h))
    hF
    (fun _ _ _ hlo hhi hev => le_parityMax hlo hhi hev)
    (fun _ _ _ hlo hhi hod => le_parityMax hlo hhi hod)

/-- Certified `ASTRA_ETG_F2` Rule A (Cut-Parity) evidence for `Exclusion T r`. -/
structure CutParityEvidence {A B C : Type} [Fintype A] [Fintype B]
    (T : TensorF2 A B C) (r : ℕ) where
  score : ℕ → ℤ
  upperEven : Vec A → ℤ
  upperOdd : Vec A → ℤ
  dualNonneg : ∀ j, 0 < j → j ≤ r → 0 ≤ krawtchoukDual score r j
  boundEven : ∀ h : Vec A, h ≠ 0 → ∀ w,
    sliceRank T h ≤ w → w ≤ r → w % 2 = 0 → score w ≤ upperEven h
  boundOdd : ∀ h : Vec A, h ≠ 0 → ∀ w,
    sliceRank T h ≤ w → w ≤ r → w % 2 = 1 → score w ≤ upperOdd h
  gap :
    (2 : ℤ) ^ r *
      (2 * score 0 +
        ∑ h ∈ Finset.univ.erase (0 : Vec A), (upperEven h + upperOdd h) +
        maxParityShift (fun h => upperEven h - upperOdd h)) <
    2 * (2 : ℤ) ^ Fintype.card A * krawtchoukDual score r 0

/-- Construct `CutParityEvidence` directly from `parityMax`. -/
def CutParityEvidence.ofParityMax {A B C : Type} [Fintype A] [Fintype B]
    {T : TensorF2 A B C} {r : ℕ}
    (score : ℕ → ℤ)
    (dualNonneg : ∀ j, 0 < j → j ≤ r → 0 ≤ krawtchoukDual score r j)
    (gap :
      (2 : ℤ) ^ r *
        (2 * score 0 +
          ∑ h ∈ Finset.univ.erase (0 : Vec A),
            (parityMax score r 0 (sliceRank T h) + parityMax score r 1 (sliceRank T h)) +
          maxParityShift (fun h =>
            parityMax score r 0 (sliceRank T h) - parityMax score r 1 (sliceRank T h))) <
      2 * (2 : ℤ) ^ Fintype.card A * krawtchoukDual score r 0) :
    CutParityEvidence T r where
  score := score
  upperEven := fun h => parityMax score r 0 (sliceRank T h)
  upperOdd := fun h => parityMax score r 1 (sliceRank T h)
  dualNonneg := dualNonneg
  boundEven := fun _ _ _ hlo hhi hev => le_parityMax hlo hhi hev
  boundOdd := fun _ _ _ hlo hhi hod => le_parityMax hlo hhi hod
  gap := gap

/-- Soundness of `CutParityEvidence` (`ASTRA_ETG_F2` Rule A). -/
theorem cut_parity_sound {A B C : Type} [Fintype A] [Fintype B]
    {T : TensorF2 A B C} {r : ℕ} (e : CutParityEvidence T r) :
    Exclusion T r := by
  rintro ⟨s, p, hs, rfl⟩
  exact e.gap.not_ge
    (cut_parity_envelope_bound s p hs e.score e.upperEven e.upperOdd
      e.dualNonneg e.boundEven e.boundOdd)

/-! ### Part 4: Theorem 3 — Unified Anisotropic Dual Certificate (`ETG-AK`) -/

/-- Exact 2-slice weight-sum identity:
    `|W_{u0}| + |W_{u1}| + |W_{u0 + u1}| = 2 · |W_{u0} ∪ W_{u1}|`. -/
theorem pencil_weight_sum_eq_two_mul_load {A B C : Type} [Fintype A]
    (s : Finset ℕ) (p : ℕ → Product A B C) (u0 u1 : Vec A) :
    (active s p u0).card + (active s p u1).card + (active s p (u0 + u1)).card =
      2 * ∑ i ∈ s, PencilDual.pencilLoad u0 u1 (p i).x := by
  unfold active PencilDual.pencilLoad
  simp only [Finset.card_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hdot : dot (u0 + u1) (p i).x = dot u0 (p i).x + dot u1 (p i).x := by
    simp [dot, add_mul, sum_add_distrib]
  rw [hdot]
  have hbit : ∀ a b : K,
      (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) + (if a + b ≠ 0 then 1 else 0) =
        2 * (if a ≠ 0 ∨ b ≠ 0 then 1 else 0) := by
    decide
  exact hbit (dot u0 (p i).x) (dot u1 (p i).x)

/-- Coupling `PencilDual.pencil_lower` with the exact 2-slice weight-sum identity:
    `2 · D_pencil(L * M(u1) * R) ≤ |W_{u0}| + |W_{u1}| + |W_{u0 + u1}|`. -/
theorem two_mul_pencilBound_le_weight_sum {A B C N : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype N]
    (s : Finset ℕ) (p : ℕ → Product A B C)
    (u0 u1 : Vec A) (L : Matrix N B K) (R : Matrix C N K)
    (hI : L * Matrix.of (Contraction (expand s p) u0) * R = 1) :
    2 * PencilDual.pencilBound (L * Matrix.of (Contraction (expand s p) u1) * R) ≤
      (active s p u0).card + (active s p u1).card + (active s p (u0 + u1)).card := by
  rw [pencil_weight_sum_eq_two_mul_load]
  exact Nat.mul_le_mul_left 2 (PencilDual.pencil_lower s p u0 u1 L R hI)

/-- A weighted 2-slice idempotent pencil lower-bound term for mode `A`. -/
structure PencilTerm (A B C : Type) [Fintype A] [Fintype B] [Fintype C] where
  N : Type
  instN : Fintype N
  u0 : Vec A
  u1 : Vec A
  L : Matrix N B K
  R : Matrix C N K
  weight : ℕ

/-- Side condition `L * M(u0) * R = I_N` for a 2-slice pencil term. -/
def PencilTerm.valid {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (pt : PencilTerm A B C) : Prop :=
  let _ := pt.instN
  pt.L * Matrix.of (Contraction T pt.u0) * pt.R = 1

/-- Certified idempotent pencil demand `D_pencil(L * M(u1) * R)`. -/
def PencilTerm.demand {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (pt : PencilTerm A B C) : ℕ :=
  let _ := pt.instN
  PencilDual.pencilBound (pt.L * Matrix.of (Contraction T pt.u1) * pt.R)

/-- Multiplicity of mask `h` in the 2-slice triple `(u0, u1, u0 + u1)`. -/
def pencilCoeff {A : Type} [Fintype A] (u0 u1 h : Vec A) : ℤ :=
  (if h = u0 then 1 else 0) + (if h = u1 then 1 else 0) + (if h = u0 + u1 then 1 else 0)

private lemma sum_pencilCoeff_mul {A : Type} [Fintype A] (u0 u1 : Vec A) (g : Vec A → ℤ) :
    (∑ h : Vec A, pencilCoeff u0 u1 h * g h) = g u0 + g u1 + g (u0 + u1) := by
  unfold pencilCoeff
  simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

/-- Induced per-mask score `c(h, w)` combining anisotropic Bochner–MacWilliams multipliers `μ(v, j)`
    and 2-slice idempotent pencil weights. -/
def maskScore {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (r : ℕ) (mu : Vec A → ℕ → ℤ)
    (pencils : Finset ℕ) (pencil : ℕ → PencilTerm A B C)
    (h : Vec A) (w : ℕ) : ℤ :=
  (∑ v : Vec A, ∑ j ∈ Finset.range (r + 1), mu v j * chi h v * krawtchouk r j w) +
  (w : ℤ) * (∑ k ∈ pencils, ((pencil k).weight : ℤ) * pencilCoeff (pencil k).u0 (pencil k).u1 h)

/-- Certified lower-bound RHS `μ(0, 0) · 2^|A| + 2 · ∑_k γ_k D_pencil(k)`. -/
def dualRhs {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (mu : Vec A → ℕ → ℤ)
    (pencils : Finset ℕ) (pencil : ℕ → PencilTerm A B C) : ℤ :=
  mu 0 0 * (2 : ℤ) ^ Fintype.card A +
    2 * ∑ k ∈ pencils, ((pencil k).weight : ℤ) * ((pencil k).demand T : ℤ)

/-- Master Anisotropic Dual lower bound:
    for every rank-`r` decomposition `(s, p)`, `dualRhs ≤ ∑_h maskScore(h, |W_h|)`. -/
theorem anisotropic_dual_lower {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (s : Finset ℕ) (p : ℕ → Product A B C) {r : ℕ} (hs : s.card ≤ r)
    (mu : Vec A → ℕ → ℤ)
    (hmu : ∀ v : Vec A, ∀ j ≤ r, (v ≠ 0 ∨ 0 < j) → 0 ≤ mu v j)
    (pencils : Finset ℕ) (pencil : ℕ → PencilTerm A B C)
    (hpencils : ∀ k ∈ pencils, (pencil k).valid (expand s p)) :
    dualRhs (expand s p) mu pencils pencil ≤
      ∑ h : Vec A, maskScore r mu pencils pencil h (active s p h).card := by
  unfold maskScore dualRhs
  rw [sum_add_distrib]
  -- Part A: Bochner–MacWilliams sum ≥ μ(0, 0) * 2^|A|
  have hbochner :
      mu 0 0 * (2 : ℤ) ^ Fintype.card A ≤
        ∑ h : Vec A, ∑ v : Vec A, ∑ j ∈ Finset.range (r + 1),
          mu v j * chi h v * krawtchouk r j (active s p h).card := by
    have hswap :
        (∑ h : Vec A, ∑ v : Vec A, ∑ j ∈ Finset.range (r + 1),
          mu v j * chi h v * krawtchouk r j (active s p h).card) =
        ∑ q ∈ (Finset.univ : Finset (Vec A)) ×ˢ Finset.range (r + 1),
          mu q.1 q.2 *
            (∑ h : Vec A, chi h q.1 * krawtchouk r q.2 (active s p h).card) := by
      rw [sum_product]
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro h _
      ring
    rw [hswap]
    have hmem00 : ((0 : Vec A), (0 : ℕ)) ∈
        (Finset.univ : Finset (Vec A)) ×ˢ Finset.range (r + 1) :=
      mem_product.mpr ⟨mem_univ 0, mem_range.mpr (Nat.zero_lt_succ r)⟩
    rw [← Finset.add_sum_erase _ _ hmem00, bochner_zero_zero s p r]
    have htail :
        0 ≤ ∑ q ∈ ((Finset.univ : Finset (Vec A)) ×ˢ Finset.range (r + 1)).erase (0, 0),
          mu q.1 q.2 *
            (∑ h : Vec A, chi h q.1 * krawtchouk r q.2 (active s p h).card) := by
      apply sum_nonneg
      intro q hq
      rcases mem_erase.mp hq with ⟨hqne, hqprod⟩
      have hqj : q.2 ≤ r := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hqprod).2)
      have hcond : q.1 ≠ 0 ∨ 0 < q.2 := by
        by_cases hv : q.1 = 0
        · right
          have hj0 : q.2 ≠ 0 := fun hj => hqne (Prod.ext hv hj)
          exact Nat.pos_of_ne_zero hj0
        · exact Or.inl hv
      exact mul_nonneg (hmu q.1 q.2 hqj hcond) (anisotropic_krawtchouk_nonneg s p hs q.2 q.1)
    linarith
  -- Part B: 2-slice pencil sum ≥ 2 * ∑ γ_k D_pencil(k)
  have hpencil :
      2 * ∑ k ∈ pencils, ((pencil k).weight : ℤ) * ((pencil k).demand (expand s p) : ℤ) ≤
        ∑ h : Vec A, ((active s p h).card : ℤ) *
          (∑ k ∈ pencils, ((pencil k).weight : ℤ) *
            pencilCoeff (pencil k).u0 (pencil k).u1 h) := by
    have hswap :
        (∑ h : Vec A, ((active s p h).card : ℤ) *
          (∑ k ∈ pencils, ((pencil k).weight : ℤ) *
            pencilCoeff (pencil k).u0 (pencil k).u1 h)) =
        ∑ k ∈ pencils, ((pencil k).weight : ℤ) *
          (((active s p (pencil k).u0).card : ℤ) +
           ((active s p (pencil k).u1).card : ℤ) +
           ((active s p ((pencil k).u0 + (pencil k).u1)).card : ℤ)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [← sum_pencilCoeff_mul (pencil k).u0 (pencil k).u1
        (fun h => ((active s p h).card : ℤ)), mul_sum]
      apply sum_congr rfl
      intro h _
      ring
    rw [hswap, mul_sum]
    apply sum_le_sum
    intro k hk
    let pt := pencil k
    let _ := pt.instN
    have hlb : 2 * pt.demand (expand s p) ≤
        (active s p pt.u0).card + (active s p pt.u1).card +
          (active s p (pt.u0 + pt.u1)).card :=
      two_mul_pencilBound_le_weight_sum s p pt.u0 pt.u1 pt.L pt.R (hpencils k hk)
    have hlb_z : (2 : ℤ) * (pt.demand (expand s p) : ℤ) ≤
        ((active s p pt.u0).card : ℤ) + ((active s p pt.u1).card : ℤ) +
          ((active s p (pt.u0 + pt.u1)).card : ℤ) := by
      exact_mod_cast hlb
    have hw : (0 : ℤ) ≤ (pt.weight : ℤ) := Nat.cast_nonneg _
    calc
      2 * ((pt.weight : ℤ) * (pt.demand (expand s p) : ℤ))
          = (pt.weight : ℤ) * (2 * (pt.demand (expand s p) : ℤ)) := by ring
      _ ≤ (pt.weight : ℤ) *
            (((active s p pt.u0).card : ℤ) + ((active s p pt.u1).card : ℤ) +
             ((active s p (pt.u0 + pt.u1)).card : ℤ)) :=
          mul_le_mul_of_nonneg_left hlb_z hw
  exact add_le_add hbochner hpencil

/-- Certified `AnisotropicDual` (`ETG-AK`) evidence combining Bochner–MacWilliams multipliers,
    2-slice idempotent pencil lower bounds, and parity-aware upper envelopes. -/
structure DualEvidence {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (r : ℕ) where
  mu : Vec A → ℕ → ℤ
  muNonneg : ∀ v : Vec A, ∀ j ≤ r, (v ≠ 0 ∨ 0 < j) → 0 ≤ mu v j
  pencils : Finset ℕ
  pencil : ℕ → PencilTerm A B C
  pencilValid : ∀ k ∈ pencils, (pencil k).valid T
  upperEven : Vec A → ℤ
  upperOdd : Vec A → ℤ
  boundEven : ∀ h : Vec A, h ≠ 0 → ∀ w,
    sliceRank T h ≤ w → w ≤ r → w % 2 = 0 →
      maskScore r mu pencils pencil h w ≤ upperEven h
  boundOdd : ∀ h : Vec A, h ≠ 0 → ∀ w,
    sliceRank T h ≤ w → w ≤ r → w % 2 = 1 →
      maskScore r mu pencils pencil h w ≤ upperOdd h
  gap :
    2 * maskScore r mu pencils pencil 0 0 +
      ∑ h ∈ Finset.univ.erase (0 : Vec A), (upperEven h + upperOdd h) +
      maxParityShift (fun h => upperEven h - upperOdd h) <
    2 * dualRhs T mu pencils pencil

/-- Construct `DualEvidence` from a parity-blind (unconditional) per-mask upper envelope
    `c(0, 0) + ∑_{h ≠ 0} U(h) < dualRhs`. -/
def DualEvidence.ofUnconditional {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} {r : ℕ}
    (mu : Vec A → ℕ → ℤ)
    (muNonneg : ∀ v : Vec A, ∀ j ≤ r, (v ≠ 0 ∨ 0 < j) → 0 ≤ mu v j)
    (pencils : Finset ℕ) (pencil : ℕ → PencilTerm A B C)
    (pencilValid : ∀ k ∈ pencils, (pencil k).valid T)
    (upper : Vec A → ℤ)
    (bound : ∀ h : Vec A, h ≠ 0 → ∀ w,
      sliceRank T h ≤ w → w ≤ r → maskScore r mu pencils pencil h w ≤ upper h)
    (gap :
      maskScore r mu pencils pencil 0 0 +
        ∑ h ∈ Finset.univ.erase (0 : Vec A), upper h <
      dualRhs T mu pencils pencil) :
    DualEvidence T r where
  mu := mu
  muNonneg := muNonneg
  pencils := pencils
  pencil := pencil
  pencilValid := pencilValid
  upperEven := upper
  upperOdd := upper
  boundEven := fun h hne w hlo hhi _ => bound h hne w hlo hhi
  boundOdd := fun h hne w hlo hhi _ => bound h hne w hlo hhi
  gap := by
    have hshift : maxParityShift (fun h => upper h - upper h) = 0 := by
      simp_rw [sub_self]
      exact maxParityShift_zero
    have hsum :
        ∑ h ∈ Finset.univ.erase (0 : Vec A), (upper h + upper h) =
          2 * ∑ h ∈ Finset.univ.erase (0 : Vec A), upper h := by
      rw [mul_sum]
      apply sum_congr rfl
      intro h _
      ring
    rw [hshift, hsum]
    linarith

/-- Construct `DualEvidence` directly from `parityMax` applied to `maskScore`. -/
def DualEvidence.ofParityMax {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} {r : ℕ}
    (mu : Vec A → ℕ → ℤ)
    (muNonneg : ∀ v : Vec A, ∀ j ≤ r, (v ≠ 0 ∨ 0 < j) → 0 ≤ mu v j)
    (pencils : Finset ℕ) (pencil : ℕ → PencilTerm A B C)
    (pencilValid : ∀ k ∈ pencils, (pencil k).valid T)
    (gap :
      2 * maskScore r mu pencils pencil 0 0 +
        ∑ h ∈ Finset.univ.erase (0 : Vec A),
          (parityMax (maskScore r mu pencils pencil h) r 0 (sliceRank T h) +
           parityMax (maskScore r mu pencils pencil h) r 1 (sliceRank T h)) +
        maxParityShift (fun h =>
          parityMax (maskScore r mu pencils pencil h) r 0 (sliceRank T h) -
          parityMax (maskScore r mu pencils pencil h) r 1 (sliceRank T h)) <
      2 * dualRhs T mu pencils pencil) :
    DualEvidence T r where
  mu := mu
  muNonneg := muNonneg
  pencils := pencils
  pencil := pencil
  pencilValid := pencilValid
  upperEven := fun h => parityMax (maskScore r mu pencils pencil h) r 0 (sliceRank T h)
  upperOdd := fun h => parityMax (maskScore r mu pencils pencil h) r 1 (sliceRank T h)
  boundEven := fun _ _ _ hlo hhi hev => le_parityMax hlo hhi hev
  boundOdd := fun _ _ _ hlo hhi hod => le_parityMax hlo hhi hod
  gap := gap

/-- **Theorem 3 (`anisotropic_dual_sound`)**:
    Any valid `DualEvidence T r` certifies `Exclusion T r`. -/
theorem anisotropic_dual_sound {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} {r : ℕ} (e : DualEvidence T r) :
    Exclusion T r := by
  rintro ⟨s, p, hs, rfl⟩
  have hlo := anisotropic_dual_lower s p hs e.mu e.muNonneg e.pencils e.pencil e.pencilValid
  have hhi := parity_envelope_sum_le s p hs
    (maskScore r e.mu e.pencils e.pencil) e.upperEven e.upperOdd e.boundEven e.boundOdd
  linarith [e.gap]

/-- Feasible-parity form of Theorem 3: any `λ` that contradicts `d_h = r` at some mask `h ≠ 0`
    (no `w ∈ [d_h, r]` with `(-1)^w = (-1)^⟨h, λ⟩`) may be skipped safely. -/
theorem anisotropic_dual_feasible_sound {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} {r : ℕ}
    (mu : Vec A → ℕ → ℤ)
    (muNonneg : ∀ v : Vec A, ∀ j ≤ r, (v ≠ 0 ∨ 0 < j) → 0 ≤ mu v j)
    (pencils : Finset ℕ) (pencil : ℕ → PencilTerm A B C)
    (pencilValid : ∀ k ∈ pencils, (pencil k).valid T)
    (gap : ∀ lam : Vec A,
      (∀ h : Vec A, h ≠ 0 → ∃ w, sliceRank T h ≤ w ∧ w ≤ r ∧ (-1 : ℤ) ^ w = chi h lam) →
      maskScore r mu pencils pencil 0 0 +
        ∑ h ∈ Finset.univ.erase (0 : Vec A),
          (if dot h lam = 0 then
            parityMax (maskScore r mu pencils pencil h) r 0 (sliceRank T h)
          else
            parityMax (maskScore r mu pencils pencil h) r 1 (sliceRank T h)) <
      dualRhs T mu pencils pencil) :
    Exclusion T r := by
  rintro ⟨s, p, hs, rfl⟩
  let lam : Vec A := ∑ i ∈ s, (p i).x
  have hfeas : ∀ h : Vec A, h ≠ 0 →
      ∃ w, sliceRank (expand s p) h ≤ w ∧ w ≤ r ∧ (-1 : ℤ) ^ w = chi h lam := by
    intro h _
    exact ⟨(active s p h).card, rank_slice_le_weight s p h,
      (card_le_card (filter_subset _ _)).trans hs, (active_card_parity s p h).symm⟩
  have hlo := anisotropic_dual_lower s p hs mu muNonneg pencils pencil pencilValid
  have hhi :
      (∑ h : Vec A, maskScore r mu pencils pencil h (active s p h).card) ≤
      maskScore r mu pencils pencil 0 0 +
        ∑ h ∈ Finset.univ.erase (0 : Vec A),
          (if dot h lam = 0 then
            parityMax (maskScore r mu pencils pencil h) r 0 (sliceRank (expand s p) h)
          else
            parityMax (maskScore r mu pencils pencil h) r 1 (sliceRank (expand s p) h)) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Vec A))]
    have hzero : (active s p 0).card = 0 := by rw [active_zero, card_empty]
    rw [hzero]
    refine add_le_add le_rfl (sum_le_sum fun h _ => ?_)
    have hlo_h := rank_slice_le_weight s p h
    have hhi_h : (active s p h).card ≤ r := (card_le_card (filter_subset _ _)).trans hs
    have hpar : chi h lam = (-1 : ℤ) ^ (active s p h).card := active_card_parity s p h
    by_cases hdot : dot h lam = 0
    · simp only [hdot, ↓reduceIte]
      have hev : (active s p h).card % 2 = 0 := by
        have hchi1 : chi h lam = 1 := by simp [chi, f2Sign, hdot]
        rcases Nat.mod_two_eq_zero_or_one (active s p h).card with h0 | h1
        · exact h0
        · rw [hchi1, (Nat.odd_iff.mpr h1).neg_one_pow] at hpar
          omega
      exact le_parityMax hlo_h hhi_h hev
    · simp only [hdot, ↓reduceIte]
      have hod : (active s p h).card % 2 = 1 := by
        have hchi1 : chi h lam = -1 := by simp [chi, f2Sign, hdot]
        rcases Nat.mod_two_eq_zero_or_one (active s p h).card with h0 | h1
        · rw [hchi1, (Nat.even_iff.mpr h0).neg_one_pow] at hpar
          omega
        · exact h1
      exact le_parityMax hlo_h hhi_h hod
  linarith [gap lam hfeas]

/-! ### Part 5: Top-Level Opcode 43 Evidence & Soundness -/

/-- Top-level certified evidence for SDT v2 Opcode 43 (`AnisotropicKrawtchouk`),
    supporting both `ASTRA_ETG_F2` Rule A (`cutParity`) and the full unified
    Bochner–MacWilliams + 2-slice pencil + cut-parity dual (`anisotropicDual`). -/
inductive Evidence {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (r : ℕ) where
  | cutParity (e : CutParityEvidence T r)
  | anisotropicDual (e : DualEvidence T r)

/-- Top-level soundness theorem for SDT v2 Opcode 43 (`AnisotropicKrawtchouk`). -/
theorem sound {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C} {r : ℕ} (e : Evidence T r) :
    Exclusion T r := by
  cases e with
  | cutParity e => exact cut_parity_sound e
  | anisotropicDual e => exact anisotropic_dual_sound e

end Sudriter.AnisotropicKrawtchouk
