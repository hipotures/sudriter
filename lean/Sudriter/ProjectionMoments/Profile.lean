module
public import Sudriter.ProjectionMoments.Transfer

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors
open scoped Classical Pointwise

variable {F I : Type} [Field F] [Fintype I] {U V N : Submodule F (I → F)}
  {v n b m r : ℕ}

lemma dual_dim : finrank F ↥(U * orthE N) + finrank F ((conductor U N)) = Fintype.card I := by
  have he : (conductor U N) = orthE (U * orthE N) := by
    ext x
    constructor
    · intro hx
      have hh : U * orthE N ≤ (pairing x).ker := by
        apply Submodule.mul_le.mpr
        intro a ha b hb
        change dotE x (a*b) = 0
        rw [dot_move',mul_comm x]
        exact hb _ (hx a ha)
      intro w hw
      rw [dotE_comm]
      exact hh hw
    · intro hx a ha
      rw [← orthE_orthE N]
      intro b hb
      rw [dotE_comm,dot_move]
      exact hx _ (mul_mem_mul ha hb)
  rw [he,finrank_add_finrank_orthE]

structure Profile (n b v m r q ρ z f e : ℕ) : Prop where
  qlo : n-1 ≤ q
  qhi : q ≤ (n-1)*m
  lower : min (n-1) m ≤ ρ
  pair : ρ ≤ q
  budget : n*b+m+q ≤ r
  kernel : ρ+z ≤ m
  second : n = 3 → q+2*z+(if 4 ≤ z then 3 else min z 2) ≤ 2*m
  dual : n*b+skewCost n m q ρ z ≤ f+(n-1)*(r-n*b-m)
  growth : G n z ≤ m
  quad : 0 < z → n*(n+1)/2+z ≤ m+q+1
  cap : e ≤ n*b
  transfer : v*e+n*m ≤ m+q + v*(n*b)
  ordered : f ≤ e
  empty : f = 0 → e = 0

namespace Jet
variable [CharP F 2] (J : Jet v U V N)
include J

lemma second (hU : finrank F U = n) (hn : n = 3)
    {A : Submodule F (I → F)} (ha : A ≤ U) (hA : finrank F A = 2)
    {L u : I → F} (hL : L ∈ U) (hl : ∀ i, L i ≠ 0) (plane : A = F ∙ L ⊔ F ∙ u) :
    let m := finrank F (V)
    let z := finrank F ((conductor U V))
    finrank F ↥(U * V) + 2*z + (if 4 ≤ z then 3 else min z 2) ≤ 3*m := by
  intro m z
  let Z₂ := conductor (U) ((conductor U V))
  let Y := Z₂.map (diagMul L)
  have hy : Y ≤ (conductor U V) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx _ hL
  have hY : finrank F Y = finrank F Z₂ := by
    apply map_inj
    intro x _ h
    exact funext fun i => (mul_eq_zero.mp (show L i * x i = 0 from congrFun h i)).resolve_left (hl i)
  have hi : U * Y ≤ ((conductor U V)).map (diagMul L) := by
    apply Submodule.mul_le.mpr
    rintro a hu _ ⟨x,hx,rfl⟩
    exact ⟨a*x,hx a hu,show L*(a*x) = a*(L*x) by ac_rfl⟩
  have reg : Regular (U) Y := fun a ha x hx => J.regularZ a ha x (hy hx)
  have pol : Polar (U) Y := fun x hx => J.polar x (hy hx)
  have grow := (subspaceGrowth reg pol _ le_rfl).trans
    ((Submodule.finrank_mono hi).trans (finrank_map_le _ _))
  rw [hY,hU] at grow
  conv_lhs at grow => lhs; rw [hn]
  have cost : finrank F Z₂ + (if 4 ≤ z then 3 else min z 2) ≤ z := by
    change G 3 (finrank F Z₂) ≤ z at grow
    exact (show ∀ x y, G 3 x ≤ y → x + (if 4 ≤ y then 3 else min y 2) ≤ y by
      intro x y he
      norm_num [G] at he
      split_ifs at he ⊢ <;> omega) _ _ grow
  have incl : U * (conductor U V) ≤ V := Submodule.mul_le.mpr fun a hx _ hy => hy a hx
  have step : finrank F A + 1 = finrank F (U) := by rw [hA,hU,hn]
  have h₁ := flag_bound incl ha step
  have h₂ := conductor_cost incl ha step
  have h₃ := plane_count (V) hl u
  have h₄ := plane_count ((conductor U V)) hl u
  rw [← plane] at h₃ h₄
  change _ ≤ finrank F Z₂ + _ at h₂
  unfold m z at *
  omega

lemma pair [Infinite F] (hn : 3 ≤ n) (hU : finrank F U = n) (hV : finrank F V = m) :
    ∃ L ∈ U, (∀ i, L i ≠ 0) ∧ ∃ u ∈ U,
      m + min (n-1) m ≤ finrank F ↥((F ∙ L ⊔ F ∙ u)*V) := by
  let k := min (n-1) m
  by_cases upper : ∀ L ∈ U, (∀ i, L i ≠ 0) → ∀ u ∈ U,
      finrank F ↥((F ∙ L ⊔ F ∙ u)*V) ≤ finrank F V + k
  · obtain ⟨g,hg⟩ := SkewAugmentation.exists_surj_coords V k (by rw [hV]; exact min_le_right _ _)
    have he (y : Fin k → F) : ∃ x ∈ V, ∀ i, x (g i) = y i := by
      obtain ⟨x,hx⟩ := hg y
      exact ⟨x,x.property,congrFun hx⟩
    have h := (pair_short J.regular J.act (show k < finrank F U by unfold k; omega)
      he le_rfl (S := ⊥) bot_le (by rintro x hx i; rw [show x = 0 from hx]; rfl) upper).2
    rw [hV] at h; exact h
  push Not at upper
  obtain ⟨L,hL,hne,u,hu,h⟩ := upper
  exact ⟨L,hL,hne,u,hu,by rw [hV] at h; exact h.le⟩

theorem profile (hn : 3 ≤ n) (hm : 0 < m)
    (hU : finrank F U = n) (hV : finrank F V = m) (hN : finrank F N = n*b)
    (hr : Fintype.card I ≤ r) {L u : I → F} (hL : L ∈ U) (hne : ∀ i, L i ≠ 0)
    (hu : u ∈ U) (low : m + min (n-1) m ≤ finrank F ↥((F ∙ L ⊔ F ∙ u)*V)) :
    ∃ q ρ, finrank F ↥(U*V) = m+q ∧ finrank F ↥((F ∙ L ⊔ F ∙ u)*V) = m+ρ ∧
      Profile n b v m r q ρ (finrank F (conductor U V)) (finrank F (conductor U N))
        (finrank F ↥(U*conductor U N)) := by
  let A := F ∙ L ⊔ F ∙ u
  let H := orthE N
  have incl : U * V ≤ H := J.inside
  have ha : A ≤ U := sup_le ((span_singleton_le_iff_mem _ _).mpr hL)
    ((span_singleton_le_iff_mem _ _).mpr hu)
  have ht : u ∉ F ∙ L := by
    intro h
    rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h),singleton_mul] at low
    have h' := finrank_map_le (diagMul L) (V)
    rw [hV] at h'
    omega
  have hL0 : L ≠ 0 := by
    intro h
    rw [h] at low
    rw [span_zero_singleton,bot_sup_eq,singleton_mul] at low
    have h' := finrank_map_le (diagMul u) (V)
    rw [hV] at h'
    omega
  have hA : finrank F A + (n-2) = finrank F (U) := by
    rw [hU]
    unfold A
    rw [finrank_sup_span_singleton ht,finrank_span_singleton hL0]
    omega
  change m + min (n-1) m ≤ finrank F ↥(A * V) at low
  obtain ⟨ρ,hρ⟩ := Nat.exists_eq_add_of_le (show m ≤ finrank F ↥(A * V) by omega)
  have hi := Submodule.finrank_mono (grow_le (V := V) ha)
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show m ≤ finrank F ↥(U * V) by omega)
  have hq' := Submodule.finrank_mono incl
  have hd : n*b + finrank F H = Fintype.card I := by
    have h := finrank_add_finrank_orthE N
    rwa [hN] at h
  have h1 := plane_count (V) hne u
  have h2 := plane_count H hne u
  change finrank F ↥(A * V) + finrank F (conductor A (V)) = _ at h1
  rw [hρ,hV] at h1
  have hz : (conductor U V) ≤ conductor A (V) := fun _ hx a ha' => hx a (ha ha')
  have hz' := Submodule.finrank_mono hz
  refine ⟨q,ρ,hq,hρ,?_⟩
  constructor
  · have H := elementaryGrowth J.regular (by omega) (by omega)
    rw [hU,hV,hq] at H
    omega
  · have H := prod_dim U V
    rw [hU,hV,hq] at H
    rw [Nat.sub_mul,one_mul]; omega
  · omega
  · omega
  · omega
  · omega
  · intro hn'
    have h := J.second hU hn' ha (by omega) hL hne (u := u) rfl
    dsimp only at h
    rw [hq,hV] at h
    omega
  · have hc : V ≤ conductor A H := fun _ hx _ hy => incl (mul_mem_mul (ha hy) hx)
    have h3 := Submodule.finrank_mono hc
    rw [hV] at h3
    have h4 := conductor_cost incl ha hA
    rw [hV] at h4
    have h5 := flag_bound incl ha hA
    rw [hρ,hq] at h5
    exact flag_arithmetic hn hr hd (by omega) (by omega) (dual_dim (U := U) (N := N)) h1 h2 h3 h4 h5

  · have he : U*conductor U V ≤ V := Submodule.mul_le.mpr fun a hx _ hy => hy a hx
    have H := (subspaceGrowth J.regularZ J.polar _ le_rfl).trans (Submodule.finrank_mono he)
    rwa [hU,hV] at H
  · intro h
    have he := J.quadrics (by omega) h
    dsimp only at he
    rwa [hU,hq] at he
  · have he : U*conductor U N ≤ N := Submodule.mul_le.mpr fun a hx _ hy => hy a hx
    exact (Submodule.finrank_mono he).trans_eq hN
  · have H := J.transfer
    dsimp only at H
    rwa [hU,hV,hN,hq,add_comm (n*m)] at H
  · have H := piece_le hL (conductor U N)
    have H' := Submodule.finrank_mono H
    rw [map_inj _ _ (by
      intro x _ e
      exact funext fun i => (mul_eq_zero.mp (show L i*x i = 0 from congrFun e i)).resolve_left
        (hne i))] at H'
    exact H'
  · intro h
    rw [Submodule.finrank_eq_zero.mp h]
    apply Submodule.finrank_eq_zero.mpr
    apply eq_bot_iff.mpr
    exact Submodule.mul_le.mpr fun _ _ b hb => by
      rw [show b = 0 from hb,mul_zero]; exact zero_mem _
end Jet
end Sudriter.ProjectionMoments
