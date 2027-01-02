module
public import Sudriter.ProjectionMoments.Rows

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors
open scoped Matrix Classical Pointwise

namespace Pressure
variable {F I : Type} [Field F] [Fintype I] {U N : Submodule F (I → F)} {J : ℕ}

/-- A word killing the shortened space kills each coordinate lift. Otherwise
rescaling the lift produces a conductor word with one-dimensional support. -/
lemma kill_lift (hp : NoPoint U (conductor U N)) {L u x : I → F} (hl : ∀ i, L i ≠ 0)
    (hu : u ∈ U) (hx : x ∈ conductor U N)
    (h : ∀ a ∈ U, ∃ c : F, u * (a*x - c • (L*x)) = 0) : u*x = 0 := by
  let y := (u*x)/L
  have he : U.map (diagMul y) ≤ F ∙ (u*x) := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨c,hc⟩ := h a ha
    rw [mul_sub,mul_smul_comm,sub_eq_zero] at hc
    refine mem_span_singleton.mpr ⟨c,?_⟩
    funext i
    have H := congrFun hc i
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul] at H
    simp only [diagMul_apply,y,Pi.mul_apply,Pi.div_apply,Pi.smul_apply,smul_eq_mul]
    field_simp [hl i]
    linear_combination -H
  have hy : y ∈ conductor U N := by
    intro a ha
    rw [mul_comm]
    exact (span_singleton_le_iff_mem _ N).mpr (hx u hu) (he ⟨_,ha,rfl⟩)
  by_contra hn
  have hy' : y ≠ 0 := by
    intro h0
    apply hn
    funext i
    exact (div_eq_zero_iff.mp (congrFun h0 i)).resolve_right (hl i)
  have := (hp y hy hy').trans_le (Submodule.finrank_mono he)
  rw [finrank_span_singleton hn] at this
  exact lt_irrefl _ this

theorem common_kernel {L : I → F} (hL : L ∈ U) (hl : ∀ i, L i ≠ 0)
    (hj : 0 < J) (hn : J+1 < finrank F U)
    (hf : 0 < finrank F (conductor U N))
    (he : finrank F ↥(U * conductor U N) = finrank F (conductor U N)+J)
    (h : ∀ x ∈ conductor U N, x ≠ 0 → J < finrank F (U.map (diagMul x))) :
    ∃ u ∈ U, u ≠ 0 ∧ ∀ x ∈ conductor U N, u*x = 0 := by
  let D := conductor U N
  let f := finrank F D
  obtain ⟨g,hg⟩ := SkewAugmentation.exists_surj_coords D f le_rfl
  let T := LinearMap.funLeft F F g
  have hs (y : Fin f → F) : ∃ x ∈ D, ∀ i, x (g i) = y i := by
    obtain ⟨x,hx⟩ := hg y
    exact ⟨_,x.property,congrFun hx⟩
  let K₀ := (U * D) ⊓ T.ker
  have hK : finrank F K₀ = J :=
    Nat.add_left_cancel ((full_eval hs hl (piece_le hL D)).trans he)
  choose x hx hv using fun i : Fin f => hs (Pi.single i 1)
  have hx' (i : Fin f) : x i ≠ 0 := by
    intro hz
    have H := hv i i
    simp [hz] at H
  have red (i : Fin f) (a : I → F) (ha : a ∈ U) :
      a * x i - (a (g i) / L (g i)) • (L*x i) ∈ K₀ := by
    refine ⟨sub_mem (mul_mem_mul ha (hx i)) (smul_mem _ _ (mul_mem_mul hL (hx i))),?_⟩
    apply LinearMap.mem_ker.mpr
    funext j
    by_cases hj : j = i
    · subst j
      simp [T,hv,hl]
    · simp [T,hv,hj]
  let i : Fin f := ⟨0,hf⟩
  have hi : L*x i ≠ 0 := by
    intro he
    apply hx' i
    exact funext fun l => (mul_eq_zero.mp (congrFun he l)).resolve_left (hl l)
  have hh : U.map (diagMul (x i)) = K₀ ⊔ F ∙ (L*x i) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨a,ha,rfl⟩
      rw [diagMul_apply,mul_comm (x i) a]
      exact mem_sup.mpr ⟨_,red i a ha,_,smul_mem _ (a (g i) / L (g i)) (mem_span_singleton_self _),
        sub_add_cancel _ _⟩
    have H := finrank_sup_add_finrank_inf_eq K₀ (F ∙ (L*x i))
    rw [finrank_span_singleton hi] at H
    have H'' := h _ (hx i) (hx' i)
    omega
  have ht := map_dim U (diagMul (x i))
  have hk : 0 < finrank F ↥(U ⊓ (diagMul (x i)).ker) := by
    rw [hh] at ht
    have H := finrank_sup_add_finrank_inf_eq K₀ (F ∙ (L*x i))
    rw [finrank_span_singleton hi] at H
    omega
  obtain ⟨u,hu,hu'⟩ := exists_mem_ne_zero_of_ne_bot (mt Submodule.finrank_eq_zero.mpr hk.ne')
  have kill (w) (hw : w ∈ K₀) : u*w = 0 := by
    obtain ⟨a,_,rfl⟩ := (show K₀ ≤ U.map (diagMul (x i)) by rw [hh];exact le_sup_left) hw
    rw [diagMul_apply,← mul_assoc,mul_comm u,show x i * u = 0 from hu.2,zero_mul]
  have hx0 (j : Fin f) : u * x j = 0 :=
    kill_lift (fun y hy hy' => Nat.succ_le_of_lt hj |>.trans_lt (h y hy hy'))
      hl hu.1 (hx j) (fun a ha => ⟨_,kill _ (red j a ha)⟩)
  refine ⟨u,hu.1,hu',fun w hw => ?_⟩
  have he : D ⊓ T.ker = ⊥ := by
    have ht := map_dim D T
    have hr : D.map T = ⊤ := by
      apply top_unique
      intro y _
      obtain ⟨a,ha,hy⟩ := hs y
      exact ⟨a,ha,funext hy⟩
    rw [hr,finrank_top,finrank_pi,Fintype.card_fin] at ht
    exact Submodule.finrank_eq_zero.mp (Nat.add_left_cancel (ht.trans (Nat.add_zero f).symm))
  have hm : w - ∑ j, w (g j) • x j ∈ D ⊓ T.ker := by
    refine ⟨sub_mem hw (D.sum_mem fun j _ => D.smul_mem _ (hx j)),LinearMap.mem_ker.mpr ?_⟩
    funext j
    simp [T,Finset.sum_apply,hv,Pi.single_apply]
  rw [he,mem_bot,sub_eq_zero] at hm
  rw [hm,mul_sum]
  simp [hx0]

open Expansion
variable [CharP F 2] {v n t : ℕ} (d : Expansion v n t) (τ : Fin v → F)

lemma zero_row (w : Fin n → F) (hw : ∀ x ∈ d.D τ, d.α τ w * x = 0) :
    projE d τ (fun _ : Unit => w) (columns F) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨e,he,rfl⟩
  apply LinearMap.mem_ker.mp
  apply d.E_induction τ he
  intro i x hx
  apply LinearMap.mem_ker.mpr
  funext ⟨_,j⟩
  simp only [slice,columns,LinearMap.comp_apply,LinearMap.pi_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,
    mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true,Pi.zero_apply]
  have H := congrFun (congrArg (d.C τ) (hw x hx)) (i,j)
  simp only [α,Fintype.linearCombination_apply,sum_mul,smul_mul_assoc,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_zero,Pi.zero_apply] at H
  simp_rw [d.swap τ hx i]
  exact H

theorem kernel_bound [NeZero n] [NeZero t] (hg : Generic τ)
    {L : d.Pos → F} (hL : L ∈ d.U τ) (hl : ∀ i, L i ≠ 0)
    (hj : 0 < J) (hn : J < n-1) (hf : 0 < finrank F (d.D τ))
    (he : finrank F (d.E τ) = finrank F (d.D τ)+J)
    (h : ∀ x ∈ d.D τ, x ≠ 0 → J < finrank F ((d.U τ).map (diagMul x))) :
    v*t ≤ finrank F (d.P τ) - v*finrank F (d.E τ) := by
  obtain ⟨u,hu,hu',hk⟩ := common_kernel (N := N F d) hL hl hj (by rw [dimU]; omega) hf he h
  have hd : finrank F ((d.V τ).map (diagMul u)) = v*t := by
    rw [map_inj,dimV]
    exact fun x hx hx' => (d.regularUV τ hg u hu x hx hx').resolve_left hu'
  rw [← α_range] at hu
  obtain ⟨w,rfl⟩ := hu
  have H := project_rows d τ (fun _ : Unit => w)
  dsimp only at H
  have hrs : Set.range (d.α τ ∘ (fun _ : Unit => w)) = {d.α τ w} := by ext; simp [eq_comm]
  rw [zero_row d τ w hk,finrank_bot,mul_zero,add_zero,hrs,singleton_mul,hd] at H
  omega
end Pressure
end Sudriter.ProjectionMoments
