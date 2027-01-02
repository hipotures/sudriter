module
public import Sudriter.ProjectionMoments.Displacements

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors
open scoped Matrix Classical Pointwise

namespace Star
open Filter Gluing
variable {F I : Type} [Field F] [Fintype I] {U V N : Submodule F (I → F)}
    {v n m : ℕ} {a b : I → F}

def Check (m q p ρ z : ℕ) :=
  ∃ t, q ≤ ρ+2*t ∧ t+min 3 z ≤ ρ ∧ 2*ρ+t+kernelCost 4 m ρ z ≤ p ∧
    (0 < z →
      z+t+(if z = 1 then 3 else 5) ≤ m+2*(2*t-(q-ρ)) ∧
      (q = ρ+2*t → ∃ c, 3 ≤ c ∧ 9+z ≤ c+m ∧ c ≤ ρ ∧ q+2*c ≤ 3*ρ))

variable {A M Q : Submodule F (I → F)} {L u : I → F}

lemma common (hu : finrank F U = 4) (ha : A ≤ U) (hd : finrank F A = 2)
    (hq : Q ≤ A*V) (maximal : ∀ b ∈ U, size Q V b ≤ finrank F ↥(A*V)) :
    finrank F ↥(U*V) + 2*finrank F Q ≤ 3*finrank F ↥(A*V) := by
  obtain ⟨b,hb,c,hc,h⟩ := extend_plane hu ha hd
  have bound (z) (hz : z ∈ U) (B : Submodule F (I → F)) (hB : Q ≤ B) :
      finrank F ↥(B ⊔ piece z V) + finrank F Q ≤ finrank F B + finrank F ↥(A*V) := by
    have H := finrank_sup_add_finrank_inf_eq B (Q ⊔ piece z V)
    rw [← sup_assoc,sup_eq_left.mpr hB] at H
    have := Submodule.finrank_mono (le_inf hB (show Q ≤ Q ⊔ piece z V from le_sup_left))
    have HH := maximal z hz
    unfold size at HH
    omega
  have H := bound b hb _ hq
  have H' := bound c hc (A*V ⊔ piece b V) (le_sup_of_le_left hq)
  rw [h,Submodule.sup_mul,Submodule.sup_mul,singleton_mul,singleton_mul]
  unfold piece at *
  omega

variable [CharP F 2]

def middle (U V A : Submodule F (I → F)) := V ⊓ conductor U (A*V)

omit [CharP F 2] [Fintype I] in
lemma middle_bound {Z : Submodule F (I → F)} (ha : A ≤ U) (h : U*Z ≤ V) :
    A*Z ≤ middle U V A := by
  refine le_inf ((grow_le ha).trans h) ?_
  apply Submodule.mul_le.mpr
  intro a ha' z hz u hu
  rw [mul_left_comm]
  exact mul_mem_mul ha' (h (mul_mem_mul hu hz))

omit [CharP F 2] [Fintype I] in
lemma middle_upper : U*middle U V A ≤ A*V :=
  Submodule.mul_le.mpr fun _ h _ hx => hx.2 _ h

variable [Infinite F] {ρ q : ℕ}

lemma pivot_rank (J : Jet v U V N) (good : Good U V L u) (hL : L ≠ 0)
    (he : A = F ∙ L ⊔ F ∙ u) (ha : A ≤ U)
    (hp : finrank F ↥(A*V) = finrank F V + ρ) :
    finrank F V + min 3 (finrank F (conductor U V)) ≤ ρ + finrank F (middle U V A) := by
  let Z := conductor U V
  let P := piece L V
  let M := middle U V A
  let f := P.mkQ.comp (diagMul u)
  have hP : finrank F P = finrank F V := piece_dim J.regular good.left hL
  have hZ : U*Z ≤ V := Submodule.mul_le.mpr fun _ ha _ hx => hx _ ha
  have hi : piece (u^2) Z ≤ piece u M := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨u*x,middle_bound ha hZ (mul_mem_mul (mem_sup_right (mem_span_singleton_self _)
      |> (show (F ∙ L ⊔ F ∙ u) ≤ A from he.ge)) hx),
      show u*(u*x) = u^2*x by rw [pow_two,mul_assoc]⟩
  have hh : V ⊓ f.ker ≤ M ⊓ f.ker := by
    intro w hw
    refine ⟨⟨hw.1,fun b hb => ?_⟩,hw.2⟩
    rw [he,← joint_eq]
    have H := linkage P V u b (fun t => good.largest _ (U.add_mem good.pivot (U.smul_mem t hb)))
      hw.1 ((Submodule.Quotient.mk_eq_zero P).mp hw.2)
    exact H
  have h₁ := Submodule.finrank_mono hh
  have h₂ := map_dim M f
  have h₃ := map_dim V f
  have h₄ := mod_dim P (piece u V)
  have h₅ := mod_dim P (piece (u^2) Z)
  have h₆ := Submodule.finrank_mono (map_mono (f := P.mkQ) hi)
  have h₇ := good.squares
  rw [he,← joint_eq] at hp
  change finrank F ↥(P ⊔ piece u V) = _ at hp
  change finrank F V + min 3 (finrank F Z) ≤ finrank F ↥(P ⊔ piece (u^2) Z) at h₇
  unfold piece at h₄ h₅ h₆ hp h₇
  rw [← Submodule.map_comp] at h₄
  conv_rhs at h₆ => rw [← Submodule.map_comp]
  change finrank F ((Z.map (diagMul (u^2))).map P.mkQ) ≤ finrank F (M.map f) at h₆
  change finrank F (V.map f) + _ = _ at h₄
  change finrank F V + min 3 (finrank F Z) ≤ ρ + finrank F M
  omega

omit [CharP F 2] [Infinite F] in
lemma tight (hu : finrank F U = 4) (good : Good U V L u)
    (he : A = F ∙ L ⊔ F ∙ u) (ha : A ≤ U) (hd : finrank F A = 2)
    (hp : finrank F ↥(A*V) = finrank F V + ρ)
    (hq : finrank F ↥(U*V) = finrank F V + q)
    (hz : 0 < finrank F (conductor U V))
    (hQ : (U*U)*conductor U V ≤ A*V)
    (hQ' : 9+finrank F (conductor U V) ≤ finrank F ↥((U*U)*conductor U V)) :
    ∃ c, 3 ≤ c ∧ 9+finrank F (conductor U V) ≤ c+finrank F V ∧ c ≤ ρ ∧ q+2*c ≤ 3*ρ := by
  let Q := (U*U)*conductor U V
  let D := piece L V ⊔ Q
  have he' : D ⊔ piece u V = A*V := by
    rw [show D = _ from rfl,sup_right_comm,← show A*V = piece L V ⊔ piece u V from
      he.symm ▸ joint_eq.symm,sup_eq_left.mpr hQ]
  have hi : D ≤ A*V := he' ▸ le_sup_left
  have h := common hu ha hd hi (fun b hb => (good.mixed b hb).trans_eq
    (congrArg (fun S : Submodule F (I → F) => finrank F S) he'))
  have hl := Submodule.finrank_mono hi
  have hh : 9 + finrank F (conductor U V) ≤ finrank F D :=
    hQ'.trans (Submodule.finrank_mono le_sup_right)
  have hc : finrank F V + 3 ≤ finrank F D := by
    unfold D
    rw [sup_comm]
    exact good.quad hz
  exact ⟨finrank F D - finrank F V,by omega,by omega,by omega,by omega⟩

omit [Infinite F] in
theorem budget (J : Jet v U V N) (hu : finrank F U = 4) (good : Good U V L u)
    (he : A = F ∙ L ⊔ F ∙ u) (ha : A ≤ U) (hd : finrank F A = 2)
    (hp : finrank F ↥(A*V) = finrank F V + ρ) (r : ℕ) (hr : Fintype.card I ≤ r) :
    finrank F N + (2*ρ + (finrank F V - finrank F (middle U V A)) +
      kernelCost 4 (finrank F V) ρ (finrank F (conductor U V))) ≤
      finrank F (conductor U N) + 3*(r-finrank F N-finrank F V) := by
  let H := orthE N
  have hin : U*V ≤ H := J.inside
  have hle : A*V ≤ H := (grow_le ha).trans hin
  have h := cross_bound hu ha hd hin le_rfl hle (by
    rw [← mul_assoc,mul_comm U,mul_assoc]
    exact Submodule.mul_le.mpr fun _ h _ h' => mul_mem_mul h (hin h'))
  have hc := conductor_cost hin ha (l := 2) (by omega)
  have h₁ := plane_count V good.full u
  have h₂ := plane_count H good.full u
  rw [← he] at h₁ h₂
  have h₃ := dual_dim (U := U) (N := N)
  have h₄ := finrank_add_finrank_orthE N
  have h₅ := Submodule.finrank_mono (show middle U V A ≤ V from inf_le_left)
  have h₆ := Submodule.finrank_mono (show V ≤ conductor A H
    from fun _ hx _ hy => hle (mul_mem_mul hy hx))
  unfold H at *
  unfold middle at *
  norm_num [kernelCost]
  omega

theorem check (J : Jet v U V N) (hu : finrank F U = 4) (good : Good U V L u)
    (hp : finrank F ↥((F ∙ L ⊔ F ∙ u)*V) = finrank F V + ρ)
    (hq : finrank F ↥(U*V) = finrank F V + q) (hρ : 0 < ρ)
    {r : ℕ} (hr : Fintype.card I ≤ r) :
    ∃ p, Check (finrank F V) q p ρ (finrank F (conductor U V)) ∧
      finrank F N + p ≤ finrank F (conductor U N) + 3*(r-finrank F N-finrank F V) := by
  let A := F ∙ L ⊔ F ∙ u
  have ha : A ≤ U := sup_le ((span_singleton_le_iff_mem _ _).mpr good.left)
    ((span_singleton_le_iff_mem _ _).mpr good.pivot)
  have hL : L ≠ 0 := by
    rintro rfl
    rw [span_zero_singleton,bot_sup_eq,singleton_mul] at hp
    have := finrank_map_le (diagMul u) V
    omega
  have hu' : u ∉ F ∙ L := by
    intro h
    rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h),singleton_mul] at hp
    have := finrank_map_le (diagMul L) V
    omega
  have hd : finrank F A = 2 := by
    unfold A
    rw [finrank_sup_span_singleton hu',finrank_span_singleton hL]
  let Z := conductor U V
  let M := middle U V A
  let t := finrank F V - finrank F M
  have hZ : U*Z ≤ V := Submodule.mul_le.mpr fun _ h _ hx => hx _ h
  have hY : A*Z ≤ M := middle_bound ha hZ
  have hM : M ≤ V := inf_le_left
  have h := cross_bound hu ha hd hZ hY hM middle_upper
  have h₁ := Submodule.finrank_mono (show Z ⊓ conductor U M ≤ Z from inf_le_left)
  have h₂ := Submodule.finrank_mono hM
  have h₃ := pivot_rank J good hL (show A = _ from rfl) ha hp
  change finrank F V + min 3 (finrank F Z) ≤ ρ + finrank F M at h₃
  change finrank F ↥(A*V) = _ at hp
  have h₄ := Submodule.finrank_mono (grow_le (V := V) ha)
  have e : t+finrank F M = finrank F V := Nat.sub_add_cancel h₂
  change ∃ p, Check (finrank F V) q p ρ (finrank F Z) ∧ _
  refine ⟨_,⟨t,by omega,by omega,le_rfl,?_⟩,budget J hu good rfl ha hd hp r hr⟩
  intro hz
  constructor
  · have H := residual_bound hu ha hd hY
    have he := subspaceGrowth J.regularZ J.polar _ le_rfl
    change G _ (finrank F Z) ≤ finrank F ↥(U*Z) at he
    rw [hu,G] at he
    by_cases hz1 : finrank F Z = 1
    · simp [hz1] at he ⊢
      omega
    · simp [hz.ne',hz1] at he ⊢
      omega
  · intro ht
    have hz' : Z ⊓ conductor U M = Z :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    have hQ : (U*U)*Z ≤ A*V := by
      rw [mul_assoc]
      apply le_trans _ (middle_upper (U := U) (A := A) (V := V))
      have hi : U*Z ≤ M := Submodule.mul_le.mpr fun _ hu _ hx =>
        (show _ ∈ Z ⊓ conductor U M from hz'.symm ▸ hx).2 _ hu
      exact Submodule.mul_le.mpr fun _ h _ hx => mul_mem_mul h (hi hx)
    have H := supportGrowth (U := U*U) hz (j := 9) (fun _ hx hne =>
      (show 9 < 4*(4+1)/2 by decide).trans_le (by simpa only [hu] using J.square_dim hx hne U le_rfl))
    exact tight hu good rfl ha hd hp hq hz hQ (by rw [add_comm];exact H)
end Star
end Sudriter.ProjectionMoments
