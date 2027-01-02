module
public import Sudriter.ProjectionMoments.Square
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors
open scoped Matrix Classical Pointwise

namespace Star
open Filter Gluing
variable {F I : Type} [Field F] [Fintype I] {U V N : Submodule F (I → F)}
    {v n m : ℕ} {a b : I → F}

omit [Field F] in
lemma cofinite_map {P : F → Prop} (h : ∀ᶠ t in cofinite, P t)
    {f : F → F} (hf : Function.Injective f) : ∀ᶠ t in cofinite, P (f t) :=
  eventually_cofinite.mpr ((eventually_cofinite.mp h).preimage hf.injOn)

lemma ranks {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] (f g : X →ₗ[F] Y) :
    ∀ᶠ t : F in cofinite, finrank F f.range ≤ finrank F (f + t • g).range := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p,hp⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  let T : Module.End F f.range := p.comp (g.comp s)
  have he : ∀ᶠ t in cofinite, ¬ T.HasEigenvalue t := by
    apply eventually_cofinite.mpr
    simp only [not_not]
    exact T.finite_hasEigenvalue
  have he' := cofinite_map he (show Function.Injective (fun t => -t⁻¹) from
    fun _ _ h => inv_injective (neg_injective h))
  filter_upwards [he',eventually_cofinite_ne 0] with t ht ht0
  have hi : Function.Injective ((f + t • g).comp s) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    apply ht
    apply Module.End.hasEigenvalue_of_hasEigenvector
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hn⟩
    have H := congrArg p hx
    have h : f (s x) = f.range.subtype x := congrArg Subtype.val (LinearMap.congr_fun hs x)
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,h,map_add,map_smul,
      show p (f.range.subtype x) = x from LinearMap.congr_fun hp x,map_zero] at H
    change x + t • T x = 0 at H
    rw [neg_smul,← smul_neg,← eq_neg_of_add_eq_zero_right H,inv_smul_smul₀ ht0]
  exact (LinearMap.finrank_range_of_inj hi).ge.trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

def size (A V : Submodule F (I → F)) (a : I → F) := finrank F ↥(A ⊔ piece a V)

lemma size_generic (A V : Submodule F (I → F)) (a b : I → F) :
    ∀ᶠ t : F in cofinite, size A V a ≤ size A V (a+t • b) := by
  let f := fun x => A.subtype.coprod ((diagMul x).comp V.subtype)
  let g := (0 : A →ₗ[F] (I → F)).coprod ((diagMul b).comp V.subtype)
  have he (x) : finrank F (f x).range = size A V x := by
    unfold f
    rw [LinearMap.range_coprod,LinearMap.range_comp,range_subtype,range_subtype];rfl
  have eq (t : F) : f a + t • g = f (a+t • b) := by
    apply LinearMap.ext
    intro x
    simp [f,g,diagMul_apply,add_mul,add_assoc]
  filter_upwards [ranks (f a) g] with t ht
  rwa [eq,he,he] at ht

omit [Fintype I] in
lemma homogeneous (A V : Submodule F (I → F)) {c : F} (hc : c ≠ 0) (a : I → F) :
    size A V (c • a) = size A V a := by
  have he : piece (c • a) V = piece a V := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨c • x,V.smul_mem _ hx,by rw [diagMul_apply,diagMul_apply,mul_smul_comm,smul_mul_assoc]⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨c⁻¹ • x,V.smul_mem _ hx,by
        rw [diagMul_apply,diagMul_apply,smul_mul_assoc,mul_smul_comm,smul_inv_smul₀ hc]⟩
  rw [size,size,he]

lemma both (A V : Submodule F (I → F)) (a b : I → F) :
    ∀ᶠ t : F in cofinite, max (size A V a) (size A V b) ≤ size A V (a+t • b) := by
  filter_upwards [size_generic A V a b,cofinite_map (size_generic A V b a) inv_injective,
    eventually_cofinite_ne 0] with t h h' ht
  apply max_le h
  rw [← homogeneous A V ht (b + t⁻¹ • a),smul_add,smul_inv_smul₀ ht,add_comm] at h'
  exact h'

lemma maximize (U A V : Submodule F (I → F)) :
    ∃ a ∈ U, ∀ b ∈ U, size A V b ≤ size A V a := by
  let P := fun i => ∃ a ∈ U, size A V a = i
  have bound (a) : size A V a ≤ finrank F (I → F) := Submodule.finrank_le _
  obtain ⟨x,hx,hx'⟩ := Nat.findGreatest_spec (P := P) (bound 0) ⟨0,U.zero_mem,rfl⟩
  exact ⟨x,hx,fun b hb => hx'.symm ▸ Nat.le_findGreatest (P := P) (bound b) ⟨b,hb,rfl⟩⟩

variable [Infinite F]

lemma linkage (P V : Submodule F (I → F)) (a b : I → F)
    (maximal : ∀ t : F, size P V (a+t • b) ≤ size P V a)
    {x : I → F} (hx : x ∈ V) (ha : a*x ∈ P) : b*x ∈ P ⊔ piece a V := by
  by_contra hn
  obtain ⟨t,he,ht⟩ := ((size_generic (P ⊔ F ∙ (b*x)) V a b).and (eventually_cofinite_ne 0)).exists
  have h : b*x ∈ P ⊔ piece (a+t • b) V := by
    apply (Submodule.smul_mem_iff _ ht).mp
    have H : (a + t • b)*x ∈ P ⊔ piece (a+t • b) V := mem_sup_right ⟨x,hx,rfl⟩
    rw [add_mul,smul_mul_assoc] at H
    simpa using (P ⊔ piece (a+t • b) V).sub_mem H (mem_sup_left ha)
  have H := maximal t
  unfold size at H he
  rw [sup_right_comm,sup_right_comm P (F ∙ (b*x)),
    sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h),finrank_sup_span_singleton hn] at he
  omega

omit [Infinite F] in
lemma many (reg : Regular U V) (hu : finrank F U = 4)
    {A : Submodule F (I → F)} {k : ℕ} (hk : k ≤ finrank F A) (hl : k ≤ 3) :
    ∃ a ∈ U, finrank F V+k ≤ size A V a := by
  obtain ⟨g,hg⟩ := SkewAugmentation.exists_surj_coords A k hk
  let T := LinearMap.funLeft F F g
  have H := map_dim U T
  have hh := (U.map T).finrank_le
  rw [finrank_pi,Fintype.card_fin] at hh
  obtain ⟨a,ha,ha'⟩ := exists_mem_ne_zero_of_ne_bot
    (show U ⊓ T.ker ≠ ⊥ from mt Submodule.finrank_eq_zero.mpr (by omega))
  let P := A ⊔ piece a V
  have hP : P.map T = ⊤ := by
    apply top_unique
    intro w _
    obtain ⟨x,hx⟩ := hg w
    exact ⟨_,mem_sup_left x.property,hx⟩
  have hle : piece a V ≤ P ⊓ T.ker := by
    refine le_inf le_sup_right ?_
    rintro _ ⟨w,_,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext j
    exact show a (g j)*w (g j) = 0 by rw [show a (g j) = 0 from congrFun (LinearMap.mem_ker.mp ha.2) j,zero_mul]
  have h := map_dim P T
  rw [hP,finrank_top,finrank_pi,Fintype.card_fin] at h
  have h' := Submodule.finrank_mono hle
  rw [piece_dim reg ha.1 ha'] at h'
  exact ⟨_,ha.1,(Nat.add_le_add_right h' k).trans_eq ((add_comm _ _).trans h)⟩

omit [Fintype I] [Infinite F] in
lemma size_comm (A V : Submodule F (I → F)) (a : I → F) :
    size A V a = finrank F ↥(piece a V ⊔ A) := by rw [size,sup_comm]

variable [CharP F 2]

structure Good (U V : Submodule F (I → F)) (L u : I → F) : Prop where
  left : L ∈ U
  full : ∀ i, L i ≠ 0
  pivot : u ∈ U
  largest : ∀ b ∈ U, size (piece L V) V b ≤ size (piece L V) V u
  mixed : ∀ b ∈ U, size (piece L V ⊔ (U*U)*conductor U V) V b ≤
    size (piece L V ⊔ (U*U)*conductor U V) V u
  squares : finrank F V + min 3 (finrank F (conductor U V)) ≤
    size (piece L V) (conductor U V) (u^2)
  quad : 0 < finrank F (conductor U V) →
    finrank F V + 3 ≤ size ((U*U)*conductor U V) V L

theorem choose_pair (J : Jet v U V N) (hu : finrank F U = 4) (ha : a ∈ U) (hb : b ∈ U) :
    ∃ L u, Good U V L u ∧ finrank F (joint a b V) ≤ finrank F (joint L u V) := by
  let Z := conductor U V
  let Q := (U*U)*Z
  let k := min 3 (finrank F Z)
  obtain ⟨s,hs,hs'⟩ := genericWord U
  have hn := fun i => hs' i (J.act i)
  let A := piece (s^2) Z
  have hd : finrank F A = finrank F Z := map_inj _ _ (by
    intro x _ he
    exact funext fun i => (mul_eq_zero.mp (show s i ^ 2 * x i = 0 from congrFun he i)).resolve_left
      (pow_ne_zero _ (hn i)))
  obtain ⟨a₀,h₀,he₀⟩ := many J.regular hu (A := A) (k := k)
    (hd.symm ▸ min_le_right _ _) (min_le_left _ _)
  obtain ⟨a₁,h₁,he₁⟩ : ∃ t ∈ U, 0 < finrank F Z → finrank F V+3 ≤ size Q V t := by
    by_cases hz : 0 < finrank F Z
    · have hq : 3 ≤ finrank F Q := by
        have h := supportGrowth (U := U*U) hz (j := 9)
          (fun _ hx hne => (show 9 < 4*(4+1)/2 by decide).trans_le
            (by simpa only [hu] using J.square_dim hx hne U le_rfl))
        unfold Q
        omega
      obtain ⟨x,hx,he⟩ := many J.regular hu hq le_rfl
      exact ⟨x,hx,fun _ => he⟩
    exact ⟨s,hs,fun h => (hz h).elim⟩
  obtain ⟨c,hc,hc'⟩ := ((both Q V a₀ a₁).and (size_generic A V a₀ a₁)).exists
  let x := a₀ + c • a₁
  have hx : x ∈ U := U.add_mem h₀ (U.smul_mem _ h₁)
  obtain ⟨d,hd₁,hd₂,hd₃⟩ := ((both (piece b V) V x a).and
    ((size_generic A V x a).and (size_generic Q V x a))).exists
  let y := x + d • a
  have hy : y ∈ U := U.add_mem hx (U.smul_mem _ ha)
  have gen : ∀ᶠ t : F in cofinite, ∀ i, (y+t • s) i ≠ 0 := by
    rw [eventually_all]
    intro i
    filter_upwards [eventually_cofinite_ne (-y i/s i)] with t ht
    exact fun h => ht ((eq_div_iff (hn i)).mpr (eq_neg_of_add_eq_zero_right h))
  obtain ⟨e,he,he₁',he₂,he₃⟩ := (gen.and ((size_generic A V y s).and
    ((size_generic Q V y s).and (size_generic (piece b V) V y s)))).exists
  let L := y + e • s
  let P := piece L V
  obtain ⟨u,hu',max₁⟩ := maximize U P V
  obtain ⟨w,hw,max₂⟩ := maximize U (P ⊔ Q) V
  obtain ⟨f,hf,hf'⟩ := ((both P V u w).and (both (P ⊔ Q) V u w)).exists
  let z := u + f • w
  have hz : z ∈ U := U.add_mem hu' (U.smul_mem _ hw)
  have hh := cofinite_map (size_generic P Z (s^2) (z^2))
    (show Function.Injective (fun t : F => t^2) from frobenius_inj F 2)
  obtain ⟨g,hg,hg',hg''⟩ := (hh.and ((both P V s z).and (both (P ⊔ Q) V s z))).exists
  let u' := s+g • z
  have hmax (b) (hb : b ∈ U) : size P V b ≤ size P V u' :=
    (max₁ _ hb).trans ((le_max_left _ _).trans hf |>.trans ((le_max_right _ _).trans hg'))
  refine ⟨L,u',⟨U.add_mem hy (U.smul_mem _ hs),he,U.add_mem hs (U.smul_mem _ hz),
    hmax,fun b hb => (max₂ _ hb).trans (((le_max_right _ _).trans hf').trans
      ((le_max_right _ _).trans hg'')),?_,fun h => (he₁ h).trans
        ((((le_max_right _ _).trans hc).trans hd₃).trans he₂)⟩,?_⟩
  · have hh' : u'^2 = s^2 + g^2 • z^2 := by
      funext i
      simp [u',CharTwo.add_sq,mul_pow]
    rw [hh']
    apply le_trans _ hg
    rw [size_comm]
    exact ((he₀.trans hc').trans hd₂).trans he₁'
  · change size (piece a V) V b ≤ size P V u'
    apply le_trans _ (hmax _ hb)
    rw [size_comm,size_comm P]
    exact ((le_max_right _ _).trans hd₁).trans he₃
end Star
end Sudriter.ProjectionMoments
