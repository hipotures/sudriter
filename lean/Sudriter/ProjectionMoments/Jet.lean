module
public import Sudriter.ProjectionMoments.Hyperplane

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors MovingSkew
open scoped Classical Pointwise

variable {F I : Type} [Field F] [Fintype I]

lemma map_dim {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] (P : Submodule F X) (L : X →ₗ[F] Y) :
    finrank F (P.map L) + finrank F ↥(P ⊓ L.ker) = finrank F P := by
  have h := (L.comp P.subtype).finrank_range_add_finrank_ker
  rwa [LinearMap.range_comp, range_subtype, LinearMap.ker_comp,
    ← finrank_map_subtype_eq, map_comap_subtype] at h

lemma map_inj {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] (P : Submodule F X) (L : X →ₗ[F] Y)
    (h : ∀ x ∈ P, L x = 0 → x = 0) : finrank F (P.map L) = finrank F P := by
  have hk : P ⊓ L.ker = ⊥ := eq_bot_iff.mpr fun x hx => h x hx.1 hx.2
  have he := map_dim P L
  rwa [hk,finrank_bot,add_zero] at he

lemma prod_dim (U V : Submodule F (I → F)) :
    finrank F ↥(U*V) ≤ finrank F U * finrank F V := by
  let e (S : Submodule F (I → F)) := fun i => S.subtype (Module.finBasis F S i)
  have he (S : Submodule F (I → F)) : span F (Set.range (e S)) = S := by
    change span F (Set.range (S.subtype ∘ Module.finBasis F S)) = S
    rw [Set.range_comp,← map_span,Basis.span_eq,Submodule.map_top,range_subtype]
  let w := fun p : Fin (finrank F U) × Fin (finrank F V) => e U p.1 * e V p.2
  have h : U*V ≤ span F (Set.range w) := by
    conv_lhs => rw [← he U,← he V,span_mul_span]
    apply span_mono
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  simpa using (Submodule.finrank_mono h).trans (span_card w)

variable [CharP F 2] {v : ℕ} {U V N : Submodule F (I → F)}

/-- The ordinary partials have a simultaneous left inverse on products.
The inverse ignores words in the output kernel, including derivatives of
words there. -/
structure Jet (v : ℕ) (U V N : Submodule F (I → F)) where
  δ : Fin v → Char2Der F
  read : I → (Fin v → I → F) →ₗ[F] (I → F)
  act : ∀ i, ∃ u ∈ U, u i ≠ 0
  inside : U * V ≤ orthE N
  stable : ∀ l w, w ∈ N → (δ l).vec w ∈ N
  kill : ∀ i w, (∀ l, w l ∈ orthE N) → read i w = 0
  recover : ∀ i u, u ∈ U → ∀ b, b ∈ V →
    read i (fun l => (δ l).vec u * b) = u i • b

namespace Jet
variable (J : Jet v U V N)
include J

theorem regular : Regular U V := by
  intro u hu b hb e
  by_cases hn : u = 0
  · exact Or.inl hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have ez : (fun l => (J.δ l).vec u * b) = 0 := by
    funext l j
    have := congrFun e j
    simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero] at this
    rcases this with H | H <;> simp [H]
  have hv := J.recover i u hu b hb
  rw [ez, map_zero] at hv
  exact Or.inr ((smul_eq_zero.mp hv.symm).resolve_left hi)

theorem regularZ : Regular U (conductor U V) := by
  intro a ha x hx he
  refine or_iff_not_imp_left.mpr fun hn => ?_
  funext i
  obtain ⟨u,hu,hi⟩ := J.act i
  have hz := (J.regular a ha _ (hx _ hu) (by rw [mul_left_comm, he, mul_zero])).resolve_left hn
  exact (mul_eq_zero.mp (show u i * x i = 0 from congrFun hz i)).resolve_left hi

lemma stable_orth (l : Fin v) {w : I → F} (hw : w ∈ orthE N) :
    (J.δ l).vec w ∈ orthE N := by
  intro x hx
  have he : J.δ l (dotE x w) = dotE ((J.δ l).vec x) w + dotE x ((J.δ l).vec w) := by
    simp [dotE,Char2Der.leibniz,sum_add_distrib]
  rw [hw x hx,Char2Der.map_zero,hw _ (J.stable l x hx),zero_add] at he
  exact he.symm

def polarMap (x : I → F) (i : I) := (J.read i).comp
  (LinearMap.pi fun l => diagMul ((J.δ l).vec x / x))

lemma polar_eq {x : I → F} (hx : x ∈ conductor U V) (i : I) {u w : I → F}
    (hu : u ∈ U) (hw : w ∈ U) :
    J.polarMap x i (u*w*x) = u i • (w*x) + w i • (u*x) := by
  have hz := J.kill i (fun l => (J.δ l).vec (u*w*x)) (fun l =>
    J.stable_orth l (by rw [mul_assoc]; exact J.inside (mul_mem_mul hu (hx _ hw))))
  have he : (fun l => (J.δ l).vec (u*w*x)) =
      (fun l => (J.δ l).vec u * (w*x)) + (fun l => (J.δ l).vec w * (u*x)) +
      (LinearMap.pi fun l => diagMul ((J.δ l).vec x / x)) (u*w*x) := by
    funext l h
    change J.δ l (u h * w h * x h) = J.δ l (u h) * (w h * x h) +
      J.δ l (w h) * (u h * x h) + J.δ l (x h) / x h * (u h*w h*x h)
    rw [Char2Der.leibniz,Char2Der.leibniz]
    by_cases h0 : x h = 0
    · simp [h0]
    · rw [mul_left_comm _ (u h*w h),div_mul_cancel₀ _ h0]
      ring
  rw [he,map_add,map_add,J.recover i _ hu _ (hx _ hw),J.recover i _ hw _ (hx _ hu)] at hz
  exact eq_neg_of_add_eq_zero_right hz |>.trans (funext fun _ => CharTwo.neg_eq _)

theorem polar : Polar U (conductor U V) := by
  intro x hx a ha b hb c hc e he eq i hi hj
  rw [← mul_assoc,← mul_assoc] at eq
  have H := congrArg (J.polarMap x i) eq
  rwa [J.polar_eq hx i ha he,J.polar_eq hx i hc hb,hi,hj,zero_smul,zero_smul,
    add_zero,zero_add] at H

/-- At each step choose a row nonzero on the multiplier. Its products
are independent modulo products of the vanishing hyperplane. -/
lemma square_dim {x : I → F} (hx : x ∈ conductor U V) (hn : x ≠ 0)
    (A : Submodule F (I → F)) (ha : A ≤ U) :
    let k := finrank F A
    k*(k+1)/2 ≤ finrank F ((A*A).map (diagMul x)) := by
  intro k
  by_cases hz : finrank F A = 0
  · simp [k,hz]
  obtain ⟨a,ha',ha0⟩ := exists_mem_ne_zero_of_ne_bot (mt Submodule.finrank_eq_zero.mpr hz)
  have hax : a*x ≠ 0 := fun h => hn ((J.regularZ _ (ha ha') _ hx h).resolve_left ha0)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hax
  obtain ⟨hi',hix⟩ := mul_ne_zero_iff.mp (show a i * x i ≠ 0 from hi)
  let l : (I → F) →ₗ[F] F := LinearMap.proj i
  let B := A ⊓ l.ker
  have lt : B < A := lt_of_le_not_ge inf_le_left (fun h => hi' (h ha').2)
  have hl := Submodule.finrank_lt_finrank_of_lt lt
  have hd : finrank F B + 1 = k := by
    have H := map_dim A l
    have h := (A.map l).finrank_le
    rw [finrank_self] at h
    change _ + finrank F B = k at H
    unfold k at *; omega
  let R := (B*B).map (diagMul x)
  let T := A.map (diagMul (a*x))
  have ht : finrank F T = k := by
    apply map_inj
    intro w hw he
    rw [diagMul_apply,mul_comm] at he
    exact (J.regular _ (ha hw) _ (hx a (ha ha')) he).resolve_right hax
  have h0 : R ≤ l.ker ⊓ (J.polarMap x i).ker := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.mul_le.mpr
    intro u hu w hw
    rw [mem_comap,diagMul_apply,mul_comm x]
    have hu' : u i = 0 := hu.2
    have hw' : w i = 0 := hw.2
    exact ⟨show u i * w i * x i = 0 by rw [hu',zero_mul,zero_mul],
      LinearMap.mem_ker.mpr (by rw [J.polar_eq hx i (ha hu.1) (ha hw.1),hu',hw'];simp)⟩
  have dis : T ⊓ R = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨u,hu,rfl⟩,hr⟩
    obtain ⟨e,H⟩ := h0 hr
    have hui := (mul_eq_zero.mp (show a i*x i*u i = 0 from e)).resolve_left hi
    replace H := LinearMap.mem_ker.mp H
    rw [diagMul_apply,mul_right_comm,J.polar_eq hx i (ha ha') (ha hu),hui,zero_smul,add_zero] at H
    have he := (smul_eq_zero.mp H).resolve_left hi'
    rw [diagMul_apply,mul_right_comm,mul_assoc,he,mul_zero,mem_bot]
  have hle : T ⊔ R ≤ (A*A).map (diagMul x) := by
    apply sup_le
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨a*u,mul_mem_mul ha' hu,show x*(a*u)=a*x*u by ac_rfl⟩
    exact map_mono (Submodule.mul_le.mpr fun _ h _ h' => mul_mem_mul h.1 h'.1)
  have he := finrank_sup_add_finrank_inf_eq T R
  rw [dis,finrank_bot,ht,add_zero] at he
  have ih := square_dim hx hn B (lt.le.trans ha)
  have le := Submodule.finrank_mono hle
  change finrank F B * (finrank F B + 1) / 2 ≤ finrank F R at ih
  rw [← hd,show (finrank F B+1)*(finrank F B+1+1) =
    finrank F B*(finrank F B+1)+2*(finrank F B+1) by ring]
  omega
termination_by finrank F A

end Jet
end Sudriter.ProjectionMoments
