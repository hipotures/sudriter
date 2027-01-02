module
public import Sudriter.ProjectionMoments.Chart

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors
open scoped Matrix Classical Pointwise

variable {a b n r v : ℕ} {S : Submodule K (Mat a b)} {d : Scheme n a b r}

lemma high_weight (h : d.On S) (hm : ¬ MissingPoint S) {Y : Mat b n} (hy : Y ≠ 0) :
    a ≤ (active (d.y Y)).card := by
  obtain ⟨i,hi⟩ : ∃ i, Y.col i ≠ 0 := by
    by_contra! h0
    exact hy (Matrix.ext fun j i => congrFun (h0 i) j)
  let L : Vec (Fin a) →ₗ[K] Vec (Fin r) := d.z.comp ((Matrix.transposeLinearEquiv _ _ K K).toLinearMap.comp
    (oneCol i))
  let I := active (d.y Y)
  let g := (LinearMap.funLeft K K (Subtype.val : ↥I → _)).comp L
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    by_contra hn
    refine hm ⟨u,Y.col i,hn,hi,fun X hx => ?_⟩
    have H := h X hx Y (oneCol i u)ᵀ
    have he : (X * Y * (oneCol i u)ᵀ).trace = dotE u (X *ᵥ Y.col i) := by
      simp [Matrix.trace,Matrix.mul_apply,oneCol,dotE,Matrix.mulVec,dotProduct,mul_comm]
    rw [← he,H]
    apply sum_eq_zero
    intro j _
    by_cases hj : d.y Y j = 0
    · simp [hj]
    · have h0 : d.z (oneCol i u)ᵀ j = 0 := congrFun hu ⟨j,mem_active.mpr hj⟩
      rw [h0,mul_zero]
  have H := LinearMap.finrank_le_finrank_of_injective hg
  rwa [finrank_pi,Fintype.card_fin,finrank_pi,Fintype.card_coe] at H

/-- A supported binary point. Every first label in the support vanishes
on the complementary row plane. -/
def Point (d : Scheme n a b r) : Prop :=
  ∃ (Y : Mat b n) (p : Vec (Fin n)), Y ≠ 0 ∧ p ≠ 0 ∧
    ∀ Z : Mat n a, (∀ j, Z.col j ∈ orthE (K ∙ p)) →
      Disjoint (active (d.y Y)) (active (d.z Z))

theorem point_deletion (ha : 0 < a) (h : d.On S) (hm : ¬ MissingPoint S) (hp : Point d) :
    ∃ t, t+b+(a-1) = r ∧ Realizes (n-1) S t := by
  obtain ⟨Y,p,hy,hp,hz⟩ := hp
  have hI := high_weight h hm hy
  obtain ⟨I,hsub,hcard⟩ := exists_subset_card_eq (Nat.le_trans (Nat.sub_le a 1) hI)
  let P := K ∙ p
  have hs := strip P
  have hq := strip (orthE P)
  have he : finrank K P = 1 := finrank_span_singleton hp
  have H := finrank_add_finrank_orthE P
  rw [Fintype.card_fin,he] at H
  rw [he] at hs
  rw [Nat.eq_sub_of_add_eq' H] at hq
  obtain ⟨s⟩ := hs
  obtain ⟨q⟩ := hq
  let g := right b s.incᵀ
  have hg : Function.Injective g :=
    right_injective (R := s.prᵀ) (by rw [← Matrix.transpose_mul,s.pi,Matrix.transpose_one]) _
  have hem : supported I (d.y.comp g) = ⊥ := by
    apply eq_bot_iff.mpr
    intro U hU
    by_contra hn
    have he := high_weight h hm (Y := g U) (fun e => hn (hg (e.trans (map_zero g).symm)))
    have hh := he.trans (card_le_card (mem_supported.mp hU))
    omega
  obtain ⟨J,f,hIJ,hJ,hf,hk⟩ := select (k := b) I d.y g (by rw [hem];simp)
  let d' : Scheme (n-1) a b r :=
    ⟨d.x, d.y.comp (f.comp (right b q.pr)), d.z.comp (left q.inc a)⟩
  have hj := card_le_univ J
  rw [Fintype.card_fin] at hj
  refine ⟨Jᶜ.card,by rw [card_compl,Fintype.card_fin];omega,keep_realizes d' Jᶜ ?_ ?_⟩
  · intro X hx Y Z
    refine Eq.trans ?_ (h X hx (f (Y * q.pr)) (q.inc * Z))
    obtain ⟨U,hu⟩ := hf (Y * q.pr)
    change f _ = _ - U * s.incᵀ at hu
    rw [hu,Matrix.mul_assoc X (_ - _),← Matrix.mul_assoc _ q.inc Z,Matrix.sub_mul,
      Matrix.mul_assoc Y,Matrix.mul_assoc U,complement_pair s q,q.pi,Matrix.mul_one,
      Matrix.mul_zero,sub_zero,← Matrix.mul_assoc]
  · intro X _ W Z i hi
    change _ * d.y (f (W * q.pr)) i * d.z (q.inc * Z) i = 0
    by_cases hI : i ∈ I
    · have h0 := disjoint_left.mp (hz (q.inc * Z) (fun j => q.mem (Z.col j))) (hsub hI)
      rw [not_not.mp (mt mem_active.mpr h0),mul_zero]
    · rw [hk i (by simpa using hi) hI,mul_zero,zero_mul]

lemma generic_sum {F : Type} [Field F] [CharP F 2] {τ : Fin v → F}
    (hg : Expansion.Generic τ) (u : Vec (Fin (v+1)))
    (e : f2Hom F (u 0) + ∑ l, τ l * f2Hom F (u l.succ) = 0) : u = 0 := by
  obtain ⟨δ,hδ⟩ := hg
  have he (l : Fin v) : f2Hom F (u l.succ) = 0 := by
    have h := congrArg (δ l) e
    simpa [MovingSkew.Char2Der.leibniz,hδ,
      show ∀ a, δ l (f2Hom F a) = 0 from fun _ => (δ l).map_f2Cast _] using h
  funext k
  apply (f2Hom_eq_zero_iff F).mp
  cases k using Fin.cases with
  | zero => simpa [he] using e
  | succ l => exact he l

lemma column_test {S : Submodule K (Mat (v+1) b)} (hv : 0 < v)
    (hd : finrank K S + 1 = (v+1)*b) (j : Fin b) :
    ∃ u : Vec (Fin (v+1)), u ≠ 0 ∧ oneCol j u ∈ S := by
  let T := S.mkQ.comp (oneCol (a := v+1) j)
  have H := T.finrank_range_add_finrank_ker
  have h := S.finrank_quotient_add_finrank
  have h' := T.range.finrank_le
  rw [dim_mat] at h
  rw [finrank_pi,Fintype.card_fin] at H
  obtain ⟨u,hu,hu'⟩ := exists_mem_ne_zero_of_ne_bot (show T.ker ≠ ⊥ from
    mt Submodule.finrank_eq_zero.mpr (by omega))
  exact ⟨u,hu',(Submodule.Quotient.mk_eq_zero S).mp (LinearMap.mem_ker.mp hu)⟩

namespace Chart
variable {F : Type} [Field F] [CharP F 2] {τ : Fin v → F}
    {d : Scheme n (v+1) b r} {S : Submodule K (Mat (v+1) b)}

lemma evaluate (h : d.On S) {j : Fin b} {u : Vec (Fin (v+1))} (hu : oneCol j u ∈ S)
    (Y : Mat b n) (i : Fin n) :
    dotE (liftVec F (d.x (oneCol j u))) (A d τ i * liftVec F (d.y Y)) =
      (f2Hom F (u 0) + ∑ l, τ l * f2Hom F (u l.succ)) * f2Hom F (Y j i) := by
  have he (l : Fin (v+1)) :
      dotE (liftVec F (d.x (oneCol j u))) (Z F d l i * liftVec F (d.y Y)) =
        f2Hom F (u l) * f2Hom F (Y j i) := by
    have H := h _ hu Y (Matrix.single i l 1)
    rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at H
    have h' : (oneCol j u * Y) l i = u l * Y j i := by
      simp [oneCol,Matrix.mul_apply,ite_mul]
    rw [h'] at H
    simpa [dotE,liftVec,Z,mul_assoc,mul_comm,mul_left_comm] using congrArg (f2Hom F) H.symm
  rw [A,add_mul,sum_mul,dotE_add_right,Expansion.pair_sum,add_mul,sum_mul]
  simp_rw [smul_mul_assoc,dotE_smul_right,he,mul_assoc]

lemma descend {y : Fin r → F} (hy : y ∈ N F d) (hy0 : y ≠ 0) :
    ∃ Y, d.y Y ≠ 0 ∧ ∀ i, y i = 0 → d.y Y i = 0 := by
  let : Algebra K F := (f2Hom F).toAlgebra
  obtain ⟨_,⟨Y,rfl⟩,hn,h⟩ := descent_nonzero (S := d.y.range) (L := F) (x := y) hy hy0
  exact ⟨Y,hn,h⟩

lemma binary_point (h : d.On S) (hg : Expansion.Generic τ) (hv : 0 < v)
    (hd : finrank K S + 1 = (v+1)*b) {Y : Mat b n} (hy : d.y Y ≠ 0)
    (i₀ : Fin n) (hr : ∀ i, ∃ c : F, ∀ k ∈ active (d.y Y), A d τ i k = c * A d τ i₀ k) :
    Point d := by
  have hY : Y ≠ 0 := fun e => hy (e ▸ map_zero d.y)
  obtain ⟨j,hj⟩ : ∃ j, Y j ≠ 0 := by
    by_contra! hh
    exact hY (Matrix.ext fun i k => congrFun (hh i) k)
  obtain ⟨u,hu,hu'⟩ := column_test hv hd j
  have h0 := mt (generic_sum hg u) hu
  have H (i : Fin n) : ∃ c : F, c * f2Hom F (Y j i₀) = f2Hom F (Y j i) ∧
      ∀ k ∈ active (d.y Y), A d τ i k = c * A d τ i₀ k := by
    obtain ⟨c,hc⟩ := hr i
    have he : A d τ i * liftVec F (d.y Y) = c • (A d τ i₀ * liftVec F (d.y Y)) := by
      funext k
      by_cases hk : d.y Y k = 0
      · simp [liftVec,hk]
      simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,hc k (mem_active.mpr hk),mul_assoc]
    have H := evaluate (τ := τ) h hu' Y i
    rw [he,dotE_smul_right,evaluate h hu',mul_left_comm] at H
    exact ⟨c,mul_left_cancel₀ h0 H,hc⟩
  have hz : Y j i₀ ≠ 0 := by
    intro hz
    apply hj
    funext l
    obtain ⟨s,hs,_⟩ := H l
    rw [hz,map_zero,mul_zero] at hs
    exact (f2Hom_eq_zero_iff F).mp hs.symm
  have H' (i : Fin n) (k : Fin r) (hk : k ∈ active (d.y Y)) :
      A d τ i k = f2Hom F (Y j i) * A d τ i₀ k := by
    obtain ⟨c,hc,h⟩ := H i
    rw [bit _ hz,map_one,mul_one] at hc
    exact hc ▸ h k hk
  refine ⟨Y,Y j,hY,hj,fun Z hZ => disjoint_left.mpr ?_⟩
  intro k hk hk'
  have eq (i : Fin n) (l : Fin (v+1)) :
      d.z (Matrix.single i l 1) k = Y j i * d.z (Matrix.single i₀ l 1) k := by
    have E := H' i k hk
    let w := fun l => d.z (Matrix.single i l 1) k - Y j i * d.z (Matrix.single i₀ l 1) k
    have hw : w = 0 := by
      apply generic_sum hg
      simp only [A,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Chart.Z,liftVec] at E
      simp only [w,map_sub,map_mul,mul_sub,sum_sub_distrib]
      simp only [mul_add,mul_sum] at E
      simp_rw [mul_left_comm (τ _) (f2Hom F (Y j i))]
      rw [← add_sub_add_comm]
      exact sub_eq_zero.mpr E
    exact sub_eq_zero.mp (congrFun hw l)
  apply mem_active.mp hk'
  rw [basis_sum Z,Fintype.sum_prod_type_right]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basisMat]
  conv_lhs => arg 2; ext l; arg 2; ext i; rw [eq]
  apply sum_eq_zero
  intro l _
  have hz := hZ l _ (mem_span_singleton_self _)
  rw [dotE_comm] at hz
  simp_rw [← mul_assoc,← sum_mul]
  exact (congrArg (· * d.z (Matrix.single i₀ l 1) k) hz).trans (zero_mul _)

theorem growth (h : d.On S) (hg : Expansion.Generic τ) (hv : 0 < v)
    (hd : finrank K S + 1 = (v+1)*b) (ha : Active d) (hp : ¬ Point d) :
    NoPoint (U d τ) (conductor (U d τ) (N F d)) := by
  intro x hx hn
  by_contra! hle
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  obtain ⟨i₀,hi₀⟩ : ∃ i, A d τ i k ≠ 0 := by
    by_contra! hz
    obtain ⟨δ,hδ⟩ := hg
    obtain ⟨u,hu,hu'⟩ := act d τ δ hδ ha k
    have hi : U d τ ≤ (LinearMap.proj k).ker :=
      span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hz i)
    exact hu' (hi hu)
  let w := A d τ i₀ * x
  have hw : w ≠ 0 := fun he => mul_ne_zero hi₀ (show x k ≠ 0 from hk) (congrFun he k)
  have he : F ∙ w = (U d τ).map (diagMul x) := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact (span_singleton_le_iff_mem _ _).mpr
        ⟨A d τ i₀,mem_rows _,show x * A d τ i₀ = w from mul_comm _ _⟩
    rwa [finrank_span_singleton hw]
  obtain ⟨Y,hy,hs⟩ := descend (hx _ (mem_rows i₀)) hw
  apply hp
  refine binary_point h hg hv hd hy i₀ fun i => ?_
  have hi : A d τ i * x ∈ F ∙ w := he.symm ▸
    (show A d τ i * x ∈ (U d τ).map (diagMul x) from ⟨_,mem_rows i,mul_comm _ _⟩)
  obtain ⟨c,hc⟩ := mem_span_singleton.mp hi
  refine ⟨c,fun l hl => ?_⟩
  have hxl : x l ≠ 0 := fun e => mem_active.mp hl (hs l (by simp [e]))
  apply mul_right_cancel₀ hxl
  rw [mul_assoc]
  exact congrFun hc.symm l
end Chart
end Sudriter.ProjectionMoments
