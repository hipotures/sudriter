module
public import Sudriter.ProjectionMoments.Generic

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors
open scoped Matrix Classical Pointwise

namespace Star
open Filter Gluing
variable {F I : Type} [Field F] [Fintype I] {U V N : Submodule F (I → F)}
    {v n m : ℕ} {a b : I → F}

variable {A M X Y : Submodule F (I → F)}

lemma extend_plane (hu : finrank F U = 4) (ha : A ≤ U) (hd : finrank F A = 2) :
    ∃ b ∈ U, ∃ c ∈ U, U = A ⊔ F ∙ b ⊔ F ∙ c := by
  obtain ⟨b,hb,hb'⟩ := IsConcreteLE.exists_of_lt
    (lt_of_le_of_ne ha (by intro h;rw [h] at hd;omega))
  have hi := sup_le ha ((span_singleton_le_iff_mem _ _).mpr hb)
  obtain ⟨c,hc,hc'⟩ := IsConcreteLE.exists_of_lt
    (lt_of_le_of_ne hi (by intro h;have := finrank_sup_span_singleton hb';rw [h] at this;omega))
  refine ⟨_,hb,_,hc,(Submodule.eq_of_le_of_finrank_le
    (sup_le hi ((span_singleton_le_iff_mem _ _).mpr hc)) ?_).symm⟩
  rw [finrank_sup_span_singleton hc',finrank_sup_span_singleton hb'];omega

omit [Fintype I] in
lemma cross_image {b c : I → F} (h : U = A ⊔ F ∙ b ⊔ F ∙ c) :
    A*X ⊔ (X.prod X).map ((diagMul c).coprod (diagMul b)) = U*X := by
  rw [h,Submodule.sup_mul,Submodule.sup_mul,singleton_mul,singleton_mul,sup_assoc]
  congr 1
  apply le_antisymm
  · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact add_mem (mem_sup_right ⟨_,hx,rfl⟩) (mem_sup_left ⟨_,hy,rfl⟩)
  · rintro _ hw
    obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩ := mem_sup.mp hw
    exact ⟨(y,x),⟨hy,hx⟩,add_comm _ _⟩

/-- Two remaining displacements. The map (x,y) ↦ cx + by vanishes
modulo AX on M × M and on all pairs (bw,cw) with w ∈ Y. -/
lemma cross_bound [CharP F 2] (hu : finrank F U = 4) (ha : A ≤ U) (hd : finrank F A = 2)
    (hy : U*Y ≤ X) (hY : A*Y ≤ M) (hm : M ≤ X) (hM : U*M ≤ A*X) :
    finrank F ↥(U*X) + 2*finrank F M + finrank F Y ≤
      finrank F ↥(A*X) + 2*finrank F X + finrank F ↥(Y ⊓ conductor U M) := by
  obtain ⟨b,hb,c,hc,h⟩ := extend_plane hu ha hd
  let L := (diagMul c).coprod (diagMul b)
  let W := (X.prod X) ⊓ ((A*X).mkQ.comp L).ker
  let T := (diagMul b).prod (diagMul c)
  have he (P : Submodule F (I → F)) : finrank F (P.prod P) = 2*finrank F P := by
    rw [(P.prodEquiv P).finrank_eq,finrank_prod,two_mul]
  have hi : M.prod M ≤ W := by
    refine le_inf (prod_mono hm hm) ?_
    intro z hz
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (add_mem (hM (mul_mem_mul hc hz.1)) (hM (mul_mem_mul hb hz.2)))
  have ht : Y.map T ≤ W := by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨⟨hy (mul_mem_mul hb hw),hy (mul_mem_mul hc hw)⟩,?_⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change c*(b*w) + b*(c*w) ∈ A*X
    rw [mul_left_comm,show b*(c*w) + b*(c*w) = 0 from funext fun _ => CharTwo.add_self_eq_zero _]
    exact zero_mem _
  have hin : Y ⊓ ((M.prod M).mkQ.comp T).ker ≤ Y ⊓ conductor U M := by
    intro w hw
    have H : T w ∈ M.prod M := (Submodule.Quotient.mk_eq_zero _).mp hw.2
    refine ⟨hw.1,fun u hu => ?_⟩
    rw [h] at hu
    obtain ⟨_,hx,_,hz,rfl⟩ := mem_sup.mp hu
    obtain ⟨_,hx',_,hy',rfl⟩ := mem_sup.mp hx
    obtain ⟨e,rfl⟩ := mem_span_singleton.mp hz
    obtain ⟨f,rfl⟩ := mem_span_singleton.mp hy'
    rw [add_mul,add_mul,smul_mul_assoc,smul_mul_assoc]
    exact M.add_mem (M.add_mem (hY (mul_mem_mul hx' hw.1)) (M.smul_mem _ H.1)) (M.smul_mem _ H.2)
  have H := map_dim (X.prod X) ((A*X).mkQ.comp L)
  rw [Submodule.map_comp,he] at H
  have H' := mod_dim (A*X) ((X.prod X).map L)
  rw [show A*X ⊔ (X.prod X).map L = U*X from cross_image h] at H'
  have H₁ := map_dim Y ((M.prod M).mkQ.comp T)
  rw [Submodule.map_comp] at H₁
  have H₂ := map_dim W (M.prod M).mkQ
  rw [ker_mkQ,inf_eq_right.mpr hi,he] at H₂
  have H₃ := Submodule.finrank_mono (map_mono (f := (M.prod M).mkQ) ht)
  have H₄ := Submodule.finrank_mono hin
  change _ + finrank F W = _ at H
  omega

lemma residual_bound (hu : finrank F U = 4) (ha : A ≤ U) (hd : finrank F A = 2)
    (hY : A*Y ≤ M) :
    finrank F ↥(U*Y) + 2*finrank F ↥(Y ⊓ conductor U M) ≤ finrank F M + 2*finrank F Y := by
  obtain ⟨b,hb,c,hc,h⟩ := extend_plane hu ha hd
  have bound (z : I → F) (hz : z ∈ U) :
      finrank F ((piece z Y).map M.mkQ) + finrank F ↥(Y ⊓ conductor U M) ≤ finrank F Y := by
    rw [piece,← Submodule.map_comp]
    have hi : Y ⊓ conductor U M ≤ Y ⊓ (M.mkQ.comp (diagMul z)).ker :=
      fun _ hx => ⟨hx.1,(Submodule.Quotient.mk_eq_zero _).mpr (hx.2 z hz)⟩
    exact (Nat.add_le_add_left (Submodule.finrank_mono hi) _).trans_eq (map_dim _ _)
  have hi : (U*Y).map M.mkQ ≤ (piece b Y).map M.mkQ ⊔ (piece c Y).map M.mkQ := by
    rw [h,Submodule.sup_mul,Submodule.sup_mul,singleton_mul,singleton_mul,
      Submodule.map_sup,Submodule.map_sup]
    have hz : (A*Y).map M.mkQ = ⊥ := by
      exact eq_bot_iff.mpr (by rintro _ ⟨x,hx,rfl⟩;exact (Submodule.Quotient.mk_eq_zero M).mpr (hY hx))
    rw [hz,bot_sup_eq];exact le_rfl
  have H := (Submodule.finrank_mono hi).trans (dims_sup _ _)
  have H' := mod_dim M (U*Y)
  have := Submodule.finrank_mono (show U*Y ≤ M ⊔ U*Y from le_sup_right)
  have := bound b hb
  have := bound c hc
  omega

end Star
end Sudriter.ProjectionMoments
