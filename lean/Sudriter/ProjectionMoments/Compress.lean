module
public import Sudriter.ProjectionMoments.Disjoint

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule Matrix
open scoped Classical

variable {a b n r x y : ℕ}

def ann (S : Submodule K (Mat a b)) : Submodule K (Vec (Fin a)) :=
  ⨅ X : S, X.valᵀ.mulVecLin.ker

def tr (S : Submodule K (Mat a b)) := S.map (transposeLinearEquiv _ _ K K).toLinearMap

def Concise (S : Submodule K (Mat a b)) := ann S = ⊥ ∧ ann (tr S) = ⊥

lemma mem_ann {S : Submodule K (Mat a b)} {u : Vec (Fin a)} :
    u ∈ ann S ↔ ∀ X ∈ S, Xᵀ *ᵥ u = 0 := by
  simp only [ann,Submodule.mem_iInf,LinearMap.mem_ker,mulVecLin_apply,Subtype.forall]

lemma mem_tr {S : Submodule K (Mat a b)} {X : Mat b a} : X ∈ tr S ↔ Xᵀ ∈ S := by
  constructor
  · rintro ⟨Y,hY,rfl⟩; exact hY
  · intro h; exact ⟨_,h,rfl⟩

@[simp] lemma tr_tr (S : Submodule K (Mat a b)) : tr (tr S) = S := by
  ext; rw [mem_tr,mem_tr,transpose_transpose]

lemma tr_dim (S : Submodule K (Mat a b)) : finrank K (tr S) = finrank K S :=
  (S.equivMapOfInjective _ (transposeLinearEquiv _ _ K K).injective).finrank_eq.symm

lemma Concise.flip {S : Submodule K (Mat a b)} (h : Concise S) : Concise (tr S) :=
  ⟨h.2, by rw [tr_tr]; exact h.1⟩

lemma mem_ann_tr {S : Submodule K (Mat a b)} {u : Vec (Fin b)} :
    u ∈ ann (tr S) ↔ ∀ X ∈ S, X *ᵥ u = 0 := by
  rw [mem_ann]
  exact ⟨fun h X hX => h Xᵀ (mem_tr.mpr hX),fun h X hX => h Xᵀ (mem_tr.mp hX)⟩

/-- A quotient coordinate frame and a section. -/
structure Frame (P : Submodule K (Vec (Fin a))) (x : ℕ) where
  q : Mat x a
  s : Mat a x
  qs : q * s = 1
  ker : q.mulVecLin.ker = P

theorem frame (P : Submodule K (Vec (Fin a))) (h : x + finrank K P = a) :
    Nonempty (Frame P x) := by
  have he := P.finrank_quotient_add_finrank
  rw [finrank_pi,Fintype.card_fin] at he
  let e := LinearEquiv.ofFinrankEq (R := K) (Vec (Fin a) ⧸ P) (Vec (Fin x))
    (by rw [finrank_pi,Fintype.card_fin]; omega)
  let f := e.toLinearMap.comp P.mkQ
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (e.surjective.comp P.mkQ_surjective))
  refine ⟨toLin'.symm f,toLin'.symm g,toLin'.injective ?_,?_⟩
  · rw [toLin'_mul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hg,toLin'_one]
  · change LinearMap.ker (toLin' (toLin'.symm f)) = P
    rw [LinearEquiv.apply_symm_apply,LinearMap.ker_comp,LinearEquiv.ker,
      Submodule.comap_bot,P.ker_mkQ]

lemma Frame.qs_vec {P : Submodule K (Vec (Fin a))} (p : Frame P x)
    (u : Vec (Fin x)) : p.q *ᵥ p.s *ᵥ u = u := by rw [mulVec_mulVec,p.qs,one_mulVec]

lemma Frame.residual {P : Submodule K (Vec (Fin a))} (p : Frame P x)
    (u : Vec (Fin a)) : u - p.s *ᵥ p.q *ᵥ u ∈ P := by
  apply p.ker.le
  rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,p.qs_vec,sub_self]

lemma Frame.fix {S : Submodule K (Mat a b)} (p : Frame (ann S) x) {X : Mat a b} (h : X ∈ S) :
    p.qᵀ * (p.sᵀ * X) = X := by
  apply transpose_injective
  rw [transpose_mul,transpose_mul,transpose_transpose,transpose_transpose]
  apply mulVec_injective
  funext u
  have H := mem_ann.mp (p.residual u) X h
  rw [mulVec_sub, sub_eq_zero] at H
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact H.symm

lemma Frame.fix_right {S : Submodule K (Mat a b)} (p : Frame (ann (tr S)) y)
    {X : Mat a b} (h : X ∈ S) : X * p.s * p.q = X := by
  apply transpose_injective
  rw [transpose_mul,transpose_mul]
  exact p.fix (mem_tr.mpr h)

def sandwich (L : Mat x a) (R : Mat b y) : Mat a b →ₗ[K] Mat x y :=
  (right x R).comp (left L b)

lemma sandwich_apply (L : Mat x a) (R : Mat b y) (X : Mat a b) :
    sandwich L R X = L * X * R := rfl

variable {S : Submodule K (Mat a b)} (p : Frame (ann S) x) (q : Frame (ann (tr S)) y)

def compressed := S.map (sandwich p.sᵀ q.s)

lemma restore {X : Mat a b} (h : X ∈ S) :
    sandwich p.qᵀ q.q (sandwich p.sᵀ q.s X) = X := by
  rw [sandwich_apply,sandwich_apply,← Matrix.mul_assoc,p.fix h,q.fix_right h]

lemma sandwich_rank (L : Mat x a) (R : Mat b y) (X : Mat a b) :
    (sandwich L R X).rank ≤ X.rank :=
  (Matrix.rank_mul_le_left (L * X) R).trans (Matrix.rank_mul_le_right L X)

lemma compressed_rank {X : Mat a b} (h : X ∈ S) : (sandwich p.sᵀ q.s X).rank = X.rank :=
  le_antisymm (sandwich_rank _ _ _) ((congrArg Matrix.rank (restore p q h)).symm.le.trans
    (sandwich_rank _ _ _))

lemma compressed_dim : finrank K (compressed p q) = finrank K S := by
  apply le_antisymm (finrank_map_le _ _)
  have he : S ≤ (compressed p q).map (sandwich p.qᵀ q.q) :=
    fun X h => ⟨_,⟨X,h,rfl⟩,restore p q h⟩
  exact (Submodule.finrank_mono he).trans (finrank_map_le _ _)

lemma compressed_population (j : ℕ) : population S j = population (compressed p q) j := by
  apply card_bij (fun X _ => sandwich p.sᵀ q.s X)
  · intro X h
    obtain ⟨hj,hS⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_rankSet.mpr ((compressed_rank p q hS).trans
      (mem_rankSet.mp hj)),⟨_,hS,rfl⟩⟩
  · intro X h Y h' e
    exact (restore p q (mem_filter.mp h).2).symm.trans
      ((congrArg _ e).trans (restore p q (mem_filter.mp h').2))
  · intro Y h
    obtain ⟨h, X,hX,rfl⟩ := mem_filter.mp h
    exact ⟨_,mem_filter.mpr ⟨mem_rankSet.mpr ((compressed_rank p q hX).symm.trans
      (mem_rankSet.mp h)),hX⟩,rfl⟩

lemma compressed_concise : Concise (compressed p q) := by
  constructor
  · apply eq_bot_iff.mpr
    intro u hu
    have H : p.s *ᵥ u ∈ ann S := by
      apply mem_ann.mpr
      intro X hX
      have he := mem_ann.mp hu _ (show sandwich p.sᵀ q.s X ∈ compressed p q from ⟨_,hX,rfl⟩)
      rw [sandwich_apply,transpose_mul,transpose_mul,transpose_transpose] at he
      have he' := congrArg (q.qᵀ *ᵥ ·) he
      rw [mulVec_zero,mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,← transpose_mul,← Matrix.mul_assoc,
        q.fix_right hX] at he'
      rwa [mulVec_mulVec]
    replace H := p.ker.ge H
    rw [LinearMap.mem_ker,mulVecLin_apply,p.qs_vec] at H
    exact H
  · apply eq_bot_iff.mpr
    intro u hu
    have H : q.s *ᵥ u ∈ ann (tr S) := by
      apply mem_ann_tr.mpr
      intro X hX
      have he := mem_ann_tr.mp hu _ (show sandwich p.sᵀ q.s X ∈ compressed p q from ⟨_,hX,rfl⟩)
      have he' := congrArg (p.qᵀ *ᵥ ·) he
      rw [sandwich_apply,mulVec_zero,mulVec_mulVec,← Matrix.mul_assoc,p.fix hX] at he'
      rwa [mulVec_mulVec]
    replace H := q.ker.ge H
    rw [LinearMap.mem_ker,mulVecLin_apply,q.qs_vec] at H
    exact H

theorem compress_realizes (h : Realizes n S r) : Realizes n (compressed p q) r := by
  obtain ⟨d,h⟩ := h
  refine ⟨⟨d.x.comp (sandwich p.qᵀ q.q), d.y.comp (left q.s n), d.z.comp (right n p.sᵀ)⟩,?_⟩
  rintro _ ⟨X,hX,rfl⟩ Y Z
  change (sandwich p.sᵀ q.s X * Y * Z).trace =
    ∑ i, d.x (sandwich p.qᵀ q.q (sandwich p.sᵀ q.s X)) i * d.y (q.s * Y) i * d.z (Z * p.sᵀ) i
  rw [restore p q hX,← h _ hX,sandwich_apply]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

end Sudriter.ProjectionMoments
