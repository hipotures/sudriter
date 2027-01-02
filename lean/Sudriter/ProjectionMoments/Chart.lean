module
public import Sudriter.ProjectionMoments.Profile

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors MovingSkew
open scoped Matrix Classical Pointwise

variable {F I : Type} [Field F] [Fintype I] {m : ℕ}

lemma choose_space (P : Submodule F (I → F)) (h : m ≤ finrank F P) :
    ∃ V ≤ P, finrank F V = m := by
  let e := P.subtype ∘ Module.finBasis F P ∘ Fin.castLE h
  have he : LinearIndependent F e :=
    ((Module.finBasis F P).linearIndependent.comp _ (Fin.castLE_injective h)).map' _ P.ker_subtype
  exact ⟨_,span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (Module.finBasis F P (Fin.castLE h i)).property),
    (finrank_span_eq_card he).trans (Fintype.card_fin _)⟩

variable [CharP F 2]

omit [Fintype I] in
lemma lift_stable (δ : Char2Der F) (R : Submodule K (Vec I)) {w : I → F} (h : w ∈ liftSpace F R) :
    δ.vec w ∈ liftSpace F R := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,_,rfl⟩ := h
    rw [show δ.vec (liftVec F x) = 0 from funext fun _ => δ.map_f2Cast _]
    exact zero_mem _
  | zero => rw [Char2Der.vec_zero]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [Char2Der.vec_add]; exact add_mem ha hb
  | smul a u hu h => rw [Char2Der.vec_smul]; exact add_mem (smul_mem _ _ hu) (smul_mem _ _ h)

namespace Chart
variable {n b v r : ℕ} [NeZero n] {S : Submodule K (Mat (v+1) b)}
  (d : Scheme n (v+1) b r)

def Active : Prop := ∀ j, ∃ i l, d.z (Matrix.single i l 1) j ≠ 0

/-- A zero first tuple contributes nothing. Move the zero to the other slot
so the moving first words cover every position. -/
theorem normalize (h : Realizes n S r) : ∃ d : Scheme n (v+1) b r, d.On S ∧ Active d := by
  obtain ⟨w,hw⟩ := h
  let P := fun j => ∃ i l, w.z (Matrix.single i l 1) j ≠ 0
  let x := LinearMap.pi fun j => if P j then (LinearMap.proj j).comp w.x else 0
  let z := LinearMap.pi fun j => if P j then (LinearMap.proj j).comp w.z else
    (show Mat n (v+1) →ₗ[K] K from
      { toFun := fun M => M 0 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })
  refine ⟨⟨x,w.y,z⟩,?_,?_⟩
  · intro X hX Y Z
    rw [hw X hX]
    apply sum_congr rfl
    intro j _
    by_cases hj : P j
    · simp [x,z,hj]
    · have h0 : ∀ i l, w.z (Matrix.single i l 1) j = 0 := by
        unfold P at hj; push Not at hj; exact hj
      have he : w.z Z j = 0 := by
        rw [basis_sum Z,map_sum]
        simp only [Finset.sum_apply,map_smul,Pi.smul_apply,basisMat,h0,smul_zero,sum_const_zero]
      simp [x,hj,he]
  · intro j
    by_cases hj : P j
    · obtain ⟨i,l,he⟩ := hj
      exact ⟨i,l,by simp [z,show P j from ⟨i,l,he⟩,he]⟩
    · refine ⟨0,0,?_⟩
      simp [z,hj]
      change Matrix.single (0 : Fin n) (0 : Fin (v+1)) (1:K) 0 0 ≠ 0
      simp

def W (F : Type) [Field F] [CharP F 2] (d : Scheme n (v+1) b r) (j : Fin b) (i : Fin n) :=
  liftVec F (d.y (Matrix.single j i 1))

def Z (F : Type) [Field F] [CharP F 2] (d : Scheme n (v+1) b r) (l : Fin (v+1)) (i : Fin n) :=
  liftVec F (d.z (Matrix.single i l 1))

def X (F : Type) [Field F] [CharP F 2] (d : Scheme n (v+1) b r) (l : Fin (v+1)) (j : Fin b) :=
  liftVec F (d.x (Matrix.single l j 1))

def N (F : Type) [Field F] [CharP F 2] (d : Scheme n (v+1) b r) := liftSpace F d.y.range
def Tests (F : Type) [Field F] [CharP F 2] (d : Scheme n (v+1) b r)
    (S : Submodule K (Mat (v+1) b)) := liftSpace F (S.map d.x)

variable (τ : Fin v → F)

def A (i : Fin n) := Z F d 0 i + ∑ l, τ l • Z F d l.succ i
def U := span F (Set.range (A d τ))

def rawEntry (F : Type) [Field F] [CharP F 2] (d : Scheme n (v+1) b r)
    (l : Fin (v+1)) (j : Fin b) := pairing (W F d j 0 * Z F d l 0)

def topRow := rowMap fun j => W F d j 0 * A d τ 0

def B (l : Fin v) (j : Fin b) := X F d l.succ j + τ l • X F d 0 j

omit [NeZero n] in
lemma single_eval (h : d.On S) {M : Mat (v+1) b} (hm : M ∈ S)
    (l : Fin (v+1)) (j : Fin b) (i p : Fin n) :
    dotE (W F d j p) (Z F d l i * liftVec F (d.x M)) =
      if p = i then f2Hom F (M l j) else 0 := by
  have he := h M hm (Matrix.single j p 1) (Matrix.single i l 1)
  have he' : (M * Matrix.single j p (1:K) * Matrix.single i l (1:K)).trace =
      if p = i then M l j else 0 := by
    rw [Matrix.mul_assoc]
    by_cases e : p = i
    · rw [e,Matrix.single_mul_single_same,Matrix.trace_mul_single]
      simp
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ e]; simp [e]
  rw [he'] at he
  have H := congrArg (f2Hom F) he.symm
  simpa [dotE,W,Z,liftVec,mul_comm,mul_left_comm,mul_assoc,apply_ite] using H

lemma raw_rule (h : d.On S) {w : Fin r → F} (hw : w ∈ Tests F d S)
    (l : Fin (v+1)) (j : Fin b) (i p : Fin n) :
    dotE (W F d j p) (Z F d l i * w) = if p = i then rawEntry F d l j w else 0 := by
  induction hw using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨_,⟨M,hm,rfl⟩,rfl⟩ := hw
    change _ = if p = i then dotE (W F d j 0 * Z F d l 0) _ else _
    rw [← dot_move',single_eval d h hm,single_eval d h hm,ite_eq_left rfl]
  | zero => simp [dotE_zero_right]
  | add x y _ _ hx hy =>
    rw [mul_add,dotE_add_right,hx,hy,map_add]
    split <;> simp
  | smul c x _ hx =>
    rw [mul_smul_comm,dotE_smul_right,hx,map_smul,smul_eq_mul]
    split <;> simp

lemma reconstruct (h : d.On S) {w : Fin r → F} (hw : w ∈ Tests F d S) :
    ∑ l, ∑ j, rawEntry F d l j w • X F d l j = w := by
  induction hw using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨_,⟨M,hm,rfl⟩,rfl⟩ := hw
    have e (l j) : rawEntry F d l j (liftVec F (d.x M)) = f2Hom F (M l j) := by
      change dotE (W F d j 0 * Z F d l 0) _ = _
      rw [← dot_move',single_eval d h hm,ite_eq_left rfl]
    have eq := congrArg d.x (basis_sum M)
    rw [Fintype.sum_prod_type,map_sum] at eq
    funext i
    simp only [e,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,X,liftVec]
    conv_rhs => rw [eq]
    simp only [map_sum,map_smul,Finset.sum_apply,basisMat,Pi.smul_apply,smul_eq_mul,map_mul]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,add_smul,sum_add_distrib,hx,hy]
  | smul c x _ hx => simp only [map_smul,smul_assoc,← Finset.smul_sum,hx]

lemma top_eq (w : Fin r → F) (j : Fin b) :
    topRow d τ w j = rawEntry F d 0 j w + ∑ l, τ l * rawEntry F d l.succ j w := by
  simp only [topRow,rowMap_apply,A,mul_add,mul_sum,mul_smul_comm,dotE_add_left,
    Expansion.pair_sum',dotE_smul_left,rawEntry,show ∀ x : Fin r → F, ⇑(pairing x) = dotE x
      from fun _ => rfl]

lemma last_rows (h : d.On S) {w : Fin r → F} (hw : w ∈ Tests F d S)
    (ht : w ∈ (topRow d τ).ker) :
    ∑ l, ∑ j, rawEntry F d l.succ j w • B d τ l j = w := by
  have he (j) : ∑ l, τ l * rawEntry F d l.succ j w = rawEntry F d 0 j w := by
    have H := congrFun (LinearMap.mem_ker.mp ht) j
    rw [top_eq] at H
    exact (eq_neg_of_add_eq_zero_right H).trans (CharTwo.neg_eq _)
  have hh := reconstruct d h hw
  rw [Fin.sum_univ_succ] at hh
  simp only [B,smul_add,sum_add_distrib,smul_smul]
  rw [add_comm,sum_comm]
  refine Eq.trans ?_ hh
  congr 1
  apply sum_congr rfl
  intro j _
  simp_rw [mul_comm _ (τ _),← Finset.sum_smul,he]

omit [NeZero n] in
lemma memW (j : Fin b) (i : Fin n) : W F d j i ∈ N F d :=
  subset_span ⟨_,⟨_,rfl⟩,rfl⟩

lemma vanish (h : d.On S) {w : Fin r → F} (hw : w ∈ Tests F d S)
    (ht : w ∈ (topRow d τ).ker) (i : Fin n) (j : Fin b) (p : Fin n) :
    dotE (W F d j p) (A d τ i * w) = 0 := by
  rw [A,add_mul,sum_mul,dotE_add_right,Expansion.pair_sum]
  simp_rw [smul_mul_assoc,dotE_smul_right,raw_rule d h hw]
  by_cases e : p = i
  · have H := congrFun (LinearMap.mem_ker.mp ht) j
    rw [top_eq] at H
    simpa only [e,↓reduceIte,Pi.zero_apply] using H
  simp [e]

lemma inside (h : d.On S) {V : Submodule F (Fin r → F)} (hv : V ≤ Tests F d S ⊓ (topRow d τ).ker) :
    U d τ * V ≤ orthE (N F d) := by
  apply Submodule.mul_le.mpr
  intro u hu w hw
  have H (i : Fin n) : A d τ i * w ∈ orthE (N F d) := by
    intro z hz
    rw [dotE_comm]
    suffices he : N F d ≤ (pairing (A d τ i*w)).ker from he hz
    apply span_le.mpr
    rintro _ ⟨_,⟨M,rfl⟩,rfl⟩
    change dotE (A d τ i * w) (liftVec F (d.y M)) = 0
    rw [dotE_comm]
    have he : liftVec F (d.y M) =
        ∑ p : Out b n, f2Hom F (M p.1 p.2) • W F d p.1 p.2 := by
      conv_lhs => rw [basis_sum M]
      funext k
      simp only [map_sum,map_smul,W,liftVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        map_mul,basisMat]
    rw [he,Expansion.pair_sum']
    exact sum_eq_zero fun p _ => by
      rw [dotE_smul_left,vanish d τ h (hv hw).1 (hv hw).2,mul_zero]
  rw [mul_comm]
  exact (show U d τ ≤ (orthE (N F d)).comap (diagMul w) by
    apply span_le.mpr; rintro _ ⟨i,rfl⟩; rw [SetLike.mem_coe,mem_comap,diagMul_apply,mul_comm]
    exact H i) hu

variable (δ : Fin v → Char2Der F)
    (hδ : ∀ l k, δ l (τ k) = if l = k then 1 else 0)

omit [NeZero n] in
include hδ in
lemma diff (l : Fin v) (i : Fin n) : (δ l).vec (A d τ i) = Z F d l.succ i := by
  have hx : ∀ k, (δ l).vec (Z F d k i) = 0 := fun k => funext fun _ => (δ l).map_f2Cast _
  rw [A,Char2Der.vec_add,hx,zero_add,Char2Der.vec_sum]
  simp [Char2Der.vec_smul,hx,hδ,ite_smul]

omit [NeZero n] in
include hδ in
lemma act (hd : Active d) (k : Fin r) : ∃ u ∈ U d τ, u k ≠ 0 := by
  by_contra! h
  have he (l : Fin v) (i : Fin n) : Z F d l.succ i k = 0 := by
    rw [← diff d τ δ hδ,Char2Der.vec_apply,h _ (mem_rows i),Char2Der.map_zero]
  obtain ⟨i,l,hl⟩ := hd k
  apply hl
  apply (f2Hom_eq_zero_iff F).mp
  change Z F d l i k = 0
  cases l using Fin.cases with
  | succ l => exact he l i
  | zero =>
    have H := h _ (show A d τ i ∈ U d τ from mem_rows _)
    simpa [A,Finset.sum_apply,he] using H

def read (k : Fin r) : (Fin v → Fin r → F) →ₗ[F] (Fin r → F) :=
  ∑ l, ∑ i, ∑ j, ((pairing (W F d j i)).comp (LinearMap.proj l)).smulRight
    (A d τ i k • B d τ l j)

omit [NeZero n] in
lemma kill (k : Fin r) (w : Fin v → Fin r → F) (hw : ∀ l, w l ∈ orthE (N F d)) :
    read d τ k w = 0 := by
  simp only [read,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,show ∀ x : Fin r → F, ⇑(pairing x) = dotE x from fun _ => rfl,
    fun l j i => hw l _ (memW d j i),zero_smul,sum_const_zero]

lemma extract (h : d.On S) {w : Fin r → F} (hw : w ∈ Tests F d S)
    (ht : w ∈ (topRow d τ).ker) (k : Fin r) (p : Fin n) :
    read d τ k (fun l => Z F d l.succ p * w) = A d τ p k • w := by
  simp only [read,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,show ∀ x : Fin r → F, ⇑(pairing x) = dotE x from fun _ => rfl,
    raw_rule d h hw,ite_smul,zero_smul]
  refine Eq.trans ?_ (congrArg (A d τ p k • ·) (last_rows d τ h hw ht))
  simp only [Finset.smul_sum]
  apply sum_congr rfl
  intro l _
  rw [sum_eq_single p]
  · simp [smul_comm (A d τ p k)]
  · intro i _ hi; simp [hi]
  · simp

include hδ in
theorem make (h : d.On S) (hd : Active d) {V : Submodule F (Fin r → F)}
    (hv : V ≤ Tests F d S ⊓ (topRow d τ).ker) : Nonempty (Jet v (U d τ) V (N F d)) := by
  refine ⟨δ,read d τ,act d τ δ hδ hd,inside d τ h hv,
    fun l _ hw => lift_stable (δ l) _ hw,kill d τ,?_⟩
  intro k u hu w hw
  induction hu using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨i,rfl⟩ := hu
    simp_rw [diff d τ δ hδ]
    exact extract d τ h (hv hw).1 (hv hw).2 k i
  | zero => simp only [Char2Der.vec_zero,zero_mul,Pi.zero_apply,zero_smul]; exact map_zero _
  | add x y _ _ hx hy =>
    simp only [Char2Der.vec_add,add_mul,← Pi.add_def,map_add,hx,hy,Pi.add_apply,add_smul]
  | smul c a ha ha' =>
    have hz : read d τ k (fun l => δ l c • (a*w)) = 0 :=
      kill d τ k _ (fun l => smul_mem _ _ (inside d τ h hv (mul_mem_mul ha hw)))
    simp only [Char2Der.vec_smul,add_mul,smul_mul_assoc,← Pi.add_def,map_add,
      hz,zero_add,← Pi.smul_def,map_smul,ha',Pi.smul_apply,smul_assoc]

lemma dimU (h : d.On S) {w : Fin r → F} (hw : w ∈ Tests F d S)
    (ht : w ∈ (topRow d τ).ker) (hne : w ≠ 0) (hg : Expansion.Generic τ) :
    finrank F (U d τ) = n := by
  obtain ⟨δ,hδ⟩ := hg
  have hi : LinearIndependent F (A d τ) := by
    rw [Fintype.linearIndependent_iff]
    intro c he i
    have H (l : Fin v) : ∑ j, c j • (Z F d l.succ j * w) ∈ orthE (N F d) := by
      have hd := congrArg (δ l).vec he
      simp only [Char2Der.vec_sum,Char2Der.vec_smul,diff d τ δ hδ,sum_add_distrib,
        Char2Der.vec_zero] at hd
      rw [show (∑ j, c j • (Z F d l.succ j * w)) =
        (∑ j, c j • Z F d l.succ j)*w by simp [sum_mul],
        eq_neg_of_add_eq_zero_right hd,neg_mul]
      apply neg_mem
      rw [sum_mul]
      apply Submodule.sum_mem
      intro j _
      rw [smul_mul_assoc]
      exact smul_mem _ _ (inside d τ h (V := Tests F d S ⊓ (topRow d τ).ker) le_rfl
        (mul_mem_mul (mem_rows j) (show w ∈ Tests F d S ⊓ (topRow d τ).ker from ⟨hw,ht⟩)))
    have e (l : Fin v) (j : Fin b) := H l _ (memW d j i)
    simp only [Expansion.pair_sum,dotE_smul_right,raw_rule d h hw] at e
    by_contra hc
    apply hne
    refine (last_rows d τ h hw ht).symm.trans ?_
    apply sum_eq_zero
    intro l _
    apply sum_eq_zero
    intro j _
    have E : c i * rawEntry F d l.succ j w = 0 := by simpa [mul_ite] using e l j
    rw [(mul_eq_zero.mp E).resolve_left hc,zero_smul]
  rw [U,finrank_span_eq_card hi,Fintype.card_fin]

end Chart
end Sudriter.ProjectionMoments
