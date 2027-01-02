module
public import Sudriter.ProjectionMoments.Line

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors
open scoped Matrix Classical Pointwise

namespace Pressure
open Expansion
variable {F : Type} [Field F] [CharP F 2] {v n : ℕ}
    (d : Expansion v n n) (τ : Fin v → F) [NeZero n]

omit [NeZero n] in
lemma right_in (l : Fin v) (x : Fin n → F) : right d τ l x ∈ d.V τ := by
  rw [right,Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun _ _ => smul_mem _ _ (d.memB τ _ _)

lemma right_independent {k : ℕ} {Y : Fin k → Fin n → F} (h : LinearIndependent F Y) :
    LinearIndependent F (fun p : Fin v × Fin k => right d τ p.1 (Y p.2)) := by
  rw [Fintype.linearIndependent_iff]
  rintro c he ⟨l,j⟩
  apply Fintype.linearIndependent_iff.mp h (fun i => c (l,i)) _ j
  have H := congrArg (Expansion.coeff F d 0 l) he
  have hp (s : Fin v) (x : Fin n → F) :
      Expansion.coeff F d 0 l (right d τ s x) = if l = s then x else 0 := by
    funext a
    by_cases h : l = s <;>
      simp [right,Fintype.linearCombination_apply,Finset.sum_apply,coeff_B,h,Pi.single_apply]
  simp [Fintype.sum_prod_type_right,hp] at H
  exact H

/-- Pair a matrix with a row and a column. -/
def entry (w : d.Pos → F) (u y : Fin n → F) :=
  ∑ i, u i * dotE (d.mat τ w i) y

lemma symmetric {w y : d.Pos → F} (hw : w ∈ d.E τ) (hy : y ∈ d.Z τ)
    (l : Fin v) (u a : Fin n → F) :
    entry d τ w u (d.evalB τ l y a) = entry d τ w a (d.evalB τ l y u) := by
  unfold entry
  conv_lhs =>
    arg 2; ext i
    rw [evalB,d.symm_eval τ hw hy]
  simp only [dotE,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [evalB,α,Fintype.linearCombination_apply,sum_mul,smul_mul_assoc,map_sum,
    map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma annihilate {S : Submodule F (d.Pos → F)} (hS : S ≤ d.Z τ)
    {w : d.Pos → F} (hw : w ∈ d.E τ) {M : Matrix (Fin n) (Fin n) F}
    (hm : M ∈ pencilSpace d τ S) {u : Fin n → F} (hu : u ∈ M.mulVecLin.ker)
    {y : Fin n → F} (hy : y ∈ M.mulVecLin.range) : entry d τ w u y = 0 := by
  obtain ⟨a,rfl⟩ := hy
  have H : entry d τ w u (M *ᵥ a) = entry d τ w a (M *ᵥ u) := by
    clear hu
    induction hm using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨⟨l,x⟩,rfl⟩ := h
      rw [member_apply,member_apply]
      exact symmetric d τ hw (hS x.property) l u a
    | zero => simp [entry,dotE_zero_right]
    | add _ _ _ _ hx hy =>
      unfold entry at *
      simp only [Matrix.add_mulVec,dotE_add_right,mul_add,sum_add_distrib,hx,hy]
    | smul _ _ _ hx =>
      unfold entry at *
      simp only [Matrix.smul_mulVec,dotE_smul_right]
      simp_rw [mul_left_comm (u _) _ (dotE _ _),mul_left_comm (a _) _ (dotE _ _),
        ← mul_sum,hx]
  rw [Matrix.mulVecLin_apply,H,show M *ᵥ u = 0 from hu]
  simp [entry,dotE_zero_right]

theorem singular_cost {S : Submodule F (d.Pos → F)} (hS : S ≤ d.Z τ)
    (reg : Regular (d.U τ) (d.V τ)) (hv : 0 < v)
    {M : Matrix (Fin n) (Fin n) F} (hm : M ∈ pencilSpace d τ S)
    (hm0 : M ≠ 0) (hlt : M.rank < n) :
    n+v-2 + v*finrank F (d.E τ) ≤ finrank F (d.P τ) := by
  let R := M.mulVecLin.range
  let K₀ := M.mulVecLin.ker
  let X := K₀.subtype ∘ Module.finBasis F K₀
  let Y := R.subtype ∘ Module.finBasis F R
  let A := span F (Set.range (d.α τ ∘ X))
  let C := span F (Set.range fun z : Fin v × Fin (finrank F R) => right d τ z.1 (Y z.2))
  have h0 : projE d τ X Y = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨w,hw,rfl⟩
    rw [mem_bot]
    funext ⟨i,j⟩
    have H := annihilate d τ hS hw hm (u := X i) (Module.finBasis F K₀ i).property
      (y := Y j) (Module.finBasis F R j).property
    simp only [LinearMap.comp_apply,slice,LinearMap.pi_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,Pi.zero_apply]
    simp only [entry,dotE,mul_sum,mat,Matrix.of_apply] at H
    simpa only [mul_assoc,mul_comm (Y j _)] using H
  have ha : finrank F A = finrank F K₀ := by
    have hx : LinearIndependent F X :=
      (Module.finBasis F K₀).linearIndependent.map' _ K₀.ker_subtype
    exact (finrank_span_eq_card (hx.map' _ (LinearMap.ker_eq_bot.mpr (d.α_inj τ)))).trans
      (Fintype.card_fin _)
  have hc : finrank F C = v*M.rank := by
    have hy : LinearIndependent F Y :=
      (Module.finBasis F R).linearIndependent.map' _ R.ker_subtype
    rw [show C = _ from rfl,finrank_span_eq_card (right_independent d τ hy),
      Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    rfl
  have hA : A ≤ d.U τ := by
    rw [← α_range]
    exact span_le.mpr (by rintro _ ⟨i,rfl⟩;exact ⟨_,rfl⟩)
  have hC : C ≤ d.V τ := span_le.mpr (by rintro _ ⟨z,rfl⟩;exact right_in d τ _ _)
  have hr : Regular A C := fun a hx c hy => reg _ (hA hx) _ (hC hy)
  have hk : M.rank + finrank F K₀ = n := by
    have H := M.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_pi,Fintype.card_fin] at H
    exact H
  have hm' : 0 < M.rank := by
    by_contra! h
    have H := Nat.eq_zero_of_le_zero h
    rw [Matrix.rank_eq_finrank_span_cols,Submodule.finrank_eq_zero] at H
    exact hm0 (Matrix.ext fun i j => congrFun
      (show M.col j = 0 from (show M.col j ∈ span F (Set.range M.col) from mem_rows j) |>
        (fun h => H ▸ h : _ → M.col j ∈ (⊥ : Submodule F _))) i)
  have hg := elementaryGrowth hr (by omega) (by rw [hc];exact Nat.mul_pos hv hm')
  rw [ha,hc] at hg
  have H := projection d τ X Y
  dsimp only at H
  rw [h0,finrank_bot,mul_zero,add_zero] at H
  have H' : finrank F ↥(A * C) + v*finrank F (d.E τ) ≤ finrank F (d.P τ) := H.2
  have he : v + M.rank ≤ v*M.rank + 1 := by nlinarith
  omega

theorem closed_cost [IsAlgClosed F] {S : Submodule F (d.Pos → F)} (hS : S ≤ d.Z τ)
    (reg : Regular (d.U τ) S) (hr : Regular (d.U τ) (d.V τ)) (hv : 0 < v)
    (hz : 2 ≤ finrank F S) (act : ∃ L ∈ d.U τ, ∀ k, L k ≠ 0) :
    n+v-2 + v*finrank F (d.E τ) ≤ finrank F (d.P τ) ∨
    finrank F S ≤ v ∧ n * (finrank F S*n + v + 1 - finrank F S) ≤ d.s.card := by
  obtain ⟨y,hy,hy'⟩ := exists_mem_ne_zero_of_ne_bot (show S ≠ ⊥ from
    mt Submodule.finrank_eq_zero.mpr (by omega))
  obtain ⟨l,u,h⟩ : ∃ l u, d.evalB τ l y u ≠ 0 := by
    by_contra! h
    exact hy' (congrArg Subtype.val (detect d τ hS reg ⟨y,hy⟩ h))
  let M := member d τ l y
  have hm : M ∈ pencilSpace d τ S := subset_span ⟨(l,⟨y,hy⟩),rfl⟩
  have hm0 : M ≠ 0 := fun he => h (by rw [← member_apply,show member d τ l y = 0 from he,
    Matrix.zero_mulVec])
  by_cases hlt : M.rank < n
  · exact Or.inl (singular_cost d τ hS hr hv hm hm0 hlt)
  by_cases hd : 1 < finrank F (pencilSpace d τ S)
  · obtain ⟨N,hN,hn,hs⟩ := pencil hd hm hm0 (le_of_not_gt hlt)
    exact Or.inl (singular_cost d τ hS hr hv hN hn hs)
  have he : F ∙ M = pencilSpace d τ S :=
    Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hm)
      (by rw [finrank_span_singleton hm0];omega)
  exact Or.inr (line_cost d τ hS reg (le_of_not_gt hlt) he.ge act)

end Pressure

lemma ext_dim {F I : Type} [Field F] [Fintype I] (L : Type) [Field L] [Algebra F L]
    (S : Submodule F (I → F)) : finrank L (extSpace L S) = finrank F S := by
  let X := S.subtype ∘ Module.finBasis F S
  have he : span F (Set.range X) = S := by
    rw [show Set.range X = S.subtype '' Set.range (Module.finBasis F S) from
      Set.range_comp _ _,← map_span,Module.Basis.span_eq,Submodule.map_top,range_subtype]
  apply le_antisymm _ (extDim L S)
  conv_lhs => rw [← he,ext_span (y := up L ∘ X) (fun _ => rfl)]
  exact (span_card _).trans_eq (Fintype.card_fin _)

namespace Pressure
open Expansion
variable {F : Type} [Field F] [CharP F 2] {v n t : ℕ} (d : Expansion v n t) (τ : Fin v → F)

lemma ext_P (L : Type) [Field L] [CharP L 2] [Algebra F L] :
    finrank L (d.P (up L τ)) = finrank F (d.P τ) := by
  have H (p) : up L (d.productRows τ p) = d.productRows (up L τ) p := by
    funext h
    simp [up,productRows,A,B,X,Y,Finset.sum_apply,up_bit,Algebra.smul_def]
  rw [P,P,rows_dim,rows_dim,← ext_span H,ext_dim]

theorem singular (d : Expansion v n n) [NeZero n] (hg : Generic τ)
    (hv : 0 < v) (hz : 2 ≤ finrank F (d.Z τ)) {r : ℕ} (hr : d.s.card ≤ r)
    {x : d.Pos → F} (hx : x ∈ d.U τ) (hx' : ∀ i, x i ≠ 0)
    (guard : v < finrank F (d.Z τ) ∨ r < n * (finrank F (d.Z τ)*n + v + 1 - finrank F (d.Z τ))) :
    n+v-2 ≤ finrank F (d.P τ) - v*finrank F (d.E τ) := by
  let L := AlgebraicClosure F
  have hU : up L x ∈ d.U (up L τ) := by rw [← extU]; exact up_mem L hx
  have hU' : ∀ k, up L x k ≠ 0 := fun k => (map_ne_zero (algebraMap F L)).mpr (hx' k)
  have he := ext_dim L (d.Z τ)
  have hV : Regular (d.U (up L τ)) (d.V (up L τ)) := by
    rw [← extU,← extV]
    exact support_descent (d.regularUV τ hg)
  rcases closed_cost d (up L τ) (d.extZ τ L) (d.extRegular τ L hg) hV hv
      (by rw [he];exact hz) ⟨_,hU,hU'⟩ with H|H
  · have H' := Nat.mul_le_mul_left v ((extDim L (d.E τ)).trans (Submodule.finrank_mono (d.extE τ L)))
    rw [ext_P] at H
    exact Nat.le_sub_of_add_le ((Nat.add_le_add_left H' _).trans H)
  · rw [he] at H
    omega
end Pressure
end Sudriter.ProjectionMoments
