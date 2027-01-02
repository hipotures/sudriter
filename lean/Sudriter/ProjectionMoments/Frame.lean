module
public import Sudriter.ProjectionMoments.Overlap

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors
open scoped Matrix Classical Pointwise

namespace Gluing
open MovingSkew
variable {F I : Type} [Field F] [Fintype I] {U V N : Submodule F (I → F)}
    {v n m : ℕ} {a b : I → F}

open MovingSkew.ActiveCtx
variable [Infinite F] [CharP F 2]

def Upper (U V : Submodule F (I → F)) (n : ℕ) :=
  ∀ L ∈ U, (∀ i, L i ≠ 0) → ∀ u ∈ U, finrank F (joint L u V) ≤ finrank F V + (n-1)

variable {g : Fin n → I} (sur : ∀ y : Fin n → F, ∃ w ∈ V, ∀ i, w (g i) = y i)
    (J : Jet v U V N) (upper : Upper U V n) (hn : 0 < n)

include sur J upper hn

lemma basis (hu : finrank F U = n) : IsEvalBasis U g := by
  obtain ⟨L,hL,hne⟩ := genericWord U
  have hl := fun i => hne i (J.act i)
  have he : Function.Injective (evalAt U g) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hz
    by_contra h
    let P := joint L u.val V
    have hc := full_eval sur hl (P := P) le_sup_left
    have hi : piece u.val V ≤ P ⊓ (LinearMap.funLeft F F g).ker := by
      refine le_inf le_sup_right ?_
      rintro _ ⟨w,_,rfl⟩
      apply LinearMap.mem_ker.mpr
      funext i
      exact show u.val (g i) * w (g i) = 0 by rw [show u.val (g i) = 0 from congrFun hz i,zero_mul]
    have H := Submodule.finrank_mono hi
    rw [piece_dim J.regular u.property (fun e => h (Subtype.ext e))] at H
    have H' : finrank F P ≤ finrank F V+(n-1) := upper L hL hl u u.property
    omega
  exact ⟨he,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hu,finrank_pi,Fintype.card_fin])).mp he⟩

lemma solve (h : IsEvalBasis U g) (i : Fin n) (w : I → F) (hw : w ∈ V)
    (hz : ∀ j, j ≠ i → w (g j) = 0) (u : I → F) (hu : u ∈ U) :
    u*w ∈ piece (dualVec h i).val V := by
  let a := (dualVec h i).val
  have ha := (dualVec h i).property
  have ea (j) : a (g j) = if j = i then 1 else 0 := dualVec_apply h _ _
  let Y := piece a V
  let T := LinearMap.funLeft F F g
  let D := (Y.comap (diagMul w)).comap U.subtype
  have ht : D = ⊤ := by
    apply MovingSkew.subspace_eq_top_of_avoiding_subspaces univ
      (fun i => ((LinearMap.proj i).comp U.subtype).ker)
    · intro l _ he
      obtain ⟨x,hx,hx'⟩ := J.act l
      exact hx' (LinearMap.mem_ker.mp (show (⟨x,hx⟩ : U) ∈
        ((LinearMap.proj l).comp U.subtype).ker by rw [he];trivial))
    intro L hL
    have hl : ∀ i, L.val i ≠ 0 := fun i => hL i (mem_univ i)
    let P := joint L.val a V
    have hi : Y.map T ≤ F ∙ (Pi.single i (1 : F) : Fin n → F) := by
      rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
      apply mem_span_singleton.mpr
      refine ⟨x (g i),?_⟩
      funext j
      change x (g i) * (Pi.single i (1 : F) : Fin n → F) j = a (g j) * x (g j)
      by_cases hj : j = i <;> simp [ea,hj]
    have hc : P ⊓ T.ker ≤ Y := by
      have hd := full_eval sur hl (P := P) le_sup_left
      have hi' := (Submodule.finrank_mono hi).trans (lineDim _)
      have hh := map_dim Y T
      rw [show finrank F Y = _ from piece_dim J.regular ha (dualVec_ne_zero h i)] at hh
      have hp : finrank F P ≤ finrank F V+(n-1) := upper _ L.property hl a ha
      have he : Y ⊓ T.ker = P ⊓ T.ker := Submodule.eq_of_le_of_finrank_le
        (inf_le_inf_right T.ker (show Y ≤ P from le_sup_right)) (by
          change n + finrank F ↥(P ⊓ T.ker) = _ at hd
          omega)
      rw [← he];exact inf_le_left
    have hw' : a*w ∈ Y := ⟨w,hw,rfl⟩
    have hsub : L.val*w - L.val (g i) • (a*w) ∈ P ⊓ T.ker := by
      refine ⟨P.sub_mem (mem_sup_left ⟨w,hw,rfl⟩)
        (mem_sup_right (Y.smul_mem _ hw')),LinearMap.mem_ker.mpr ?_⟩
      funext j
      by_cases hj : j = i
      · simp [T,hj,ea]
      simp [T,hz j hj]
    change w * L.val ∈ Y
    rw [mul_comm,← sub_add_cancel (L.val*w) (L.val (g i) • (a*w))]
    exact Y.add_mem (hc hsub) (Y.smul_mem _ hw')
  rw [mul_comm]
  exact (show (⟨u,hu⟩ : U) ∈ D by rw [ht];trivial)

lemma pair_dim (hu : finrank F U = n) (hm : n < finrank F V ∨ (n = 3 ∧ finrank F V = 3 ∧ finrank F ↥(U*V) < 6))
    (h : IsEvalBasis U g) (i j : Fin n) (hne : i ≠ j) :
    finrank F (joint (dualVec h i).val (dualVec h j).val V) = finrank F V + 1 := by
  let T := LinearMap.funLeft F F g
  let S := V ⊓ T.ker
  have hs : finrank F S + n = finrank F V := by
    have he : V.map T = ⊤ := by
      apply top_unique
      intro y _
      obtain ⟨x,hx,he⟩ := sur y
      exact ⟨x,hx,funext he⟩
    have H := map_dim V T
    rw [he,finrank_top,finrank_pi,Fintype.card_fin,add_comm] at H
    exact H
  have hi (k : Fin n) : U*S ≤ piece (dualVec h k).val V :=
    Submodule.mul_le.mpr fun _ hy x hx => solve sur J upper hn h k x hx.1
      (fun l _ => congrFun (LinearMap.mem_ker.mp hx.2) l) _ hy
  have hb : finrank F V ≤ finrank F ↥(piece (dualVec h i).val V ⊓ piece (dualVec h j).val V) + 1 := by
    rcases hm with hm|⟨rfl,hv,hd⟩
    · have he := elementaryGrowth (show Regular U S from fun _ hx _ hy => J.regular _ hx _ hy.1)
        (by omega) (by omega)
      have := Submodule.finrank_mono (le_inf (hi i) (hi j))
      omega
    obtain ⟨k,hk,hk'⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> decide
    let P := joint (dualVec h i).val (dualVec h j).val V
    have hl : P < U*V := by
      refine lt_of_le_not_ge (sup_le (piece_le (dualVec h i).property V)
        (piece_le (dualVec h j).property V)) ?_
      intro he
      obtain ⟨w,hw,h1⟩ := sur 1
      obtain ⟨_,⟨x,_,rfl⟩,_,⟨y,_,rfl⟩,eq⟩ :=
        mem_sup.mp (he (mul_mem_mul (dualVec h k).property hw))
      have := congrFun eq (g k)
      simp [diagMul_apply,dualVec_apply,hk,hk',h1] at this
    have := Submodule.finrank_lt_finrank_of_lt hl
    have hh := finrank_sup_add_finrank_inf_eq (piece (dualVec h i).val V) (piece (dualVec h j).val V)
    rw [piece_dim J.regular (dualVec h i).property (dualVec_ne_zero h i),
      piece_dim J.regular (dualVec h j).property (dualVec_ne_zero h j)] at hh
    unfold P joint at this
    omega
  have hd := finrank_sup_add_finrank_inf_eq (piece (dualVec h i).val V) (piece (dualVec h j).val V)
  have hdim (k : Fin n) := piece_dim J.regular (dualVec h k).property (dualVec_ne_zero h k)
  have hh : piece (dualVec h i).val V < joint (dualVec h i).val (dualVec h j).val V := by
    apply lt_of_le_not_ge le_sup_left
    intro hle
    obtain ⟨w,hw,h1⟩ := sur 1
    obtain ⟨y,_,hy⟩ := hle (mem_sup_right (show (dualVec h j).val*w ∈ piece _ V from ⟨w,hw,rfl⟩))
    have := congrFun hy (g j)
    simp [diagMul_apply,dualVec_apply,hne.symm,h1] at this
  have H := Submodule.finrank_lt_finrank_of_lt hh
  unfold joint at *
  rw [hdim,hdim] at hd
  rw [hdim] at H
  omega

lemma endpoint (hu : finrank F U = n) (hm : n < finrank F V ∨ (n = 3 ∧ finrank F V = 3 ∧ finrank F ↥(U*V) < 6))
    (h : IsEvalBasis U g) {i j : Fin n} (hne : i ≠ j) (l : I)
    (hi : (dualVec h i).val l = 0) (hj : (dualVec h j).val l ≠ 0)
    {w : I → F} (hw : w ∈ V) (hz : w (g j) = 0) : w l = 0 := by
  let a := (dualVec h i).val
  let b := (dualVec h j).val
  let P := joint a b V
  let T : (I → F) →ₗ[F] F := LinearMap.proj (g j)
  have he : piece a V = P ⊓ T.ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · refine le_inf le_sup_left ?_
      rintro _ ⟨y,_,rfl⟩
      change a (g j) * y (g j) = 0
      simp [a,dualVec_apply,hne.symm]
    have lt : P ⊓ T.ker < P := by
      apply lt_of_le_not_ge inf_le_left
      intro hle
      obtain ⟨x,hx,hx'⟩ := sur 1
      have hh : b*x ∈ P := mem_sup_right ⟨x,hx,rfl⟩
      have H : b (g j) * x (g j) = 0 := (hle hh).2
      simp [b,dualVec_apply,hx'] at H
    have H := Submodule.finrank_lt_finrank_of_lt lt
    have hP : finrank F P = finrank F V+1 := pair_dim sur J upper hn hu hm h i j hne
    rw [piece_dim J.regular (dualVec h i).property (dualVec_ne_zero h i)]
    omega
  have hw' : b*w ∈ piece a V := by
    rw [he]
    exact ⟨mem_sup_right ⟨w,hw,rfl⟩,show b (g j) * w (g j) = 0 by rw [hz,mul_zero]⟩
  obtain ⟨u,_,he⟩ := hw'
  have H : a l * u l = b l * w l := congrFun he l
  rw [show a l = 0 from hi,zero_mul] at H
  exact (mul_eq_zero.mp H.symm).resolve_left hj

lemma fit (hu : finrank F U = n) (hm : n < finrank F V ∨ (n = 3 ∧ finrank F V = 3 ∧ finrank F ↥(U*V) < 6)) (hv : v < finrank F V-1)
    (h : IsEvalBasis U g) (i : Fin n) (w : I → F) (hw : w ∈ V)
    (hz : ∀ j, j ≠ i → w (g j) = 0) :
    w ∈ (conductor U V).map (diagMul (dualVec h i).val) := by
  let a := fun j => (dualVec h j).val
  have ha (j) : a j ∈ U := (dualVec h j).property
  have ea (j k) : a j (g k) = if k = j then 1 else 0 := dualVec_apply h _ _
  choose y hy ey using fun j => (show ∃ x ∈ V, a i * x = a j * w from
    solve sur J upper hn h i w hw hz _ (ha j))
  have compat (j k) : a j * y k = a k * y j := by
    by_cases hj : j = i
    · subst j
      have e : y i = w := by
        apply sub_eq_zero.mp
        exact (J.regular _ (ha i) _ (V.sub_mem (hy i) hw)
          (by rw [mul_sub,ey,sub_self])).resolve_left (dualVec_ne_zero h i)
      rw [ey,e]
    by_cases hk : k = i
    · subst k
      have e : y i = w := by
        apply sub_eq_zero.mp
        exact (J.regular _ (ha i) _ (V.sub_mem (hy i) hw)
          (by rw [mul_sub,ey,sub_self])).resolve_left (dualVec_ne_zero h i)
      rw [ey,e]
    by_cases hne : j = k
    · rw [hne]
    apply sub_eq_zero.mp
    refine separate J hv (ha j) (ha k) (i := g j) (by simp [ea]) (by simp [ea,hne])
      (dualVec_ne_zero h k) (pair_dim sur J upper hn hu hm h j k hne)
      (sub_mem (mem_sup_left ⟨_,hy k,rfl⟩) (mem_sup_right ⟨_,hy j,rfl⟩)) ?_
    intro l hj' hk'
    by_cases hi : a i l = 0
    · have h0 (x) (hx : x ∈ V) : x l = 0 := by
        obtain ⟨b,hb,eb⟩ := sur (Pi.single j 1)
        have hb0 := endpoint sur J upper hn hu hm h (Ne.symm hk) l hi hk' hb (by simp [eb,Ne.symm hne])
        have he := endpoint sur J upper hn hu hm h (Ne.symm hj) l hi hj'
          (V.sub_mem hx (V.smul_mem (x (g j)) hb)) (by simp [eb])
        simpa [hb0] using he
      simp [h0 _ (hy j),h0 _ (hy k)]
    apply mul_left_cancel₀ hi
    have he : a i * (a j * y k - a k * y j) = 0 := by
      rw [mul_sub,mul_left_comm (a i),mul_left_comm (a i) (a k),ey,ey,
        mul_left_comm (a j),sub_self]
    rw [mul_zero]
    exact congrFun he l
  have act (l) : ∃ j, a j l ≠ 0 := by
    by_contra! h0
    obtain ⟨u,hu,hu'⟩ := J.act l
    have H : u = ∑ j, u (g j) • a j := dualVec_repr h ⟨u,hu⟩
    exact hu' (by simpa [Finset.sum_apply,h0] using congrFun H l)
  choose p hp using act
  let x := fun l => y (p l) l / a (p l) l
  have he (j) : a j * x = y j := by
    funext l
    simp only [x,Pi.mul_apply,← mul_div_assoc]
    rw [div_eq_iff (hp l),mul_comm (y j l)]
    exact congrFun (compat j (p l)) l
  refine ⟨x,?_,?_⟩
  · intro u hu
    have H : u = ∑ j, u (g j) • a j := dualVec_repr h ⟨u,hu⟩
    rw [H,sum_mul]
    exact V.sum_mem fun j _ => by rw [smul_mul_assoc,he];exact V.smul_mem _ (hy j)
  · change a i * x = w
    rw [he]
    exact sub_eq_zero.mp ((J.regular _ (ha i) _ (V.sub_mem (hy i) hw)
      (by rw [mul_sub,ey,sub_self])).resolve_left (dualVec_ne_zero h i))

omit sur hn in
theorem strict (hu : finrank F U = n) (hn' : 3 ≤ n)
    (hm : n < finrank F V) (hv : v < finrank F V-1) : False := by
  obtain _|n := n
  · omega
  obtain ⟨g,hg⟩ := SkewAugmentation.exists_surj_coords V (n+1) hm.le
  have he (y : Fin (n+1) → F) : ∃ w ∈ V, ∀ i, w (g i) = y i := by
    obtain ⟨w,hw⟩ := hg y
    exact ⟨_,w.property,congrFun hw⟩
  have h := basis he J upper (by omega) hu
  let T := LinearMap.funLeft F F (g ∘ Fin.succ)
  have hi : V ⊓ T.ker ≤ (conductor U V).map (diagMul (dualVec h 0).val) := by
    intro w hw
    refine fit he J upper (by omega) hu (Or.inl hm) hv h 0 w hw.1 ?_
    intro j hj
    cases j using Fin.cases with
    | zero => contradiction
    | succ k => exact congrFun (LinearMap.mem_ker.mp hw.2) k
  have H := (Submodule.finrank_mono hi).trans (finrank_map_le _ _)
  have H' := map_dim V T
  have hr := (V.map T).finrank_le
  rw [finrank_pi,Fintype.card_fin] at hr
  have hle : U * conductor U V ≤ V := Submodule.mul_le.mpr fun _ h _ hx => hx _ h
  have he' := (subspaceGrowth J.regularZ J.polar _ le_rfl).trans (Submodule.finrank_mono hle)
  rw [hu,G] at he'
  have hG : 2 ≤ finrank F (conductor U V) := by omega
  simp [show finrank F (conductor U V) ≠ 0 by omega,show finrank F (conductor U V) ≠ 1 by omega,show n ≠ 0 by omega] at he'
  omega
end Gluing
end Sudriter.ProjectionMoments

namespace Sudriter.ProjectionMoments
open Module Submodule OutputTransfer CoupledConductors
open scoped Matrix Classical Pointwise
variable {F I : Type} [Field F] [Fintype I] [Infinite F] [CharP F 2]
  {U V N : Submodule F (I → F)} {v n m : ℕ}

theorem three_square (J : Jet 1 U V N) (hu : finrank F U = 3) (hm : finrank F V = 3)
    (upper : Gluing.Upper U V 3) : 6 ≤ finrank F ↥(U*V) := by
  by_contra! h
  obtain ⟨g,hg⟩ := SkewAugmentation.exists_surj_coords V 3 hm.ge
  have he (y : Fin 3 → F) : ∃ w ∈ V, ∀ i, w (g i) = y i := by
    obtain ⟨w,hw⟩ := hg y
    exact ⟨_,w.property,congrFun hw⟩
  have H := Gluing.basis he J upper (by decide) hu
  obtain ⟨w,hw,hw'⟩ := he (Pi.single 0 1)
  obtain ⟨x,hx,hx'⟩ := Gluing.fit he J upper (by decide) hu (Or.inr ⟨rfl,hm,h⟩)
    (by omega) H 0 w hw (fun i hi => by simp [hw',hi])
  have hn : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx'
    have h' := hw' 0
    simp [← hx'] at h'
  have hg := J.quadrics (by omega) (Nat.pos_of_ne_zero (fun e =>
    hn (show x ∈ (⊥ : Submodule F _) from Submodule.finrank_eq_zero.mp e ▸ hx)))
  dsimp only at hg
  rw [hu] at hg
  have he : finrank F (conductor U V) ≠ 0 := fun e =>
    hn (show x ∈ (⊥ : Submodule F _) from Submodule.finrank_eq_zero.mp e ▸ hx)
  omega

def StrictRank (n m v ρ : ℕ) := n < m → v < m-1 → n ≤ ρ

theorem Jet.strong_pair (J : Jet v U V N) (hn : 3 ≤ n)
    (hu : finrank F U = n) (hm : finrank F V = m) :
    ∃ L ∈ U, (∀ i, L i ≠ 0) ∧ ∃ u ∈ U,
      m + min (n-1) m ≤ finrank F ↥((F ∙ L ⊔ F ∙ u)*V) ∧
        (∀ ρ, finrank F ↥((F ∙ L ⊔ F ∙ u)*V) = m+ρ → StrictRank n m v ρ) := by
  by_cases hh : n < m ∧ v < m-1
  · have H : ¬ Gluing.Upper U V n := fun h =>
      Gluing.strict J h hu hn (by omega) (by omega)
    unfold Gluing.Upper at H
    push Not at H
    obtain ⟨L,hL,hne,u,hu',he⟩ := H
    rw [Gluing.joint_eq] at he
    exact ⟨_,hL,hne,_,hu',by omega,fun ρ e _ _ => by omega⟩
  obtain ⟨L,hL,hne,u,hu',he⟩ := J.pair hn hu hm
  exact ⟨_,hL,hne,_,hu',he,fun _ _ h h' => (hh ⟨h,h'⟩).elim⟩
end Sudriter.ProjectionMoments
