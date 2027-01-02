module
public import Sudriter.ProjectionMoments.Profile

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors
open scoped Matrix Classical Pointwise

namespace Gluing
open MovingSkew
variable {F I : Type} [Field F] [Fintype I] {U V N : Submodule F (I → F)}
    {v n m : ℕ} {a b : I → F}

def piece (a : I → F) (V : Submodule F (I → F)) := V.map (diagMul a)
def joint (a b : I → F) (V : Submodule F (I → F)) := piece a V ⊔ piece b V

omit [Fintype I] in
lemma joint_eq : joint a b V = (F ∙ a ⊔ F ∙ b)*V := by
  rw [Submodule.sup_mul,singleton_mul,singleton_mul]; rfl

lemma piece_dim (reg : Regular U V) (ha : a ∈ U) (hne : a ≠ 0) :
    finrank F (piece a V) = finrank F V :=
  map_inj _ _ fun _ hx e => (reg _ ha _ hx e).resolve_left hne

/-- On a finite set a subspace invariant by a diagonal operator is
invariant by any function of it. -/
lemma invariant {W : Submodule F (I → F)} {x : I → F}
    (h : ∀ w ∈ W, x*w ∈ W) (f : F → F) (w : I → F) (hw : w ∈ W) : (f ∘ x)*w ∈ W := by
  suffices H : ∀ s : Finset F, ∀ w ∈ W, (∀ i, w i ≠ 0 → x i ∈ s) → (f ∘ x)*w ∈ W from
    H (univ.image x) w hw (fun i _ => mem_image_of_mem x (mem_univ i))
  intro s
  induction s using Finset.induction_on generalizing f with
  | empty =>
    intro y _ h0
    have he : y = 0 := by
      funext i; by_contra hn
      exact notMem_empty _ (h0 i hn)
    rw [he,mul_zero]; exact W.zero_mem
  | @insert c s _ ih =>
    intro y hy hs
    let g := fun t => (f t - f c) / (t - c)
    have hz : x*y-c • y ∈ W := W.sub_mem (h _ hy) (W.smul_mem c hy)
    have he : (f ∘ x)*y = (g ∘ x)*(x*y-c • y) + f c • y := by
      funext i
      by_cases hi : x i = c
      · simp [hi]
      simp only [Function.comp_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
        smul_eq_mul,g,← sub_mul,← mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr hi)]
      ring
    rw [he]
    refine W.add_mem (ih g _ hz ?_) (W.smul_mem _ hy)
    intro i hi
    have hn : y i ≠ 0 := fun h => hi (by simp [h])
    exact (mem_insert.mp (hs i hn)).resolve_left fun he => hi (by simp [he])

def mask (a : I → F) := fun i => if a i = 0 then (0 : F) else 1

/-- If the joint space has a nonzero word invisible on the overlap,
the two projected images agree there. -/
lemma overlap (reg : Regular U V) (ha : a ∈ U) (hb : b ∈ U)
    (ha0 : a ≠ 0) (hb0 : b ∉ F ∙ a)
    (hd : finrank F (joint a b V) = finrank F V + 1)
    {w : I → F} (hw : w ∈ joint a b V) (hw0 : w ≠ 0)
    (hz : ∀ i, a i ≠ 0 → b i ≠ 0 → w i = 0) :
    let T := diagMul (mask a * mask b)
    (joint a b V).map T = (piece a V).map T := by
  intro T
  have ht := map_dim (joint a b V) T
  have hk : 0 < finrank F ↥(joint a b V ⊓ T.ker) := by
    apply Nat.pos_of_ne_zero
    intro he
    have h : w ∈ joint a b V ⊓ T.ker := by
      refine ⟨hw,LinearMap.mem_ker.mpr ?_⟩
      funext i
      by_cases e : a i = 0
      · simp [T,diagMul_apply,mask,e]
      by_cases e' : b i = 0
      · simp [T,diagMul_apply,mask,e']
      simp [T,diagMul_apply,hz i e e']
    rw [Submodule.finrank_eq_zero.mp he,mem_bot] at h
    exact hw0 h
  let S := V ⊓ T.ker
  have hm := map_dim (piece a V) T
  have he : S.map (diagMul a) = piece a V ⊓ T.ker := by
    apply le_antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy.1,rfl⟩,LinearMap.mem_ker.mpr (by
        change T (a*y) = 0
        rw [show T (a*y) = a * T y from mul_left_comm _ _ _,show T y = 0 from hy.2,mul_zero])⟩
    · rintro _ ⟨⟨y,hy,rfl⟩,hy'⟩
      refine ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
      funext i
      by_cases hi : a i = 0
      · simp [T,diagMul_apply,mask,hi]
      have h := congrFun (LinearMap.mem_ker.mp hy') i
      change T (a*y) i = 0 at h
      rw [show T (a*y) = a*T y from mul_left_comm _ _ _] at h
      exact (mul_eq_zero.mp h).resolve_left hi
  rw [← he,piece_dim reg ha ha0,map_inj S _ (fun _ hy e => (reg _ ha _ hy.1 e).resolve_left ha0)] at hm
  symm
  apply Submodule.eq_of_le_of_finrank_le (map_mono (show piece a V ≤ joint a b V from le_sup_left))
  by_cases hs : finrank F S = 0
  · omega
  let A := F ∙ a ⊔ F ∙ b
  have hA : A ≤ U := sup_le ((span_singleton_le_iff_mem _ _).mpr ha)
    ((span_singleton_le_iff_mem _ _).mpr hb)
  have he' : finrank F A = 2 := by
    rw [show A = _ from rfl,finrank_sup_span_singleton hb0,finrank_span_singleton ha0]
  have hi : A*S ≤ joint a b V ⊓ T.ker := by
    rw [joint_eq]
    apply Submodule.mul_le.mpr
    intro u hu y hy
    refine ⟨mul_mem_mul hu hy.1,LinearMap.mem_ker.mpr ?_⟩
    rw [show T (u*y) = u*T y from mul_left_comm _ _ _,show T y = 0 from hy.2,mul_zero]
  have rg : Regular A S := fun _ h _ h' => reg _ (hA h) _ h'.1
  have H := elementaryGrowth rg (by omega) (by omega)
  have := Submodule.finrank_mono hi
  omega

omit [Fintype I] in
lemma fixed {x : I → F} (h : x ∈ piece a V ⊓ piece b V) :
    diagMul (mask a * mask b) x = x := by
  obtain ⟨⟨u,_,hu⟩,⟨w,_,hw⟩⟩ := h
  funext i
  by_cases e : a i = 0
  · simp [← hu,diagMul_apply,e]
  by_cases e' : b i = 0
  · simp [← hw,diagMul_apply,e']
  simp [mask,diagMul_apply,e,e']

lemma preserved (hv : (joint a b V).map (diagMul (mask a * mask b)) =
    (piece a V).map (diagMul (mask a * mask b))) (f : F → F) {x : I → F}
    (hx : x ∈ piece a V ⊓ piece b V) :
    (f ∘ (b/a)) * x ∈ (piece a V).map (diagMul (mask a * mask b)) := by
  refine invariant (x := b/a) (W := (piece a V).map (diagMul (mask a * mask b))) ?_ f x ⟨x,hx.1,fixed hx⟩
  rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
  rw [← hv]
  refine ⟨b*w,mem_sup_right ⟨w,hw,rfl⟩,?_⟩
  funext i
  by_cases h : a i = 0
  · simp [diagMul_apply,mask,h]
  simp only [diagMul_apply,Pi.mul_apply,Pi.div_apply]
  field_simp

variable [CharP F 2]

lemma log_rule (δ : Char2Der F) {a b u w : F} (h : a*u = b*w) :
    δ (b/a) / (b/a) * (a*u) = δ b * w - δ a * u := by
  by_cases ha : a = 0
  · rw [ha,zero_mul] at h
    rcases mul_eq_zero.mp h.symm with rfl|rfl <;> simp [ha]
  by_cases hb : b = 0
  · rw [hb,zero_mul] at h
    simp [hb,(mul_eq_zero.mp h).resolve_left ha]
  have e := δ.leibniz (b/a) a
  rw [div_mul_cancel₀ _ ha] at e
  have E : δ (b/a) / (b/a) = δ b / b - δ a / a := by
    rw [e]; field_simp; ring
  rw [E,sub_mul,h,← mul_assoc,div_mul_cancel₀ _ hb,← h,← mul_assoc,div_mul_cancel₀ _ ha]

theorem separate (J : Jet v U V N) (hm : v < finrank F V - 1)
    (ha : a ∈ U) (hb : b ∈ U) {i : I} (hai : a i ≠ 0) (hbi : b i = 0)
    (hb0 : b ≠ 0) (hd : finrank F (joint a b V) = finrank F V+1)
    {w : I → F} (hw : w ∈ joint a b V)
    (hz : ∀ i, a i ≠ 0 → b i ≠ 0 → w i = 0) : w = 0 := by
  by_contra hw0
  have ha0 : a ≠ 0 := fun e => hai (congrFun e i)
  have hba : b ∉ F ∙ a := by
    intro h
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp h
    exact hb0 (by rw [(mul_eq_zero.mp hbi).resolve_right hai,zero_smul])
  have eq := overlap J.regular ha hb ha0 hba hd hw hw0 hz
  let T := diagMul (mask a * mask b)
  let P := joint a b V
  let D := piece a V ⊓ piece b V
  let Q := ((piece a V).map T).map P.mkQ
  have hD : finrank F D + 1 = finrank F V := by
    have H := finrank_sup_add_finrank_inf_eq (piece a V) (piece b V)
    rw [piece_dim J.regular ha ha0,piece_dim J.regular hb hb0] at H
    unfold D
    unfold joint at hd
    omega
  have hQ : finrank F Q ≤ 1 := by
    have hi : D ≤ (piece a V).map T ⊓ P.mkQ.ker := by
      intro x hx
      exact ⟨⟨_,hx.1,fixed hx⟩,LinearMap.mem_ker.mpr
        ((Submodule.Quotient.mk_eq_zero P).mpr (mem_sup_left hx.1))⟩
    have H := map_dim ((piece a V).map T) P.mkQ
    have H' := Submodule.finrank_mono hi
    have H'' := finrank_map_le T (piece a V)
    rw [piece_dim J.regular ha ha0] at H''
    unfold Q
    omega
  let F₀ := fun l : Fin v => (fun t => J.δ l t / t) ∘ (b/a)
  let L : D →ₗ[F] (Fin v → Q) := LinearMap.pi fun l =>
    LinearMap.codRestrict Q ((P.mkQ.comp (diagMul (F₀ l))).comp D.subtype) (fun x =>
      ⟨_,preserved eq _ x.property,rfl⟩)
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨⟨u,hu,eu⟩,⟨y,hy,ey⟩⟩ := x.property
    have hk (l : Fin v) : F₀ l * x.val ∈ P :=
      (Submodule.Quotient.mk_eq_zero P).mp (congrArg Subtype.val (congrFun hx l))
    have hj : P ≤ orthE N := by
      unfold P;rw [joint_eq]
      exact (grow_le (sup_le ((span_singleton_le_iff_mem _ _).mpr ha)
        ((span_singleton_le_iff_mem _ _).mpr hb))).trans J.inside
    have H := J.kill i _ fun l => hj (hk l)
    have H' : (fun l => F₀ l * x.val) =
        (fun l => (J.δ l).vec b * y) - (fun l => (J.δ l).vec a * u) := by
      funext l j
      rw [← eu]
      exact log_rule (J.δ l) (congrFun (eu.trans ey.symm) j :
        a j * u j = b j * y j)
    rw [H',map_sub,J.recover i b hb y hy,J.recover i a ha u hu,hbi,zero_smul,
      zero_sub,neg_eq_zero] at H
    apply Subtype.ext
    rw [← eu,(smul_eq_zero.mp H).resolve_left hai,map_zero];rfl
  have H := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at H
  have := H.trans (Nat.mul_le_mul_left v hQ)
  omega
end Gluing
end Sudriter.ProjectionMoments
