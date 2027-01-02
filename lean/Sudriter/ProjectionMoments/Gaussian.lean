module
public import Sudriter.ProjectionMoments.Basic
public import Sudriter.ProjectionMoments.GaussianDefs

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Submodule Finset
open scoped Classical

variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

lemma image_dim [FiniteDimensional K V] (P : Submodule K V) (f : V →ₗ[K] W) :
    finrank K (P.map f) + finrank K ↥(P ⊓ f.ker) = finrank K P := by
  have h := (f.comp P.subtype).finrank_range_add_finrank_ker
  rwa [LinearMap.range_comp, range_subtype, LinearMap.ker_comp,
    ← finrank_map_subtype_eq, map_comap_subtype] at h

variable [Fintype V]

lemma binary_card (V : Type) [AddCommGroup V] [Module K V] [Fintype V] :
    Fintype.card V = 2 ^ finrank K V := by
  rw [Module.card_eq_pow_finrank (K := K)]
  simp [K]

def planes (V : Type) [AddCommGroup V] [Module K V] [Fintype V] (i : ℕ) :=
  univ.filter fun P : Submodule K V => finrank K P = i

@[simp] lemma mem_planes {P : Submodule K V} {i : ℕ} : P ∈ planes V i ↔ finrank K P = i := by
  simp [planes]

def lists (V : Type) [AddCommGroup V] [Module K V] [Fintype V] (i : ℕ) :=
  univ.filter fun x : Fin i → V => LinearIndependent K x

lemma lists_card (i : ℕ) (h : i ≤ finrank K V) :
    (lists V i).card = listsCount (finrank K V) i := by
  have e := card_linearIndependent (K := K) (V := V) h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at e
  unfold lists listsCount
  rw [e, ← Fin.prod_univ_eq_prod_range]
  simp [K]

lemma lists_fiber {i : ℕ} (P : Submodule K V) (hP : finrank K P = i) :
    ((lists V i).filter fun x => span K (Set.range x) = P).card = listsCount i i := by
  have eq := lists_card (V := P) i hP.ge
  rw [hP] at eq
  refine Eq.trans ?_ eq
  symm
  apply card_bij (fun x _ => P.subtype ∘ x)
  · intro x hx
    have H := (mem_filter.mp hx).2.map' P.subtype P.ker_subtype
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,H⟩,
      Submodule.eq_of_le_of_finrank_le (span_le.mpr ?_) ?_⟩
    · rintro _ ⟨j,rfl⟩
      exact (x j).property
    · rw [finrank_span_eq_card H,Fintype.card_fin,hP]
  · exact fun _ _ _ _ eq => funext fun i => Subtype.ext (congrFun eq i)
  · intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    let x : Fin i → P := fun j => ⟨y j, by rw [← e]; exact subset_span ⟨j,rfl⟩⟩
    exact ⟨x,mem_filter.mpr ⟨mem_univ _, LinearIndependent.of_comp P.subtype
      (show LinearIndependent K (P.subtype ∘ x) from (mem_filter.mp hy).2)⟩,rfl⟩

theorem planes_card (V : Type) [AddCommGroup V] [Module K V] [Fintype V] (i : ℕ) :
    (planes V i).card = gaussian (finrank K V) i := by
  unfold gaussian
  by_cases hi : i ≤ finrank K V
  · have H : Set.MapsTo (fun x => span K (Set.range x)) (lists V i : Set (Fin i → V))
        (planes V i : Set (Submodule K V)) := by
      intro x hx
      exact mem_planes.mpr ((finrank_span_eq_card (mem_filter.mp hx).2).trans (Fintype.card_fin _))
    have e := card_eq_sum_card_fiberwise H
    rw [lists_card i hi, sum_congr rfl (fun P hP => lists_fiber P (mem_planes.mp hP)),
      sum_const, smul_eq_mul] at e
    rw [e,Nat.mul_div_cancel]
    apply prod_pos
    intro l hl
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (mem_range.mp hl))
  · have z : planes V i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro P h
      exact hi ((mem_planes.mp h).symm.le.trans P.finrank_le)
    have e : listsCount (finrank K V) i = 0 :=
      prod_eq_zero (mem_range.mpr (not_le.mp hi)) (by simp)
    rw [z,e,card_empty,Nat.zero_div]

theorem below_card (P : Submodule K V) (i : ℕ) :
    ((planes V i).filter (· ≤ P)).card = gaussian (finrank K P) i := by
  rw [← planes_card]
  symm
  apply card_bij (fun Q _ => Q.map P.subtype)
  · intro Q hQ
    exact mem_filter.mpr ⟨mem_planes.mpr ((finrank_map_subtype_eq P Q).trans
      (mem_planes.mp hQ)), by rintro _ ⟨x,_,rfl⟩; exact x.property⟩
  · exact fun _ _ _ _ e => map_injective_of_injective P.subtype_injective e
  · intro Q hQ
    obtain ⟨hQ,h⟩ := mem_filter.mp hQ
    exact ⟨_,mem_planes.mpr ((comapSubtypeEquivOfLe h).finrank_eq.trans (mem_planes.mp hQ)),
      (map_comap_subtype P Q).trans (inf_eq_right.mpr h)⟩

theorem above_card (P : Submodule K V) (i : ℕ) :
    ((planes V i).filter (P ≤ ·)).card =
    if finrank K P ≤ i then gaussian (finrank K V - finrank K P) (i - finrank K P) else 0 := by
  by_cases hi : finrank K P ≤ i
  · have hdim := P.finrank_quotient_add_finrank
    rw [ite_eq_left hi, show finrank K V - finrank K P = finrank K (V ⧸ P) by omega, ← planes_card]
    have hmap (Q : Submodule K V) (h : P ≤ Q) :
        finrank K (Q.map P.mkQ) + finrank K P = finrank K Q := by
      have H := image_dim Q P.mkQ
      rwa [P.ker_mkQ, inf_eq_right.mpr h] at H
    apply card_bij (fun Q _ => Q.map P.mkQ)
    · intro Q hQ
      obtain ⟨hQ,h⟩ := mem_filter.mp hQ
      exact mem_planes.mpr (by rw [← mem_planes.mp hQ, ← hmap _ h, Nat.add_sub_cancel])
    · intro Q hQ R hR e
      have := congrArg (Submodule.comap P.mkQ) e
      rwa [comap_map_mkQ, comap_map_mkQ, sup_eq_right.mpr (mem_filter.mp hQ).2,
        sup_eq_right.mpr (mem_filter.mp hR).2] at this
    · intro Q hQ
      have h : P ≤ Q.comap P.mkQ := by
        intro x hx
        rw [mem_comap, show P.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero P).mpr hx]
        exact zero_mem _
      have e := map_comap_eq_of_surjective P.mkQ_surjective Q
      have he := hmap _ h
      rw [e,mem_planes.mp hQ] at he
      exact ⟨_,mem_filter.mpr ⟨mem_planes.mpr (by omega),h⟩,e⟩
  · rw [ite_eq_right hi,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro Q hQ
    obtain ⟨hQ,h⟩ := mem_filter.mp hQ
    exact hi ((Submodule.finrank_mono h).trans_eq (mem_planes.mp hQ))

end Sudriter.ProjectionMoments
