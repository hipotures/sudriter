module
public import Sudriter.LowLoss
@[expose] public section
noncomputable section
namespace Sudriter
open Module Finset Submodule
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def confined (s : Positions) (p : ℕ → Product A B C) (V : Submodule K (Vec A)) (u : Positions) :=
  V ⊓ LinearMap.ker (restrictWords p (s \ u))

omit [Fintype B] [Fintype C] in
theorem confinedSpec (s : Positions) (p : ℕ → Product A B C) (V : Submodule K (Vec A))
    (u : Positions) (h : Vec A) : h ∈ confined s p V u ↔ h ∈ V ∧ active s p h ⊆ u := by
  constructor
  · rintro ⟨hv,hk⟩
    refine ⟨hv,?_⟩
    intro i hi
    by_contra no
    obtain ⟨hs,nz⟩ := mem_filter.mp hi
    exact nz (congrFun (LinearMap.mem_ker.mp hk) ⟨i,mem_sdiff.mpr ⟨hs,no⟩⟩)
  rintro ⟨hv,sub⟩
  refine ⟨hv,LinearMap.mem_ker.mpr ?_⟩
  funext i
  change dot h (p i.val).x = 0
  by_contra nz
  obtain ⟨hs,no⟩ := mem_sdiff.mp i.property
  exact no (sub (mem_filter.mpr ⟨hs,nz⟩))

omit [Fintype B] [Fintype C] in
theorem starDimension (s : Positions) (p : ℕ → Product A B C) (V : Submodule K (Vec A))
    (u D : Positions) (edges : ∀ i ∈ D, ∃ h ∈ V, active s p h ⊆ u ∧
      ∀ j ∈ D, j ∈ active s p h ↔ j = i) (sub : D ⊆ s) :
    D.card ≤ finrank K (confined s p V u) := by
  let W := confined s p V u
  let f := (restrictWords p D).comp W.subtype
  have top : LinearMap.range f = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun K ↥D).span_eq]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨h,hv,hu,only⟩ := edges i i.property
    refine ⟨⟨h,(confinedSpec _ _ _ _ _).mpr ⟨hv,hu⟩⟩,?_⟩
    rw [Pi.basisFun_apply]
    funext j
    change dot h (p j.val).x = (Pi.single i (1 : K) : Vec ↥D) j
    have e := only j j.property
    simp only [active,mem_filter,sub j.property,true_and] at e
    by_cases same : j = i
    · subst j
      rw [Pi.single_eq_same]
      exact (by decide : ∀ x : K, x ≠ 0 → x = 1) _ (e.mpr rfl)
    rw [Pi.single_eq_of_ne same]
    by_contra ne
    exact same (Subtype.ext (e.mp ne))
  have b := LinearMap.finrank_le_finrank_of_surjective (LinearMap.range_eq_top.mp top)
  simpa only [Vec,finrank_pi,Fintype.card_coe] using b

def classLimit (T : TensorF2 A B C) (V : Submodule K (Vec A)) (M : ℕ) :=
  ∀ W : Submodule K (Vec A), W ≤ V → 0 < finrank K W →
    need T W ≤ finrank K W + 1 → finrank K W + 1 ≤ M

def cliqueCap (m d l : ℕ) :=
  min (m*d/2) (max (m*(d-1)/2) (if l ≤ 2*d then d + m*(2*d-l)/2 else 0))

theorem cliqueArithmetic {ι : Type} (G : Finset ι) (a : ι → ℕ) (m d l : ℕ)
    (bounds : ∀ i ∈ G, 2 ≤ a i ∧ a i ≤ m)
    (rank : (∑ i ∈ G, (a i-1)) ≤ d)
    (full : (∑ i ∈ G, (a i-1)) = d → l ≤ ∑ i ∈ G, a i) :
    (∑ i ∈ G, (a i).choose 2) ≤ cliqueCap m d l := by
  have basic := sum_le_sum (s:=G) (show ∀ i ∈ G, 2*(a i).choose 2 ≤ m*(a i-1) by
    intro i hi
    obtain ⟨lo,up⟩ := bounds i hi
    nlinarith only [chooseTwoDouble (a i),Nat.mul_le_mul_right (a i-1) up,
      congrArg (a i * ·) (Nat.sub_add_cancel (show 1 ≤ a i by omega))])
  rw [← mul_sum,← mul_sum] at basic
  refine le_min (by have := basic.trans (Nat.mul_le_mul_left m rank); omega) ?_
  rcases rank.eq_or_lt with e | lt
  · apply le_max_of_le_right
    have ref := sum_le_sum (s:=G) (show ∀ i ∈ G,
        2*(a i).choose 2 ≤ 2*(a i-1) + m*(a i-2) by
      intro i hi
      obtain ⟨lo,up⟩ := bounds i hi
      nlinarith only [chooseTwoDouble (a i),Nat.mul_le_mul_right (a i-2) up,
        congrArg (a i * ·) (Nat.sub_add_cancel lo),Nat.sub_add_cancel (show 1 ≤ a i by omega)])
    rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,e] at ref
    have eq := sum_congr (s₁:=G) rfl (show ∀ i ∈ G, (a i-2)+a i = 2*(a i-1) by
      intro i hi; have := bounds i hi; omega)
    rw [sum_add_distrib,← mul_sum,e] at eq
    have := full e
    rw [ite_eq_left (show l ≤ 2*d by omega)]
    have := Nat.mul_le_mul_left m (show (∑ i ∈ G, (a i-2)) ≤ 2*d-l by omega)
    omega
  · apply le_max_of_le_left
    have := basic.trans (Nat.mul_le_mul_left m (show (∑ i ∈ G, (a i-1)) ≤ d-1 by omega))
    omega

theorem weightTwoClass (s : Positions) (p : ℕ → Product A B C)
    (far : ∀ h : Labels A, 2 ≤ (wordsOf s p h).card)
    (V : Submodule K (Vec A)) (closed : lowMasks (expand s p) 2 = labelsIn V)
    (m : ℕ) (limit : classLimit (expand s p) V m) :
    weightCount (wordsOf s p) 2 ≤ cliqueCap m (finrank K V) (need (expand s p) V) := by
  let w := wordsOf s p
  have inc (h : Labels A) : w h ⊆ s := filter_subset _ _
  have mem (h : Labels A) (e : (w h).card = 2) : h.val ∈ V := by
    have le : finrank K (supportAt (expand s p) h) ≤ 2 := (contraction s p h.val).trans e.le
    have hl : h ∈ lowMasks (expand s p) 2 := mem_filter.mpr ⟨mem_univ _,le⟩
    rw [closed] at hl
    exact (mem_filter.mp hl).2
  have eq (h : Labels A) : active s p h.val ∩ s = w h := inter_eq_left.mpr (inc h)
  have ch := activationChart s s p (fun h hn => by
    change 0 < (active s p (⟨h,hn⟩ : Labels A).val ∩ s).card
    rw [eq]
    exact lt_of_lt_of_le (by decide : 0 < 2) (far _))
  rw [funext eq] at ch
  obtain ⟨c⟩ := ch
  let F := fun t => s.filter fun i => c.syn {i} = t
  let G := univ.filter fun t => 2 ≤ (F t).card
  have two (t) (ht : t ∈ G) : 2 ≤ (F t).card := (mem_filter.mp ht).2
  have cost : weightCount w 2 ≤ ∑ t ∈ G, (F t).card.choose 2 := by
    have le : (univ.filter fun h => (w h).card = 2).image w ⊆
        G.biUnion (fun t => (F t).powersetCard 2) := by
      intro x hx
      obtain ⟨h,hh,rfl⟩ := mem_image.mp hx
      have sz := (mem_filter.mp hh).2
      obtain ⟨i,j,ne,e⟩ := card_eq_two.mp sz
      have sub : w h ⊆ F (c.syn {j}) := by
        intro a ha
        refine mem_filter.mpr ⟨inc _ ha,?_⟩
        rw [e] at ha
        rcases mem_insert.mp ha with rfl | hj
        · exact c.pair _ _ _ ne e
        rw [mem_singleton.mp hj]
      exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,sz.ge.trans (card_le_card sub)⟩,
        mem_powersetCard.mpr ⟨sub,sz⟩⟩
    have z := (card_le_card le).trans card_biUnion_le
    simp only [card_image_of_injective _ c.unique,card_powersetCard] at z
    exact z
  have nonempty (t) (ht : t ∈ G) : (F t).Nonempty :=
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (two t ht))
  let rep := fun t => if h : t ∈ G then (nonempty t h).choose else 0
  have hr (t) (ht : t ∈ G) : rep t ∈ F t := by
    simp only [rep,dite_eq_left ht]
    exact (nonempty t ht).choose_spec
  let D := fun t => (F t).erase (rep t)
  have ds (t) (ht : t ∈ G) : (D t).card = (F t).card-1 := card_erase_of_mem (hr t ht)
  have inside (t) : D t ⊆ s := (erase_subset _ _).trans (filter_subset _ _)
  let U := G.biUnion F
  let R := G.biUnion D
  have edges (t) (ht : t ∈ G) (i) (hi : i ∈ D t) :
      ∃ h ∈ V, active s p h ⊆ F t ∧ ∀ j ∈ R, j ∈ active s p h ↔ j = i := by
    obtain ⟨ne,fi⟩ := mem_erase.mp hi
    obtain ⟨si,bi⟩ := mem_filter.mp fi
    obtain ⟨sr,br⟩ := mem_filter.mp (hr t ht)
    obtain ⟨h,he⟩ := c.clash {i} {rep t} (singleton_subset_iff.mpr si) (singleton_subset_iff.mpr sr)
      (by simp [ne]) (bi.trans br.symm)
    have pair : w h = {i,rep t} := by
      rw [he]
      ext
      simp only [mem_symmDiff,mem_singleton,mem_insert]
      grind
    refine ⟨h.val,mem h (by simp [pair,ne]),?_,?_⟩
    · change w h ⊆ _
      rw [pair]
      exact insert_subset fi (singleton_subset_iff.mpr (hr t ht))
    intro j hj
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hj
    have out : j ≠ rep t := by
      intro e
      subst j
      obtain ⟨nd,hb⟩ := mem_erase.mp hb
      exact nd (congrArg rep (br.symm.trans (mem_filter.mp hb).2))
    change j ∈ w h ↔ _
    simp [pair,out]
  have size : R.card = ∑ t ∈ G, ((F t).card-1) := by
    unfold R
    rw [card_biUnion]
    · exact sum_congr rfl ds
    intro t _ b _ ne
    rw [Function.onFun,disjoint_left]
    intro i hi hj
    exact ne ((mem_filter.mp (mem_erase.mp hi).2).2.symm.trans (mem_filter.mp (mem_erase.mp hj).2).2)
  have tot : R.card ≤ finrank K (confined s p V U) := by
    apply starDimension
    · intro i hi
      obtain ⟨t,ht,hit⟩ := mem_biUnion.mp hi
      obtain ⟨h,hv,sub,e⟩ := edges t ht i hit
      exact ⟨h,hv,sub.trans (subset_biUnion_of_mem F ht),e⟩
    exact biUnion_subset.mpr (fun t _ => inside t)
  have sub : confined s p V U ≤ V := inf_le_left
  apply cost.trans
  apply cliqueArithmetic
  · intro t ht
    have a := two t ht
    have d := ds t ht
    have b : (D t).card ≤ finrank K (confined s p V (F t)) := by
      apply starDimension _ _ _ _ _ _ (inside t)
      intro i hi
      obtain ⟨h,hv,sub,e⟩ := edges t ht i hi
      exact ⟨h,hv,sub,fun j hj => e j (subset_biUnion_of_mem D ht hj)⟩
    have lower := needBound s p far (confined s p V (F t)) (F t)
      (fun h hh => ((confinedSpec _ _ _ _ _).mp hh).2)
    have := limit _ (show confined s p V (F t) ≤ V from inf_le_left) (by omega) (by omega)
    exact ⟨a,by omega⟩
  · rw [← size]
    exact tot.trans (finrank_mono sub)
  intro e
  have same := eq_of_le_of_finrank_le sub (by omega)
  apply le_trans _ (card_biUnion_le (s:=G) (t:=F))
  apply needBound s p far
  intro h hh
  rw [← same] at hh
  exact ((confinedSpec _ _ _ _ _).mp hh).2
end Sudriter
