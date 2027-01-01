module
public import Sudriter.Rules.TightCover
public import Sudriter.PunctureMargin
public import Sudriter.Rules.RestrictedRQ
public import Sudriter.Incidence
@[expose] public section
noncomputable section
namespace Sudriter
open Module Finset Submodule
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C]

omit [Fintype A] in
theorem productSpanFits (T : TensorF2 A B C) (U : Set (MatrixF2 B C))
    (prod : ∀ M ∈ U, ∃ y z, M = simple y z)
    (sub : ∀ a, T a ∈ span K U) : Fits T (finrank K (span K U)) := by
  classical
  obtain ⟨t,inc,sz,eq,_⟩ := exists_finset_span_eq_linearIndepOn K U
  let f := fun i : ℕ => if h : i < t.card then (t.equivFin.symm ⟨i,h⟩).val else 0
  have dec : ∀ i, ∃ y z, i ∈ range t.card → f i = simple y z := by
    intro i
    by_cases h : i < t.card
    · obtain ⟨y,z,e⟩ := prod _ (inc (t.equivFin.symm ⟨i,h⟩).property)
      exact ⟨y,z,fun _ => by simpa [f,h] using e⟩
    exact ⟨0,0,fun hi => (h (mem_range.mp hi)).elim⟩
  choose y z gen using dec
  have incl : slices (fun j k a => T a j k) ≤ familySpan (range t.card) (fun i => simple (y i) (z i)) := by
    apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    have le : span K U ≤ familySpan (range t.card) (fun i => simple (y i) (z i)) := by
      rw [← eq]
      apply span_mono
      intro M hM
      let i := t.equivFin ⟨M,hM⟩
      have m := mem_range.mpr i.isLt
      refine ⟨i.val,m,?_⟩
      change simple (y i) (z i) = M
      rw [← gen _ m]
      simp [f,i]
    exact le (sub a)
  obtain ⟨x,hx⟩ := expandFromSpan _ _ y z incl
  refine ⟨range t.card,fun i => ⟨x i,y i,z i⟩,by rw [card_range,sz],?_⟩
  funext a j k
  simpa [expand,mul_comm,mul_assoc,mul_left_comm] using congrFun (congrFun (congrFun hx j) k) a

def cm (T : TensorF2 A B C) : Vec A →ₗ[K] MatrixF2 B C where
  toFun := Contraction T
  map_add' := by intros; funext j k; simp [Contraction,add_mul,sum_add_distrib]
  map_smul' := by intros; funext j k; simp [Contraction,mul_sum,mul_assoc]

open scoped Classical
def hitsInside (s : Positions) (p : ℕ → Product A B C) (U : Submodule K (Vec B)) :=
  s.filter fun i => (p i).y ∈ U

/-- The mask subspace killed by a support projection must have a large
intersection with the inverse image of the inside product span. -/
theorem insideDimension (s : Positions) (p : ℕ → Product A B C)
    (I : Positions) (inc : I ⊆ s)
    (L : MatrixF2 B C →ₗ[K] MatrixF2 B C)
    (kill : ∀ i ∈ I, L (simple (p i).y (p i).z) = 0)
    (G : Submodule K (Vec A)) (vanish : ∀ h ∈ G, L (Contraction (expand s p) h) = 0)
    (m : ℕ) (lower : m ≤ finrank K ((familySpan s (fun i => simple (p i).y (p i).z)).map L)) :
    ∃ H : Submodule K (Vec A), H ≤ G ∧
      finrank K G + m + I.card ≤ s.card + finrank K H ∧
      finrank K (rowSpace (H.map (cm (expand s p)))) ≤ I.card := by
  let P := fun i => simple (p i).y (p i).z
  let X := familySpan I P
  let Y := familySpan (s \ I) P
  let g := cm (expand s p)
  let f := X.mkQ.comp g
  have zero : X ≤ LinearMap.ker L := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact kill i hi
  have le : familySpan s P ≤ X ⊔ Y := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_cases h : i ∈ I
    · exact mem_sup_left (subset_span (Set.mem_image_of_mem _ h))
    exact mem_sup_right (subset_span (Set.mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,h⟩)))
  have out : (familySpan s P).map L ≤ Y.map L := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp (le hx)
    exact ⟨b,hb,by rw [map_add,show L a = 0 from zero ha,zero_add]⟩
  have bound := lower.trans (finrank_mono out)
  have gen : G.map f ≤ (Y ⊓ LinearMap.ker L : Submodule K _).map X.mkQ := by
    rintro _ ⟨h,hh,rfl⟩
    have mem : g h ∈ familySpan s P := by
      have e : g h = ∑ n ∈ active s p h, dot h (p n).x • P n := by
        funext j k
        simp [g,cm,P,simple,contract_sum,mul_assoc]
      rw [e]
      exact Submodule.sum_mem _ (fun n hn => Submodule.smul_mem _ _
        (subset_span (Set.mem_image_of_mem _ (mem_filter.mp hn).1)))
    obtain ⟨a,ha,b,hb,e⟩ := mem_sup.mp (le mem)
    have z : L (g h) = 0 := vanish h hh
    rw [← e,map_add,show L a = 0 from zero ha,zero_add] at z
    refine ⟨b,⟨hb,z⟩,?_⟩
    change X.mkQ b = X.mkQ (g h)
    rw [← e,map_add,show X.mkQ a = 0 by simpa using ha,zero_add]
  let H := G ⊓ LinearMap.ker f
  refine ⟨H,inf_le_left,?_,?_⟩
  · have a := (finrank_mono gen).trans (finrank_map_le _ _)
    have b := rankOnSpace L Y
    have c := rankOnSpace f G
    have d : finrank K Y ≤ (s \ I).card := familyBound _ _
    rw [card_sdiff_of_subset inc] at d
    have := card_le_card inc
    unfold H
    omega
  · have sub : H.map g ≤ X := by
      rintro _ ⟨h,hh,rfl⟩
      have : X.mkQ (g h) = 0 := hh.2
      simpa using this
    have mono : rowSpace (H.map g) ≤ rowSpace X := by
      apply span_mono
      rintro _ ⟨M,hM,j,rfl⟩
      exact ⟨M,sub hM,j,rfl⟩
    apply (finrank_mono mono).trans
    apply le_trans _ (familyBound I P)
    apply productRows
    rintro _ ⟨i,_,rfl⟩
    exact ⟨_,_,rfl⟩

def projected (T : TensorF2 A B C) (L : MatrixF2 B C →ₗ[K] MatrixF2 B C)
    (pick : D → A) : TensorF2 D B C := fun d => L (T (pick d))

def codeMinimum (T : TensorF2 A B C) (m : ℕ) :=
  m = 0 ∨ (∃ d, 0 < Fintype.card A ∧ m ≤ Fintype.card A + d ∧
    ∀ h : Vec A, h ≠ 0 → d+1 ≤ finrank K (colSpan (Contraction T h))) ∨
    (∃ k, (∀ h : Vec A, h ≠ 0 → k+3 ≤ finrank K (colSpan (Contraction T h))) ∧
      ∀ l ≤ m-1-k, 2^l < 2^(Fintype.card A) * (l+1))

omit [Fintype C] in
theorem codeMinimumBound {T : TensorF2 A B C} {r m : ℕ} (b : codeMinimum T m)
    (fits : Fits T r) : m ≤ r := by
  classical
  by_contra! small
  rcases b with e | ⟨d,pos,sz,dist⟩ | ⟨k,dist,space⟩
  · omega
  · obtain ⟨s,p,hs,rfl⟩ := fits
    obtain ⟨u,us,hu⟩ := exists_subset_card_eq (min_le_left s.card (r-d))
    have far (h : Vec A) (hn : h ≠ 0) : 0 < (active s p h ∩ u).card := by
      by_contra! e
      have sub : active s p h ⊆ s \ u := by
        intro i hi
        refine mem_sdiff.mpr ⟨(mem_filter.mp hi).1,fun m => ?_⟩
        exact (not_lt.mpr e) (card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,m⟩⟩)
      have := ((dist h hn).trans (contraction s p h)).trans (card_le_card sub)
      rw [card_sdiff_of_subset us] at this
      omega
    let f := fun (h : Vec A) (i : ↥u) => dot h (p i.val).x
    have inj : Function.Injective f := by
      intro h g e
      by_contra ne
      obtain ⟨i,hi⟩ := card_pos.mp (far (h-g) (sub_ne_zero.mpr ne))
      obtain ⟨a,b⟩ := mem_inter.mp hi
      have eq : dot h (p i).x = dot g (p i).x := congrFun e ⟨i,b⟩
      apply (mem_filter.mp a).2
      simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]
      exact sub_eq_zero.mpr eq
    have count := Fintype.card_le_of_injective f inj
    simp only [Vec,K,Fintype.card_fun,ZMod.card,Fintype.card_coe] at count
    exact (not_lt.mpr count) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  · exact packing T r k dist (fun l hl => space l (by omega)) fits

def regularSpace (T : TensorF2 A B C) (r : ℕ) (U : Submodule K (Vec B)) : Prop :=
  ∃ (L : MatrixF2 B C →ₗ[K] MatrixF2 B C) (G : Submodule K (Vec A)) (n m : ℕ)
    (pick : Fin n → A),
    (∀ y z, ∃ a b, L (simple y z) = simple a b) ∧
    (∀ y ∈ U, ∀ z, L (simple y z) = 0) ∧
    (∀ h ∈ G, L (Contraction T h) = 0) ∧
    codeMinimum (projected T L pick) m ∧
    ∀ k, 7 ≤ k → k + m ≤ r → ∀ H : Submodule K (Vec A), H ≤ G →
      finrank K H = finrank K G - (r - k - m) → k < finrank K (rowSpace (H.map (cm T)))

theorem regularLimit (s : Positions) (p : ℕ → Product A B C) (r : ℕ)
    (hs : s.card ≤ r) (U : Submodule K (Vec B)) (reg : regularSpace (expand s p) r U) :
    (hitsInside s p U).card < 7 := by
  obtain ⟨L,G,n,m,pick,prod,kill,vanish,code,hyper⟩ := reg
  let I := hitsInside s p U
  let P := fun i => simple (p i).y (p i).z
  let X := familySpan s P
  have lower : m ≤ finrank K (X.map L) := by
    unfold X familySpan
    rw [map_span]
    apply codeMinimumBound code
    apply productSpanFits
    · rintro _ ⟨_,⟨i,_,rfl⟩,rfl⟩
      exact prod _ _
    intro d
    rw [← map_span]
    apply Submodule.mem_map_of_mem
    have eq : expand s p (pick d) = ∑ i ∈ s, (p i).x (pick d) • P i := by
      funext j k
      simp [P,simple,expand,mul_assoc]
    rw [eq]
    exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _
      (subset_span (Set.mem_image_of_mem _ hi)))
  obtain ⟨H,sub,dim,rows⟩ := insideDimension s p I (filter_subset _ _) L
    (fun i hi => kill _ (mem_filter.mp hi).2 _) G vanish m lower
  have := finrank_mono sub
  by_contra! big
  change 7 ≤ I.card at big
  let b := finrank K G - (r - I.card - m)
  have le : b ≤ finrank K H := by unfold b; omega
  obtain ⟨S,hS,_,size⟩ := extendAllowed (H : Set (Vec A)) ∅ (Set.empty_subset _) b (by rw [span_empty,finrank_bot,zero_add,span_eq]; exact le)
  rw [span_empty,finrank_bot,zero_add] at size
  have subH : span K S ≤ H := span_le.mpr hS
  have mono : rowSpace ((span K S).map (cm (expand s p))) ≤ rowSpace (H.map (cm (expand s p))) := by
    apply span_mono
    rintro _ ⟨M,hM,j,rfl⟩
    exact ⟨M,map_mono subH hM,j,rfl⟩
  exact (hyper I.card big (by omega) _ (subH.trans sub) size).not_ge ((finrank_mono mono).trans rows)
end Sudriter
