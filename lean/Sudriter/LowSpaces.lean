module
public import Sudriter.GroupCaps
@[expose] public section
noncomputable section
namespace Sudriter
open Module Finset Submodule
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def labelsIn (V : Submodule K (Vec A)) := univ.filter fun h : Labels A => h.val ∈ V

def joint (T : TensorF2 A B C) (V : Submodule K (Vec A)) :=
  finrank K (⨆ h : V, colSpan (Contraction T h.val) : Submodule K (Vec B))

def need (T : TensorF2 A B C) (V : Submodule K (Vec A)) :=
  max (finrank K V) (max (joint T V) (joint (flipBC T) V))

omit [Fintype C] in
theorem jointBound (s : Positions) (p : ℕ → Product A B C)
    (V : Submodule K (Vec A)) (u : Positions) (sub : ∀ h ∈ V, active s p h ⊆ u) :
    joint (expand s p) V ≤ u.card := by
  apply le_trans _ (familyBound u (fun i => (p i).y))
  apply finrank_mono
  apply iSup_le
  intro h
  exact (contracted_le s p h.val).trans (span_mono (Set.image_mono (sub h.val h.property)))

def restrictWords (p : ℕ → Product A B C) (u : Positions) : Vec A →ₗ[K] Vec ↥u where
  toFun := fun h i => dot h (p i.val).x
  map_add' := by intros; funext i; simp [dot,add_mul,sum_add_distrib]
  map_smul' := by intros; funext i; simp [dot,mul_sum,mul_assoc]

theorem needBound (s : Positions) (p : ℕ → Product A B C)
    (far : ∀ h : Labels A, 2 ≤ (wordsOf s p h).card)
    (V : Submodule K (Vec A)) (u : Positions) (sub : ∀ h ∈ V, active s p h ⊆ u) :
    need (expand s p) V ≤ u.card := by
  unfold need
  rw [flipExpand]
  refine max_le ?_ (max_le (jointBound s p V u sub) (jointBound s (flipTerms p) V u sub))
  let f := (restrictWords p u).comp V.subtype
  have inj : Function.Injective f := by
    intro x y he
    by_contra ne
    have nz : x.val-y.val ≠ 0 := sub_ne_zero.mpr (fun e => ne (Subtype.ext e))
    obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (far ⟨_,nz⟩))
    have m := sub _ (V.sub_mem x.property y.property) hi
    have zero := congrFun (show f (x-y) = 0 by rw [map_sub,he,sub_self]) ⟨i,m⟩
    exact (mem_filter.mp hi).2 zero
  simpa only [Vec,finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective inj

omit [Fintype B] [Fintype C] in
theorem halfUnused (s : Positions) (p : ℕ → Product A B C)
    (V : Submodule K (Vec A)) (i : ℕ) (hi : i ∈ (labelsIn V).biUnion (wordsOf s p)) :
    ((labelsIn V).filter fun h => i ∉ wordsOf s p h).card ≤ (labelsIn V).card / 2 := by
  let G := labelsIn V
  obtain ⟨h,hh,used⟩ := mem_biUnion.mp hi
  obtain ⟨ins,nz⟩ := mem_filter.mp used
  let off := G.filter fun g => i ∉ wordsOf s p g
  let on := G.filter fun g => i ∈ wordsOf s p g
  let shift := fun g : Labels A => h.val - g.val
  have le : off.card ≤ on.card := by
    apply le_trans _ (card_image_le (s:=on) (f:=fun g => g.val))
    apply card_le_card_of_injOn shift
    · intro g hg
      obtain ⟨mem,no⟩ := mem_filter.mp hg
      have zero : dot g.val (p i).x = 0 := by
        by_contra out
        exact no (mem_filter.mpr ⟨ins,out⟩)
      have ne : h.val ≠ g.val := by intro e; rw [e] at nz; contradiction
      let x : Labels A := ⟨shift g,sub_ne_zero.mpr ne⟩
      have xv : x.val ∈ V := V.sub_mem (mem_filter.mp hh).2 (mem_filter.mp mem).2
      have dx : dot x.val (p i).x ≠ 0 := by
        change dot (h.val-g.val) (p i).x ≠ 0
        rw [show dot (h.val-g.val) (p i).x = dot h.val (p i).x - dot g.val (p i).x by
          simp [dot,sub_mul,sum_sub_distrib],zero,sub_zero]
        exact nz
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,xv⟩,
        mem_filter.mpr ⟨ins,dx⟩⟩,rfl⟩
    exact fun _ _ _ _ e => Subtype.ext (sub_right_injective e)
  have both : on.card + off.card = G.card := card_filter_add_card_filter_not _
  change off.card ≤ G.card / 2
  omega

def heavyCount (n L k : ℕ) := if k < L then n - (n/2)*L/(L-k) else 0

theorem heavyBound (s : Positions) (p : ℕ → Product A B C)
    (far : ∀ h : Labels A, 2 ≤ (wordsOf s p h).card)
    (V : Submodule K (Vec A)) (k : ℕ) :
    heavyCount (labelsIn V).card (need (expand s p) V) k ≤
      ((labelsIn V).filter fun h => k < (wordsOf s p h).card).card := by
  let G := labelsIn V
  let u := G.biUnion (wordsOf s p)
  let L := need (expand s p) V
  have sub (h) (hh : h ∈ G) : wordsOf s p h ⊆ u := subset_biUnion_of_mem (wordsOf s p) hh
  have lower : L ≤ u.card := by
    apply needBound s p far
    intro h hh
    by_cases zero : h = 0
    · simp [zero,active,dot]
    exact sub ⟨h,zero⟩ (mem_filter.mpr ⟨mem_univ _,hh⟩)
  let S := G.filter fun h => ¬ k < (wordsOf s p h).card
  have upper : S.card * (u.card - k) ≤ u.card * (G.card/2) := by
    calc
      _ ≤ ∑ h ∈ G, (u \ wordsOf s p h).card := by
        rw [← smul_eq_mul,← sum_const]
        apply le_trans _ (sum_le_sum_of_subset (show S ⊆ G from filter_subset _ _))
        apply sum_le_sum
        intro h hh
        obtain ⟨a,b⟩ := mem_filter.mp hh
        rw [card_sdiff_of_subset (sub h a)]
        omega
      _ = ∑ i ∈ u, (G.filter fun h => i ∉ wordsOf s p h).card := by
        simp only [sdiff_eq_filter,card_filter]
        rw [sum_comm]
      _ ≤ _ := by
        rw [← smul_eq_mul,← sum_const]
        exact sum_le_sum (fun i hi => halfUnused s p V i hi)
  unfold heavyCount
  split
  · rename_i h
    change k < L at h
    have le : S.card ≤ (G.card/2)*L/(L-k) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < L-k)).mpr
      by_cases small : S.card ≤ G.card/2
      · exact Nat.mul_le_mul small (Nat.sub_le _ _)
      have diff : u.card-k = (L-k)+(u.card-L) := by omega
      rw [diff,mul_add] at upper
      nlinarith only [upper,Nat.mul_le_mul_right (u.card-L) (le_of_not_ge small),
        congrArg (· * (G.card/2)) (Nat.sub_add_cancel lower)]
    have both := card_filter_add_card_filter_not (s:=G) (fun h => k < (wordsOf s p h).card)
    change _ + S.card = G.card at both
    change G.card - (G.card/2)*L/(L-k) ≤ (G.filter fun h => k < (wordsOf s p h).card).card
    omega
  exact Nat.zero_le _
end Sudriter
