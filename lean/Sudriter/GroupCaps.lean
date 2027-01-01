module
public import Sudriter.GroupWords
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
noncomputable section
namespace Sudriter
open Module Finset
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

structure SideBudget (T : TensorF2 A B C) (r bound groups : ℕ) where
  tag : Labels A → ℕ
  valid : ∀ h, finrank K (supportAt T h) = 4 → tag h < groups
  separate : ∀ g h, finrank K (supportAt T g) = 4 → finrank K (supportAt T h) = 4 →
    tag g = tag h → g ≠ h → separated T r g h
  tracked : Finset ℕ
  spaces : Vec B → Finset ℕ
  budget : ℕ
  maximum : ∀ y, y ≠ 0 → (spaces y).card ≤ budget
  includes : ∀ h, finrank K (supportAt T h) = 4 → tag h ∈ tracked →
    ∀ y ∈ supportAt T h, y ≠ 0 → tag h ∈ spaces y
  enough : groups ≤ bound ∨ ((range groups \ tracked).card + r*budget/4 ≤ bound)

def charged (s : Positions) (p : ℕ → Product A B C) :=
  univ.filter fun h => finrank K (supportAt (expand s p) h) = 4 ∧ uses s p h

theorem sideBound (s : Positions) (p : ℕ → Product A B C) (r bound groups : ℕ)
    (hs : s.card ≤ r) (v : SideBudget (expand s p) r bound groups)
    (dist : ∀ h : Labels A, 4 ≤ finrank K (supportAt (expand s p) h))
    (other : ∀ h : Labels A, 4 ≤ finrank K (supportAt (flipBC (expand s p)) h)) :
    (charged s p).card ≤ groups ∧ weightCount (wordsOf s p) 4 ≤ bound := by
  let G := charged s p
  let F := univ.filter fun h => (wordsOf s p h).card = 4
  have tight (h) (hh : h ∈ F) : finrank K (supportAt (expand s p) h) = 4 :=
    le_antisymm ((contraction s p h.val).trans (mem_filter.mp hh).2.le) (dist h)
  have incl : F ⊆ G := by
    intro h hh
    refine mem_filter.mpr ⟨mem_univ _,tight h hh,?_⟩
    intro i hi
    exact (pairSupports s p h.val (mem_filter.mp hh).2 (dist h) (other h) i hi).1
  have inj : Set.InjOn v.tag ↑G := by
    intro g hg h hh e
    obtain ⟨a,b⟩ := (mem_filter.mp hg).2
    obtain ⟨c,d⟩ := (mem_filter.mp hh).2
    by_contra ne
    exact onePerGroup s p r hs _ _ b d (v.separate _ _ a c e ne)
  have cap : G.card ≤ groups := by
    rw [← card_image_of_injOn inj]
    apply le_trans _ (card_range groups).le
    apply card_le_card
    intro i hi
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (v.valid h (mem_filter.mp hh).2.1)
  refine ⟨cap,?_⟩
  rcases v.enough with small | enough
  · exact (card_le_card incl).trans (cap.trans small)
  let W := F.filter fun h => v.tag h ∈ v.tracked
  have win : W ⊆ F := filter_subset _ _
  have untracked : (F \ W).card ≤ (range groups \ v.tracked).card := by
    rw [← card_image_of_injOn (inj.mono (show (↑(F \ W) : Set (Labels A)) ⊆ ↑G from
      fun _ hh => incl (mem_sdiff.mp hh).1))]
    apply card_le_card
    intro i hi
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hh
    exact mem_sdiff.mpr ⟨mem_range.mpr (v.valid _ (tight h a)),fun m => b (mem_filter.mpr ⟨a,m⟩)⟩
  have point (i : ℕ) : (W.filter fun h => i ∈ wordsOf s p h).card ≤ v.budget := by
    let V := W.filter fun h => i ∈ wordsOf s p h
    have sub : V ⊆ W := filter_subset _ _
    by_cases empty : V = ∅
    · change V.card ≤ _
      simp [empty]
    obtain ⟨h,hh⟩ := nonempty_iff_ne_empty.mpr empty
    have hf := win (sub hh)
    have nz := (tightDrop s p h.val (mem_filter.mp hf).2 (tight h hf) i (mem_filter.mp hh).2).1
    apply le_trans _ (v.maximum _ nz)
    change V.card ≤ _
    rw [← card_image_of_injOn (inj.mono (show (↑V : Set (Labels A)) ⊆ ↑G from
      fun _ ha => incl (win (sub ha))))]
    apply card_le_card
    intro a ha
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
    have gf := win (sub hg)
    exact v.includes g (tight g gf) (mem_filter.mp (sub hg)).2 _
      ((mem_filter.mp (incl gf)).2.2 i (mem_filter.mp hg).2) nz
  have pay := sum_le_sum (s:=s) (fun i _ => point i)
  simp only [card_filter,wordsOf,active,mem_filter,sum_const,smul_eq_mul] at pay
  have cost : W.card * 4 ≤ r*v.budget := by
    apply le_trans _ (Nat.mul_le_mul_right _ hs)
    apply le_trans _ pay
    rw [sum_comm]
    have eq : ∀ h ∈ W, (wordsOf s p h).card = 4 := fun h hh => (mem_filter.mp (win hh)).2
    rw [← smul_eq_mul,← sum_const,← sum_congr rfl eq]
    apply sum_le_sum
    intro h _
    simp only [wordsOf,active,card_filter]
    apply sum_le_sum
    intro i hi
    simp [hi]
  rw [card_sdiff_of_subset win] at untracked
  change F.card ≤ bound
  omega

theorem supportRankFlip (T : TensorF2 A B C) (h : Labels A) :
    finrank K (supportAt T h) = finrank K (supportAt (flipBC T) h) := by
  let M := Matrix.of (Contraction T h.val)
  have eq := Matrix.rank_transpose M
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols] at eq
  exact eq.symm

theorem supportGroupPuncturedCode (T : TensorF2 A B C) (r a b x y : ℕ)
    (dist : ∀ h : Labels A, 4 ≤ finrank K (supportAt T h))
    (left : SideBudget T r x a) (right : SideBudget (flipBC T) r y b)
    (margin : punctureMargin (Fintype.card A) r (exactRankCount T 4)
      (exactRankCount T 5) (min x y) (a+b)) : Exclusion T r := by
  have same := supportRankFlip T
  have other := fun h => (dist h).trans (same h).le
  apply punctureFromCaps T r _ _ dist _ margin
  rintro s p hs rfl
  obtain ⟨ca,fa⟩ := sideBound s p r x a hs left dist other
  rw [flipExpand] at right other same
  have dist' : ∀ h, 4 ≤ finrank K (supportAt (flipBC (expand s (flipTerms p))) h) := by
    rw [← flipExpand]
    exact dist
  obtain ⟨cb,fb⟩ := sideBound s (flipTerms p) r y b hs right other dist'
  refine ⟨le_min fa fb,le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add ca cb) _)⟩
  simp only [weightCount,charged,exactRankCount,card_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro h _
  have low := dist h
  have hi : finrank K (supportAt (expand s p) h) ≤ (active s p h.val).card := contraction _ _ _
  have opp := other h
  have top : finrank K (supportAt (expand s (flipTerms p)) h) ≤ (active s p h.val).card :=
    contraction s (flipTerms p) h.val
  change _ ≤ _ + (if finrank K (supportAt (expand s p) h) = 5 then 1 else 0)
  by_cases four : (active s p h.val).card = 4
  · have l : uses s p h := fun i m => (pairSupports s p h.val four low
      (by rw [← flipExpand] at opp; exact opp) i m).1
    have rr : uses s (flipTerms p) h := by
      intro i m
      rw [← flipExpand]
      rw [← flipExpand] at opp
      exact (pairSupports s p h.val four low opp i m).2
    simp [four,l,rr,show finrank K (supportAt (expand s p) h) = 4 by omega,
      show finrank K (supportAt (expand s (flipTerms p)) h) = 4 by omega]
  by_cases five : (active s p h.val).card = 5
  · by_cases eq : finrank K (supportAt (expand s p) h) = 5
    · simp [eq,five]
    have l := fiveUses s p h five (by rw [flipExpand]; exact opp)
    have rt : finrank K (supportAt (expand s (flipTerms p)) h) = 4 := by
      by_contra ne
      have := same h
      omega
    rcases l with l | l <;> simp [l,five,rt,show finrank K (supportAt (expand s p) h) = 4 by omega]
  simp [four,five]
end Sudriter
