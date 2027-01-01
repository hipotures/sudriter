module
public import Sudriter.SupportGroups
@[expose] public section
noncomputable section
namespace Sudriter
open Module Finset Submodule
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def flipBC (T : TensorF2 A B C) : TensorF2 A C B := fun a k j => T a j k
def flipTerms (p : ℕ → Product A B C) : ℕ → Product A C B :=
  fun i => ⟨(p i).x,(p i).z,(p i).y⟩

omit [Fintype A] [Fintype B] [Fintype C] in
theorem flipExpand (s : Positions) (p : ℕ → Product A B C) :
    flipBC (expand s p) = expand s (flipTerms p) := by
  funext a k j
  simp [expand,flipBC,flipTerms,mul_right_comm]

def supportAt (T : TensorF2 A B C) (h : Labels A) := colSpan (Contraction T h.val)
def uses (s : Positions) (p : ℕ → Product A B C) (h : Labels A) :=
  ∀ i ∈ wordsOf s p h, (p i).y ∈ supportAt (expand s p) h

omit [Fintype B] in
theorem fiveUses (s : Positions) (p : ℕ → Product A B C) (h : Labels A)
    (five : (wordsOf s p h).card = 5)
    (right : 4 ≤ finrank K (supportAt (flipBC (expand s p)) h)) :
    uses s p h ∨ uses s (flipTerms p) h := by
  by_cases a : uses s p h
  · exact .inl a
  unfold uses at a
  push Not at a
  obtain ⟨i,hi,out⟩ := a
  obtain ⟨f,nz,ker⟩ := exists_le_ker_of_notMem out
  let W := wordsOf s p h
  let z := fun n => (p n).z
  let coeff := fun n => dot h.val (p n).x * f (p n).y
  have dep : (∑ n ∈ W, coeff n • z n) = 0 := by
    funext k
    have e : (fun j => Contraction (expand s p) h.val j k) =
        ∑ n ∈ W, (dot h.val (p n).x * (p n).z k) • (p n).y := by
      funext j
      simp [W,wordsOf,contract_sum,mul_comm,mul_left_comm,mul_assoc]
    have zero : f (fun j => Contraction (expand s p) h.val j k) = 0 :=
      ker (subset_span (Set.mem_range_self k))
    rw [e,map_sum] at zero
    simpa [coeff,z,mul_comm,mul_left_comm,mul_assoc] using zero
  let U := familySpan (W.erase i) z
  have inside : z i ∈ U := by
    have m : (∑ n ∈ W.erase i, coeff n • z n) ∈ U :=
      Submodule.sum_mem _ (fun n hn => Submodule.smul_mem _ _
        (subset_span (Set.mem_image_of_mem _ hn)))
    rw [← sum_erase_add _ _ (show i ∈ W from hi)] at dep
    have t : coeff i • z i ∈ U := by
      rw [eq_neg_of_add_eq_zero_right dep]
      exact U.neg_mem m
    have one : coeff i = 1 := (by decide : ∀ a : K, a ≠ 0 → a = 1) _
      (mul_ne_zero (mem_filter.mp hi).2 nz)
    simpa [one] using t
  have gen : familySpan W z ≤ U := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    by_cases e : j = i
    · exact e.symm ▸ inside
    exact subset_span (Set.mem_image_of_mem _ (mem_erase.mpr ⟨e,hj⟩))
  rw [flipExpand] at right
  have lower : supportAt (expand s (flipTerms p)) h ≤ U :=
    (contracted_le s (flipTerms p) h.val).trans gen
  have upper : finrank K U ≤ 4 := by
    apply (familyBound _ _).trans
    rw [card_erase_of_mem hi]
    change (wordsOf s p h).card - 1 ≤ _
    omega
  have eq := eq_of_le_of_finrank_le lower (upper.trans right)
  right
  intro j hj
  rw [eq]
  exact gen (subset_span (Set.mem_image_of_mem _ hj))

def separated (T : TensorF2 A B C) (r : ℕ) (g h : Labels A) :=
  regularSpace T r (supportAt T g) ∧ supportAt T h = supportAt T g ∧
  7 ≤ finrank K (supportAt (flipBC T) g ⊔ supportAt (flipBC T) h : Submodule K (Vec C))

theorem onePerGroup (s : Positions) (p : ℕ → Product A B C) (r : ℕ)
    (hs : s.card ≤ r)
    (g h : Labels A) (ug : uses s p g) (uh : uses s p h)
    (sep : separated (expand s p) r g h) : False := by
  obtain ⟨reg,eq,dim⟩ := sep
  let W := wordsOf s p g ∪ wordsOf s p h
  have sub : W ⊆ hitsInside s p (supportAt (expand s p) g) := by
    intro i hi
    rcases mem_union.mp hi with a | b
    · exact mem_filter.mpr ⟨(mem_filter.mp a).1,ug i a⟩
    exact mem_filter.mpr ⟨(mem_filter.mp b).1,eq ▸ uh i b⟩
  have small := (card_le_card sub).trans_lt (regularLimit s p r hs _ reg)
  rw [flipExpand] at dim
  have mem (x : Labels A) (hx : wordsOf s p x ⊆ W) :
      supportAt (expand s (flipTerms p)) x ≤ familySpan W (fun n => (p n).z) := by
    apply (contracted_le _ _ _).trans
    exact span_mono (Set.image_mono hx)
  have both := sup_le (mem g subset_union_left) (mem h subset_union_right)
  exact small.not_ge (dim.trans ((finrank_mono both).trans (familyBound _ _)))
end Sudriter
