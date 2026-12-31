module
public import Sudriter.Rules.RestrictedRQ
@[expose] public section
noncomputable section
namespace Sudriter
open Finset Module Submodule
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Every nonzero label contributes at most one dimension beyond the joint
    span of the zero class and all same-label differences. -/
theorem spanCut [Finite V] (S D : Submodule K V) (W : Set V) (incl : S ≤ span K W)
    (zero : ∀ x ∈ W, x ∈ S → x ∈ D)
    (diff : ∀ x ∈ W, ∀ y ∈ W, x-y ∈ S → x-y ∈ D) :
    finrank K (span K W) + 1 ≤ finrank K D + 2 ^ (finrank K (span K W) - finrank K S) := by
  classical
  let L := (span K W).map S.mkQ
  have : Finite (V ⧸ S) := Finite.of_surjective _ (Submodule.mkQ_surjective S)
  let _ : Fintype L := Fintype.ofFinite L
  let F : Finset L := univ.erase 0
  let rep : L → V := fun q =>
    if h : ∃ v ∈ W, S.mkQ v = q.val then h.choose else 0
  let E := span K (↑(F.image rep) : Set V)
  have gen : span K W ≤ D ⊔ E := by
    apply span_le.mpr
    intro x hx
    by_cases hz : x ∈ S
    · exact mem_sup_left (zero x hx hz)
    let q : L := ⟨S.mkQ x, x, subset_span hx, rfl⟩
    have hq : q ≠ 0 := by
      intro he
      apply hz
      have : S.mkQ x = 0 := congrArg Subtype.val he
      simpa using this
    have h : ∃ v ∈ W, S.mkQ v = q.val := ⟨x,hx,rfl⟩
    have spec : rep q ∈ W ∧ S.mkQ (rep q) = q.val := by
      simp only [rep,dite_eq_left h]
      exact h.choose_spec
    have dm := diff x hx (rep q) spec.1 ((Submodule.Quotient.eq S).mp spec.2.symm)
    have em : rep q ∈ E := subset_span (mem_image_of_mem rep (show q ∈ F by simp [F,hq]))
    exact mem_sup.mpr ⟨_,dm,_,em,sub_add_cancel x (rep q)⟩
  have b := (finrank_mono gen).trans (finrank_add_le_finrank_add_finrank D E)
  have e : finrank K E ≤ F.card :=
    (finrank_span_finset_le_card (R := K) (F.image rep)).trans card_image_le
  have size : F.card + 1 = 2 ^ (finrank K (span K W) - finrank K S) := by
    change (univ.erase (0 : L)).card + 1 = _
    rw [card_erase_add_one (mem_univ _),card_univ]
    exact binaryLabelCount S (span K W) incl
  omega

variable {A B : Type} [Fintype A]
theorem differenceRank (x z : Vec A) (y w : Vec B) :
    finrank K (colSpan (simple x y - simple z w)) ≤ 2 := by
  classical
  have gen : colSpan (simple x y - simple z w) ≤ span K (↑({x,z} : Finset _) : Set (Vec A)) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    have e : (fun i => (simple x y - simple z w) i j) = y j • x - w j • z := by
      ext i
      simp [simple,mul_comm]
    change (fun i => (simple x y - simple z w) i j) ∈ span K (↑({x,z} : Finset _) : Set (Vec A))
    rw [e]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (subset_span (by simp)))
      (Submodule.smul_mem _ _ (subset_span (by simp)))
  exact (finrank_mono gen).trans ((finrank_span_finset_le_card (R := K) {x,z}).trans
    (by simpa using card_insert_le x ({z} : Finset _)))

/-- The rank-two relaxation is sufficient for all same-label differences. -/
theorem lowRankCover {C : Type} [Fintype B] (T : TensorF2 A B C) (r : ℕ)
    (allowed : Set (MatrixF2 A B)) (D : Submodule K (MatrixF2 A B))
    (prod : ∀ M ∈ allowed, ∃ x y, M = simple x y)
    (supports : ∀ (s : Finset ℕ) p, s.card ≤ r → T = expand s p → ∀ i ∈ s, products p i ∈ allowed)
    (low : ∀ M ∈ slices T, finrank K (colSpan M) ≤ 2 → M ∈ D)
    (gap : let g := min r (finrank K (span K allowed))
           finrank K D + 2 ^ (g - finrank K (slices T)) ≤ g) : Exclusion T r := by
  rintro ⟨s,p,hs,rfl⟩
  obtain ⟨W,hw,gen,dim⟩ := restrictedRQ s p allowed (supports s p hs rfl) hs
  have b := spanCut _ D W gen (by
    intro m hm hmS
    apply low _ hmS
    obtain ⟨x,y,rfl⟩ := prod m (hw hm)
    have e : simple (0 : Vec A) (0 : Vec B) = 0 := by ext i j; simp [simple]
    have f := differenceRank x (0 : Vec A) y (0 : Vec B)
    rw [e,sub_zero] at f
    exact f) (by
    intro m hm n hn h
    apply low _ h
    obtain ⟨x,y,rfl⟩ := prod m (hw hm)
    obtain ⟨z,w,rfl⟩ := prod n (hw hn)
    exact differenceRank x z y w)
  rw [dim] at b
  exact Nat.not_succ_le_self _ (b.trans gap)
end Sudriter
