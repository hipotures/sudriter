module
public import Sudriter.SplitMargin
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
noncomputable section
namespace Sudriter
open Finset Module Submodule
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype C]

omit [DecidableEq A] [Fintype C] in
theorem tightDrop (s : Positions) (p : ℕ → Product A B C) (h : Vec A)
    (four : (active s p h).card = 4) (rank : finrank K (colSpan (Contraction (expand s p) h)) = 4)
    (i : ℕ) (hi : i ∈ active s p h) :
    (p i).y ≠ 0 ∧ (p i).z ≠ 0 ∧
    finrank K (colSpan (Contraction (expand s p) h + simple (p i).y (p i).z)) = 3 := by
  let M := Contraction (expand s p) h
  let y := (p i).y
  let z := (p i).z
  let R := M + simple y z
  have one : dot h (p i).x = 1 := by
    have ne := (mem_filter.mp hi).2
    exact (by decide : ∀ a : K, a ≠ 0 → a = 1) _ ne
  have sub : colSpan R ≤ familySpan ((active s p h).erase i) (fun n => (p n).y) := by
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    have eq : (fun j => R j k) = ∑ n ∈ (active s p h).erase i,
        (dot h (p n).x * (p n).z k) • (p n).y := by
      funext j
      simp only [R,M,Pi.add_apply,contract_sum,simple,y,z]
      rw [← sum_erase_add _ _ hi,one,one_mul,add_assoc,
        (by decide : ∀ a : K, a+a = 0),add_zero]
      simp [mul_comm,mul_left_comm,mul_assoc]
    change (fun j => R j k) ∈ _
    rw [eq]
    exact Submodule.sum_mem _ (fun n hn => Submodule.smul_mem _ _
      (subset_span (Set.mem_image_of_mem _ hn)))
  have hiR := (finrank_mono sub).trans (familyBound _ _)
  rw [card_erase_of_mem hi,four] at hiR
  change finrank K (colSpan M) = 4 at rank
  have nz : simple y z ≠ 0 := by
    intro e
    unfold R at hiR
    rw [e,add_zero,rank] at hiR
    contradiction
  refine ⟨fun e => nz (by funext j k; change y j * z k = 0; simp [y,e]),
    fun e => nz (by funext j k; change y j * z k = 0; simp [z,e]),?_⟩
  let U := familySpan {i} (fun n => (p n).y)
  have incl : colSpan M ≤ colSpan R ⊔ U := by
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    have eq : (fun j => M j k) = (fun j => R j k) - z k • y := by
      funext j
      simp [R,simple,mul_comm]
    change (fun j => M j k) ∈ _
    rw [eq]
    apply Submodule.sub_mem
    · exact mem_sup_left (subset_span (Set.mem_range_self k))
    · exact mem_sup_right (Submodule.smul_mem _ _ (subset_span
        (Set.mem_image_of_mem _ (mem_singleton_self i))))
  have le := finrank_mono incl
  have total := finrank_sup_add_finrank_inf_eq (colSpan R) U
  have small : finrank K U ≤ 1 := familyBound {i} _
  change finrank K (colSpan R) = 3
  exact le_antisymm hiR (by have z := total.le.trans (Nat.add_le_add_left small _); omega)

def projectionSize (T : TensorF2 A B C)
    (L : MatrixF2 B C →ₗ[K] MatrixF2 B C) :=
  finrank K (span K (Set.range (fun a => L (T a))))

omit [Fintype A] [DecidableEq A] in
theorem thresholdCount (s : Positions) (p : ℕ → Product A B C)
    (hits : Vec B → Vec C → ℕ) (k : ℕ)
    (L : MatrixF2 B C →ₗ[K] MatrixF2 B C)
    (kill : ∀ y z, k < hits y z → L (simple y z) = 0) :
    projectionSize (expand s p) L + (s.filter fun i => k < hits (p i).y (p i).z).card ≤ s.card := by
  apply codingProjection s (fun i => L (simple (p i).y (p i).z)) _ (filter_subset _ _)
    (fun i hi => kill _ _ (mem_filter.mp hi).2) _ (fun a i => (p i).x a)
  intro a
  simp only [← map_smul,← map_sum]
  congr 1
  funext j k
  simp [expand,simple,mul_assoc]

def tightSet (T : TensorF2 A B C) (s : Positions) (p : ℕ → Product A B C) :=
  univ.filter fun h : Labels A => finrank K (colSpan (Contraction T h.val)) = 4 ∧
    (wordsOf s p h).card = 4

structure VoteCover (T : TensorF2 A B C) (J : ℕ) where
  votes : Vec B → Vec C → Finset (Labels A)
  ceiling : ∀ y z, (votes y z).card ≤ J
  cover : ∀ y z, y ≠ 0 → z ≠ 0 → ∀ h : Labels A,
    finrank K (colSpan (Contraction T h.val)) = 4 →
    y ∈ colSpan (Contraction T h.val) → z ∈ colSpan (fun k j => Contraction T h.val j k) →
    finrank K (colSpan (Contraction T h.val + simple y z)) = 3 → h ∈ votes y z
  proj : ℕ → MatrixF2 B C →ₗ[K] MatrixF2 B C
  kill : ∀ k < J, ∀ y z, k < (votes y z).card → proj k (simple y z) = 0

def incidenceCap {T : TensorF2 A B C} {J : ℕ} (v : VoteCover T J) (r : ℕ) :=
  (∑ k ∈ range J, (r - projectionSize T (v.proj k))) / 4

theorem tightIncidence (s : Positions) (p : ℕ → Product A B C) (r J : ℕ)
    (hs : s.card ≤ r) (v : VoteCover (expand s p) J) :
    (tightSet (expand s p) s p).card ≤ incidenceCap v r := by
  classical
  let G := tightSet (expand s p) s p
  let hits := fun y z => (v.votes y z).card
  let val := fun i => hits (p i).y (p i).z
  have count (i : ℕ) : (G.filter fun h => i ∈ wordsOf s p h).card ≤ val i := by
    apply card_le_card
    intro h hh
    obtain ⟨hg,hi⟩ := mem_filter.mp hh
    obtain ⟨rk,sz⟩ := (mem_filter.mp hg).2
    obtain ⟨ny,nz,drop⟩ := tightDrop s p h.val sz rk i hi
    have opp : 4 ≤ finrank K (colSpan (fun k j => Contraction (expand s p) h.val j k)) := by
      let M := Matrix.of (Contraction (expand s p) h.val)
      have eq := Matrix.rank_transpose M
      rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols] at eq
      exact rk.ge.trans eq.ge
    obtain ⟨left,right⟩ := pairSupports s p h.val sz rk.ge opp i hi
    exact v.cover _ _ ny nz h rk left right drop
  have layers (i : ℕ) : val i = ∑ k ∈ range J, if k < val i then 1 else 0 := by
    have le : val i ≤ J := v.ceiling _ _
    have eq : (range J).filter (· < val i) = range (val i) := by
      ext k
      simp only [mem_filter,mem_range]
      omega
    rw [sum_boole,eq,card_range,Nat.cast_id]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  calc
    G.card * 4 = ∑ h ∈ G, (wordsOf s p h).card := by
      rw [sum_congr rfl (show ∀ h ∈ G, (wordsOf s p h).card = 4 from
        fun _ hh => (mem_filter.mp hh).2.2),sum_const,smul_eq_mul]
    _ = ∑ i ∈ s, (G.filter fun h => i ∈ wordsOf s p h).card := by
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      have eq : s.filter (· ∈ wordsOf s p h) = wordsOf s p h := by
        ext; simp [wordsOf,active]
      rw [sum_boole,eq,Nat.cast_id]
    _ ≤ ∑ i ∈ s, val i := sum_le_sum (fun i _ => count i)
    _ ≤ _ := by
      rw [sum_congr rfl (fun i _ => layers i),sum_comm]
      apply sum_le_sum
      intro k hk
      rw [sum_boole,Nat.cast_id]
      have h := (thresholdCount s p hits k (v.proj k) (v.kill k (mem_range.mp hk))).trans hs
      exact Nat.le_sub_of_add_le (by rw [add_comm]; exact h)

theorem thresholdMixedDistancePacking (T : TensorF2 A B C) (r J : ℕ)
    (distance : ∀ h : Labels A, 2 ≤ finrank K (colSpan (Contraction T h.val)))
    (v : VoteCover T J)
    (margin : splitMargin (Fintype.card A) r (rankCensus T 2) (rankCensus T 3)
      (rankCensus T 3 + incidenceCap v r)) : Exclusion T r := by
  apply mixedFromCaps T r _ _ _ distance _ margin
  rintro s p hs rfl
  refine ⟨?_,?_,le_trans ?_ (Nat.add_le_add_left (tightIncidence s p r J hs v) _)⟩ <;>
    simp only [weightCount,rankCensus,tightSet,card_filter,← sum_add_distrib] <;>
    apply sum_le_sum <;> intro h _ <;>
    have hle : finrank K (colSpan (Contraction (expand s p) h.val)) ≤
      (wordsOf s p h).card := contraction _ _ _ <;> split_ifs <;> omega
end Sudriter
