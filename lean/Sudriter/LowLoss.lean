module
public import Sudriter.LowSpaces
@[expose] public section
noncomputable section
namespace Sudriter
open Module Finset Submodule
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def lowMasks (T : TensorF2 A B C) (d : ℕ) :=
  univ.filter fun h : Labels A => finrank K (supportAt T h) ≤ d

/-- Each constructor records one selected group, including the whole union
used for overlap deductions. The greedy order is immaterial. -/
inductive Loss (T : TensorF2 A B C) (d k : ℕ) : Finset (Labels A) → ℕ → Prop where
  | start : Loss T d k ∅ 0
  | step {U n} (prev : Loss T d k U n) (V : Submodule K (Vec A))
      (ok : labelsIn V ⊆ lowMasks T d) :
      Loss T d k (U ∪ labelsIn V)
        (n + (heavyCount (labelsIn V).card (need T V) k - (labelsIn V ∩ U).card))

theorem lossBound (s : Positions) (p : ℕ → Product A B C)
    (far : ∀ h : Labels A, 2 ≤ (wordsOf s p h).card)
    (d k n : ℕ) (U : Finset (Labels A)) (loss : Loss (expand s p) d k U n) :
    ((lowMasks (expand s p) d).filter fun h => (wordsOf s p h).card ≤ k).card ≤
      (lowMasks (expand s p) d).card - n := by
  let heavy := fun h => k < (wordsOf s p h).card
  have inv : U ⊆ lowMasks (expand s p) d ∧ n ≤ (U.filter heavy).card := by
    induction loss with
    | start => simp
    | @step W l _ V ok ih =>
      refine ⟨union_subset ih.1 ok,?_⟩
      have lo := heavyBound s p far V k
      let F := (labelsIn V).filter heavy
      have ov : (W.filter heavy ∩ F).card ≤ (labelsIn V ∩ W).card := by
        apply card_le_card
        intro h hh
        obtain ⟨a,b⟩ := mem_inter.mp hh
        exact mem_inter.mpr ⟨(mem_filter.mp b).1,(mem_filter.mp a).1⟩
      rw [filter_union]
      have := card_union_add_card_inter (W.filter heavy) F
      have := card_le_card (subset_union_left (s₁:=W.filter heavy) (s₂:=F))
      unfold F heavy at *
      omega
  have b := inv.2.trans (card_le_card (filter_subset_filter heavy inv.1))
  have c := card_filter_add_card_filter_not (s:=lowMasks (expand s p) d) heavy
  simp only [heavy,not_lt] at c b
  omega
end Sudriter
