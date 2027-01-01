module
public import Sudriter.Clique
@[expose] public section
noncomputable section
namespace Sudriter
open Module Finset
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def shortLow (T : TensorF2 A B C) (d k cap : ℕ) :=
  ∃ U n, Loss T d k U n ∧ (lowMasks T d).card - n ≤ cap

def twoLimit (T : TensorF2 A B C) (a : ℕ) :=
  shortLow T 2 2 a ∨ ∃ V m, lowMasks T 2 = labelsIn V ∧ classLimit T V m ∧
    cliqueCap m (finrank K V) (need T V) ≤ a

def fourLimit (T : TensorF2 A B C) (r f : ℕ) :=
  exactRankCount T 4 ≤ f ∨ ∃ (J : ℕ) (v : VoteCover T J), incidenceCap v r ≤ f

/-- Zero loss covers the raw census. A zero projection gives the uniform
incidence bound. Projection choices can change at every threshold. -/
structure MixedEvidence (T : TensorF2 A B C) (r : ℕ) where
  distance : ∀ h : Labels A, 2 ≤ finrank K (supportAt T h)
  a : ℕ
  b : ℕ
  d : ℕ
  f : ℕ
  two : twoLimit T a
  three : shortLow T 3 3 b
  low : shortLow T 3 4 d
  four : fourLimit T r f
  margin : splitMargin (Fintype.card A) r (min a b) b (d+f)

theorem mixedDistancePacking {T : TensorF2 A B C} {r : ℕ} (e : MixedEvidence T r) :
    Exclusion T r := by
  apply mixedFromCaps T r _ _ _ e.distance _ e.margin
  rintro s p hs rfl
  let w := wordsOf s p
  have far (h : Labels A) : 2 ≤ (w h).card := (e.distance h).trans (contraction s p h.val)
  have short (d k cap) (bound : shortLow (expand s p) d k cap) :
      ((lowMasks (expand s p) d).filter fun h => (w h).card ≤ k).card ≤ cap := by
    obtain ⟨U,n,loss,b⟩ := bound
    exact (lossBound s p far d k n U loss).trans b
  have le (h : Labels A) : finrank K (supportAt (expand s p) h) ≤ (w h).card :=
    contraction s p h.val
  have two : weightCount w 2 ≤ e.a := by
    rcases e.two with a | ⟨V,m,closed,lim,b⟩
    · apply le_trans _ (short _ _ _ a)
      apply card_le_card
      intro h hh
      have eq := (mem_filter.mp hh).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(le h).trans eq.le⟩,eq.le⟩
    exact (weightTwoClass s p far V closed m lim).trans b
  have three : weightCount w 2 + weightCount w 3 ≤ e.b := by
    apply le_trans _ (short _ _ _ e.three)
    simp only [lowMasks,weightCount,filter_filter,card_filter,← sum_add_distrib]
    apply sum_le_sum
    intro h _
    have := le h
    split_ifs <;> omega
  have four : (tightSet (expand s p) s p).card ≤ e.f := by
    rcases e.four with f | ⟨J,v,f⟩
    · apply le_trans _ f
      apply card_le_card
      intro h hh
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh).2.1⟩
    exact (tightIncidence s p r J hs v).trans f
  refine ⟨le_min two (Nat.le_trans (Nat.le_add_right _ _) three),three,?_⟩
  apply le_trans _ (Nat.add_le_add (short _ _ _ e.low) four)
  change weightCount w 2 + weightCount w 3 + weightCount w 4 ≤ _
  simp only [weightCount,lowMasks,tightSet,filter_filter,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro h _
  have := le h
  unfold supportAt w at *
  split_ifs <;> omega
end Sudriter
