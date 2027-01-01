module
public import Sudriter.FourSpectrum
public import Sudriter.Rules.BasisPricing
@[expose] public section
noncomputable section
namespace Sudriter
open Module Finset
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def spectrumGain (T : TensorF2 A B C) (V : Submodule K (Vec A)) (x : ℕ) :=
  let n := (labelsIn V ∩ lowMasks T 2).card
  if 9 ≤ need T V ∧ n = 0 then 5
  else if 8 ≤ need T V ∧ (lowMasks T 2).card < n+x then 3
  else 1

/-- If all available rank-two labels already have weight two, none
of them can be in the intersection of two sets of heavy words. -/
def chargeable (T : TensorF2 A B C) (x : ℕ) (U : Finset (Labels A)) :=
  if x = (lowMasks T 2).card then U \ lowMasks T 2 else U

inductive SpectrumLoss (T : TensorF2 A B C) (x : ℕ) : Finset (Labels A) → ℕ → Prop where
  | start : SpectrumLoss T x ∅ 0
  | step {U n} (prev : SpectrumLoss T x U n) (V : Submodule K (Vec A))
      (ok : labelsIn V ⊆ lowMasks T 3) (size : (labelsIn V).card = 15) (len : 7 ≤ need T V) :
      SpectrumLoss T x (U ∪ labelsIn V)
        (n + (spectrumGain T V x - (chargeable T x (labelsIn V ∩ U)).card))

theorem spectrumBound (s : Positions) (p : ℕ → Product A B C)
    (far : ∀ h : Labels A, 2 ≤ (wordsOf s p h).card)
    (U : Finset (Labels A)) (n : ℕ)
    (loss : SpectrumLoss (expand s p) (weightCount (wordsOf s p) 2) U n) :
    ((lowMasks (expand s p) 3).filter fun h => (wordsOf s p h).card ≤ 4).card ≤
      (lowMasks (expand s p) 3).card - n := by
  let T := expand s p
  let w := wordsOf s p
  let R := lowMasks T 2
  let Z := univ.filter fun h => (w h).card = 2
  let heavy := fun h => 4 < (w h).card
  have sub : Z ⊆ R := by
    intro h hh
    exact mem_filter.mpr ⟨mem_univ _,(contraction s p h.val).trans (mem_filter.mp hh).2.le⟩
  have gain (V : Submodule K (Vec A)) (size : (labelsIn V).card = 15) (len : 7 ≤ need T V) :
      spectrumGain T V Z.card ≤ ((labelsIn V).filter heavy).card := by
    let G := labelsIn V
    have eq : G ∩ Z = G.filter fun h => (w h).card = 2 := by
      ext h
      simp [Z]
    obtain ⟨one,three,five⟩ := fourSpectrum s p V size far
    unfold spectrumGain
    dsimp only
    split
    · rename_i h
      apply five h.1
      change (G.filter fun h => (w h).card = 2).card = 0
      rw [← eq]
      exact Nat.eq_zero_of_le_zero ((card_le_card (inter_subset_inter (Subset.refl G) sub)).trans h.2.le)
    split
    · rename_i h
      apply three h.1
      change 0 < (G.filter fun h => (w h).card = 2).card
      rw [← eq]
      have inc : (G ∩ R) ∪ Z ⊆ R := union_subset inter_subset_right sub
      have b := card_le_card inc
      have c := card_union_add_card_inter (G ∩ R) Z
      rw [inter_assoc,inter_eq_right.mpr sub] at c
      have : R.card < (G ∩ R).card + Z.card := h.2
      omega
    exact one len
  have inv : U ⊆ lowMasks T 3 ∧ n ≤ (U.filter heavy).card := by
    induction loss with
    | start => simp
    | @step W l _ V ok size len ih =>
      refine ⟨union_subset ih.1 ok,?_⟩
      have lo := gain V size len
      let F := (labelsIn V).filter heavy
      have ov : (W.filter heavy ∩ F).card ≤
          (chargeable T Z.card (labelsIn V ∩ W)).card := by
        apply card_le_card
        intro h hh
        obtain ⟨a,b⟩ := mem_inter.mp hh
        have both := mem_inter.mpr ⟨(mem_filter.mp b).1,(mem_filter.mp a).1⟩
        unfold chargeable
        split
        · rename_i all
          refine mem_sdiff.mpr ⟨both,?_⟩
          intro hr
          have hz : h ∈ Z := (eq_of_subset_of_card_le sub all.ge).symm ▸ hr
          have small := (mem_filter.mp hz).2
          have big : 4 < (w h).card := (mem_filter.mp b).2
          omega
        exact both
      rw [filter_union]
      have := card_union_add_card_inter (W.filter heavy) F
      have := card_le_card (subset_union_left (s₁:=W.filter heavy) (s₂:=F))
      change l + (spectrumGain T V Z.card - (chargeable T Z.card (labelsIn V ∩ W)).card) ≤
        (W.filter heavy ∪ F).card
      unfold F at *
      omega
  have b := inv.2.trans (card_le_card (filter_subset_filter heavy inv.1))
  have c := card_filter_add_card_filter_not (s:=lowMasks T 3) heavy
  simp only [heavy,not_lt] at c b
  change ((lowMasks T 3).filter fun h => (w h).card ≤ 4).card ≤ (lowMasks T 3).card - n
  omega

structure SpectrumEvidence (T : TensorF2 A B C) (r : ℕ) where
  len : 3 ≤ r
  distance : ∀ h, 2 ≤ finrank K (supportAt T h)
  a : ℕ
  d : ℕ → ℕ
  f : ℕ
  two : twoLimit T a
  low : ∀ x ≤ a, shortLow T 3 4 (d x) ∨
    ∃ U n, SpectrumLoss T x U n ∧ (lowMasks T 3).card - n ≤ d x
  four : fourLimit T r f ∨ Nonempty (PriceTable T r f)
  margin : balancedMargin (Fintype.card A) r a f d

theorem subcodeSpectrum {T : TensorF2 A B C} {r : ℕ} (e : SpectrumEvidence T r) :
    Exclusion T r := by
  apply balancedExclusion T r _ _ _ e.len e.distance e.two _ _ e.margin
  · rintro s p rfl small
    have far (h : Labels A) : 2 ≤ (wordsOf s p h).card :=
      (e.distance h).trans (contraction s p h.val)
    rcases e.low _ small with ⟨U,n,loss,b⟩ | ⟨U,n,loss,b⟩
    · exact (lossBound s p far 3 4 n U loss).trans b
    exact (spectrumBound s p far U n loss).trans b
  rintro s p rfl hs
  rcases e.four with (f | ⟨J,v,f⟩) | ⟨b⟩
  · apply le_trans _ f
    apply card_le_card
    intro h hh
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh).2.1⟩
  · exact (tightIncidence s p r J hs v).trans f
  exact priceBound s p hs (Classical.choice b)
end Sudriter
