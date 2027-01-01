module
public import Sudriter.BalancedCharge
@[expose] public section
noncomputable section
namespace Sudriter
open Finset Module Submodule
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def rankFour (T : TensorF2 A B C) :=
  univ.filter fun h : Labels A => finrank K (supportAt T h) = 4

/-- Each pair of factors has a common budget across the whole census.
For each unordered column basis the rows are its unique coordinates.
The cutoff is a dual variable, so sorting is not a trusted premise. -/
structure PriceTable (T : TensorF2 A B C) (r f : ℕ) where
  budget : ℕ
  cutoff : ℕ
  price : Labels A → Vec B → Vec C → ℕ
  cost : Labels A → ℕ
  shared : ∀ y z, ∑ h ∈ rankFour T, price h y z ≤ budget
  bases : ∀ h ∈ rankFour T, ∀ (Y : Finset (Vec B)) (z : Vec B → Vec C),
    Y.card = 4 → span K (Y : Set (Vec B)) = supportAt T h →
    (∀ j k, Contraction T h.val j k = ∑ y ∈ Y, y j * z y k) →
    cost h ≤ ∑ y ∈ Y, price h y (z y)
  strict : r * budget + ∑ h ∈ rankFour T, (cutoff - cost h) < (f+1) * cutoff

omit [Fintype C] in
theorem priceOfBasis (s : Positions) (p : ℕ → Product A B C) {r f : ℕ}
    (b : PriceTable (expand s p) r f) (h : Labels A)
    (hh : h ∈ tightSet (expand s p) s p) :
    b.cost h ≤ ∑ i ∈ s, b.price h (p i).y (p i).z := by
  let W := wordsOf s p h
  let y := fun i => (p i).y
  let Y := W.image y
  obtain ⟨rank,sz⟩ := (mem_filter.mp hh).2
  change W.card = 4 at sz
  have eq : span K (Y : Set (Vec B)) = supportAt (expand s p) h := by
    unfold Y
    rw [coe_image]
    exact (eq_of_le_of_finrank_le (contracted_le s p h.val)
      ((familyBound W y).trans (sz.trans rank.symm).le)).symm
  have dim : finrank K (span K (Y : Set (Vec B))) ≤ Y.card := finrank_span_finset_le_card (R:=K) Y
  rw [eq] at dim
  change finrank K (supportAt (expand s p) h) = 4 at rank
  have size : Y.card = W.card := le_antisymm card_image_le ((sz.trans rank.symm).le.trans dim)
  have inj := card_image_iff.mp size
  let z := fun a => (p (Function.invFunOn y W a)).z
  have get (i) (hi : i ∈ W) : z (y i) = (p i).z := by
    unfold z
    rw [Set.InjOn.leftInvOn_invFunOn inj hi]
  have reconstruction (j k) : Contraction (expand s p) h.val j k =
      ∑ a ∈ Y, a j * z a k := by
    rw [contract_sum,sum_image inj]
    apply sum_congr rfl
    intro i hi
    have one := (by decide : ∀ x : K, x ≠ 0 → x = 1) _ (mem_filter.mp hi).2
    rw [get i hi,one,one_mul]
  have cost := b.bases h (mem_filter.mpr ⟨mem_univ _,rank⟩) Y z (size.trans sz) eq reconstruction
  rw [sum_image inj] at cost
  apply cost.trans
  apply le_trans _ (sum_le_sum_of_subset (show W ⊆ s from filter_subset _ _))
  apply sum_le_sum
  intro i hi
  rw [get i hi]

omit [Fintype C] in
theorem priceBound (s : Positions) (p : ℕ → Product A B C) {r f : ℕ}
    (hs : s.card ≤ r) (b : PriceTable (expand s p) r f) :
    (tightSet (expand s p) s p).card ≤ f := by
  let G := tightSet (expand s p) s p
  have sub : G ⊆ rankFour (expand s p) :=
    fun h hh => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh).2.1⟩
  have budget : (∑ h ∈ G, b.cost h) ≤ r * b.budget := by
    apply (sum_le_sum (priceOfBasis s p b)).trans
    rw [sum_comm]
    apply le_trans _ (Nat.mul_le_mul_right b.budget hs)
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    exact (sum_le_sum_of_subset sub).trans (b.shared _ _)
  have bound : G.card * b.cutoff ≤ r * b.budget +
      ∑ h ∈ rankFour (expand s p), (b.cutoff - b.cost h) := by
    apply le_trans _ (Nat.add_le_add budget (sum_le_sum_of_subset sub))
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    omega
  by_contra! extra
  exact (not_le_of_gt b.strict) ((Nat.mul_le_mul_right b.cutoff extra).trans bound)

structure PricingEvidence (T : TensorF2 A B C) (r : ℕ) where
  len : 3 ≤ r
  distance : ∀ h, 2 ≤ finrank K (supportAt T h)
  a : ℕ
  d : ℕ
  f : ℕ
  two : twoLimit T a
  low : shortLow T 3 4 d
  table : PriceTable T r f
  margin : balancedMargin (Fintype.card A) r a f (fun _ => d)

theorem basisPricing {T : TensorF2 A B C} {r : ℕ} (e : PricingEvidence T r) :
    Exclusion T r := by
  apply balancedExclusion T r _ _ _ e.len e.distance e.two _ _ e.margin
  · rintro s p rfl _
    obtain ⟨U,n,loss,b⟩ := e.low
    exact (lossBound s p (fun h => (e.distance h).trans (contraction s p h.val))
      3 4 n U loss).trans b
  rintro s p rfl hs
  exact priceBound s p hs e.table
end Sudriter
