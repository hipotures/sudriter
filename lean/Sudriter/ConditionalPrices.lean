module
public import Sudriter.BalancedCharge
@[expose] public section
noncomputable section
/-!
Double counting for two levels of integer pricing. H consists of eligible
labels and G of the tight labels in a hypothetical decomposition. The
positions are indices, so equal factor pairs may occur more than once.
-/
namespace Sudriter.TwoPass
open Finset
open scoped Classical

variable {α β : Type}

/-- Either the whole list fits, or the price at the first excluded index
gives a strict certificate. There is no assumption about sorting. -/
def cutoff (H : Finset α) (cost : α → ℕ) (money cap : ℕ) : Prop :=
  H.card ≤ cap ∨ ∃ c : ℕ, money + ∑ h ∈ H, (c - cost h) < (cap+1)*c

theorem countBound {H G : Finset α} {cost : α → ℕ} {money cap : ℕ}
    (sub : G ⊆ H) (paid : ∑ h ∈ G, cost h ≤ money)
    (test : cutoff H cost money cap) : G.card ≤ cap := by
  rcases test with trivialCap | ⟨c,strict⟩
  · exact (card_le_card sub).trans trivialCap
  have bound : G.card * c ≤ money + ∑ h ∈ H, (c - cost h) := by
    refine le_trans ?_ (Nat.add_le_add paid (sum_le_sum_of_subset sub))
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro h _
    omega
  by_contra! extra
  exact (not_le_of_gt strict) ((Nat.mul_le_mul_right c extra).trans bound)

variable [DecidableEq β]
noncomputable def through (G : Finset α) (W : α → Finset β) (i : β) :=
  G.filter fun h => i ∈ W h

/-- Each position spends at most S units even when used in many words. -/
theorem sharedBound (s : Finset β) (H G : Finset α) (W : α → Finset β)
    (D : β → ℕ) (cost : α → ℕ) (r S cap : ℕ)
    (size : s.card ≤ r) (sub : G ⊆ H) (within : ∀ h ∈ G, W h ⊆ s)
    (incidence : ∀ i ∈ s, (through G W i).card ≤ D i)
    (basis : ∀ h ∈ G, cost h ≤ ∑ i ∈ W h, S / D i)
    (test : cutoff H cost (r*S) cap) : G.card ≤ cap := by
  apply countBound sub _ test
  have localBound (h : α) (hh : h ∈ G) :
      cost h ≤ ∑ i ∈ s, if i ∈ W h then S / D i else 0 := by
    rw [← sum_filter]
    refine (basis h hh).trans (sum_le_sum_of_subset ?_)
    exact fun i hi => mem_filter.mpr ⟨within h hh hi,hi⟩
  refine (sum_le_sum localBound).trans ?_
  rw [sum_comm]
  apply le_trans _ (Nat.mul_le_mul_right S size)
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right (S / D i) (incidence i hi)).trans (Nat.mul_div_le S (D i))


end Sudriter.TwoPass

namespace Sudriter.Higher
open Finset Module TwoPass
open scoped Classical
variable {A B C : Type} [Fintype A]

abbrev Pair (B C : Type) := Vec B × Vec C

def layer (T : TensorF2 A B C) (k : ℕ) :=
  univ.filter fun h : Labels A => finrank K (supportAt T h) = k

def chosen (s : Positions) (p : ℕ → Product A B C) (k : ℕ) :=
  (layer (expand s p) k).filter fun h => (wordsOf s p h).card = k

/-- Finite minimum-cost checks on shortest bases of a single matrix.
A basis may be indexed by any k positions. The tests are invariant
under bijection of these positions. No decomposition of T is supplied. -/
structure Table (T : TensorF2 A B C) (k r f : ℕ) where
  scale : ℕ
  D : Pair B C → ℕ
  H : Pair B C → Finset (Labels A)
  partners : Pair B C → Pair B C → Finset (Labels A)
  inner : Pair B C → Labels A → ℕ
  price : Labels A → ℕ
  first : ∀ a, cutoff (H a) (inner a) ((r-1)*scale) (D a)
  second : cutoff (layer T k) price (r*scale) f
  bases : ∀ h ∈ layer T k, ∀ (W : Positions) (v : ℕ → Pair B C),
    W.card = k → Contraction T h.val = ∑ i ∈ W, simple (v i).1 (v i).2 →
    price h ≤ ∑ i ∈ W, scale / D (v i) ∧
    ∀ i ∈ W, h ∈ H (v i) ∧
      (∀ j ∈ W.erase i, h ∈ partners (v i) (v j)) ∧
      inner (v i) h ≤ ∑ j ∈ W.erase i, scale / (partners (v i) (v j)).card

theorem reconstruct (s : Positions) (p : ℕ → Product A B C) (h : Vec A) :
    Contraction (expand s p) h = ∑ i ∈ active s p h, simple (p i).y (p i).z := by
  funext j k
  simp only [contract_sum, Finset.sum_apply]
  apply sum_congr rfl
  intro i hi
  have one := (by decide : ∀ x : K, x ≠ 0 → x = 1) _ (mem_filter.mp hi).2
  simp [one,simple]

theorem priced (s : Positions) (p : ℕ → Product A B C) {k r f : ℕ}
    (hs : s.card ≤ r) (b : Table (expand s p) k r f) :
    (chosen s p k).card ≤ f := by
  let v : ℕ → Pair B C := fun i => ((p i).y,(p i).z)
  let W := wordsOf s p
  let G := chosen s p k
  have go (h : Labels A) (hh : h ∈ G) :=
    b.bases h (mem_filter.mp hh).1 (W h) v (mem_filter.mp hh).2 (reconstruct s p h.val)
  have sub (h : Labels A) : W h ⊆ s := filter_subset _ _
  apply sharedBound s _ G W (fun i => b.D (v i)) b.price r b.scale f hs
    (filter_subset _ _) (fun h _ => sub h) _ (fun h hh => (go h hh).1) b.second
  intro i hi
  have inner (h : Labels A) (hh : h ∈ through G W i) :=
    (go h (mem_filter.mp hh).1).2 i (mem_filter.mp hh).2
  apply sharedBound (s.erase i) (b.H (v i)) (through G W i)
    (fun h => (W h).erase i) (fun j => (b.partners (v i) (v j)).card)
    (b.inner (v i)) (r-1) b.scale (b.D (v i)) _
    (fun _ hh => (inner _ hh).1) (fun h _ => erase_subset_erase i (sub h)) _
    (fun _ hh => (inner _ hh).2.2) (b.first _)
  · rw [card_erase_of_mem hi]
    omega
  intro j _
  apply card_le_card
  intro h hh
  exact (inner h (mem_filter.mp hh).1).2.1 j (mem_filter.mp hh).2

def costs (T : TensorF2 A B C) (k r f : ℕ) :=
  (layer T k).card ≤ f ∨ Nonempty (Table T k r f)

theorem tightBound (s : Positions) (p : ℕ → Product A B C) {k r f : ℕ}
    (hs : s.card ≤ r) (b : costs (expand s p) k r f) :
    (chosen s p k).card ≤ f := by
  rcases b with small|witness
  · exact (card_le_card (show chosen s p k ⊆ layer (expand s p) k from filter_subset _ _)).trans small
  obtain ⟨table⟩ := witness
  exact priced s p hs table
end Sudriter.Higher
