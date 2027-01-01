module
public import Sudriter.Rules.Cross
@[expose] public section
namespace Sudriter
open Finset Module
variable {A B C : Type} [Fintype A] [Fintype B]

theorem profile (s : Finset ℕ) (p : ℕ → Product A B C) (h : Vec A)
    (live : Finset (Vec A))
    (cover : ∀ j ∈ active s p h, (p j).x ∈ live)
    (unique : Set.InjOn (fun j => (p j).x) ↑(active s p h)) :
    finrank K (colSpan (Contraction (expand s p) h)) ≤ live.card :=
  (contraction s p h).trans (card_le_card_of_injOn (fun j => (p j).x) cover unique)

/-- Each deletion must preserve every possible active factor. -/
theorem profileChain {V : Type} (present : V → Prop) (sets : ℕ → Set V)
    (init : ∀ x, present x → x ∈ sets 0)
    (step : ∀ n x, present x → x ∈ sets n → x ∈ sets (n+1)) :
    ∀ n x, present x → x ∈ sets n := by
  intro n x hx
  induction n with
  | zero => exact init x hx
  | succ n ih => exact step n x hx ih

/-- Replay one sparse deletion. A retained closed cell forbids distinct
    indices at its endpoints. A single such cell in a neighbor's row
    also bounds the multiplicity of that row by one. -/
theorem profileRemoval (s : Finset ℕ) (p : ℕ → Product A B C) (h : Vec A)
    (x : Vec B) (neighbors : Finset (Vec A)) (closed : Vec A → Vec B → Prop)
    (cell : ∀ a b, closed a b → ∀ i ∈ s, ∀ j ∈ s,
      ((p i).x = a ∨ (p i).y = b) → ((p j).x = a ∨ (p j).y = b) → i = j)
    (live : ∀ i ∈ active s p h, ¬ closed (p i).x x → (p i).x ∈ neighbors)
    (single : ∀ a ∈ neighbors, ∃ b, closed a b)
    (cut : let M := colSpan (Contraction (expand s p) h)
           neighbors.card + 1 < finrank K M ∨
           (neighbors.card + 1 = finrank K M ∧ x ∉ M)) :
    ∀ i ∈ s, (p i).y ≠ x := by
  intro i hi hx
  have cover : ∀ j ∈ active s p h, j ≠ i → (p j).x ∈ neighbors := by
    intro j hj ne
    apply live j hj
    intro bad
    exact ne (cell _ _ bad j (mem_filter.mp hj).1 i hi (Or.inl rfl) (Or.inr hx))
  have unique : ∀ j ∈ active s p h, j ≠ i → ∀ k ∈ active s p h, k ≠ i →
      (p j).x = (p k).x → j = k := by
    intro j hj ne k hk _ eq
    obtain ⟨b,hb⟩ := single _ (cover j hj ne)
    exact cell _ b hb j (mem_filter.mp hj).1 k (mem_filter.mp hk).1
      (Or.inl rfl) (Or.inl eq.symm)
  obtain ⟨le,tight⟩ := cross s p h i neighbors cover unique
  rcases cut with lt | ⟨eq,out⟩
  · exact lt.not_ge le
  · apply out
    rw [← hx]
    exact tight eq.symm

/-- The final certificate row enforces tightness using only retained cells. -/
theorem tightProfile (s : Finset ℕ) (p : ℕ → Product A B C) (h : Vec A)
    (g : Vec B) (live : Finset (Vec A))
    (cover : ∀ j ∈ active s p h, (p j).x ∈ live)
    (unique : Set.InjOn (fun j => (p j).x) ↑(active s p h))
    (sat : live.card = finrank K (colSpan (Contraction (expand s p) h)))
    (none : ∀ i ∈ s, (p i).y ∈ colSpan (Contraction (expand s p) h) → dot g (p i).y = 0)
    (nz : ∃ k, dot g (fun j => Contraction (expand s p) h j k) ≠ 0) : False := by
  have tight := (card_le_card_of_injOn (fun j => (p j).x) cover unique).trans sat.le
  obtain ⟨k,hn⟩ := nz
  exact hn (tightConflict s p h g tight none k)
end Sudriter
