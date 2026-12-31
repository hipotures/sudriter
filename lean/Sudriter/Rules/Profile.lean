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
