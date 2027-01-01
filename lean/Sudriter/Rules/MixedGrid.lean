module
public import Sudriter.Rules.Quotient
@[expose] public section
namespace Sudriter
open Finset
variable {A B C D E : Type} [Fintype A] [Fintype B]

/-- A closed cell excludes two different indices, even if their products agree. -/
theorem mixedGrid (s : Finset ℕ) (p : ℕ → Product A B C) {r : ℕ}
    (cap : s.card ≤ r) (u : D → Vec A) (v : E → Vec B)
    (cut : Exclusion (Quotient (expand s p) u v) (r-2))
    {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s)
    (kill : ∀ n ∈ ({i,j} : Finset ℕ),
      (∀ a, dot (u a) (p n).x = 0) ∨ (∀ b, dot (v b) (p n).y = 0)) :
    i = j := by
  by_contra ne
  have sub : ({i,j} : Finset ℕ) ⊆ s := by
    intro n hn
    simp only [mem_insert,mem_singleton] at hn
    rcases hn with rfl | rfl <;> assumption
  obtain ⟨w,q,b,e⟩ := quotient_drop s {i,j} p u v kill
  rw [card_sdiff_of_subset sub,card_pair ne] at b
  exact cut ⟨w,q,by omega,e⟩

/-- Convert a per-cell quotient witness to the endpoint condition used
    by sparse profile replay, including two occurrences in the same row. -/
theorem gridEndpoints (s : Finset ℕ) (p : ℕ → Product A B C) {r : ℕ}
    (cap : s.card ≤ r) (u : D → Vec A) (v : E → Vec B)
    (a : Vec A) (b : Vec B) (left : ∀ i, dot (u i) a = 0)
    (right : ∀ j, dot (v j) b = 0)
    (cut : Exclusion (Quotient (expand s p) u v) (r-2)) :
    ∀ i ∈ s, ∀ j ∈ s, ((p i).x = a ∨ (p i).y = b) →
      ((p j).x = a ∨ (p j).y = b) → i = j := by
  intro i hi j hj first second
  apply mixedGrid s p cap u v cut hi hj
  intro n hn
  have hit : (p n).x = a ∨ (p n).y = b := by
    simp only [mem_insert,mem_singleton] at hn
    rcases hn with rfl | rfl <;> assumption
  rcases hit with x | y
  · exact Or.inl (by rw [x]; exact left)
  · exact Or.inr (by rw [y]; exact right)
end Sudriter
