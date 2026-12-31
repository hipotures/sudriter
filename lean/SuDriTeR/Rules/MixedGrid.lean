module
public import SuDriTeR.Rules.Quotient
@[expose] public section
namespace SuDriTeR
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
end SuDriTeR
