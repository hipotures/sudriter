module
public import Sudriter.Rules.MixedGrid
public import Sudriter.Rules.Tight
@[expose] public section
namespace Sudriter
open Finset Module
variable {A B C : Type} [Fintype A] [Fintype B]

/-- At most one common summand can escape the distinct-index test. -/
theorem cross (s : Finset ℕ) (p : ℕ → Product A B C) (h : Vec A) (i : ℕ)
    (neighbors : Finset (Vec A))
    (cover : ∀ j ∈ active s p h, j ≠ i → (p j).x ∈ neighbors)
    (unique : ∀ j ∈ active s p h, j ≠ i → ∀ k ∈ active s p h, k ≠ i →
      (p j).x = (p k).x → j = k) :
    let M := colSpan (Contraction (expand s p) h)
    finrank K M ≤ neighbors.card + 1 ∧
    (finrank K M = neighbors.card + 1 → (p i).y ∈ M) := by
  dsimp only
  let a := active s p h
  have E : (a.erase i).card ≤ neighbors.card := by
    apply card_le_card_of_injOn (fun j => (p j).x)
    · intro j hj
      exact cover j (mem_erase.mp hj).2 (mem_erase.mp hj).1
    · intro j hj k hk
      exact unique j (mem_erase.mp hj).2 (mem_erase.mp hj).1 k (mem_erase.mp hk).2 (mem_erase.mp hk).1
  have b := contraction s p h
  change finrank K _ ≤ a.card at b
  by_cases hi : i ∈ a
  · have Ecard := card_erase_add_one hi
    refine ⟨by omega, fun eq => tightMember s p h (by change a.card ≤ _; omega) hi⟩
  · rw [erase_eq_of_notMem hi] at E
    exact ⟨by omega, fun eq => by omega⟩

end Sudriter
