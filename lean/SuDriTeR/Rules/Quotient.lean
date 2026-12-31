module
public import SuDriTeR.Core
@[expose] public section
noncomputable section
namespace SuDriTeR
open Finset
variable {A B C D E : Type} [Fintype A] [Fintype B]

def project (u : D → Vec A) (v : E → Vec B) (p : Product A B C) : Product D E C :=
  ⟨fun i => dot (u i) p.x, fun j => dot (v j) p.y, p.z⟩

theorem project_sum (s : Finset ℕ) (p : ℕ → Product A B C) (u : D → Vec A) (v : E → Vec B) :
    Quotient (expand s p) u v = expand s (fun n => project u v (p n)) := by
  funext i j k
  simp only [Quotient, expand, project, dot, mul_sum, sum_mul]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem project_fits {T : TensorF2 A B C} {r : ℕ} (u : D → Vec A) (v : E → Vec B)
    (h : Fits T r) : Fits (Quotient T u v) r := by
  obtain ⟨s,p,hs,rfl⟩ := h
  exact ⟨s,_,hs,project_sum s p u v⟩

theorem quotient_drop (s cut : Finset ℕ) (p : ℕ → Product A B C) (u : D → Vec A) (v : E → Vec B)
    (kill : ∀ n ∈ cut, (∀ i, dot (u i) (p n).x = 0) ∨ (∀ j, dot (v j) (p n).y = 0)) :
    Fits (Quotient (expand s p) u v) (s \ cut).card := by
  refine ⟨s \ cut,fun n => project u v (p n),le_rfl,?_⟩
  rw [project_sum]
  funext i j k
  symm
  apply sum_subset sdiff_subset
  intro n hn he
  have hc : n ∈ cut := by simpa [hn] using he
  rcases kill n hc with hx | hy
  · simp [project,hx i]
  · simp [project,hy j]

theorem forbidFactor (s : Finset ℕ) (p : ℕ → Product A B C) (r : ℕ)
    (u : D → Vec A) (v : E → Vec B)
    (cap : s.card ≤ r) (cut : Exclusion (Quotient (expand s p) u v) (r-1))
    (i : ℕ) (hi : i ∈ s) : ¬ (∀ a, dot (u a) (p i).x = 0) := by
  intro eq
  have deleting := quotient_drop s {i} p u v (by
    intro n hn
    obtain rfl := mem_singleton.mp hn
    exact Or.inl eq)
  obtain ⟨w,q,b,e⟩ := deleting
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr hi),card_singleton] at b
  exact cut ⟨w,q,by omega,e⟩
end SuDriTeR
