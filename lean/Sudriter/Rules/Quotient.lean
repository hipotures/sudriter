module
public import Sudriter.Core
@[expose] public section
noncomputable section
namespace Sudriter
open Finset
variable {A B C D E F : Type} [Field F] [Fintype A] [Fintype B]

def project (u : D → A → F) (v : E → B → F) (p : RankOne F A B C) : RankOne F D E C :=
  ⟨fun i => dot (u i) p.x, fun j => dot (v j) p.y, p.z⟩

theorem project_sum (s : Finset ℕ) (p : ℕ → RankOne F A B C) (u : D → A → F) (v : E → B → F) :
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

theorem project_fits {T : Tensor F A B C} {r : ℕ} (u : D → A → F) (v : E → B → F)
    (h : Fits T r) : Fits (Quotient T u v) r := by
  obtain ⟨s,p,hs,rfl⟩ := h
  exact ⟨s,_,hs,project_sum s p u v⟩

theorem quotient_drop (s cut : Finset ℕ) (p : ℕ → RankOne F A B C) (u : D → A → F) (v : E → B → F)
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

theorem forbidFactor (s : Finset ℕ) (p : ℕ → RankOne F A B C) (r : ℕ)
    (u : D → A → F) (v : E → B → F)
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
omit [Fintype B] in
theorem substitution_drop (s : Finset ℕ) (p : ℕ → RankOne F A B C)
    (u : D → A → F) (i : ℕ) (hi : i ∈ s)
    (killed : ∀ d, dot (u d) (p i).x = 0) :
    Fits (Substitution (expand s p) u) (s.card - 1) := by
  refine ⟨s.erase i,fun n => ⟨fun d => dot (u d) (p n).x,(p n).y,(p n).z⟩,
    le_of_eq (card_erase_of_mem hi),?_⟩
  funext d j k
  simp only [Substitution, Contraction, expand, mul_sum]
  rw [sum_comm]
  have e : ∀ n, (∑ a, u d a * ((p n).x a * (p n).y j * (p n).z k)) =
      dot (u d) (p n).x * (p n).y j * (p n).z k := by
    intro n
    simp [dot, sum_mul, mul_assoc]
  simp_rw [e]
  rw [← add_sum_erase _ _ hi, killed, zero_mul, zero_mul, zero_add]

omit [Fintype B] in
/-- A nonzero contracted entry forces a factor in the affine cover.
    No concision hypothesis is needed. Over K the nonzero dot product is one. -/
theorem mandatoryCover (T : Tensor F A B C) (r : ℕ) (h : A → F)
    (nz : ∃ j k, Contraction T h j k ≠ 0) (rows : (A → F) → D → A → F)
    (kill : ∀ x, dot h x ≠ 0 → ∀ d, dot (rows x d) x = 0)
    (children : ∀ x, dot h x ≠ 0 → Exclusion (Substitution T (rows x)) (r - 1)) :
    Exclusion T r := by
  rintro ⟨s,p,hs,rfl⟩
  have zero : ∀ i ∈ s, dot h (p i).x = 0 := by
    intro i hi
    by_contra active
    obtain ⟨w,q,b,e⟩ := substitution_drop s p (rows (p i).x) i hi (kill _ active)
    exact children _ active ⟨w,q,by omega,e⟩
  obtain ⟨j,k,entry⟩ := nz
  apply entry
  simp only [Contraction, expand, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have e : (∑ a, h a * ((p i).x a * (p i).y j * (p i).z k)) =
      dot h (p i).x * (p i).y j * (p i).z k := by
    simp [dot, sum_mul, mul_assoc]
  rw [e, zero i hi, zero_mul, zero_mul]
end Sudriter
