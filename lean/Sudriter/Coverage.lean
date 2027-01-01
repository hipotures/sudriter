module
public import Sudriter.BlockRank
public import Sudriter.Rules.Quotient
@[expose] public section
noncomputable section
namespace Sudriter.Coverage
open Finset
open scoped Classical
variable {A B C D E H : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]

structure Projection (A B C H : Type) where
  x : H → Vec A
  y : B → Vec B
  z : C → Vec C

def change (T : TensorF2 A B C) (f : Projection A B C H) : TensorF2 H B C :=
  fun i j k => ∑ l, f.z k l * Quotient T f.x f.y i j l

def sees (f : Projection A B C H) (u : Vec A) := ∃ h, dot (f.x h) u ≠ 0

theorem length (s : Finset ℕ) (p : ℕ → Product A B C) (f : Projection A B C H)
    {l : ℕ} (_pos : 0 < l) (cut : Exclusion (change (expand s p) f) (l-1)) :
    l ≤ ∑ i ∈ s, if sees f (p i).x then 1 else 0 := by
  rw [← card_filter]
  by_contra! h
  apply cut
  refine ⟨_,fun i => ⟨fun d => dot (f.x d) (p i).x,fun j => dot (f.y j) (p i).y,
    fun k => dot (f.z k) (p i).z⟩,Nat.le_sub_one_of_lt h,?_⟩
  funext i j k
  simp only [change,project_sum,expand,mul_sum,project]
  rw [sum_comm]
  symm
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  split
  · simp [dot,mul_sum,mul_comm,mul_left_comm,mul_assoc]
  · rename_i hn
    have hz : dot (f.x i) (p n).x = 0 := by_contra fun he => hn ⟨i,he⟩
    simp [hz]

structure Evidence (T : TensorF2 A B C) (r : ℕ) where
  D : Type
  E : Type
  H : Type
  [fd : Fintype D]
  [fe : Fintype E]
  phi : Block.Map A D E
  rows : Finset ℕ
  tests : ℕ → Projection A B C H
  l : ℕ
  pos : 0 < l
  valid : ∀ i ∈ rows, Exclusion (change T (tests i)) (l-1)
  a : ℕ
  b : ℕ
  peak : ℕ
  budget : ∀ u, a * Block.cost phi u +
      b * (∑ i ∈ rows, if sees (tests i) u then 1 else 0) ≤ peak
  gap : r * peak < a * (Block.flat T phi).rank + b * (rows.card * l)

attribute [local instance] Evidence.fd Evidence.fe

theorem sound {T : TensorF2 A B C} {r : ℕ} (e : Evidence T r) : Exclusion T r := by
  rintro ⟨s,p,hs,rfl⟩
  apply e.gap.not_ge
  have act := sum_le_sum (s:=e.rows) (fun j hj => length s p (e.tests j) e.pos (e.valid j hj))
  rw [sum_comm (s:=e.rows) (t:=s),sum_const,smul_eq_mul] at act
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ (Block.lower s p e.phi))
    (Nat.mul_le_mul_left _ act)).trans
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact (sum_le_card_nsmul _ _ _ (fun i _ => e.budget (p i).x)).trans (Nat.mul_le_mul_right _ hs)

end Sudriter.Coverage
