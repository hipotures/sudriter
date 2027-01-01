module
public import Sudriter.InnerInverse
@[expose] public section
noncomputable section
namespace Sudriter.Block
open Finset
open scoped Classical
variable {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]

abbrev Map (A D E : Type) := D → E → Vec A

def cost (f : Map A D E) (x : Vec A) :=
  (Matrix.of fun i j => dot (f i j) x).rank

def flat (T : TensorF2 A B C) (f : Map A D E) : Matrix (D × B) (E × C) K :=
  Matrix.of fun i j => Contraction T (f i.1 j.1) i.2 j.2

def term (u : Product A B C) (f : Map A D E) : Matrix (D × B) (E × C) K :=
  Matrix.of fun i j => dot (f i.1 j.1) u.x * u.y i.2 * u.z j.2

omit [Fintype B] in
theorem single (u : Product A B C) (f : Map A D E) :
    (term u f).rank ≤ cost f u.x := by
  let L : Matrix (D × B) D K := Matrix.of fun i j => if i.1 = j then u.y i.2 else 0
  let R : Matrix E (E × C) K := Matrix.of fun i j => if i = j.1 then u.z j.2 else 0
  let H : Matrix D E K := Matrix.of fun i j => dot (f i j) u.x
  have eq : term u f = L * H * R := by
    ext i j
    simp [term,Matrix.mul_apply,L,R,H,mul_ite,mul_comm]
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem lower (s : Finset ℕ) (p : ℕ → Product A B C) (f : Map A D E) :
    (flat (expand s p) f).rank ≤ ∑ i ∈ s, cost f (p i).x := by
  have eq : flat (expand s p) f = ∑ i ∈ s, term (p i) f := by
    ext i j
    simp only [flat,Matrix.of_apply,Contraction,expand,mul_sum,term,Matrix.sum_apply]
    rw [sum_comm]
    simp [dot,sum_mul,mul_assoc]
  rw [eq]
  clear eq
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (Inverse.rankAdd _ _).trans (Nat.add_le_add (single _ _) ih)

end Sudriter.Block
