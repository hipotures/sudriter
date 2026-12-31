module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-! Indexed sums retain multiplicities. Zero summands may always be deleted. -/
@[expose] public section
noncomputable section
namespace Sudriter
open Finset Module Submodule
abbrev K := ZMod 2
abbrev Vec (A : Type) := A → K
abbrev Tensor (F A B C : Type) := A → B → C → F
abbrev TensorF2 := Tensor K
abbrev MatrixF2 (A B : Type) := A → B → K

structure RankOne (F A B C : Type) where
  x : A → F
  y : B → F
  z : C → F

abbrev Product := RankOne K

variable {A B C F : Type} [Field F]

def simple (x : Vec A) (y : Vec B) : MatrixF2 A B := fun a b => x a * y b

def expand (s : Finset ℕ) (p : ℕ → RankOne F A B C) : Tensor F A B C :=
  fun i j k => ∑ n ∈ s, (p n).x i * (p n).y j * (p n).z k

def Fits (T : Tensor F A B C) (r : ℕ) : Prop :=
  ∃ (s : Finset ℕ) (p : ℕ → RankOne F A B C), s.card ≤ r ∧ T = expand s p

def Exclusion (T : Tensor F A B C) (r : ℕ) : Prop := ¬ Fits T r

def TensorRank (T : Tensor F A B C) (r : ℕ) : Prop :=
  Fits T r ∧ ∀ m < r, Exclusion T m

theorem boundary {T : Tensor F A B C} {r : ℕ} (yes : Fits T (r+1)) (no : Exclusion T r) :
    TensorRank T (r+1) := by
  refine ⟨yes, ?_⟩
  rintro m hm ⟨s,p,h,e⟩
  exact no ⟨s,p,by omega,e⟩

def colSpan (M : MatrixF2 A B) : Submodule K (Vec A) :=
  span K (Set.range fun j => fun i => M i j)

def familySpan {V : Type} [AddCommGroup V] [Module K V] (s : Finset ℕ) (v : ℕ → V) :
    Submodule K V := span K (v '' (s : Set ℕ))

theorem familyBound {V : Type} [AddCommGroup V] [Module K V] (s : Finset ℕ) (v : ℕ → V) :
    finrank K (familySpan s v) ≤ s.card := by
  classical
  unfold familySpan
  rw [← Finset.coe_image]
  exact
    (finrank_span_finset_le_card (R := K) (s.image v)).trans (card_image_le)

def dot [Fintype A] (h x : A → F) : F := ∑ i, h i * x i

def Contraction [Fintype A] (T : Tensor F A B C) (h : A → F) : B → C → F :=
  fun j k => ∑ i, h i * T i j k

def Quotient [Fintype A] [Fintype B] {D E : Type} (T : Tensor F A B C)
    (u : D → A → F) (v : E → B → F) : Tensor F D E C :=
  fun i j k => ∑ a, ∑ b, u i a * v j b * T a b k

def Substitution [Fintype A] {D : Type} (T : Tensor F A B C) (u : D → A → F) :
    Tensor F D B C := fun d => Contraction T (u d)

/-- Composition independent of the layout of a byte stream. P is the
    existence of a countermodel in the current chamber. -/
inductive ProofTree : Prop → Prop where
  | clash {P : Prop} {x y : ℕ} (lower : P → x ≤ y) (upper : y < x) : ProofTree P
  | project {P Q : Prop} (f : P → Q) (child : ProofTree Q) : ProofTree P
  | cases {P : Prop} {ι : Type} (Q : ι → Prop) (cover : P → ∃ i, Q i)
      (children : ∀ i, ProofTree (Q i)) : ProofTree P

theorem ProofTree.sound {P : Prop} (tree : ProofTree P) : ¬P := by
  induction tree with
  | clash lo hi => exact fun p => (Nat.not_le.mpr hi) (lo p)
  | project f _ ih => exact fun p => ih (f p)
  | cases Q cover _ ih =>
    intro h
    obtain ⟨i,u⟩ := cover h
    exact ih i u

theorem refutation {T : Tensor F A B C} {r : ℕ} (tree : ProofTree (Fits T r)) :
    Exclusion T r := tree.sound
end Sudriter
