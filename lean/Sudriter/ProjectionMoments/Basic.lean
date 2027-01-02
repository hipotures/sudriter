module
public import Sudriter.CoupledConductors
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule Matrix
open scoped Classical

abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) K

variable {a b n r : ℕ}

lemma dim_mat (a b : ℕ) : finrank K (Mat a b) = a*b := by
  simp [Mat, finrank_matrix]

def active (u : Vec (Fin r)) := univ.filter fun i => u i ≠ 0

@[simp] lemma mem_active {u : Vec (Fin r)} {i : Fin r} :
    i ∈ active u ↔ u i ≠ 0 := by simp [active]

lemma active_bound (u : Vec (Fin r)) : (active u).card ≤ r :=
  (card_le_univ _).trans_eq (Fintype.card_fin r)

def away (I : Finset (Fin r)) (f : Mat a b →ₗ[K] Vec (Fin r)) :=
  ((LinearMap.funLeft K K (Subtype.val : ↥I → Fin r)).comp f).ker

lemma mem_away {I : Finset (Fin r)} {f : Mat a b →ₗ[K] Vec (Fin r)} {X : Mat a b} :
    X ∈ away I f ↔ Disjoint I (active (f X)) := by
  simp [away, LinearMap.mem_ker, funext_iff, Finset.disjoint_left]

/-- Evaluation words, padded with zero positions up to the cap. -/
structure Scheme (n a b r : ℕ) where
  x : Mat a b →ₗ[K] Vec (Fin r)
  y : Mat b n →ₗ[K] Vec (Fin r)
  z : Mat n a →ₗ[K] Vec (Fin r)

namespace Scheme
variable (d : Scheme n a b r)

/-- Restrict just the tested slot. The ambient linear maps remain defined
everywhere, so one can restrict further without extending anything. -/
def On (S : Submodule K (Mat a b)) : Prop :=
  ∀ X ∈ S, ∀ (Y : Mat b n) (Z : Mat n a),
    (X * Y * Z).trace = ∑ i, d.x X i * d.y Y i * d.z Z i

def Full : Prop := d.On ⊤

def rot : Scheme a b n r := ⟨d.y,d.z,d.x⟩

def flip : Scheme n b a r where
  x := d.x.comp (transposeLinearEquiv _ _ K K).toLinearMap
  y := d.z.comp (transposeLinearEquiv _ _ K K).toLinearMap
  z := d.y.comp (transposeLinearEquiv _ _ K K).toLinearMap

lemma Full.rot {d : Scheme n a b r} (h : d.Full) : d.rot.Full := by
  intro X _ Y Z
  rw [trace_mul_cycle, h Z (by trivial)]
  exact sum_congr rfl fun _ _ => by simp [Scheme.rot, mul_assoc, mul_comm]

lemma on_flip (S : Submodule K (Mat a b)) (h : d.On S) :
    d.flip.On (S.map (transposeLinearEquiv _ _ K K).toLinearMap) := by
  rintro _ ⟨X,hX,rfl⟩ Y Z
  change (Xᵀ * Y * Z).trace = ∑ i, d.x X i * d.z Yᵀ i * d.y Zᵀ i
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
    trace_mul_cycle, h X hX]
  exact sum_congr rfl fun _ _ => by ring

lemma Full.flip {d : Scheme n a b r} (h : d.Full) : d.flip.Full := by
  have H := d.on_flip ⊤ h
  rw [Submodule.map_top, LinearEquiv.range] at H
  exact H
end Scheme

def Realizes (n : ℕ) (S : Submodule K (Mat a b)) (r : ℕ) : Prop :=
  ∃ d : Scheme n a b r, d.On S

def Grid (n a b r : ℕ) : Prop := ∃ d : Scheme n a b r, d.Full

theorem transpose_iff (S : Submodule K (Mat a b)) :
    Realizes n S r ↔ Realizes n (S.map (transposeLinearEquiv _ _ K K).toLinearMap) r := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨_,d.on_flip _ h⟩
  rintro ⟨d,h⟩
  have H := d.on_flip _ h
  rw [← Submodule.map_comp, show ((transposeLinearEquiv (Fin b) (Fin a) K K).toLinearMap.comp
    (transposeLinearEquiv (Fin a) (Fin b) K K).toLinearMap) = LinearMap.id by rfl,
    Submodule.map_id] at H
  exact ⟨_,H⟩

theorem Grid.rot (h : Grid n a b r) : Grid a b n r :=
  h.elim fun d hd => ⟨d.rot,hd.rot⟩

theorem Grid.flip (h : Grid n a b r) : Grid n b a r :=
  h.elim fun d hd => ⟨d.flip,hd.flip⟩

end Sudriter.ProjectionMoments
