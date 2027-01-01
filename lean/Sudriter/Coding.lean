module
public import Sudriter.Rules.Packing
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Sudriter
open Finset Module

/-- All energies count unordered pairs of different errors. -/
def energyFloor (e bins : ℕ) : ℕ :=
  bins * (e / bins).choose 2 + (e / bins) * (e % bins)

theorem chooseTwoDouble (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

theorem collisionTangent (m k : ℕ) :
    k * m ≤ m.choose 2 + (k+1).choose 2 := by
  have a := chooseTwoDouble m
  have b := chooseTwoDouble (k+1)
  rcases Nat.lt_or_ge k m with h | h
  · nlinarith [Nat.mul_le_mul (show k+1 ≤ m by omega) (show k ≤ m by omega)]
  · nlinarith [Nat.mul_le_mul (show m ≤ k+1 by omega) h]

theorem binEnergy {I : Type} (bins : Finset I) (load : I → ℕ) (k : ℕ) :
    k * (∑ i ∈ bins, load i) ≤ (∑ i ∈ bins, (load i).choose 2) + bins.card * (k+1).choose 2 := by
  have h := sum_le_sum (s := bins) (fun i _ => collisionTangent (load i) k)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at h
  exact h

theorem balancedEnergy {I : Type} (bins : Finset I) (load : I → ℕ) :
    energyFloor (∑ i ∈ bins, load i) bins.card ≤ ∑ i ∈ bins, (load i).choose 2 := by
  let e := ∑ i ∈ bins, load i
  let k := e / bins.card
  have h := binEnergy bins load k
  have d : e = bins.card * k + e % bins.card := (Nat.div_add_mod e bins.card).symm
  have step : k * k = k.choose 2 + (k+1).choose 2 := by
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    change k*k=k.choose 2 + (k + k.choose 2)
    have := chooseTwoDouble k
    omega
  have eq : k * e = bins.card * (k.choose 2 + (k+1).choose 2) + k * (e % bins.card) := by
    rw [← step]
    calc
      _ = k * (bins.card * k + e % bins.card) := congrArg (k * ·) d
      _ = _ := by ring
  change k * e ≤ _ at h
  rw [eq,mul_add] at h
  change bins.card * k.choose 2 + k * (e % bins.card) ≤ _
  omega

/-- A threshold projection kills all marked terms. The remaining factors
    have to span every output slice in the projected image. -/
theorem codingProjection {I V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (s : Finset ℕ) (x : ℕ → V) (marked : Finset ℕ) (sub : marked ⊆ s)
    (kill : ∀ i ∈ marked, x i = 0)
    (slices : I → V) (coeff : I → ℕ → K)
    (factor : ∀ j, slices j = ∑ i ∈ s, coeff j i • x i) :
    finrank K (Submodule.span K (Set.range slices)) + marked.card ≤ s.card := by
  have le : Submodule.span K (Set.range slices) ≤ familySpan (s \ marked) x := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    rw [factor, ← sum_subset (sdiff_subset (s := s) (t := marked)) (by
      intro i hi hn
      have m : i ∈ marked := by simpa [hi] using hn
      simp [kill i m])]
    exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_image_of_mem x hi)))
  have h := (Submodule.finrank_mono le).trans (familyBound _ _)
  rw [card_sdiff_of_subset sub] at h
  have := card_le_card sub
  omega

end Sudriter
