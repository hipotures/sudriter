module
public import Sudriter.Rules.Concision
public import Sudriter.Rules.Quotient
@[expose] public section
noncomputable section
namespace Sudriter
open Finset Module Submodule
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem extendAllowed (allowed : Set V) (W : Set V) (hw : W ⊆ allowed)
    (k : ℕ) (bound : finrank K (span K W) + k ≤ finrank K (span K allowed)) :
    ∃ U ⊆ allowed, W ⊆ U ∧ finrank K (span K U) = finrank K (span K W) + k := by
  induction k generalizing W with
  | zero => exact ⟨W,hw,Set.Subset.rfl,rfl⟩
  | succ k ih =>
    obtain ⟨x,hx,h⟩ : ∃ x ∈ allowed, x ∉ span K W := by
      by_contra! h
      have le : span K allowed ≤ span K W := span_le.mpr h
      have := Submodule.finrank_mono le
      omega
    have e : finrank K (span K (Insert.insert x W)) = finrank K (span K W) + 1 := by
      rw [span_insert,sup_comm,finrank_sup_span_singleton h]
    obtain ⟨U,hu,hwu,eq⟩ := ih (Insert.insert x W) (Set.insert_subset hx hw) (by omega)
    exact ⟨U,hu,Set.Subset.trans (Set.subset_insert x W) hwu,by omega⟩

theorem labelDimension (S U : Submodule K V) (le : S ≤ U) :
    finrank K (U.map S.mkQ) + finrank K S = finrank K U := by
  let f := S.mkQ.comp U.subtype
  have E : LinearMap.range f = U.map S.mkQ := by
    simp [f,LinearMap.range_comp]
  have F : (LinearMap.ker f).map U.subtype = S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change S.mkQ y.val = 0 at hy
      simpa using hy
    · intro hx
      refine ⟨⟨x,le hx⟩,?_,rfl⟩
      change S.mkQ x = 0
      simpa
  have N := f.finrank_range_add_finrank_ker
  rwa [E,← U.finrank_map_subtype_eq (LinearMap.ker f),F] at N

theorem binaryLabelCount (S U : Submodule K V) (le : S ≤ U)
    [Fintype (U.map S.mkQ)] :
    Fintype.card (U.map S.mkQ) = 2 ^ (finrank K U - finrank K S) := by
  rw [Module.card_eq_pow_finrank (K := K), ZMod.card]
  congr 1
  have := labelDimension S U le
  omega

variable {A B C : Type} [Fintype A] [Fintype B]
theorem restrictedRQ (s : Finset ℕ) (p : ℕ → Product A B C) (allowed : Set (MatrixF2 A B))
    (ok : ∀ i ∈ s, products p i ∈ allowed) {r : ℕ} (limit : s.card ≤ r) :
    ∃ U ⊆ allowed, slices (expand s p) ≤ span K U ∧
      finrank K (span K U) = min r (finrank K (span K allowed)) := by
  let W := products p '' (s : Set ℕ)
  have incl : W ⊆ allowed := Set.image_subset_iff.mpr ok
  have le : finrank K (span K W) ≤ min r (finrank K (span K allowed)) :=
    le_min ((familyBound s (products p)).trans limit) (finrank_mono (span_mono incl))
  obtain ⟨U,hu,hs,h⟩ := extendAllowed allowed W incl
    (min r (finrank K (span K allowed)) - finrank K (span K W)) (by omega)
  exact ⟨U,hu,(slices_le s p).trans (span_mono hs),by omega⟩

theorem restrictedExclusion (T : TensorF2 A B C) (r : ℕ) (allowed : Set (MatrixF2 A B))
    (bounds : ∀ (s : Finset ℕ) p, s.card ≤ r → T = expand s p → ∀ i ∈ s, products p i ∈ allowed)
    (trace : ProofTree (∃ U ⊆ allowed, slices T ≤ span K U ∧
      finrank K (span K U) = min r (finrank K (span K allowed)))) :
    Exclusion T r := by
  rintro ⟨s,p,hs,rfl⟩
  exact trace.sound (restrictedRQ s p allowed (bounds s p hs rfl) hs)

/-- Recover the admissibility premise from checked quotient exclusions
    on either input axis. All maps act in the current node's coordinates. -/
theorem checkedRestrictions {ι D E : Type} (T : TensorF2 A B C) (r : ℕ)
    (u : ι → D → Vec A) (v : ι → E → Vec B)
    (cuts : ∀ i, Exclusion (Quotient T (u i) (v i)) (r-1))
    (allowed : Set (MatrixF2 A B))
    (table : ∀ x y, simple x y ∉ allowed →
      ∃ i, (∀ a, dot (u i a) x = 0) ∨ (∀ b, dot (v i b) y = 0))
    (trace : ProofTree (∃ U ⊆ allowed, slices T ≤ span K U ∧
      finrank K (span K U) = min r (finrank K (span K allowed)))) :
    Exclusion T r := by
  refine restrictedExclusion T r allowed ?_ trace
  rintro s p hs rfl n hn
  by_contra absent
  obtain ⟨i,kill⟩ := table (p n).x (p n).y absent
  obtain ⟨w,q,b,e⟩ := quotient_drop s {n} p (u i) (v i) (by
    intro j hj
    obtain rfl := mem_singleton.mp hj
    exact kill)
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr hn),card_singleton] at b
  exact cuts i ⟨w,q,by omega,e⟩
end Sudriter
