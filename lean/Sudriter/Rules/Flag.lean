module
public import Sudriter.Rules.Concision
@[expose] public section
noncomputable section
namespace Sudriter
open Finset Module Submodule
variable {V W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]

theorem rankOnSpace (f : V →ₗ[K] W) (S : Submodule K V) :
    finrank K (S.map f) + finrank K (S ⊓ LinearMap.ker f : Submodule K V) = finrank K S := by
  let g := f.comp S.subtype
  have E : LinearMap.range g = S.map f := by simp [g, LinearMap.range_comp]
  have F : (LinearMap.ker g).map S.subtype = S ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨x,hx⟩,hy,rfl⟩
  have N := g.finrank_range_add_finrank_ker
  rwa [E,← S.finrank_map_subtype_eq (LinearMap.ker g),F] at N

variable {A B C D : Type}
def rowSpace (S : Submodule K (MatrixF2 A B)) : Submodule K (Vec B) :=
  span K {v | ∃ M ∈ S, ∃ i, M i = v}

theorem rowsOfSpan [Fintype B] (U : Set (MatrixF2 A B)) (R : Submodule K (Vec B))
    (ok : ∀ M ∈ U, ∀ i, M i ∈ R) : rowSpace (span K U) ≤ R := by
  apply span_le.mpr
  rintro _ ⟨m,hm,i,rfl⟩
  change m i ∈ R
  induction hm using span_induction with
  | mem m h => exact ok m h i
  | zero => exact R.zero_mem
  | add _ _ _ _ h g => exact R.add_mem h g
  | smul a _ _ h => exact R.smul_mem a h

theorem productRows [Fintype A] [Fintype B] (U : Set (MatrixF2 A B))
    (prod : ∀ M ∈ U, ∃ x y, M = simple x y) :
    finrank K (rowSpace (span K U)) ≤ finrank K (span K U) := by
  classical
  obtain ⟨t,sub,size,gen,_⟩ := exists_finset_span_eq_linearIndepOn K U
  have dec : ∀ M, ∃ y : Vec B, M ∈ U → ∃ x, M = simple x y := by
    intro M
    by_cases h : M ∈ U
    · obtain ⟨x,y,e⟩ := prod M h
      exact ⟨y,fun _ => ⟨x,e⟩⟩
    · exact ⟨0,fun j => (h j).elim⟩
  choose v hv using dec
  have b : rowSpace (span K (↑t : Set (MatrixF2 A B))) ≤ span K (↑(t.image v) : Set (Vec B)) := by
    apply rowsOfSpan
    intro M hm i
    obtain ⟨x,e⟩ := hv M (sub hm)
    have h : M i = x i • v M := by
      conv_lhs => rw [e]
      rfl
    rw [h]
    exact Submodule.smul_mem _ _ (subset_span (mem_image_of_mem v hm))
  rw [gen] at b
  exact (finrank_mono b).trans ((finrank_span_finset_le_card (R := K) (t.image v)).trans
    (card_image_le.trans size.le))

/-- The diminished flattening loses at most the kernel on all product
    generators. The opposite support survives inside their image. -/
theorem flag [Fintype A] [Fintype B] [Fintype D]
    (s : Finset ℕ) (p : ℕ → Product A B C) (f : MatrixF2 A B →ₗ[K] MatrixF2 D B)
    (simpleImage : ∀ x y, ∃ u v, f (simple x y) = simple u v) :
    let S := slices (expand s p)
    finrank K S + finrank K (rowSpace (S.map f)) ≤ s.card + finrank K (S.map f) := by
  let S := slices (expand s p)
  let P := familySpan s (products p)
  have incl : S ≤ P := slices_le s p
  have rows : rowSpace (S.map f) ≤ rowSpace (P.map f) := by
    apply span_mono
    rintro _ ⟨M,h,i,e⟩
    exact ⟨M,map_mono incl h,i,e⟩
  have images : finrank K (rowSpace (P.map f)) ≤ finrank K (P.map f) := by
    unfold P familySpan
    rw [map_span]
    apply productRows
    rintro _ ⟨_,⟨i,_,rfl⟩,rfl⟩
    exact simpleImage _ _
  have loss := finrank_mono (inf_le_inf_left (LinearMap.ker f) incl)
  rw [inf_comm,inf_comm (LinearMap.ker f) P] at loss
  have l := rankOnSpace f S
  have m := rankOnSpace f P
  have bound : finrank K P ≤ s.card := familyBound _ _
  have h := finrank_mono rows
  change finrank K S + finrank K (rowSpace (S.map f)) ≤ s.card + finrank K (S.map f)
  omega
end Sudriter
