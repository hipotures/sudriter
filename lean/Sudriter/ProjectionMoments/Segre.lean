module
public import Sudriter.ProjectionMoments.Singular
public import Sudriter.ProjectionMoments.Incidence

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors
open scoped Matrix Classical Pointwise

namespace Pressure
open Expansion
variable {F I J : Type} [Field F] [CharP F 2] {v n t : ℕ}
    (d : Expansion v n t) (τ : Fin v → F)

open Incidence

omit [CharP F 2] in
lemma complement (P Q : Submodule F (I → F)) [Fintype I] (h : Q ≤ P) :
    ∃ B, Q ⊔ B = P ∧ finrank F B = finrank F P - finrank F Q := by
  obtain ⟨C,hC⟩ := Q.exists_isCompl
  have he : Q ⊔ C ⊓ P = P := by rw [← sup_inf_assoc_of_le C h,hC.sup_eq_top,top_inf_eq]
  have hi : Q ⊓ (C ⊓ P) = ⊥ := by rw [← inf_assoc,hC.inf_eq_bot,bot_inf_eq]
  have H := finrank_sup_add_finrank_inf_eq Q (C ⊓ P)
  rw [he,hi,finrank_bot] at H
  exact ⟨_,he,by omega⟩

omit [CharP F 2] in
lemma on_basis {D : Type} [AddCommGroup D] [Module F D] [FiniteDimensional F D]
    [Fintype I] {R : Type} [CommRing R] (σ : F →+* R) (x : I → R) (L : D →ₗ[F] (I → F))
    (h : ∀ i, form σ x (L (finBasis F D i)) = 0) : ∀ y, form σ x (L y) = 0 := by
  let _ := σ.toAlgebra
  let g : (I → F) →ₗ[F] R := Fintype.linearCombination F x
  have hg (b : I → F) : g b = form σ x b := by
    rw [show g = _ from rfl,Fintype.linearCombination_apply]
    rfl
  have he : g.comp L = 0 := (finBasis F D).ext fun i => (hg _).trans (h i)
  intro y
  rw [← hg]
  exact LinearMap.congr_fun he y

variable {R : Type} [CommRing R]
omit [CharP F 2] in
lemma factor (σ : F →+* R) {z : Fin v × Fin n × Fin t → R} (h : Triple z)
    (a : Fin v) (k : Fin n) (j : Fin t) (u : Fin n → F) (w : Fin v × Fin t → F) :
    form σ (fun i => z (a,i,j)) u * form σ (fun p => z (p.1,k,p.2)) w =
      form σ z (fun p => u p.2.1 * w (p.1,p.2.2)) * z (a,k,j) := by
  simp only [form,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,map_mul]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro b _
  linear_combination σ (u i) * σ (w (l,b)) * h a i j l k b

omit [CharP F 2] in
lemma descend_form [Fintype I] (σ : F →+* R) (x : I → R) (u : I → F)
    (φ : let _ := σ.toAlgebra; R →ₗ[F] F) :
    dotE (φ ∘ x) u = φ (form σ x u) := by
  let _ := σ.toAlgebra
  simp only [form,dotE,map_sum,Function.comp_apply]
  exact sum_congr rfl fun i _ => (mul_comm _ _).trans (φ.map_smul (u i) (x i)).symm

lemma no_triple [IsDomain R] [NeZero n] [NeZero t] (hg : Generic τ)
    (σ : F →+* R) {z : Fin v × Fin n × Fin t → R} (h : Triple z)
    (hnz : ∃ p, z p ≠ 0) (hz : ∀ g ∈ d.P τ, form σ z g = 0) : False := by
  obtain ⟨⟨a,k,j⟩,hne⟩ := hnz
  let _ := σ.toAlgebra
  obtain ⟨φ,hφ⟩ := functional (F := F) hne
  let x := fun i => z (a,i,j)
  let y := fun p : Fin v × Fin t => z (p.1,k,p.2)
  let u := d.α τ (φ ∘ x)
  let w := Fintype.linearCombination F (fun p : Fin v × Fin t => d.B τ p.1 p.2) (φ ∘ y)
  have hu : u ∈ d.U τ := by rw [← α_range];exact ⟨_,rfl⟩
  have hw : w ∈ d.V τ := by rw [V,← Fintype.range_linearCombination];exact ⟨_,rfl⟩
  have he : u * w = 0 := by
    funext l
    have H := factor σ h a k j (d.dir τ l) (fun p => d.movingRow τ l p.1 p.2)
    change form σ x _ * form σ y _ = form σ z (d.generator τ l) * _ at H
    rw [hz _ (d.gen_mem τ l),zero_mul] at H
    have ew : w l = dotE (φ ∘ y) (fun p => d.movingRow τ l p.1 p.2) := by
      simp [w,Fintype.linearCombination_apply,dotE,movingRow,Finset.sum_apply]
    rw [Pi.mul_apply,ew,show u l = _ from d.α_eval τ (φ ∘ x) l,descend_form,descend_form]
    rcases mul_eq_zero.mp H with H|H <;> simp [H]
  rcases d.regularUV τ hg u hu w hw he with H | H
  · have H' := d.α_inj τ (H.trans (map_zero _).symm)
    exact one_ne_zero (α := F) (hφ.symm.trans (congrFun H' k))
  · have hi : LinearIndependent F (fun p : Fin v × Fin t => d.B τ p.1 p.2) := by
      rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_fin]
      exact (d.dimV τ).symm
    unfold w at H
    rw [Fintype.linearCombination_apply] at H
    exact one_ne_zero (α := F) (hφ.symm.trans (Fintype.linearIndependent_iff.mp hi _ H (a,j)))

/-- The projective incidence obstruction. The bundle equations descend
from the first cone. Only a complement is charged on the second cone. -/
theorem segre [NeZero n] [NeZero t] (hg : Generic τ) (hv : 0 < v)
    (he : finrank F (d.E τ) ≤ n+t-2) :
    n+t+v-2 ≤ finrank F (d.E τ) + (finrank F (d.P τ) - v*finrank F (d.E τ)) := by
  by_contra! h
  obtain ⟨B,hB,hb⟩ := complement _ _ (d.bundle_le τ)
  rw [bundle_dim] at hb
  rw [← hb] at h
  let L := (d.C τ).comp (d.E τ).subtype
  obtain ⟨R,_,_,σ,z,hz,hnz,h1,h2⟩ := Incidence.incidence (v := v) (fun i => L (finBasis F (d.E τ) i))
    (fun j => B.subtype (finBasis F B j)) (NeZero.pos n) (NeZero.pos t) hv he h
  apply no_triple d τ hg σ hz hnz
  intro g hmem
  rw [← hB] at hmem
  obtain ⟨_,⟨f,rfl⟩,b,hb,rfl⟩ := mem_sup.mp hmem
  have H : form σ z (d.bundle τ f) = 0 := by
    rw [form,Fintype.sum_prod_type]
    apply sum_eq_zero
    intro l _
    simp_rw [bundle_apply]
    exact on_basis σ (fun p => z (l,p)) L (h1 l) (f l)
  have H' : form σ z b = 0 := on_basis σ z B.subtype h2 ⟨b,hb⟩
  simp only [form,Pi.add_apply,map_add,add_mul,sum_add_distrib] at H H' ⊢
  rw [H,H',zero_add]
end Pressure
end Sudriter.ProjectionMoments
