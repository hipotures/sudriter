module
public import Sudriter.ProjectionMoments.Profile

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors
open scoped Matrix Classical Pointwise

namespace Pressure
open Expansion
variable {F I J : Type} [Field F] [CharP F 2] {v n t : ℕ}
    (d : Expansion v n t) (τ : Fin v → F)

def slice (X : I → Fin n → F) (Y : J → Fin t → F) :
    (Out n t → F) →ₗ[F] (I × J → F) :=
  LinearMap.pi fun p => ∑ i, ∑ j, (X p.1 i * Y p.2 j) • LinearMap.proj (i,j)

def parallel (X : I → Fin n → F) (Y : J → Fin t → F) :
    (Fin v × Out n t → F) →ₗ[F] (Fin v × I × J → F) :=
  LinearMap.pi fun p => ((LinearMap.proj p.2).comp (slice X Y)).comp
    (LinearMap.funLeft F F (Prod.mk p.1))

def right (l : Fin v) := Fintype.linearCombination F (d.B τ l)

lemma parallel_P (X : I → Fin n → F) (Y : J → Fin t → F) :
    (parallel X Y).comp (rowMap (d.productRows τ)) =
      rowMap (fun p : Fin v × I × J => d.α τ (X p.2.1) * right d τ p.1 (Y p.2.2)) := by
  apply LinearMap.ext
  intro x
  funext ⟨l,i,j⟩
  simp only [parallel,slice,LinearMap.comp_apply,LinearMap.pi_apply,LinearMap.proj_apply,
    LinearMap.funLeft_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,rowMap_apply,
    productRows,α,right,Fintype.linearCombination_apply,sum_mul,mul_sum,smul_mul_assoc,
    mul_smul_comm]
  rw [dotE_comm _ x]
  simp only [pair_sum,dotE_smul_right,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [dotE_comm];ring

lemma parallel_bundle (X : I → Fin n → F) (Y : J → Fin t → F) :
    (d.bundle τ).range.map (parallel X Y) =
      copies (Fin v) ((d.E τ).map ((slice X Y).comp (d.C τ))) := by
  have he (f : Fin v → d.E τ) (l : Fin v) :
      (fun p => parallel X Y (d.bundle τ f) (l,p)) = slice X Y (d.C τ (f l)) := by
    funext p
    have H : (LinearMap.funLeft F F (Prod.mk l)) (d.bundle τ f) = d.C τ (f l) :=
      funext (d.bundle_apply τ f l)
    simp only [parallel,LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.proj_apply,H]
  ext w
  constructor
  · rintro ⟨_,⟨f,rfl⟩,rfl⟩ l
    exact ⟨_,(f l).property,(he f l).symm⟩
  · intro h
    choose f hf hg using (show ∀ l, ∃ x ∈ d.E τ, slice X Y (d.C τ x) = fun p => w (l,p) from h)
    let g : Fin v → d.E τ := fun l => ⟨_,hf l⟩
    exact ⟨_,⟨g,rfl⟩,funext fun p => congrFun ((he g p.1).trans (hg p.1)) p.2⟩

omit [CharP F 2] in
lemma product_span {A B D : Type} (x : A → D → F) (y : Fin v × B → D → F) :
    span F (Set.range (fun p : Fin v × A × B => x p.2.1 * y (p.1,p.2.2))) =
      span F (Set.range x) * span F (Set.range y) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact mul_mem_mul (mem_rows _) (mem_rows _)
  apply Submodule.mul_le.mpr
  intro a ha b hb
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    induction hb using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨⟨l,j⟩,rfl⟩ := h
      exact subset_span ⟨(l,i,j),rfl⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

def projE (X : I → Fin n → F) (Y : J → Fin t → F) :=
  (d.E τ).map ((slice X Y).comp (d.C τ))

theorem projection [Fintype I] [Fintype J] (X : I → Fin n → F) (Y : J → Fin t → F) :
    let j := finrank F (projE d τ X Y)
    let p := finrank F ↥(span F (Set.range (d.α τ ∘ X)) *
      span F (Set.range fun z : Fin v × J => right d τ z.1 (Y z.2)))
    v*j ≤ p ∧ p + v*finrank F (d.E τ) ≤ finrank F (d.P τ) + v*j := by
  intro j p
  let L := parallel (v := v) X Y
  have he : finrank F ((d.bundle τ).range.map L) = v*j := by
    rw [parallel_bundle,copies_dim,Fintype.card_fin]; rfl
  have hp : finrank F ((d.P τ).map L) = p := by
    rw [P,← LinearMap.range_comp,parallel_P,rows_dim]
    exact congrArg (fun S : Submodule F (d.Pos → F) => finrank F S)
      (product_span (d.α τ ∘ X) (fun z : Fin v × J => right d τ z.1 (Y z.2)))
  have h := d.bundle_le τ
  have ha := Submodule.finrank_mono (map_mono (f := L) h)
  have hb := Submodule.finrank_mono (inf_le_inf_left L.ker h)
  rw [inf_comm,inf_comm L.ker] at hb
  have hc := map_dim (d.P τ) L
  have hd := map_dim (d.bundle τ).range L
  rw [bundle_dim] at hd
  omega

def columns (F : Type) [Field F] (j : Fin t) : Fin t → F := Pi.single j 1

lemma all_columns (l : Fin v) (j : Fin t) : right d τ l (columns F j) = d.B τ l j := by
  simp [columns,right,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]

lemma project_rows [Fintype I] (X : I → Fin n → F) :
    let j := finrank F (projE d τ X (columns F))
    let p := finrank F ↥(span F (Set.range (d.α τ ∘ X)) * d.V τ)
    v*j ≤ p ∧ p + v*finrank F (d.E τ) ≤ finrank F (d.P τ) + v*j := by
  have H := projection d τ X (columns F)
  dsimp only at H
  have eq : (fun z : Fin v × Fin t => right d τ z.1 (columns F z.2)) =
      (fun z => d.B τ z.1 z.2) := funext fun _ => all_columns d τ _ _
  rw [eq] at H
  exact H

end Pressure

/-- Dimensions of the projections of the conductor bundle onto one and two rows. -/
def TwoRows (v t e ρ R : ℕ) :=
  ∃ i j, i ≤ t ∧ i ≤ e ∧ i ≤ j ∧ j ≤ 2*i ∧ j ≤ e ∧
    v*j ≤ v*i+ρ ∧ v*t+ρ ≤ R+v*j

namespace Pressure
open Expansion
variable {F : Type} [Field F] [CharP F 2] {v n t ρ : ℕ}
    (d : Expansion v n t) (τ : Fin v → F)

theorem two_rows {L u : d.Pos → F} (hL : L ∈ d.U τ) (hu : u ∈ d.U τ)
    (hρ : finrank F ↥((F ∙ L ⊔ F ∙ u)*d.V τ) = v*t+ρ) :
    TwoRows v t (finrank F (d.E τ)) ρ (finrank F (d.P τ) - v*finrank F (d.E τ)) := by
  rw [← α_range] at hL hu
  obtain ⟨x,rfl⟩ := hL
  obtain ⟨y,rfl⟩ := hu
  let X := fun i : Bool => if i then x else y
  let j := finrank F (projE d τ X (columns F))
  have hs : span F (Set.range (d.α τ ∘ X)) = F ∙ d.α τ x ⊔ F ∙ d.α τ y := by
    rw [← Submodule.span_union]
    congr 1
    ext z
    simp [X,or_comm]
  have H := project_rows d τ X
  dsimp only at H
  rw [hs,hρ] at H
  have hj : j ≤ 2*t := by
    have hh := (projE d τ X (columns F)).finrank_le
    simpa [j] using hh
  have he : j ≤ finrank F (d.E τ) := finrank_map_le _ _
  refine ⟨min j t,j,by omega,by omega,by omega,by omega,he,?_,by unfold j;omega⟩
  rcases le_total j t with h|h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; exact H.1

end Pressure
end Sudriter.ProjectionMoments
