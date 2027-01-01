module
public import Sudriter.HigherCaps
@[expose] public section
noncomputable section
namespace Sudriter.Plane
open Higher Finset Module Submodule
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

abbrev End (B : Type) := Vec B →ₗ[K] Vec B

def both (P : End B) (Q : End C) (Y : MatrixF2 B C) : MatrixF2 B C :=
  fun i j => Q (fun c => P (fun b => Y b c) i) j

omit [Fintype B] [Fintype C] in
theorem applied (P : End B) (Q : End C) (s : Positions) (y : ℕ → Vec B) (z : ℕ → Vec C) :
    both P Q (∑ i ∈ s, simple (y i) (z i)) =
    ∑ i ∈ s, simple (P (y i)) (Q (z i)) := by
  have eq (c) : (fun b => (∑ i ∈ s, simple (y i) (z i)) b c) =
      ∑ i ∈ s, z i c • y i := by
    funext b
    simp [simple,mul_comm]
  have eq' (b) : (fun c => P (fun j => (∑ i ∈ s, simple (y i) (z i)) j c) b) =
      ∑ i ∈ s, (P (y i)) b • z i := by
    funext c
    rw [eq]
    simp [mul_comm]
  funext b c
  unfold both
  rw [eq']
  simp [simple]

omit [Fintype C] in
theorem joint (s : Positions) (p : ℕ → Product A B C) (h g : Vec A)
    (P : End B) (res : ∀ x, x - P x ∈ familySpan (active s p h) (fun i => (p i).y)) :
    finrank K (colSpan (Contraction (expand s p) h) ⊔ colSpan (Contraction (expand s p) g) :
      Submodule K (Vec B)) ≤ finrank K (familySpan (active s p h) (fun i => (p i).y)) +
      finrank K (familySpan (active s p g \ active s p h) (fun i => P (p i).y)) := by
  let U := familySpan (active s p h) (fun i => (p i).y)
  let V := familySpan (active s p g \ active s p h) (fun i => P (p i).y)
  refine le_trans (b:=finrank K (U ⊔ V : Submodule K (Vec B))) (finrank_mono
    (sup_le ((contracted_le s p h).trans le_sup_left) ((contracted_le s p g).trans ?_))) ?_
  · apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_cases hj : i ∈ active s p h
    · exact (show U ≤ U ⊔ V from le_sup_left) (subset_span (Set.mem_image_of_mem _ hj))
    exact mem_sup.mpr ⟨_,res (p i).y,_,subset_span
      (Set.mem_image_of_mem _ (show i ∈ active s p g \ active s p h from mem_sdiff.mpr ⟨hi,hj⟩)),
      sub_add_cancel _ _⟩
  rw [← finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right _ _

omit [Fintype C] in
theorem small (s : Positions) (y : ℕ → Vec B) (z : ℕ → Vec C) :
    finrank K (colSpan (∑ i ∈ s, simple (y i) (z i))) ≤ s.card := by
  apply le_trans _ (familyBound s y)
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨c,rfl⟩
  have eq : (fun b => (∑ i ∈ s, simple (y i) (z i)) b c) = ∑ i ∈ s, z i c • y i := by
    funext b
    simp [simple,mul_comm]
  change (fun b => (∑ i ∈ s, simple (y i) (z i)) b c) ∈ familySpan s y
  rw [eq]
  exact sum_mem fun i hi => smul_mem _ _ (subset_span (Set.mem_image_of_mem _ hi))

def side (T : TensorF2 A B C) (h : Vec A) := colSpan (Contraction T h)
def dim (T : TensorF2 A B C) (h g : Vec A) :=
  finrank K (side T h ⊔ side T g : Submodule K (Vec B))

/-- A rank decomposition of the second matrix modulo both supports
of the first. Each discarded product must vanish on at least one side. -/
def bound (T : TensorF2 A B C) (h g : Vec A) (b : ℕ) :=
  ∃ (s : Positions) (y : ℕ → Vec B) (z : ℕ → Vec C),
    Contraction T g = ∑ i ∈ s, simple (y i) (z i) ∧
    b + finrank K (side T h) +
      (s.filter fun i => y i ∉ side T h ∧ z i ∉ side (flipBC T) h).card ≤
        dim T h g + dim (flipBC T) h g

omit [Fintype C] in
theorem upper {T : TensorF2 A B C} {h g : Vec A} {b : ℕ} (a : bound T h g b)
    (P : End B) (Q : End C)
    (hp : side T h ≤ LinearMap.ker P) (hq : side (flipBC T) h ≤ LinearMap.ker Q) :
    b + finrank K (side T h) + finrank K (colSpan (both P Q (Contraction T g))) ≤
      dim T h g + dim (flipBC T) h g := by
  obtain ⟨s,y,z,eq,hi⟩ := a
  let f := s.filter fun i => y i ∉ side T h ∧ z i ∉ side (flipBC T) h
  have rest : both P Q (Contraction T g) = ∑ i ∈ f, simple (P (y i)) (Q (z i)) := by
    rw [eq,applied]
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hf
    by_cases inP : y i ∈ side T h
    · funext j k
      simp [simple,LinearMap.mem_ker.mp (hp inP)]
    have inQ : z i ∈ side (flipBC T) h := by_contra fun ne =>
      hf (mem_filter.mpr ⟨hi,inP,ne⟩)
    funext j k
    simp [simple,LinearMap.mem_ker.mp (hq inQ)]
  rw [rest]
  exact (Nat.add_le_add_left (small f (fun i => P (y i)) (fun i => Q (z i))) _).trans hi

theorem unionBound (s : Positions) (p : ℕ → Product A B C) (h g : Vec A)
    {b : ℕ} (e : bound (expand s p) h g b) :
    b ≤ (active s p h ∪ active s p g).card := by
  let J := active s p h
  let I := active s p g
  let y := fun i => (p i).y
  let z := fun i => (p i).z
  let U := familySpan J y
  let V := familySpan J z
  obtain ⟨D,l⟩ := U.exists_isCompl
  obtain ⟨E,r⟩ := V.exists_isCompl
  let P := D.projection U l.symm
  let Q := E.projection V r.symm
  have hp : side (expand s p) h ≤ LinearMap.ker P := by
    rw [show LinearMap.ker P = U from ker_projection l.symm]
    exact contracted_le s p h
  have hq : side (flipBC (expand s p)) h ≤ LinearMap.ker Q := by
    rw [show LinearMap.ker Q = V from ker_projection r.symm,flipExpand]
    exact contracted_le s (flipTerms p) h
  have hi := upper e P Q hp hq
  have ca : dim (expand s p) h g ≤ finrank K U +
      finrank K (familySpan (I \ J) (fun i => P (y i))) :=
    joint s p h g P (sub_projection_mem l.symm)
  have cb : dim (flipBC (expand s p)) h g ≤ finrank K V +
      finrank K (familySpan (I \ J) (fun i => Q (z i))) := by
    rw [flipExpand]
    exact joint s (flipTerms p) h g Q (sub_projection_mem r.symm)
  have eq : both P Q (Contraction (expand s p) g) =
      ∑ i ∈ I \ J, simple (P (y i)) (Q (z i)) := by
    rw [reconstruct,applied]
    symm
    apply sum_subset sdiff_subset
    intro i hi he
    have ij : i ∈ J := by_contra fun ne => he (mem_sdiff.mpr ⟨hi,ne⟩)
    have zero : P (y i) = 0 := projection_apply_right l.symm
      ⟨y i,subset_span (Set.mem_image_of_mem _ ij)⟩
    change simple (P (y i)) (Q (z i)) = 0
    funext j k
    simp [simple,zero]
  have first : finrank K U + finrank K V ≤ finrank K (side (expand s p) h) + J.card :=
    sylvester J y z _ (reconstruct s p h)
  have second := sylvester (I \ J) (fun i => P (y i)) (fun i => Q (z i)) _ eq
  have card : (J ∪ I).card = J.card + (I \ J).card := by
    rw [← union_sdiff_self_eq_union]
    apply card_union_of_disjoint
    exact disjoint_left.mpr fun _ hj hx => (mem_sdiff.mp hx).2 hj
  change b ≤ (J ∪ I).card
  linarith! only [card,hi,ca,cb,first,second]

end Sudriter.Plane
