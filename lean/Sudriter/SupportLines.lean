module
public import Sudriter.ChargeGroups
@[expose] public section
noncomputable section
namespace Sudriter.Higher
open Finset Module Submodule
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]


def WSpace (s : Positions) (p : ℕ → Product A B C) (h : Vec A) :=
  familySpan (active s p h) (fun i => (p i).y)

omit [Fintype B] [Fintype C] in
theorem spaceSub (s : Positions) (p : ℕ → Product A B C) (x y : Vec A) :
    WSpace s p (x-y) ≤ WSpace s p x ⊔ WSpace s p y := by
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨is,act⟩ := mem_filter.mp (show i ∈ active s p (x-y) from hi)
  by_cases a : dot x (p i).x = 0
  · have b : dot y (p i).x ≠ 0 := by
      intro b
      apply act
      simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]
      change dot x (p i).x - dot y (p i).x = 0
      rw [a,b,sub_zero]
    exact mem_sup_right (subset_span (Set.mem_image_of_mem _ (mem_filter.mpr ⟨is,b⟩)))
  exact mem_sup_left (subset_span (Set.mem_image_of_mem _ (mem_filter.mpr ⟨is,a⟩)))

def keep (s : Positions) (p : ℕ → Product A B C) (G : Submodule K (Vec A))
    (V : Submodule K (Vec B)) : Submodule K (Vec A) :=
  G ⊓ LinearMap.ker (restrictWords p (s \ hitsInside s p V))

omit [Fintype B] [Fintype C] in
theorem memKeep (s : Positions) (p : ℕ → Product A B C) (G : Submodule K (Vec A))
    (V : Submodule K (Vec B)) (h : Vec A) :
    h ∈ keep s p G V ↔ h ∈ G ∧ WSpace s p h ≤ V := by
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro hn
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨is,act⟩ := mem_filter.mp (show i ∈ active s p h from hi)
    by_contra outside
    have q : i ∈ s \ hitsInside s p V :=
      mem_sdiff.mpr ⟨is, fun m => outside (mem_filter.mp m).2⟩
    exact act (congrFun (LinearMap.mem_ker.mp hn) ⟨i,q⟩)
  intro sub
  apply LinearMap.mem_ker.mpr
  funext i
  change dot h (p i.val).x = 0
  by_contra nz
  obtain ⟨is,no⟩ := mem_sdiff.mp i.property
  exact no (mem_filter.mpr ⟨is,sub (subset_span (Set.mem_image_of_mem _ (mem_filter.mpr ⟨is,nz⟩)))⟩)

def dimRows (T : TensorF2 A B C) (G : Submodule K (Vec A)) :=
  finrank K (rowSpace (G.map (cm T)))

omit [Fintype B] [Fintype C] in
theorem restrictEq (s : Positions) (p : ℕ → Product A B C) (V : Submodule K (Vec B))
    (h : Vec A) (sub : WSpace s p h ≤ V) :
    Contraction (expand (hitsInside s p V) p) h = Contraction (expand s p) h := by
  have act : active (hitsInside s p V) p h = active s p h := by
    ext i
    constructor
    · exact fun hi => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    intro hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hi).1,
      sub (subset_span (Set.mem_image_of_mem _ hi))⟩,(mem_filter.mp hi).2⟩
  rw [reconstruct,reconstruct,act]

omit [Fintype B] [Fintype C] in
theorem sameRows (s : Positions) (p : ℕ → Product A B C) (V : Submodule K (Vec B))
    (H : Submodule K (Vec A)) (all : ∀ h ∈ H, WSpace s p h ≤ V) :
    dimRows (expand (hitsInside s p V) p) H = dimRows (expand s p) H := by
  unfold dimRows
  have eq : H.map (cm (expand (hitsInside s p V) p)) = H.map (cm (expand s p)) := by
    ext m
    constructor <;> rintro ⟨h,hh,rfl⟩ <;> refine ⟨h,hh,?_⟩
    · exact (restrictEq s p V h (all h hh)).symm
    exact restrictEq s p V h (all h hh)
  rw [eq]

omit [Fintype B] in
theorem rowsInside (s : Positions) (p : ℕ → Product A B C) (V : Submodule K (Vec B))
    (H : Submodule K (Vec A)) (all : ∀ h ∈ H, WSpace s p h ≤ V) :
    dimRows (expand s p) H ≤ (hitsInside s p V).card := by
  rw [← sameRows s p V H all]
  let I := hitsInside s p V
  let R := familySpan I (fun i => (p i).z)
  apply le_trans _ (familyBound I (fun i => (p i).z))
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨_,⟨h,_,rfl⟩,j,rfl⟩
  change Contraction (expand I p) h j ∈ R
  rw [reconstruct,Finset.sum_apply]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem R ((p i).y j)
    (subset_span (Set.mem_image_of_mem _ (mem_filter.mp hi).1))

/-- The extension is checked for each line of the input quotient.
Its last premise is the tensor rank bound on that further projection. -/
def LineData (T : TensorF2 A B C) (U : Submodule K (Vec B))
    (G : Submodule K (Vec A)) (r : ℕ) :=
  (∀ h ∈ G, colSpan (Contraction T h) ≤ U) ∧ finrank K G = 4 ∧ finrank K U = 4 ∧
  (∀ H : Submodule K (Vec A), H ≤ G → 2 ≤ finrank K H → 7 ≤ dimRows T H) ∧
  (∀ t, 7 ≤ t → t ≤ r → forbiddenSize T r U t) ∧
  (∃ (L : MatrixF2 B C →ₗ[K] MatrixF2 B C),
    (∀ y ∈ U, ∀ z, L (simple y z) = 0) ∧
    (∀ y ∉ U, ∀ z, ∃ y' : Vec B, y' ≠ 0 ∧ L (simple y z) = simple y' z) ∧
    (∀ h ∈ G, L (Contraction T h) = 0)) ∧
  (∀ V : Submodule K (Vec B), U < V → finrank K V ≤ 5 →
    r < dimRows T G + 3 ∨ ∃ m, Section T V m ∧ r < dimRows T G + 3 + (m+1))

theorem insideSix (s : Positions) (p : ℕ → Product A B C)
    {r : ℕ} (hs : s.card ≤ r) {U : Submodule K (Vec B)} {G : Submodule K (Vec A)}
    (data : LineData (expand s p) U G r) : (hitsInside s p U).card ≤ 6 := by
  have size := (card_le_card (show hitsInside s p U ⊆ s from filter_subset _ _)).trans hs
  by_contra! h
  obtain ⟨m,proj,bad⟩ := data.2.2.2.2.1 _ h size
  rcases bad with bad|⟨D,onU,large⟩
  · exact bad.not_ge (positionLimit s p hs proj)
  obtain ⟨H,subH,lo,hi⟩ := sectionBound s p U proj D onU
  exact (large H subH (lo.trans (Nat.add_le_add_right hs _))).not_ge hi


/-- If all active factors were inside a fixed extension, projection modulo
the original support would leave at least R-t dimensions of products.
The inside dimension inequality would then force a plane inside U. -/
theorem properLine (s : Positions) (p : ℕ → Product A B C)
    {r : ℕ} (hs : s.card ≤ r) {U : Submodule K (Vec B)} {G : Submodule K (Vec A)}
    (data : LineData (expand s p) U G r) (V : Submodule K (Vec B))
    (big : U < V) (size : finrank K V ≤ 5) :
    ¬ ∀ h ∈ G, WSpace s p h ≤ V := by
  intro all
  have six := insideSix s p hs data
  obtain ⟨_,dg,_,plane,_,⟨L,kill,prod,zero⟩,test⟩ := data
  let I := hitsInside s p U
  let J := hitsInside s p V
  let P := fun i => simple (p i).y (p i).z
  let Y := (familySpan J P).map L
  let R := familySpan I (fun i => (p i).z)
  have length : J.card < dimRows (expand s p) G + 3 := by
    rcases test V big size with small|⟨m,proj,small⟩
    · exact lt_of_le_of_lt ((card_le_card (filter_subset _ _)).trans hs) small
    have := positionLimit s p hs proj
    unfold J
    omega
  have inside : I ⊆ J := fun i hi => mem_filter.mpr
    ⟨(mem_filter.mp hi).1,big.le (mem_filter.mp hi).2⟩
  have dim : dimRows (expand s p) G ≤ I.card + finrank K Y := by
    have bound : finrank K (rowSpace Y) ≤ finrank K Y := by
      unfold Y familySpan
      rw [map_span]
      apply productRows
      rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
      by_cases h : (p i).y ∈ U
      · exact ⟨0,0,(kill _ h _).trans (by funext j k; simp [simple])⟩
      obtain ⟨y,_,eq⟩ := prod _ h (p i).z
      exact ⟨_,_,eq⟩
    have zmem (i : ℕ) (hi : i ∈ J) : (p i).z ∈ R ⊔ rowSpace Y := by
      by_cases h : (p i).y ∈ U
      · exact mem_sup_left (subset_span (Set.mem_image_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp hi).1,h⟩)))
      obtain ⟨y,nz,eq⟩ := prod _ h (p i).z
      obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
      have one := (by decide : ∀ a : K, a ≠ 0 → a = 1) (y j) hj
      have mem : L (P i) ∈ Y :=
        Submodule.mem_map_of_mem (subset_span (Set.mem_image_of_mem _ hi))
      refine mem_sup_right (subset_span ⟨_,mem,j,?_⟩)
      change L (simple (p i).y (p i).z) j = _
      rw [eq]
      funext k
      simp [simple,one]
    rw [← sameRows s p V G all]
    have incl : rowSpace (G.map (cm (expand J p))) ≤ R ⊔ rowSpace Y := by
      apply span_le.mpr
      rintro _ ⟨_,⟨h,_,rfl⟩,j,rfl⟩
      change Contraction (expand J p) h j ∈ _
      rw [reconstruct,Finset.sum_apply]
      apply Submodule.sum_mem
      intro i hi
      exact Submodule.smul_mem _ ((p i).y j) (zmem i (mem_filter.mp hi).1)
    have h := finrank_sup_add_finrank_inf_eq R (rowSpace Y)
    have b : finrank K R ≤ I.card := familyBound I _
    exact (finrank_mono incl).trans ((Nat.le_add_right _ _).trans
      (h.le.trans (Nat.add_le_add b bound)))
  have zeroJ (h) (hh : h ∈ G) : L (Contraction (expand J p) h) = 0 := by
    rw [restrictEq s p V h (all h hh)]
    exact zero h hh
  obtain ⟨H,subH,lo,hi⟩ := insideDimension J p I inside L
    (fun i hi => kill _ (mem_filter.mp hi).2 _) G zeroJ (finrank K Y) le_rfl
  change I.card ≤ 6 at six
  have h2 : 2 ≤ finrank K H := by omega
  have m := plane H subH h2
  rw [← sameRows s p V H (fun h hh => all h (subH hh))] at m
  exact (by omega : ¬7 ≤ I.card) (m.trans hi)

end Sudriter.Higher
