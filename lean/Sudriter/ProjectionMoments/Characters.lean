module
public import Sudriter.ProjectionMoments.Gaussian
public import Sudriter.ProjectionMoments.Inversion
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule
open scoped Matrix Classical

variable {a b j : ℕ}

def sign (x : K) : ℤ := if x = 0 then 1 else -1

@[simp] lemma sign_zero : sign 0 = 1 := rfl
@[simp] lemma sign_sq (x : K) : sign x * sign x = 1 := by
  unfold sign; split <;> decide

lemma sign_add : ∀ x y : K, sign (x + y) = sign x * sign y := by decide

/-- Translation cancels a nontrivial binary character. -/
theorem sum_sign {V : Type} [AddCommGroup V] [Module K V] [Fintype V] (f : V →ₗ[K] K) :
    ∑ x, sign (f x) = if f = 0 then (Fintype.card V : ℤ) else 0 := by
  split
  · subst f
    simp
  next h =>
    obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! h0
      exact h (LinearMap.ext h0)
    have e := Equiv.sum_comp (Equiv.addLeft x) (fun y => sign (f y))
    simp only [Equiv.coe_addLeft,map_add,sign_add,← mul_sum,
      show sign (f x) = -1 from ite_eq_right hx] at e
    omega

def rankSet (a b j : ℕ) := univ.filter fun X : Mat a b => X.rank = j
@[simp] lemma mem_rankSet {X : Mat a b} : X ∈ rankSet a b j ↔ X.rank = j := by simp [rankSet]

def columns (X : Mat a b) := span K (Set.range X.col)

theorem rank_columns (X : Mat a b) : X.rank = finrank K (columns X) :=
  X.rank_eq_finrank_span_cols

lemma col_mem (X : Mat a b) (j : Fin b) : X.col j ∈ columns X := subset_span ⟨j,rfl⟩

lemma rank_bound (X : Mat a b) : X.rank ≤ min a b := by
  simpa using le_min X.rank_le_card_height X.rank_le_card_width

lemma rank_zero_iff (X : Mat a b) : X.rank = 0 ↔ X = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ Matrix.rank_zero⟩
  rw [rank_columns,Submodule.finrank_eq_zero] at h
  ext i j
  have h' := col_mem X j
  rw [h,mem_bot] at h'
  exact congrFun h' i

def oneCol (j : Fin b) : Vec (Fin a) →ₗ[K] Mat a b where
  toFun x := Matrix.of fun i k => if k = j then x i else 0
  map_add' x y := by ext i k; by_cases h : k = j <;> simp [h]
  map_smul' c x := by ext i k; by_cases h : k = j <;> simp [h]

def label (f : Mat a b →ₗ[K] K) : Vec (Fin a) →ₗ[K] Vec (Fin b) :=
  LinearMap.pi fun j => f.comp (oneCol j)

lemma eval_label (f : Mat a b →ₗ[K] K) (X : Mat a b) :
    f X = ∑ j, label f (X.col j) j := by
  have e : X = ∑ j, oneCol j (X.col j) := by
    ext i k
    simp [Matrix.sum_apply,oneCol]
  exact (congrArg f e).trans (map_sum f _ _)

lemma label_zero (f : Mat a b →ₗ[K] K) :
    finrank K (label f).range = 0 ↔ f = 0 := by
  rw [Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
  constructor
  · intro h
    exact LinearMap.ext fun X => by simp [eval_label f X,h]
  · rintro rfl
    ext; rfl

def assemble (b : ℕ) (P : Submodule K (Vec (Fin a))) : (Fin b → P) →ₗ[K] Mat a b where
  toFun x := Matrix.of fun i j => (x j).val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma comp_assemble (P : Submodule K (Vec (Fin a))) (f : Mat a b →ₗ[K] K) :
    f.comp (assemble b P) = 0 ↔ P ≤ (label f).ker := by
  constructor
  · intro h x hx
    apply LinearMap.mem_ker.mpr
    funext j
    let y : Fin b → P := fun k => if k = j then ⟨x,hx⟩ else 0
    have e : oneCol j x = assemble b P y := by
      ext i k
      change (if k = j then x i else 0) = (y k).val i
      by_cases hk : k = j <;> simp [y,hk]
    change f (oneCol j x) = 0
    rw [e]
    exact LinearMap.congr_fun h y
  · intro h
    apply LinearMap.ext
    intro x
    change f (assemble b P x) = 0
    rw [eval_label]
    exact sum_eq_zero fun j _ => congrFun (LinearMap.mem_ker.mp (h (x j).property)) j

lemma column_sum (P : Submodule K (Vec (Fin a))) (f : Mat a b →ₗ[K] K) :
    ∑ X : Mat a b with columns X ≤ P, sign (f X) =
    if P ≤ (label f).ker then (2:ℤ)^(b*finrank K P) else 0 := by
  have e : ∑ x, sign (f.comp (assemble b P) x) =
      ∑ X : Mat a b with columns X ≤ P, sign (f X) := by
    apply sum_bij (fun x _ => assemble b P x)
    · intro x _
      refine mem_filter.mpr ⟨mem_univ _,span_le.mpr ?_⟩
      rintro _ ⟨j,rfl⟩
      exact (x j).property
    · exact fun _ _ _ _ h => funext fun j => Subtype.ext (funext fun i => congrArg (fun M : Mat a b => M i j) h)
    · intro X hX
      exact ⟨fun j => ⟨X.col j,(mem_filter.mp hX).2 (col_mem X j)⟩,mem_univ _,rfl⟩
    · intros; rfl
  rw [← e,sum_sign,comp_assemble,Fintype.card_fun,binary_card (↥P),Fintype.card_fin,
    ← pow_mul,mul_comm (finrank K P)]
  simp

/-- Count the same pairs of a test matrix and an enclosing plane in both orders. -/
lemma incidence (i : ℕ) (f : Mat a b →ₗ[K] K) :
    ∑ X : Mat a b, (above a X.rank i : ℤ) * sign (f X) =
    (gaussian (a-finrank K (label f).range) i : ℤ) * 2^(b*i) := by
  have h := (label f).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at h
  calc
    _ = ∑ X : Mat a b, ∑ P ∈ planes (Vec (Fin a)) i,
        if columns X ≤ P then sign (f X) else 0 := by
      apply sum_congr rfl
      intro X _
      rw [← sum_filter,sum_const,nsmul_eq_mul,above_card,rank_columns,finrank_pi,Fintype.card_fin]
      rfl
    _ = ∑ P ∈ planes (Vec (Fin a)) i,
        if P ≤ (label f).ker then (2:ℤ)^(b*i) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro P hP
      rw [← sum_filter,column_sum,mem_planes.mp hP]
    _ = _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,below_card,
        show a - finrank K (label f).range = finrank K (label f).ker by omega]

/-- Subspace Möbius inversion for the opcode's full range of dimensions.
The inverse triangular matrix is checked in the kernel in `Inversion`. -/
theorem rank_character (ha : a ≤ 7) (hj : j ≤ a) (f : Mat a b →ₗ[K] K) :
    ∑ X ∈ rankSet a b j, sign (f X) = character a b j (finrank K (label f).range) := by
  unfold character
  simp_rw [← incidence _ f, mul_sum]
  rw [sum_comm,rankSet,sum_filter]
  apply sum_congr rfl
  intro X _
  simp_rw [← mul_assoc,← sum_mul]
  rw [inversion ha hj ((rank_bound X).trans (min_le_left _ _)),ite_mul,one_mul,zero_mul]

theorem rankSet_card (ha : a ≤ 7) (hb : b ≤ 7) (hj : j ≤ a) :
    (rankSet a b j).card = number a b j := by
  have e := rank_character ha hj (0 : Mat a b →ₗ[K] K)
  rw [(label_zero _).mpr rfl, character_zero ha hb hj] at e
  simpa using e

lemma label_bound (f : Mat a b →ₗ[K] K) :
    finrank K (label f).range ≤ min a b := by
  simpa using le_min (LinearMap.finrank_range_le (label f)) (label f).range.finrank_le

end Sudriter.ProjectionMoments
