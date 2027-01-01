module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Sudriter.ConditionalPrices
public import Sudriter.Rules.Concision
@[expose] public section
noncomputable section
namespace Sudriter.Inverse
open Finset Module Submodule
open scoped Classical
variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype I]

theorem rankAdd (X Y : Matrix B C K) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  simp only [Matrix.rank_eq_finrank_span_cols]
  refine le_trans (finrank_mono (show span K (Set.range (X+Y).col) ≤
    span K (Set.range X.col) ⊔ span K (Set.range Y.col) from ?_)) ?_
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact mem_sup.mpr ⟨_,subset_span (Set.mem_range_self (f:=X.col) j),
      _,subset_span (Set.mem_range_self (f:=Y.col) j),rfl⟩
  rw [← finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right _ _

theorem residual [DecidableEq I] (U : Matrix B I K) (V : Matrix I C K)
    (M : Matrix B C K) (G : Matrix C B K) (fac : U*V = M) (inner : M*G*M = M) :
    (1 - V*G*U).rank + M.rank ≤ Fintype.card I := by
  have id : (1 - V*G*U)*(V*G*M) = 0 := by
    have eq : U*(V*G*M) = M := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,fac,inner]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc (V*G) U,eq,sub_self]
  have m : M.rank ≤ (V*G*M).rank := by
    have eq : U*(V*G*M) = M := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,fac,inner]
    have h := Matrix.rank_mul_le_right U (V*G*M)
    rwa [eq] at h
  have out := Matrix.rank_mul_ge (1 - V*G*U) (V*G*M)
  rw [id,Matrix.rank_zero] at out
  omega

def slice (T : TensorF2 A B C) (h : Vec A) : Matrix B C K :=
  Matrix.of (Contraction T h)

def left (p : ℕ → Product A B C) (W : Finset ℕ) : Matrix B W K :=
  Matrix.of fun b i => (p i.val).y b

def right (p : ℕ → Product A B C) (W : Finset ℕ) : Matrix W C K :=
  Matrix.of fun i c => (p i.val).z c

omit [Fintype B] [Fintype C] in
theorem factor (s : Finset ℕ) (p : ℕ → Product A B C) (h : Vec A) :
    left p (active s p h) * right p (active s p h) = slice (expand s p) h := by
  ext j k
  simp only [slice,Matrix.of_apply,Higher.reconstruct,Finset.sum_apply,simple,
    Matrix.mul_apply,left,right]
  exact Finset.sum_attach (active s p h) (fun i => (p i).y j * (p i).z k)

theorem compressed (s J : Finset ℕ) (p : ℕ → Product A B C) (h : Vec A)
    (G : Matrix C B K) (sub : J ⊆ active s p h)
    (inner : let M := slice (expand s p) h; M*G*M = M) :
    (1 - right p J*G*left p J).rank + (slice (expand s p) h).rank ≤ (active s p h).card := by
  let f : J → active s p h := fun i => ⟨i.val,sub i.property⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun t : active s p h => t.val) e)
  let R := 1 - right p (active s p h) * G * left p (active s p h)
  have he : R.submatrix f f = 1 - right p J * G * left p J := by
    ext i j
    simp only [R,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.one_apply,inj.eq_iff]
    rfl
  have shr := R.rank_submatrix_le f f
  rw [he] at shr
  have h0 := residual _ _ _ G (factor s p h) inner
  rw [Fintype.card_coe] at h0
  exact (Nat.add_le_add_right shr _).trans h0

theorem three (s J : Finset ℕ) (p : ℕ → Product A B C) (x y z : Vec A)
    (G H L : Matrix C B K) (rel : G + H + L = 0)
    (sx : J ⊆ active s p x) (sy : J ⊆ active s p y) (sz : J ⊆ active s p z)
    (gx : let M := slice (expand s p) x; M*G*M = M)
    (gy : let M := slice (expand s p) y; M*H*M = M)
    (gz : let M := slice (expand s p) z; M*L*M = M) :
    J.card + ((slice (expand s p) x).rank + (slice (expand s p) y).rank +
        (slice (expand s p) z).rank) ≤
      (active s p x).card + (active s p y).card + (active s p z).card := by
  let R := fun D : Matrix C B K => 1 - right p J * D * left p J
  have id : R G + R H + R L = 1 := by
    have e : (1 : Matrix J J K) + 1 = 0 := by
      ext i j
      exact (by decide : ∀ x : K, x+x=0) _
    unfold R
    rw [sub_add_sub_comm,sub_add_sub_comm,e,zero_add,← Matrix.add_mul,
        ← Matrix.mul_add,← Matrix.add_mul,← Matrix.mul_add,rel,Matrix.mul_zero,Matrix.zero_mul,sub_zero]
  have ra := (rankAdd (R G + R H) (R L)).trans (Nat.add_le_add_right (rankAdd (R G) (R H)) _)
  rw [id,Matrix.rank_one,Fintype.card_coe] at ra
  unfold R at ra
  have a := compressed s J p x G sx gx
  have b := compressed s J p y H sy gy
  have c := compressed s J p z L sz gz
  omega

end Sudriter.Inverse
