module
public import Sudriter.Rules.TightCover
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace Sudriter
open Module Submodule Finset

variable {B C : Type} [Fintype B] [Fintype C]

/-- The B support of a space of B by C contraction matrices. -/
def coverColumns (U : Submodule K (MatrixF2 B C)) : Submodule K (Vec B) :=
  ⨆ M : U, colSpan M.val

/-- Each basis matrix contributes at most the common B dimension to the
joint C support. -/
theorem coverProductBound (U : Submodule K (MatrixF2 B C)) :
    finrank K (rowSpace U) ≤ finrank K U * finrank K (coverColumns U) := by
  classical
  have bound (t : Finset (MatrixF2 B C)) (sub : (↑t : Set (MatrixF2 B C)) ⊆ U) :
      finrank K (rowSpace (span K (↑t : Set (MatrixF2 B C)))) ≤ t.card * finrank K (coverColumns U) := by
    induction t using Finset.induction_on with
    | empty =>
      have le : rowSpace (span K (↑(∅ : Finset (MatrixF2 B C)) : Set (MatrixF2 B C))) ≤ ⊥ := by
        apply rowsOfSpan
        simp
      simpa using finrank_mono le
    | @insert M t hm ih =>
      have mem : M ∈ U := sub (mem_insert_self _ _)
      have tc : (↑t : Set (MatrixF2 B C)) ⊆ U := fun _ hx => sub (mem_insert_of_mem hx)
      let R := rowSpace (span K (↑t : Set (MatrixF2 B C)))
      let S := colSpan (fun c b => M b c)
      have incl : rowSpace (span K (↑(insert M t) : Set (MatrixF2 B C))) ≤ R ⊔ S := by
        apply rowsOfSpan
        intro X hx i
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_sup_right (subset_span (Set.mem_range_self i))
        exact mem_sup_left (subset_span ⟨X,subset_span hx,i,rfl⟩)
      have transpose := Matrix.rank_transpose (Matrix.of M)
      rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols] at transpose
      have small : finrank K S ≤ finrank K (coverColumns U) := by
        have le : colSpan M ≤ coverColumns U :=
          le_iSup (fun X : U => colSpan X.val) ⟨M,mem⟩
        exact transpose.le.trans (finrank_mono le)
      rw [card_insert_of_notMem hm,add_mul,one_mul]
      exact (finrank_mono incl).trans ((finrank_add_le_finrank_add_finrank R S).trans
        (Nat.add_le_add (ih tc) small))
  obtain ⟨t,sub,size,gen,_⟩ := exists_finset_span_eq_linearIndepOn K (U : Set (MatrixF2 B C))
  have b := bound t sub
  rw [gen, size, span_eq] at b
  exact b

/-- Projections keep their A contraction spaces inside the original one.
Disjoint B supports force the corresponding A contraction spaces to be disjoint. -/
theorem coverPairBound (P U V : Submodule K (MatrixF2 B C))
    (u : U ≤ P) (v : V ≤ P) (d : Disjoint (coverColumns U) (coverColumns V)) :
    finrank K U + finrank K V ≤ finrank K P ∧
    finrank K (coverColumns U) + finrank K (coverColumns V) ≤ Fintype.card B := by
  have zero : U ⊓ V = ⊥ := by
    apply eq_bot_iff.mpr
    intro M h
    change M = 0
    funext b c
    have mem (W : Submodule K (MatrixF2 B C)) (hw : M ∈ W) :
        (fun i => M i c) ∈ coverColumns W := by
      have le : colSpan M ≤ coverColumns W :=
        le_iSup (fun X : W => colSpan X.val) ⟨M,hw⟩
      exact le (subset_span (Set.mem_range_self c))
    exact congrFun (Submodule.disjoint_def.mp d _ (mem U h.1) (mem V h.2)) b
  constructor
  · rw [← finrank_sup_add_finrank_inf_eq,zero,finrank_bot,add_zero]
    exact finrank_mono (sup_le u v)
  rw [← finrank_sup_add_finrank_inf_eq,d.eq_bot,finrank_bot,add_zero,← finrank_pi K]
  exact Submodule.finrank_le _

/-- The arithmetic used by the dispatcher is necessary for the three
projections accepted by TightCover, in their current orientation. -/
theorem tightCoverRoom (P U V W : Submodule K (MatrixF2 B C)) (a r k : ℕ)
    (dim : finrank K P ≤ a) (u : U ≤ P) (v : V ≤ P) (w : W ≤ P)
    (uv : Disjoint (coverColumns U) (coverColumns V))
    (uw : Disjoint (coverColumns U) (coverColumns W))
    (vw : Disjoint (coverColumns V) (coverColumns W))
    (ku : finrank K (rowSpace U) = k) (kv : finrank K (rowSpace V) = k)
    (kw : finrank K (rowSpace W) = k) (over : r < 2*k) (small : 2*r < 3*k+2) :
    max (r / 2 + 1) ((2*r + 1) / 3) ≤ (a / 2) * (Fintype.card B / 2) := by
  have ab := coverPairBound P U V u v uv
  have ac := coverPairBound P U W u w uw
  have bc := coverPairBound P V W v w vw
  have choice :
      (finrank K U ≤ a/2 ∧ finrank K (coverColumns U) ≤ Fintype.card B/2) ∨
      (finrank K V ≤ a/2 ∧ finrank K (coverColumns V) ≤ Fintype.card B/2) ∨
      (finrank K W ≤ a/2 ∧ finrank K (coverColumns W) ≤ Fintype.card B/2) := by omega
  apply le_trans (b:=k) (by omega)
  rcases choice with hu | hv | hw
  · exact ku.ge.trans ((coverProductBound U).trans (Nat.mul_le_mul hu.1 hu.2))
  · exact kv.ge.trans ((coverProductBound V).trans (Nat.mul_le_mul hv.1 hv.2))
  · exact kw.ge.trans ((coverProductBound W).trans (Nat.mul_le_mul hw.1 hw.2))

variable {A D E F : Type} [Fintype A]

def coverSlices (T : TensorF2 A B C) := span K (Set.range T)

omit [Fintype B] [Fintype C] in
theorem coverProjection (T : TensorF2 A B C) (f : D → Vec A) :
    coverSlices (Substitution T f) ≤ coverSlices T := by
  apply span_le.mpr
  rintro _ ⟨d,rfl⟩
  have eq : Substitution T f d = ∑ i, f d i • T i := by
    funext j k
    simp [Substitution,Contraction]
  change Substitution T f d ∈ coverSlices T
  rw [eq]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (subset_span (Set.mem_range_self i)))

theorem tightCoverFilter (T : TensorF2 A B C) (f : D → Vec A) (g : E → Vec A) (h : F → Vec A)
    (r k : ℕ) (over : r < 2*k) (small : 2*r < 3*k+2) :
    let U := coverSlices (Substitution T f)
    let V := coverSlices (Substitution T g)
    let W := coverSlices (Substitution T h)
    Disjoint (coverColumns U) (coverColumns V) →
    Disjoint (coverColumns U) (coverColumns W) →
    Disjoint (coverColumns V) (coverColumns W) →
    finrank K (rowSpace U) = k → finrank K (rowSpace V) = k → finrank K (rowSpace W) = k →
    max (r / 2 + 1) ((2*r + 1) / 3) ≤ (Fintype.card A / 2) * (Fintype.card B / 2) := by
  intro U V W uv uw vw ku kv kw
  apply tightCoverRoom (coverSlices T) U V W _ r k _ (coverProjection T f)
    (coverProjection T g) (coverProjection T h) uv uw vw ku kv kw over small
  classical
  have sub : coverSlices T ≤ span K (↑(univ.image T) : Set (MatrixF2 B C)) := by
    apply span_mono
    rintro _ ⟨i,rfl⟩
    exact mem_image_of_mem T (mem_univ i)
  exact (finrank_mono sub).trans ((finrank_span_finset_le_card (R:=K) (univ.image T)).trans
    (card_image_le.trans (card_univ.le)))
end Sudriter
