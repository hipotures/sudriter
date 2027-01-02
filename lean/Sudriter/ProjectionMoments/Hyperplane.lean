module
public import Sudriter.ProjectionMoments.Deletion

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule Matrix OutputTransfer
open scoped Classical

variable {a b n r : ℕ} {S : Submodule K (Mat a b)}

def MissingPoint (S : Submodule K (Mat a b)) :=
  ∃ (u : Vec (Fin a)) (v : Vec (Fin b)), u ≠ 0 ∧ v ≠ 0 ∧
    ∀ X ∈ S, dotE u (X *ᵥ v) = 0

lemma MissingPoint.flip (h : MissingPoint S) : MissingPoint (tr S) := by
  obtain ⟨u,v,hu,hv,h⟩ := h
  refine ⟨v,u,hv,hu,fun X hX => ?_⟩
  have H := h _ (mem_tr.mp hX)
  change v ⬝ᵥ (X *ᵥ u) = 0
  rw [dotProduct_mulVec, dotProduct_comm,← mulVec_transpose]
  exact H

def point (u : Vec (Fin a)) (v : Vec (Fin b)) : Mat a b →ₗ[K] K where
  toFun X := dotE u (X *ᵥ v)
  map_add' _ _ := by rw [Matrix.add_mulVec,dotE_add_right]
  map_smul' _ _ := by rw [Matrix.smul_mulVec,dotE_smul_right]; rfl

theorem point_hyperplane (hd : finrank K S + 1 = a*b)
    {u : Vec (Fin a)} {v : Vec (Fin b)} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ X ∈ S, dotE u (X *ᵥ v) = 0) : S = (point u v).ker := by
  have ne : point u v ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    change u i ≠ 0 at hi
    change v j ≠ 0 at hj
    intro hz
    have H := LinearMap.congr_fun hz (single i j 1)
    change dotE u ((single i j (1:K)) *ᵥ v) = 0 at H
    simp [dotE,mulVec,dotProduct,single_apply,ite_and,hi,hj] at H
  have hl := (point u v).finrank_range_add_finrank_ker
  have hm := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp (mt LinearMap.range_eq_bot.mp ne))
  rw [dim_mat] at hl
  exact eq_of_le_of_finrank_le (fun X hX => LinearMap.mem_ker.mpr (h X hX)) (by omega)

theorem missing_column (hd : finrank K S + 1 = a*b) (hc : Concise S) (h : Realizes n S r)
    (hm : MissingPoint S) : ∃ t, t+n = r ∧ Grid n a (b-1) t := by
  obtain ⟨u,v,hu,hv,he⟩ := hm
  let P := K ∙ v
  have hp := strip P
  have hq := strip (orthE P)
  have he' : finrank K P = 1 := finrank_span_singleton hv
  have H := finrank_add_finrank_orthE P
  rw [Fintype.card_fin,he'] at H
  rw [he'] at hp
  rw [Nat.eq_sub_of_add_eq' H] at hq
  obtain ⟨p⟩ := hp
  obtain ⟨q⟩ := hq
  apply drop_column hc h p q
  intro X
  rw [point_hyperplane hd hu hv he]
  have h0 : q.incᵀ *ᵥ v = 0 := by
    funext j
    have hw := q.mem (Pi.single j 1) v (mem_span_singleton_self v)
    rw [mulVec_single_one,dotE_comm] at hw
    exact hw
  change dotE u ((X * q.incᵀ) *ᵥ v) = 0
  rw [← mulVec_mulVec,h0,mulVec_zero,dotE_zero_right]

theorem rank_one_price (hd : finrank K S + 1 = a*b) (hc : Concise S) (h : Realizes n S r)
    (hm : MissingPoint S) {L R : ℕ}
    (hl : GridFloor n (a-1) b L) (hr : GridFloor n a (b-1) R) :
    n + max L R ≤ r := by
  obtain ⟨i,hi,gi⟩ := missing_column hd hc h hm
  have hd' : finrank K (tr S) + 1 = b*a := by rw [tr_dim,hd,mul_comm]
  obtain ⟨j,hj,gj⟩ := missing_column hd' hc.flip ((transpose_iff _).mp h) hm.flip
  have := hl _ gj.flip
  have := hr _ gi
  omega

end Sudriter.ProjectionMoments
