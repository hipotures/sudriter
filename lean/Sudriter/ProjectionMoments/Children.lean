module
public import Sudriter.ProjectionMoments.Grid

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors
open scoped Classical

variable {v n t x L : ℕ}

def GridFloor (n a b L : ℕ) := ∀ r, Grid n a b r → L ≤ r

private def row (M : Mat n x) (p : Blocks v x) : Vec (Blocks v n) :=
  fun i => if p.1 = i.1 then M i.2 p.2 else 0

private def decode (N : Mat x n) : Vec (Out n t) →ₗ[K] Vec (Out x t) where
  toFun w p := ∑ i, N p.1 i * w (i,p.2)
  map_add' _ _ := by funext p; simp [mul_add,sum_add_distrib]
  map_smul' c w := by funext p; simp [mul_sum,mul_left_comm]

private lemma row_orth {J : Submodule K (Vec (Fin n))} (p : Strip (orthE J) x)
    (i : Blocks v x) : row p.inc i ∈ orthA (Expansion.labels J) := by
  intro w hw
  have H := p.mem (Pi.single i.2 1)
  rw [Matrix.mulVec_single_one] at H
  simpa [dotE,Fintype.sum_prod_type,row,mul_ite] using H _ (hw i.1)

private lemma decode_sub {J : Submodule K (Vec (Fin n))} (p : Strip (orthE J) x)
    (i : Blocks v x) (b : Blocks v t) :
    decode p.pr (Substitution (block v n t) (row p.inc) i b) = block v x t i b := by
  have E (a : Fin n) (k : Fin t) :
      Substitution (block v n t) (row p.inc) i b (a,k) =
        if i.1 = b.1 ∧ k = b.2 then p.inc a i.2 else 0 := by
    by_cases h : i.1 = b.1 <;> by_cases he : k = b.2 <;>
      simp [Substitution,Contraction,Fintype.sum_prod_type,row,block,Pi.single_apply,
        ite_mul,mul_ite,h,he]
  funext ⟨j,k⟩
  have he : ∑ a, p.pr j a * p.inc a i.2 = if j = i.2 then 1 else 0 := by
    rw [← Matrix.mul_apply,p.pi,Matrix.one_apply]
  by_cases h : i.1 = b.1 <;> by_cases h' : k = b.2 <;>
    simp [decode,E,h,h',he,block,Pi.single_apply]

/-- Every plane used by the support budget is covered by the same smaller
grid. The coordinate map acts contragrediently on the shared index. -/
theorem child (J : Submodule K (Vec (Fin n))) (hL : 0 < L)
    (h : GridFloor (n - finrank K J) (v+1) t L) : Nonempty (Expansion.Child J v t L) := by
  let k := n - finrank K J
  have hd : finrank K (orthE J) = k := by
    have H := finrank_add_finrank_orthE J
    rw [Fintype.card_fin] at H
    exact Nat.eq_sub_of_add_eq' H
  have H := strip (orthE J)
  rw [hd] at H
  obtain ⟨p⟩ := H
  let e : Blocks v k ≃ Fin (k*(v+1)) :=
    Fintype.equivFinOfCardEq (by simp [Blocks,mul_comm])
  let g : Out k t ≃ Fin (k*t) := Fintype.equivFinOfCardEq (by simp [Out])
  refine ⟨(row p.inc) ∘ e.symm,fun i => row_orth p _, (LinearMap.funLeft K K g.symm).comp
    (decode p.pr),hL,?_⟩
  intro fits
  obtain ⟨s,w,hs,eq⟩ := fits
  suffices he : Fits (block v k t) (L-1) by
    have := h _ (grid_of_block he)
    omega
  refine ⟨s,fun i => ⟨(w i).x ∘ e,(w i).y,(w i).z ∘ g⟩,hs,?_⟩
  funext i b c
  have hh := congrFun (congrFun (congrFun eq (e i)) b) (g c)
  change decode p.pr (Substitution (block v n t) ((row p.inc) ∘ e.symm) (e i) b)
    (g.symm (g c)) = _ at hh
  rw [Equiv.symm_apply_apply] at hh
  unfold Substitution at hh
  rw [Function.comp_apply,Equiv.symm_apply_apply] at hh
  exact (congrFun (decode_sub p i b) c).symm.trans hh

def Prefix (n t v r J : ℕ) :=
  ∀ j, 1 ≤ j → j ≤ J → ∃ L, 0 < L ∧ GridFloor (n-j) (v+1) t L ∧ r < L+j*t+v*j

theorem Prefix.loss {r J : ℕ} (h : Prefix n t v r J) : Expansion.Loss n t v r J := by
  intro j hj hJ
  obtain ⟨L,hL,hg,hlt⟩ := h j hj hJ
  exact Or.inl ⟨L,hlt,fun S he => child S hL (by rwa [he])⟩

end Sudriter.ProjectionMoments
