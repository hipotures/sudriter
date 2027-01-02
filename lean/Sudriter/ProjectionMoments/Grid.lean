module
public import Sudriter.ProjectionMoments.Spectrum

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule Matrix CoupledConductors
open scoped Classical

variable {a b n t v r : ℕ}

lemma pad_terms {A B C : Type} {T : TensorF2 A B C} (h : Fits T r) :
    ∃ p : Fin r → Product A B C, ∀ i j k, T i j k =
      ∑ l, (p l).x i * (p l).y j * (p l).z k := by
  obtain ⟨s,p,hs,rfl⟩ := h
  let e := (Fin.castLE hs) ∘ (Fintype.equivFinOfCardEq (Fintype.card_coe s))
  have hi : Function.Injective e := (Fin.castLE_injective hs).comp (Equiv.injective _)
  let q := Function.extend e (fun i => p i.val) (fun _ => ⟨0,0,0⟩)
  refine ⟨q,fun i j k => ?_⟩
  unfold expand
  rw [← sum_attach]
  change ∑ l : ↥s, (p l).x i * (p l).y j * (p l).z k = _
  apply Fintype.sum_of_injective e hi
  · intro l hl
    simp [q,Function.extend_apply' _ _ _ hl]
  · intro l
    rw [show q (e l) = p l from hi.extend_apply _ _ l]

lemma asFits {A B C : Type} {T : TensorF2 A B C} (p : Fin r → Product A B C)
    (h : ∀ i j k, T i j k = ∑ l, (p l).x i * (p l).y j * (p l).z k) : Fits T r := by
  refine ⟨range r,fun l => if e : l < r then p ⟨l,e⟩ else ⟨0,0,0⟩,by simp,?_⟩
  funext i j k
  rw [h,expand,← Fin.sum_univ_eq_sum_range]
  simp

def basisMat (i : Out a b) : Mat a b := single i.1 i.2 1

def byEntries (p : Fin r → Vec (Out a b)) : Mat a b →ₗ[K] Vec (Fin r) where
  toFun X l := ∑ i : Out a b, X i.1 i.2 * p l i
  map_add' _ _ := by ext; simp [add_mul,sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_sum,mul_assoc]

lemma byEntries_basis (p : Fin r → Vec (Out a b)) (i : Out a b) (l : Fin r) :
    byEntries p (basisMat i) l = p l i := by
  change ∑ j : Out a b, single i.1 i.2 (1:K) j.1 j.2 * p l j = _
  simp [single_apply,← Prod.ext_iff]

lemma basis_sum (X : Mat a b) : X = ∑ i : Out a b, X i.1 i.2 • basisMat i := by
  ext i j
  simp [basisMat,Matrix.sum_apply,single_apply,Fintype.sum_prod_type,ite_and]

lemma full_of_basis (d : Scheme n a b r)
    (h : ∀ (i : Out a b) (j : Out b n) (k : Out n a),
      (basisMat i * basisMat j * basisMat k).trace =
      ∑ l, d.x (basisMat i) l * d.y (basisMat j) l * d.z (basisMat k) l) : d.Full := by
  intro X _ Y Z
  rw [basis_sum X,basis_sum Y,basis_sum Z]
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,
    map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma block_trace (i : Out (v+1) t) (j : Out t n) (k : Out n (v+1)) :
    (basisMat i * basisMat j * basisMat k).trace = block v n t k.swap i j.swap := by
  rw [trace_mul_cycle]
  unfold basisMat
  by_cases e : k.2 = i.1
  · rw [e,single_mul_single_same,trace_single_mul]
    rcases j with ⟨j,l⟩
    simp [single_apply,block,e,Pi.single_apply,and_comm]
  · rw [single_mul_single_of_ne _ _ _ _ e]
    simp [block,e]

theorem grid_of_block (h : Fits (block v n t) r) : Grid n (v+1) t r := by
  obtain ⟨p,hp⟩ := pad_terms h
  let d : Scheme n (v+1) t r := ⟨byEntries fun l => (p l).y,
    byEntries fun l j => (p l).z j.swap,byEntries fun l k => (p l).x k.swap⟩
  refine ⟨d,full_of_basis d fun i j k => ?_⟩
  simp only [d,byEntries_basis,block_trace,hp]
  exact sum_congr rfl fun _ _ => by ring

theorem block_of_grid (h : Grid n (v+1) t r) : Fits (block v n t) r := by
  obtain ⟨d,hd⟩ := h
  apply asFits (r := r) fun l => ⟨fun k => d.z (basisMat k.swap) l,
    fun i => d.x (basisMat i) l,fun j => d.y (basisMat j.swap) l⟩
  intro k i j
  rw [← show (basisMat i * basisMat j.swap * basisMat k.swap).trace = block v n t k i j from
    block_trace i j.swap k.swap,hd _ mem_top]
  exact sum_congr rfl fun _ _ => by ring

lemma grid_flat (h : Grid n a b r) (hn : 0 < n) : a*b ≤ r := by
  obtain ⟨d,hd⟩ := h
  have he := LinearMap.finrank_le_finrank_of_injective (hd.injective hn)
  rwa [dim_mat,finrank_pi,Fintype.card_fin] at he

theorem grid_lower {a' : ℕ} (h : Grid n a b r) (ha : a' ≤ a) : Grid n a' b r := by
  obtain ⟨d,hd⟩ := h
  let P := Submodule.span K (Set.range fun i : Fin a' => (Pi.single (Fin.castLE ha i) 1 : Vec (Fin a)))
  have hp : finrank K P = a' := by
    have H := (Pi.basisFun K (Fin a)).linearIndependent.comp _ (Fin.castLE_injective ha)
    have E : (Pi.basisFun K (Fin a) : Fin a → Vec (Fin a)) = fun i => Pi.single i 1 := by
      funext i; exact Pi.basisFun_apply _ _ _
    rw [E] at H
    exact (finrank_span_eq_card H).trans (Fintype.card_fin _)
  obtain ⟨p⟩ := strip P
  have he : Grid n b (finrank K P) r := ⟨_,p.full hd.flip⟩
  rw [hp] at he
  exact he.flip

end Sudriter.ProjectionMoments
