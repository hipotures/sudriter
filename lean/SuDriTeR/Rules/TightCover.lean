module
public import SuDriTeR.Rules.Flag
public import SuDriTeR.Rules.Quotient
@[expose] public section
noncomputable section
namespace SuDriTeR
open Finset Module Submodule
variable {A B C : Type}

theorem expandFromSpan (T : TensorF2 A B C) (s : Finset ℕ) (x : ℕ → Vec A)
    (y : ℕ → Vec B)
    (h : slices T ≤ familySpan s (fun i => simple (x i) (y i))) :
    ∃ z : ℕ → Vec C, T = expand s (fun i => ⟨x i, y i, z i⟩) := by
  have coeff : ∀ k, ∃ d : ℕ → K, (∑ i ∈ s, d i • simple (x i) (y i)) =
      (fun a b => T a b k) := by
    intro k
    exact (mem_span_image_finset_iff_exists_fun' K).mp
      (h (subset_span (Set.mem_range_self k)))
  choose d hd using coeff
  refine ⟨fun i k => d k i, ?_⟩
  funext a b k
  have e := congrFun (congrFun (hd k) a) b
  simpa [expand,simple,mul_comm] using e.symm

/-- A slice-space automorphism transports even the named summands.
    The reconstructed third factors may include zeros. -/
theorem transportProducts (s : Finset ℕ) (p : ℕ → Product A B C)
    (g : Vec A → Vec A) (f : MatrixF2 A B →ₗ[K] MatrixF2 A B)
    (acts : ∀ x y, f (simple x y) = simple (g x) y)
    (stable : slices (expand s p) ≤ (slices (expand s p)).map f) :
    ∃ z : ℕ → Vec C, expand s p = expand s (fun i => ⟨g (p i).x,(p i).y,z i⟩) := by
  apply expandFromSpan
  refine stable.trans ((map_mono (slices_le s p)).trans ?_)
  unfold familySpan
  rw [map_span]
  apply span_mono
  rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
  exact ⟨i,hi,(acts _ _).symm⟩

theorem tightProjection [Fintype A] [Fintype B] (s : Finset ℕ) (p : ℕ → Product A B C)
    (tight : s.card ≤ finrank K (slices (expand s p)))
    {i : ℕ} (hi : i ∈ s) (nz : (p i).x ≠ 0) :
    (p i).y ∈ rowSpace (slices (expand s p)) := by
  have e := Submodule.eq_of_le_of_finrank_le (slices_le s p) ((familyBound _ _).trans tight)
  obtain ⟨j,hj⟩ : ∃ j, (p i).x j ≠ 0 := Function.ne_iff.mp nz
  let U := rowSpace (slices (expand s p))
  have h : (p i).x j • (p i).y ∈ U := by
    apply subset_span
    refine ⟨products p i,?_,j,rfl⟩
    rw [e]
    exact subset_span (Set.mem_image_of_mem _ hi)
  have := U.smul_mem ((p i).x j)⁻¹ h
  rwa [inv_smul_smul₀ hj] at this

theorem sharedTerm {X : Type} [DecidableEq X] (s u v : Finset X) (r k : ℕ)
    (cap : s.card ≤ r) (us : u ⊆ s) (vs : v ⊆ s) (a : k ≤ u.card) (b : k ≤ v.card)
    (over : r < 2*k) : ∃ i ∈ u, i ∈ v := by
  have h := card_le_card (union_subset us vs)
  have e := card_union_add_card_inter u v
  obtain ⟨i,ih⟩ := card_pos.mp (show 0 < (u ∩ v).card by omega)
  exact ⟨i, (mem_inter.mp ih).1,(mem_inter.mp ih).2⟩

theorem tightCover (s u v w : Finset ℕ) (r k : ℕ) (cap : s.card ≤ r)
    (us : u ⊆ s) (vs : v ⊆ s) (ws : w ⊆ s)
    (cover : ∀ i ∈ s, i ∉ u ∨ i ∉ v ∨ i ∉ w)
    (a : k ≤ u.card) (b : k ≤ v.card) (c : k ≤ w.card)
    (over : r < 2*k) (small : 2*r < 3*k+2)
    (uv : u.card = k → v.card = k → ∀ i ∈ u, i ∉ v)
    (vw : v.card = k → w.card = k → ∀ i ∈ v, i ∉ w)
    (uw : u.card = k → w.card = k → ∀ i ∈ u, i ∉ w) : False := by
  have costs : ∀ t : Finset ℕ, t ⊆ s → t.card = ∑ i ∈ s, if i ∈ t then 1 else 0 := by
    intro t sub
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  have total : u.card + v.card + w.card ≤ 2*r := by
    rw [costs u us,costs v vs,costs w ws,← sum_add_distrib,← sum_add_distrib]
    apply le_trans (b := ∑ _ ∈ s, 2)
    · apply sum_le_sum
      intro i hi
      rcases cover i hi with h|h|h <;> simp only [ite_eq_right h] <;> split_ifs <;> omega
    · simp only [sum_const,smul_eq_mul]
      omega
  obtain ⟨i,hi,ji⟩ := sharedTerm s u v r k cap us vs a b over
  obtain ⟨j,hj,jj⟩ := sharedTerm s v w r k cap vs ws b c over
  obtain ⟨l,hl,jl⟩ := sharedTerm s u w r k cap us ws a c over
  have p := fun e f => uv e f i hi ji
  have q := fun e f => vw e f j hj jj
  have t := fun e f => uw e f l hl jl
  by_cases hu : u.card = k
  · by_cases hv : v.card = k
    · exact p hu hv
    · exact t hu (by omega)
  · exact q (by omega) (by omega)
end SuDriTeR
