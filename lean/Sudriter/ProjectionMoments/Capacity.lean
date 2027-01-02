module
public import Sudriter.ProjectionMoments.Characters

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule
open scoped Classical

variable {a b j : ℕ}

def population (S : Submodule K (Mat a b)) (j : ℕ) :=
  ((rankSet a b j).filter (· ∈ S)).card

lemma population_bound (S : Submodule K (Mat a b)) (hj : 0 < j) :
    population S j ≤ 2 ^ finrank K S - 1 := by
  let T := univ.filter (· ∈ S)
  have hc : T.card = 2 ^ finrank K S := by
    rw [← binary_card (↥S), Fintype.card_subtype]
  rw [← hc,← card_erase_of_mem (show (0 : Mat a b) ∈ T by simp [T])]
  apply card_le_card
  intro X hX
  obtain ⟨h,h'⟩ := mem_filter.mp hX
  exact mem_erase.mpr ⟨fun e => hj.ne ((rank_zero_iff X).mpr e ▸ mem_rankSet.mp h),
    mem_filter.mpr ⟨mem_univ _,h'⟩⟩

/-- Multiply by the order of the annihilator before comparing. The division
in the checker is the floor of a signed quotient. -/
theorem annihilator (S : Submodule K (Mat a b)) (ha : a ≤ 7) (hb : b ≤ 7) (hj : j ≤ a)
    (u : ℤ) (hu : ∀ k, 0 < k → k ≤ min a b → character a b j k ≤ u) :
    let h := a*b - finrank K S
    (population S j : ℤ) * 2^h ≤ number a b j + (2^h - 1)*u := by
  intro h
  let A := S.dualAnnihilator
  let : Fintype ↥A := Fintype.ofInjective
    (fun f : A => (f.val : Mat a b → K)) (fun _ _ h => Subtype.ext (LinearMap.ext (congrFun h)))
  have hc : (Fintype.card ↥A : ℤ) = 2^h := by
    have H := Subspace.finrank_add_finrank_dualAnnihilator_eq S
    rw [dim_mat] at H
    rw [binary_card,show finrank K ↥A = h by unfold h A; omega]
    simp
  have H (X : Mat a b) : ∑ f : A, sign (f.val X) = if X ∈ S then (2:ℤ)^h else 0 := by
    let l := (Module.Dual.eval K (Mat a b) X).comp A.subtype
    have he : l = 0 ↔ X ∈ S := by
      rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
      exact ⟨fun e f hf => LinearMap.congr_fun e ⟨f,hf⟩,fun e =>
        LinearMap.ext fun f => e f.val f.property⟩
    have eq := sum_sign (V := ↥A) l
    rw [hc,he] at eq
    exact eq
  let g : A → ℤ := fun f => ∑ X ∈ rankSet a b j, sign (f.val X)
  have he : (population S j : ℤ) * 2^h = ∑ f, g f := by
    unfold g
    rw [sum_comm]
    simp_rw [H]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  have h0 : g 0 = number a b j := by simp [g,rankSet_card ha hb hj]
  rw [he,← add_sum_erase _ g (mem_univ 0),h0]
  apply add_le_add_right
  have eq : ((univ.erase (0 : A)).card : ℤ) = 2^h-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub (Fintype.card_pos),hc,Nat.cast_one]
  rw [← eq,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro f hf
  unfold g
  rw [rank_character ha hj]
  exact hu _ (Nat.pos_of_ne_zero fun hk => (mem_erase.mp hf).1
    (Subtype.ext ((label_zero f.val).mp hk))) (label_bound _)

/-- Arithmetic capacity certificate. In the nontrivial case the witness
`u` may be the maximum of the nonzero label characters. -/
def Capacity (a b d j B : ℕ) : Prop :=
  j > min a b ∨ 2^d - 1 ≤ B ∨
    ∃ u : ℤ, (∀ k, 0 < k → k ≤ min a b → character a b j k ≤ u) ∧
      (number a b j + (2^(a*b-d) - 1)*u) / 2^(a*b-d) ≤ B

theorem capacity_bound (S : Submodule K (Mat a b)) (ha : a ≤ 7) (hb : b ≤ 7)
    (hj : 0 < j) {B : ℕ} (h : Capacity a b (finrank K S) j B) : population S j ≤ B := by
  by_cases hdim : min a b < j
  · have hz : rankSet a b j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro X hX
      exact hdim.not_ge ((mem_rankSet.mp hX).symm.le.trans (rank_bound X))
    simp [population,hz]
  rcases h with h | h | ⟨u,hu,he⟩
  · contradiction
  · exact (population_bound S hj).trans h
  have H := annihilator S ha hb ((not_lt.mp hdim).trans (min_le_left _ _)) u hu
  exact_mod_cast ((Int.le_ediv_iff_mul_le (by positivity)).mpr H).trans he

end Sudriter.ProjectionMoments
