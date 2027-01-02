module
public import Sudriter.ProjectionMoments.Characters

@[expose] public section
noncomputable section

namespace Sudriter.ProjectionMoments
open Finset
open scoped Classical

/-! ## Rank-one activations and reverse pairs

The length is the cap, with zero labels allowed. In particular different
positions whose labels happen to coincide still count as different positions
in the quadratic moment.
-/

/-- Minimum number of nonzero partners when the two binary spaces have
combined dimension at least `d`. -/
def pairFloor (d : ℕ) : ℕ := 2^(d/2) * (2 + d%2) - 2

theorem pairFloor_le {u v d : ℕ} (h : d ≤ u + v) :
    pairFloor d ≤ (2^u - 1) + (2^v - 1) := by
  wlog huv : u ≤ v generalizing u v
  · rw [add_comm]
    exact this (by omega) (by omega)
  have hr : d % 2 = 0 ∨ d % 2 = 1 := by omega
  unfold pairFloor
  by_cases hu : d/2 ≤ u
  · have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hu
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show d/2 + d%2 ≤ v by omega)
    rw [pow_add] at h₂
    rcases hr with he | he <;> rw [he] at h₂ ⊢ <;> norm_num at h₂ ⊢ <;> omega
  · have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show d/2 + (1 + d%2) ≤ v by omega)
    rw [pow_add] at h₂
    rcases hr with he | he <;> rw [he] at h₂ ⊢ <;> norm_num at h₂ ⊢ <;> omega

variable {a b n r m B : ℕ}

def total (x : Mat a b →ₗ[K] Vec (Fin r)) (X : Mat a b) : ℤ := ∑ i, sign (x X i)

lemma sign_sum_eq {I : Type} (s : Finset I) (f : I → K) :
    ∑ i ∈ s, sign (f i) = (s.card : ℤ) - 2 * ((s.filter fun i => f i ≠ 0).card : ℤ) := by
  have E : ∀ i, sign (f i) = (1:ℤ) - 2 * (if f i ≠ 0 then 1 else 0) := by
    intro i
    by_cases h : f i = 0 <;> simp [h,sign]
  simp_rw [E]
  rw [sum_sub_distrib,← mul_sum,← sum_filter]
  simp

lemma total_eq (x : Mat a b →ₗ[K] Vec (Fin r)) (X : Mat a b) :
    total x X = r - 2 * ((active (x X)).card : ℤ) := by
  simpa only [total,active,card_univ,Fintype.card_fin] using sign_sum_eq univ (x X)

def MeanClose (a b r m : ℕ) : Prop :=
  ∃ A : ℕ, (∀ k, 1 ≤ k → k ≤ min a b →
    ((number a b 1 : ℤ) - character a b 1 k) / 2 ≤ A) ∧ r*A < m*number a b 1

/-- Count active tests by labels, including zero padding. -/
theorem mean (ha : a ≤ 7) (hb : b ≤ 7) (ha' : 1 ≤ a)
    (x : Mat a b →ₗ[K] Vec (Fin r))
    (floor : ∀ X, X.rank = 1 → m ≤ (active (x X)).card) (h : MeanClose a b r m) : False := by
  obtain ⟨A,hA,hlt⟩ := h
  have step (i : Fin r) : (number a b 1 : ℤ) - 2*A ≤
      ∑ X ∈ rankSet a b 1, sign (x X i) := by
    let l := (LinearMap.proj i).comp x
    have e := rank_character ha ha' l
    change _ ≤ ∑ X ∈ rankSet a b 1, sign (l X)
    rw [e]
    by_cases he : Module.finrank K (label l).range = 0
    · rw [he,character_zero ha hb ha']; omega
    · have := hA _ (Nat.pos_of_ne_zero he) (label_bound l)
      have parity := sign_sum_eq (rankSet a b 1) l
      rw [e,rankSet_card ha hb ha'] at parity
      omega
  have lo := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at lo
  have hi := sum_le_sum (s := rankSet a b 1)
    (f := total x) (g := fun _ => (r:ℤ)-2*m) (fun X hX => by
      rw [total_eq]
      have := floor X (mem_rankSet.mp hX)
      omega)
  rw [sum_const,nsmul_eq_mul,rankSet_card ha hb ha'] at hi
  have h' : (r:ℤ)*A < (m:ℤ)*number a b 1 := by exact_mod_cast hlt
  linarith [lo.trans hi]

def partners (j : ℕ) (u : Vec (Fin r)) (f : Mat a b →ₗ[K] Vec (Fin r)) :=
  ((rankSet a b j).filter fun X => Disjoint (active u) (active (f X))).card

lemma swap_partners (x y : Mat n n →ₗ[K] Vec (Fin r)) (i j : ℕ) :
    ∑ X ∈ rankSet n n i, (partners j (x X) y : ℤ) =
    ∑ Y ∈ rankSet n n j, (partners i (y Y) x : ℤ) := by
  simp only [partners,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [disjoint_comm]

def Forward (B : ℕ) (x y z : Mat n n →ₗ[K] Vec (Fin r)) : Prop :=
  ∀ X, X.rank = 1 → partners (n-1) (x X) y + partners (n-1) (x X) z ≤ B

def Reverse (x y z : Mat n n →ₗ[K] Vec (Fin r)) : Prop :=
  ∀ X, X.rank = n-1 → pairFloor (n*n+n - (active (x X)).card) ≤
    partners 1 (x X) y + partners 1 (x X) z

def pairSum (i j : ℕ) (x y z : Mat n n →ₗ[K] Vec (Fin r)) : ℤ :=
  ∑ X ∈ rankSet n n i, ((partners j (x X) y : ℤ) + partners j (x X) z)

lemma forward_sum (hn : n ≤ 7) (hn' : 1 ≤ n) (x y z : Mat n n →ₗ[K] Vec (Fin r))
    (h : Forward B x y z) :
    pairSum 1 (n-1) x y z ≤ (number n n 1 : ℤ) * B := by
  rw [← rankSet_card hn hn hn',← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun X hX => by exact_mod_cast h X (mem_rankSet.mp hX)

lemma total_lower {j : ℕ} (hn : n ≤ 7) (hj : j ≤ n) (μ : ℤ)
    (hμ : ∀ k, k ≤ n → μ ≤ character n n j k)
    (x : Mat n n →ₗ[K] Vec (Fin r)) :
    r * μ ≤ ∑ X ∈ rankSet n n j, total x X ∧
    r * (number n n j : ℤ) + r * ((r:ℤ)-1)*μ ≤ ∑ X ∈ rankSet n n j, (total x X)^2 := by
  have lower (l : Mat n n →ₗ[K] K) : μ ≤ ∑ X ∈ rankSet n n j, sign (l X) := by
    rw [rank_character hn hj]
    exact hμ _ ((label_bound l).trans (min_le_left _ _))
  constructor
  · unfold total
    rw [sum_comm]
    conv_lhs => rw [← Fintype.card_fin r,← nsmul_eq_mul,← card_univ,← sum_const]
    exact sum_le_sum fun i _ => lower ((LinearMap.proj i).comp x)
  have he (i k : Fin r) : μ + (if i = k then (number n n j : ℤ) - μ else 0) ≤
      ∑ X ∈ rankSet n n j, sign (x X i) * sign (x X k) := by
    by_cases e : i = k
    · subst k
      simp [sign_sq,rankSet_card hn hn hj]
    · rw [ite_eq_right e,add_zero]
      simp_rw [← sign_add]
      exact lower (((LinearMap.proj i).comp x) + ((LinearMap.proj k).comp x))
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun k _ => he i k
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Fintype.sum_ite_eq] at h
  refine le_trans (b := (r:ℤ)*(r*μ)+r*((number n n j:ℤ) - μ)) (by apply le_of_eq; ring) (h.trans_eq ?_)
  simp_rw [total,sq,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [sum_comm]

def momentLhs (n r : ℕ) (μ : ℤ) : ℤ :=
  let c : ℤ := ↑(n*n+n)
  let M : ℤ := ↑(number n n (n-1))
  (2*c-r)*r*M + r*M + (2*c*r + r*((r:ℤ)-1))*μ

/-- Check the minorant with a signed right hand side even for weights above c. -/
def Minorant (n r : ℕ) (σ : ℤ) : Prop :=
  ∀ w : ℕ, w ≤ r → ((↑(n*n+n) : ℤ) - w) * ((r:ℤ) - w) ≤ σ * pairFloor (n*n+n-w)

def MomentClose (n r B : ℕ) : Prop :=
  3 ≤ n ∧ ∃ μ : ℤ, (∀ k, k ≤ n → μ ≤ character n n (n-1) k) ∧
    let σ := (r:ℤ) - ↑(n*n+n) + 2
    0 < σ ∧ Minorant n r σ ∧ 4*σ*number n n 1*B < momentLhs n r μ

lemma reverse_sum (hn : n ≤ 7) {μ σ : ℤ} (hμ : ∀ k, k ≤ n → μ ≤ character n n (n-1) k)
    (hs : 0 < σ) (hp : Minorant n r σ)
    (x y z : Mat n n →ₗ[K] Vec (Fin r)) (h : Reverse x y z) :
    momentLhs n r μ ≤ 4 * σ * pairSum (n-1) 1 x y z := by
  let c : ℤ := ↑(n*n+n)
  have he (X : Mat n n) (hX : X ∈ rankSet n n (n-1)) :
      (2*c-r)*r + 2*c*total x X + (total x X)^2 ≤
        4 * σ * ((partners 1 (x X) y : ℤ) + partners 1 (x X) z) := by
    have H := h X (mem_rankSet.mp hX)
    have H' : (pairFloor (n*n+n - (active (x X)).card) : ℤ) ≤
        (partners 1 (x X) y : ℤ) + partners 1 (x X) z := by exact_mod_cast H
    have hi := (hp _ (active_bound (x X))).trans (mul_le_mul_of_nonneg_left H' hs.le)
    rw [total_eq]
    unfold c
    linarith only [hi]
  have hi := sum_le_sum he
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    rankSet_card hn hn (Nat.sub_le _ _)] at hi
  obtain ⟨hl,hu⟩ := total_lower hn (Nat.sub_le n 1) μ hμ x
  refine le_trans ?_ hi
  unfold momentLhs
  change (2*c-r)*r*↑(number n n (n-1)) + _ + (2*c*r+_)*μ ≤ _
  linarith only [hu,mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*c by unfold c; positivity)]

theorem moment (hn : n ≤ 7) (x y z : Mat n n →ₗ[K] Vec (Fin r))
    (fx : Forward B x y z) (fy : Forward B y z x) (fz : Forward B z x y)
    (rx : Reverse x y z) (ry : Reverse y z x) (rz : Reverse z x y)
    (h : MomentClose n r B) : False := by
  obtain ⟨hn',μ,hμ,hs,hp,hlt⟩ := h
  let σ := (r:ℤ) - ↑(n*n+n) + 2
  have pos : 0 ≤ 4 * σ := by change 0 < σ at hs; omega
  have lo := add_le_add (add_le_add (reverse_sum hn hμ hs hp x y z rx)
    (reverse_sum hn hμ hs hp y z x ry)) (reverse_sum hn hμ hs hp z x y rz)
  have h1 : 1 ≤ n := by omega
  have hi := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (forward_sum hn h1 x y z fx)
    (forward_sum hn h1 y z x fy)) (forward_sum hn h1 z x y fz)) pos
  simp only [pairSum, sum_add_distrib] at lo hi
  rw [swap_partners x y,swap_partners x z,swap_partners y z,swap_partners y x (n-1),
    swap_partners z x (n-1),swap_partners z y (n-1)] at lo
  unfold σ at hi
  linarith only [lo,hi,hlt]

end Sudriter.ProjectionMoments
