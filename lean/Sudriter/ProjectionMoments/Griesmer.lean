module
public import Sudriter.ProjectionMoments.Disjoint

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module K V] [Fintype V] {r d m : ℕ}

/-- Successive binary ceilings. -/
def griesmer : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, m => m + griesmer k ((m+1)/2)

lemma griesmer_eq (d m : ℕ) :
    griesmer d m = ∑ i ∈ range d, (m + 2^i - 1)/2^i := by
  induction d generalizing m with
  | zero => simp [griesmer]
  | succ d ih =>
    rw [griesmer, ih, sum_range_succ',pow_zero]
    simp only [Nat.add_sub_cancel,Nat.div_one,add_comm _ m]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    congr 1
    have := Nat.two_pow_pos i
    omega

def wt (I : Finset (Fin r)) (x : Vec (Fin r)) := (I.filter fun i => x i ≠ 0).card

lemma split_weight (I : Finset (Fin r)) (x y : Vec (Fin r)) :
    wt I y + wt I (x+y) = wt I x + 2 * wt (I \ active x) y := by
  have e : (I \ active x).filter (fun i => y i ≠ 0) = I.filter
      (fun i => x i = 0 ∧ y i ≠ 0) := by ext; simp [and_assoc]
  unfold wt
  rw [e]
  simp only [card_filter,mul_sum,← sum_add_distrib,Pi.add_apply]
  apply sum_congr rfl
  intro i _
  exact (show ∀ u v : K, (if v ≠ 0 then 1 else 0) + (if u+v ≠ 0 then 1 else 0) =
    (if u ≠ 0 then 1 else 0) + 2 * (if u = 0 ∧ v ≠ 0 then 1 else 0) by decide) _ _

lemma drop_coord (f : V →ₗ[K] Vec (Fin r)) (i : Fin r) :
    finrank K V ≤ 1 + finrank K ((LinearMap.proj i).comp f).ker := by
  let L := (LinearMap.proj i).comp f
  have h := L.range.finrank_le
  rw [Module.finrank_self] at h
  exact L.finrank_range_add_finrank_ker.ge.trans (Nat.add_le_add_right h _)

theorem griesmer_bound (f : V →ₗ[K] Vec (Fin r)) (I : Finset (Fin r))
    (hd : d ≤ finrank K V) (hm : ∀ x, x ≠ 0 → m ≤ wt I (f x)) :
    griesmer d m ≤ I.card := by
  induction d generalizing V I m with
  | zero => simp [griesmer]
  | succ d ih =>
    by_cases h : m = 0
    · simp [griesmer,h]
      exact ih f I (by omega) (by intros; omega)
    have : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
    obtain ⟨x,hx,hmin⟩ := (univ.erase (0 : V)).exists_min_image (fun x => wt I (f x))
      (by obtain ⟨x,hx⟩ := exists_ne (0 : V); exact ⟨x,by simp [hx]⟩)
    have hw := hm x (mem_erase.mp hx).1
    obtain ⟨i,hi⟩ := card_pos.mp ((Nat.pos_of_ne_zero h).trans_le hw)
    have hne := (mem_filter.mp hi).2
    let P := ((LinearMap.proj i).comp f).ker
    have hp : d ≤ finrank K P := by
      have := drop_coord f i
      unfold P; omega
    have low (y : P) (hy : y ≠ 0) : (m+1)/2 ≤ wt (I \ active (f x)) (f y.val) := by
      have hy' : y.val ≠ 0 := fun e => hy (Subtype.ext e)
      have hxy : x + y.val ≠ 0 := by
        intro e
        have h0 : f y.val i = 0 := LinearMap.mem_ker.mp y.property
        have he := congrArg (fun z => f z i) e
        exact hne (by simpa [h0] using he)
      have h1 := hmin y.val (by simp [hy'])
      have h2 := hmin (x+y.val) (by simp [hxy])
      rw [map_add] at h2
      have he := split_weight I (f x) (f y.val)
      omega
    have hs := ih (f.comp P.subtype) _ hp low
    have he := card_sdiff_add_card_inter I (active (f x))
    rw [show I ∩ active (f x) = I.filter (fun i => f x i ≠ 0) by ext; simp] at he
    rw [griesmer]
    change m ≤ (I.filter (fun i => f x i ≠ 0)).card at hw
    omega

/-- On the exact support of a word, a second independent word would
partition the support into two sets of at least the minimum distance. -/
theorem one_word (f : V →ₗ[K] Vec (Fin r)) (x : V)
    (hx : x ≠ 0) (hm : ∀ y, y ≠ 0 → m ≤ (active (f y)).card)
    (hs : ∀ y, active (f y) ⊆ active (f x)) (hw : (active (f x)).card < 2*m) :
    finrank K V ≤ 1 := by
  obtain ⟨i,hi⟩ := card_pos.mp ((show 0 < m by omega).trans_le (hm x hx))
  let P := ((LinearMap.proj i).comp f).ker
  have he : P = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    by_contra hn
    have h1 := hm y hn
    have hxy : x+y ≠ 0 := by
      intro e
      have h0 : f y i = 0 := LinearMap.mem_ker.mp hy
      exact mem_active.mp hi (by simpa [h0] using congrArg (fun z => f z i) e)
    have h2 := hm (x+y) hxy
    rw [map_add] at h2
    have H := split_weight univ (f x) (f y)
    have e : wt (univ \ active (f x)) (f y) = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_of_forall_notMem fun j hj =>
        (mem_sdiff.mp (mem_filter.mp hj).1).2 (hs y (mem_active.mpr (mem_filter.mp hj).2))
    rw [e,mul_zero,add_zero] at H
    change (active (f y)).card + (active (f x+f y)).card = (active (f x)).card at H
    omega
  have H := drop_coord f i
  rw [Submodule.finrank_eq_zero.mpr he] at H
  exact H

end Sudriter.ProjectionMoments
