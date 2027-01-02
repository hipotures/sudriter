module
public import Sudriter.ProjectionMoments.Point
public import Sudriter.ProjectionMoments.Frame

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Submodule OutputTransfer CoupledConductors
open scoped Matrix Classical Pointwise

variable {a b k n r v m p : ℕ} {S : Submodule K (Mat a b)}

/-- Necessary numerical conditions on one orientation of an arbitrary test space. -/
def JetPrice (n a b k r p : ℕ) :=
  ∀ v, a = v+1 → 0 < v → 3 ≤ n → b < k →
    ∃ q ρ z f e, Profile n b v (k-b) r q ρ z f e ∧ StrictRank n (k-b) v ρ ∧ (0 < f → f+p ≤ e)

namespace Chart
variable {F : Type} [Field F] [CharP F 2] [Infinite F] {τ : Fin v → F}
    {d : Scheme n (v+1) b r} {S : Submodule K (Mat (v+1) b)}

lemma price (h : d.On S) (hc : Concise S) (hg : Expansion.Generic τ) (ha : Active d)
    (hn : 3 ≤ n) (hm : b < finrank K S)
    (hp : ∀ x ∈ conductor (U d τ) (N F d), x ≠ 0 → p < finrank F ((U d τ).map (diagMul x))) :
    ∃ q ρ z f e, Profile n b v (finrank K S-b) r q ρ z f e ∧
      StrictRank n (finrank K S-b) v ρ ∧ (0 < f → f+p ≤ e) := by
  let : NeZero n := ⟨by omega⟩
  have ht : finrank F (Tests F d S) = finrank K S := by
    rw [Tests,lift_dim]
    apply map_inj
    intro x hx he
    exact congrArg Subtype.val (h.injective (by omega) (a₁ := ⟨x,hx⟩) (a₂ := 0)
      (he.trans (map_zero d.x).symm))
  have hg' := map_dim (Tests F d S) (topRow d τ)
  have he := ((Tests F d S).map (topRow d τ)).finrank_le
  rw [finrank_pi,Fintype.card_fin] at he
  obtain ⟨V,hV,hv⟩ := choose_space (Tests F d S ⊓ (topRow d τ).ker)
    (show finrank K S-b ≤ _ by omega)
  obtain ⟨w,hw,hnz⟩ := exists_mem_ne_zero_of_ne_bot (show V ≠ ⊥ from
    mt Submodule.finrank_eq_zero.mpr (by omega))
  have hu := dimU d τ h (hV hw).1 (hV hw).2 hnz hg
  have hN : finrank F (N F d) = n*b := by
    rw [N,lift_dim,LinearMap.finrank_range_of_inj (h.y_inj hc),dim_mat,mul_comm]
  obtain ⟨δ,hδ⟩ := hg
  obtain ⟨J⟩ := make d τ δ hδ h ha hV
  obtain ⟨L,hL,hne,u,hu',low,st⟩ := J.strong_pair hn hu hv
  obtain ⟨q,ρ,_,hρ,hpr⟩ := J.profile hn (by omega) hu hv hN (Fintype.card_fin r).le hL hne hu' low
  exact ⟨q,ρ,_,_,_,hpr,st ρ hρ,fun h => supportGrowth h hp⟩
end Chart

theorem jet_price (hc : Concise S) (h : Realizes n S r) : JetPrice n a b (finrank K S) r 0 := by
  rintro v rfl hv hn hm
  let : NeZero n := ⟨by omega⟩
  let : NeZero v := ⟨hv.ne'⟩
  obtain ⟨d,h,ha⟩ := Chart.normalize h
  apply Chart.price h hc (Expansion.rational_generic v) ha hn hm
  intro x _ hx
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
  obtain ⟨δ,hδ⟩ := Expansion.rational_generic v
  obtain ⟨u,hu,hu'⟩ := Chart.act d variableAt δ hδ ha k
  apply Nat.pos_of_ne_zero
  apply mt Submodule.finrank_eq_zero.mp
  intro he
  have hw : x * u ∈ (Chart.U d variableAt).map (diagMul x) := ⟨u,hu,rfl⟩
  rw [he] at hw
  exact mul_ne_zero (show x k ≠ 0 from hk) hu' (congrFun (show x*u = 0 from hw) k)

theorem higher_price (hc : Concise S) (h : Realizes n S r)
    (hd : finrank K S+1 = a*b) (hm : ¬ MissingPoint S) (hn : 3 ≤ n) (ha : 2 ≤ a) :
    JetPrice n a b (finrank K S) r 1 ∨
      ∃ s, s+b+(a-1) = r ∧ Realizes (n-1) S s := by
  cases a with
  | zero => omega
  | succ v =>
    let : NeZero n := ⟨by omega⟩
    let : NeZero v := ⟨by omega⟩
    obtain ⟨d,h,hact⟩ := Chart.normalize h
    by_cases hp : Point d
    · exact Or.inr (point_deletion (by omega) h hm hp)
    left
    intro v' he _ _ hb
    cases Nat.succ.inj he
    have hg := Expansion.rational_generic v
    exact Chart.price h hc hg hact hn hb (Chart.growth h hg (by omega) hd hact hp)

abbrev Bounds := ℕ → ℕ → ℕ → ℕ → Prop
def Correct (B : Bounds) := ∀ {n a b L}, B n a b L → GridFloor n a b L

/-- In a hyperplane the missing form has rank one, or it has rank at
least two. Either alternative must be excluded before raising the cost. -/
def HyperplanePrice (B : Bounds) (C : Price) (n a b k r : ℕ) :=
  (∀ L R, B n (a-1) b L → B n a (b-1) R → n + max L R ≤ r) ∨
    (∃ s, s+b+(a-1) = r ∧ anySpan C (n-1) a b k s) ∨
    JetPrice n a b k r 1 ∧ JetPrice n b a k r 1

structure Step (B : Bounds) (C : Price) (n a b k r : ℕ) : Prop where
  basic : k ≤ r ∧ b*n ≤ r ∧ a*n ≤ r
  direct : JetPrice n a b k r 0
  transposed : JetPrice n b a k r 0
  full : k = a*b → ∀ L, B n a b L → L ≤ r
  prev : 1 < n → ∃ s, s+b = r ∧ anySpan C (n-1) a b k s
  defect : 3 ≤ n → 2 ≤ a → 2 ≤ b → k+1 = a*b → HyperplanePrice B C n a b k r

/-- Structural recursion on the repetition count. Both orientations are
checked, so the cost is invariant under transposing the unknown subspace. -/
def Cost (B : Bounds) : Price
  | 0, _, _, _, _ => True
  | n+1, a, b, k, r =>
    let C : Price := fun _ => Cost B n
    k = 0 ∨ Step B C (n+1) a b k r ∧ Step B C (n+1) b a k r

variable {B : Bounds}

theorem cost_transpose : Cost B n a b k r ↔ Cost B n b a k r := by
  cases n with
  | zero => simp [Cost]
  | succ n => rw [Cost,Cost]; exact or_congr_right and_comm

theorem step_valid (hb : Correct B) {C : Price} (hc : Concise S) (h : Realizes n S r)
    (hn : 0 < n) (ih : ∀ s, 1 < n → Realizes (n-1) S s → anySpan C (n-1) a b (finrank K S) s) :
    Step B C n a b (finrank K S) r := by
  refine ⟨basic_bounds hn hc h,jet_price hc h,?_,?_,?_,?_⟩
  · have H := jet_price hc.flip ((transpose_iff _).mp h)
    rwa [tr_dim] at H
  · intro hd L hl
    have e : S = ⊤ := Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,dim_mat,hd])
    rw [e] at h
    exact hb hl r h
  · intro h'
    obtain ⟨s,hs,hr⟩ := drop_repeat h' hc h
    exact ⟨s,hs,ih s h' hr⟩
  · intro hn' ha hb' hd
    by_cases hm : MissingPoint S
    · exact Or.inl fun _ _ hl hr => rank_one_price hd hc h hm (hb hl) (hb hr)
    right
    rcases higher_price hc h hd hm hn' ha with hp | ⟨s,hs,hr⟩
    · have hdm : finrank K (tr S)+1 = b*a := by rw [tr_dim,hd,mul_comm]
      have hnm : ¬ MissingPoint (tr S) := fun h => hm (tr_tr S ▸ h.flip)
      rcases higher_price hc.flip ((transpose_iff _).mp h) hdm hnm hn' hb' with hq | ⟨s,hs,hr⟩
      · rw [tr_dim] at hq
        exact Or.inr ⟨hp,hq⟩
      · exact Or.inl ⟨s,by omega,ih s (by omega) ((transpose_iff _).mpr hr)⟩
    · exact Or.inl ⟨s,hs,ih s (by omega) hr⟩

theorem cost_valid (hb : Correct B) : Valid (Cost B) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ hn; omega
  | succ n ih =>
    have prev {a b s} {S : Submodule K (Mat a b)} (hn : 1 < n+1) (h : Realizes n S s) :
        anySpan (fun _ => Cost B n) n a b (finrank K S) s := by
      have hc : Valid (fun j i l k r => j = n → Cost B n i l k r) := by
        intro j i l r T hp hc hT hj
        subst j
        exact ih hp hc hT
      rcases anySpan_valid (C := fun j i l k r => j = n → Cost B n i l k r) hc (by omega : 0 < n) h with
        h | ⟨x,y,hx,ha,hy,hb,hd,H⟩
      · exact Or.inl h
      exact Or.inr ⟨x,y,hx,ha,hy,hb,hd,H rfl⟩
    intro a b r S hn hc h
    rw [Cost]
    right
    constructor
    · exact step_valid hb hc h hn fun _ h' hr => prev h' hr
    · have H := step_valid (C := fun _ => Cost B n) hb hc.flip ((transpose_iff _).mp h)
        hn (fun _ h' hr => prev h' hr)
      rwa [tr_dim] at H

end Sudriter.ProjectionMoments
