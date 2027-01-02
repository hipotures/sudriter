module
public import Sudriter.ProjectionMoments.Cost

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments.Table
open CoupledConductors

/-! ## Numerical prices used by the projection test

The set infima are minima of the candidate prices. The jet search includes
the naive product limit as a fallback. The span search includes every pair
of positive joint dimensions that can contain the tested space. Only the
grid lower bounds need to be supplied by the preceding grid calculation.
-/

abbrev Grids := ℕ → ℕ → ℕ → ℕ
abbrev Prices := ℕ → ℕ → ℕ → ℕ

variable {a b k n p r v m q ρ z f e : ℕ}

def OpenJet (n b v m r p : ℕ) : Prop :=
  ∃ q ρ z, n-1 ≤ q ∧ q ≤ (n-1)*m ∧ n*b+m+q ≤ r ∧
    min (n-1) m ≤ ρ ∧ ρ ≤ q ∧ ρ+z ≤ m ∧ StrictRank n m v ρ ∧
    (0 < z → n*(n+1)/2+z ≤ m+q+1 ∧ G n z ≤ m) ∧
    let s := skewCost n m q ρ z
    let lo := n*b+s - (n-1)*(r-n*b-m)
    let hi := min (n*b) ((m+q+n*(v*b-m))/v)
    (n = 3 → 4 ≤ z → q+3 ≤ 2*s) ∧ lo ≤ hi ∧ (lo = 0 ∨ lo+p ≤ hi)

lemma open_jet (hv : 0 < v) (h : Profile n b v m r q ρ z f e)
    (hs : StrictRank n m v ρ) (hp : 0 < f → f+p ≤ e) : OpenJet n b v m r p := by
  refine ⟨q,ρ,z,h.qlo,h.qhi,h.budget,h.lower,h.pair,h.kernel,hs,
    fun hz => ⟨h.quad hz,h.growth⟩,?_,?_⟩
  · intro hn hz
    have H := h.second hn
    rw [ite_eq_left hz] at H
    rw [hn]
    simp [skewCost,kernelCost]
    have := h.kernel
    omega
  · have hi : e ≤ min (n*b) ((m+q+n*(v*b-m))/v) := by
      refine le_min h.cap ((Nat.le_div_iff_mul_le hv).mpr ?_)
      rw [mul_comm e,Nat.mul_sub,show n*(v*b) = v*(n*b) by ac_rfl]
      have := h.transfer
      omega
    have := h.dual
    have := h.ordered
    omega

def jet (n a b k p : ℕ) : ℕ :=
  if 3 ≤ n ∧ 2 ≤ a ∧ b < k then
    sInf {r | r = n*a*b ∨ r ≤ n*a*b ∧ OpenJet n b (a-1) (k-b) r p}
  else 0

lemma jet_le (h : JetPrice n a b k r p) : jet n a b k p ≤ r := by
  unfold jet
  split
  next hg =>
    by_cases hr : n*a*b ≤ r
    · exact (Nat.sInf_le (m := n*a*b) (Or.inl rfl)).trans hr
    apply Nat.sInf_le
    obtain ⟨q,ρ,z,f,e,H,hs,hp⟩ := h (a-1) (by omega) (by omega) hg.1 hg.2.2
    exact Or.inr ⟨by omega,open_jet (by omega) H hs hp⟩
  next => exact Nat.zero_le _

def any (c : Prices) (a b k : ℕ) : ℕ :=
  if k = 0 then 0 else
    sInf {r | ∃ x y, 0 < x ∧ x ≤ a ∧ 0 < y ∧ y ≤ b ∧ k ≤ x*y ∧ c x y k = r}

lemma any_le {c : Prices} {C : Price}
    (ih : ∀ {x y k s}, C n x y k s → c x y k ≤ s)
    (h : anySpan C n a b k r) : any c a b k ≤ r := by
  unfold any
  split
  · exact Nat.zero_le _
  next hk =>
    obtain ⟨x,y,hx,ha,hy,hb,hm,he⟩ := h.resolve_left hk
    refine le_trans (b := c x y k) (Nat.sInf_le ?_) (ih he)
    exact ⟨x,y,hx,ha,hy,hb,hm,rfl⟩

/-- The smaller side is first. Only a proper subspace uses the deletion
bound. A codimension-one test pays the cheaper of the two rank cases. -/
def entry (g : Grids) (prev : Prices) (n a b k : ℕ) :=
  let base := max (max k (b*n)) (max (jet n a b k 0) (jet n b a k 0))
  if k = a*b then max base (g n a b) else
  let l := any prev a b k
  let basic := if 1 < n then max base (b+l) else base
  if k+1 = a*b ∧ 2 ≤ a ∧ 3 ≤ n then
    let one := n + max (g n (a-1) b) (g n a (b-1))
    let point := l + b + (a-1)
    let higher := max (min (jet n a b k 1) point) (min (jet n b a k 1) point)
    max basic (min one higher)
  else basic

def cost (g : Grids) : ℕ → Prices
  | 0 => fun _ _ _ => 0
  | n+1 => fun a b k => if k = 0 then 0 else
      entry g (cost g n) (n+1) (min a b) (max a b) k

lemma swap (g : Grids) : cost g n a b k = cost g n b a k := by
  cases n with
  | zero => rfl
  | succ n => simp only [cost,min_comm a b,max_comm a b]

variable {B : Bounds} {g : Grids}

def Checked (B : Bounds) (g : Grids) : Prop := ∀ n a b, B n a b (g n a b)

lemma entry_le (hg : Checked B g) {prev : Prices} {C : Price}
    (ih : ∀ {x y k s}, C (n-1) x y k s → prev x y k ≤ s)
    (hab : a ≤ b) (h : Step B C n a b k r) : entry g prev n a b k ≤ r := by
  let base := max (max k (b*n)) (max (jet n a b k 0) (jet n b a k 0))
  have hb : base ≤ r := max_le (max_le h.basic.1 h.basic.2.1)
    (max_le (jet_le h.direct) (jet_le h.transposed))
  have basic : (if 1 < n then max base (b + any prev a b k) else base) ≤ r := by
    split
    next hn =>
      obtain ⟨s,hs,hh⟩ := h.prev hn
      have := any_le ih hh
      exact max_le hb (by omega)
    exact hb
  unfold entry
  split
  next he => exact max_le hb (h.full he _ (hg _ _ _))
  by_cases hg' : k+1 = a*b ∧ 2 ≤ a ∧ 3 ≤ n
  · simp only [ite_eq_left hg']
    refine max_le basic ?_
    obtain ⟨hd,ha,hn⟩ := hg'
    rcases h.defect hn ha (ha.trans hab) hd with one|⟨s,hs,hh⟩|⟨ja,jb⟩
    · exact min_le_of_left_le (one _ _ (hg _ _ _) (hg _ _ _))
    · have hp : any prev a b k + b + (a-1) ≤ r := by
        have := any_le ih hh
        omega
      exact min_le_of_right_le (max_le (min_le_of_right_le hp) (min_le_of_right_le hp))
    · exact min_le_of_right_le (max_le (min_le_of_left_le (jet_le ja))
        (min_le_of_left_le (jet_le jb)))
  simpa only [ite_eq_right hg'] using basic

theorem cost_le (hg : Checked B g) (h : Cost B n a b k r) : cost g n a b k ≤ r := by
  induction n generalizing a b k r with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Cost] at h
    simp only [cost]
    split
    · exact Nat.zero_le _
    next hk₀ =>
      obtain ⟨h₁,h₂⟩ := h.resolve_left hk₀
      rcases le_total a b with hab|hab
      · rw [min_eq_left hab,max_eq_right hab]
        exact entry_le (C := fun _ => Cost B n) hg ih hab h₁
      · rw [min_eq_right hab,max_eq_left hab]
        exact entry_le (C := fun _ => Cost B n) hg ih hab h₂

def priced (g : Grids) : Price := fun n a b k r => cost g n a b k ≤ r

/-- Thus the strip loss with these prices scans precisely the dimensions
whose minimum over joint spans fits the available length. -/
theorem any_iff (hk : k ≤ a*b) :
    anySpan (priced g) n a b k r ↔ any (cost g n) a b k ≤ r := by
  constructor
  · exact any_le (fun h => h)
  intro h
  by_cases he : k = 0
  · exact Or.inl he
  right
  have ha : 0 < a := Nat.pos_of_mul_pos_right ((Nat.pos_of_ne_zero he).trans_le hk)
  have hb : 0 < b := Nat.pos_of_mul_pos_left ((Nat.pos_of_ne_zero he).trans_le hk)
  have H := Nat.sInf_mem (s := {s | ∃ x y, 0 < x ∧ x ≤ a ∧ 0 < y ∧ y ≤ b ∧ k ≤ x*y ∧
    cost g n x y k = s}) ⟨_,a,b,ha,le_rfl,hb,le_rfl,hk,rfl⟩
  obtain ⟨x,y,hx,hxa,hy,hyb,hk',eq⟩ := H
  refine ⟨x,y,hx,hxa,hy,hyb,hk',?_⟩
  unfold priced
  rw [eq]
  rwa [any,ite_eq_right he] at h

theorem valid (hb : Correct B) (hg : Checked B g) : Valid (priced g) := by
  intro n a b r S hn hc h
  exact cost_le hg (cost_valid hb hn hc h)

end Sudriter.ProjectionMoments.Table
