module
public import Sudriter.ProjectionMoments.Cost
public import Sudriter.ProjectionMoments.Kernel
public import Sudriter.ProjectionMoments.Segre
public import Sudriter.ProjectionMoments.Star

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors
open scoped Matrix Classical Pointwise

/-- A surviving row of the full-grid test. The inequalities involving the
residual dimension are guarded by the transfer inequality, so subtraction
is exact. In the three-displacement test we allow any sufficient skew rank. -/
structure Survives (n t v r J q ρ z f e : ℕ) : Prop where
  profile : Profile n t v (v*t) r q ρ z f e
  strict : StrictRank n (v*t) v ρ
  transfer : v*e ≤ v*t+q
  growth : 0 < f → f+J ≤ e
  square : v = 1 → n = t → ρ = n-1 → n*(n+1)/2 ≤ v*t+q
  star : v = 1 → n = 4 → 4 ≤ t → ∃ p, skewCost 4 t q ρ z ≤ p ∧
    p ≤ 3*(r-n*t-t) ∧ Star.Check t q p ρ z ∧ n*t+p ≤ f+3*(r-n*t-t)
  saturation : 2 ≤ v → n*(v+1)*t > r → v*t+q = v*e → G (n-1) z + v*2 ≤ v*t
  segre : e ≤ n+t-2 → n+t+v-2 ≤ e + (v*t+q-v*e)
  kernel : 0 < J → J < n-1 → 0 < f → e = f+J → v*t ≤ v*t+q-v*e
  twoRows : TwoRows v t e ρ (v*t+q-v*e)
  singular : n = t → 2 ≤ z → (v < z ∨ r < n*(z*t+v+1-z)) → n+v-2 ≤ v*t+q-v*e

def Filtered (n t v r J : ℕ) := ∀ q ρ z f e, ¬ Survives n t v r J q ρ z f e

namespace Pressure
open Expansion Gluing
variable {F I : Type} [Field F] [Fintype I] [Infinite F] [CharP F 2]
    {U V N : Submodule F (I → F)} {v n t r j : ℕ}

theorem maximal_pair (J : Jet v U V N) (hn : 3 ≤ n) (hu : finrank F U = n) :
    ∃ L ∈ U, (∀ i, L i ≠ 0) ∧ ∃ u ∈ U,
      (∀ a ∈ U, (∀ i, a i ≠ 0) → ∀ b ∈ U, finrank F (joint a b V) ≤ finrank F (joint L u V)) ∧
        (n = 4 → Star.Good U V L u) := by
  let P := fun i => ∃ a ∈ U, (∀ j, a j ≠ 0) ∧ ∃ b ∈ U, finrank F (joint a b V) = i
  have bound (a b) : finrank F (joint a b V) ≤ finrank F (I → F) := Submodule.finrank_le _
  obtain ⟨L,hL,hne,u,hu',_⟩ := J.pair hn hu rfl
  obtain ⟨a,ha,ha',b,hb,e⟩ := Nat.findGreatest_spec (P := P) (bound L u) ⟨_,hL,hne,_,hu',rfl⟩
  have hmax (x) (hx : x ∈ U) (hx' : ∀ i, x i ≠ 0) (y) (hy : y ∈ U) :
      finrank F (joint x y V) ≤ finrank F (joint a b V) := by
    rw [e]
    exact Nat.le_findGreatest (P := P) (bound x y) ⟨_,hx,hx',_,hy,rfl⟩
  by_cases hn' : n = 4
  · obtain ⟨l,w,H,h⟩ := Star.choose_pair J (hu.trans hn') ha hb
    exact ⟨l,H.left,H.full,w,H.pivot,fun x hx hx' y hy => (hmax x hx hx' y hy).trans h,fun _ => H⟩
  exact ⟨a,ha,ha',b,hb,hmax,fun h => (hn' h).elim⟩

theorem survives [NeZero n] [NeZero t] (d : Expansion v n t) (τ : Fin v → F)
    (hg : Generic τ) (hn : 3 ≤ n) (hv : 0 < v) (hr : d.s.card ≤ r) (loss : Prefix n t v r j)
    (orient : v = 1 → n = t → Upper (d.U τ) (d.V τ) n →
      n*(n+1)/2 ≤ finrank F ↥(d.U τ*d.V τ)) :
    ∃ q ρ z f e, Survives n t v r j q ρ z f e := by
  obtain ⟨J⟩ := Square.chart d τ hg
  have hm := Nat.mul_pos hv (NeZero.pos t)
  obtain ⟨L,hL,hne,u,hu,hmax,good⟩ := maximal_pair J hn (d.dimU τ)
  obtain ⟨a,ha,ha',b,hb,hl⟩ := J.pair hn (d.dimU τ) (d.dimV τ)
  have he := hmax _ ha ha' _ hb
  rw [joint_eq,joint_eq] at he
  have hcard : Fintype.card d.Pos ≤ r := by simpa [Expansion.Pos] using hr
  obtain ⟨q,ρ,hq,hρ,hpr⟩ := J.profile hn hm (d.dimU τ) (d.dimV τ) d.dimN hcard
    hL hne hu (hl.trans he)
  have hup (h : ρ ≤ n-1) : Upper (d.U τ) (d.V τ) n := by
    intro x hx hx' y hy
    rw [joint_eq,dimV]
    have hh := hmax x hx hx' y hy
    rw [joint_eq,joint_eq] at hh
    exact hh.trans (hρ.le.trans (Nat.add_le_add_left h _))
  have hP := (d.P_dim τ).trans hq
  refine ⟨q,ρ,_,_,_,hpr,?_,(d.transfer_dim τ).trans hP.le,
    d.support_growth τ hg hv hr loss.loss,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hn' hv'
    by_contra! h
    exact Gluing.strict J (hup (by omega)) (d.dimU τ) hn
      (by rw [dimV];exact hn') (by rw [dimV];exact hv')
  · intro hv' he he'
    exact (orient hv' he (hup he'.le)).trans_eq hq
  · rintro rfl rfl ht
    have H := hpr.lower
    rw [← d.dimV τ] at hρ hq
    have hh := Star.check J (d.dimU τ) (good rfl) hρ hq
      (by rw [one_mul] at H;omega) hcard
    rw [dimN,dimV,one_mul] at hh
    obtain ⟨p,hp,hbudget⟩ := hh
    refine ⟨p,?_,?_,hp,hbudget⟩
    · obtain ⟨s,hq',_,hs,_⟩ := hp
      simp only [skewCost,show 4-2 = 2 by decide,show 4-3 = 1 by decide,one_mul]
      omega
    · have hft := hpr.ordered.trans hpr.cap
      omega
  · intro hv' hlt he
    by_contra! h
    exact hlt.not_ge ((d.saturation τ hg hv' h (hP.trans he)).trans hr)
  · rw [← hP]
    exact segre d τ hg hv
  · rw [← hP]
    exact fun hj hn hf he => kernel_bound d τ hg hL hne hj hn hf he
      (fun _ hx hx' => d.support τ hg hv hr loss.loss hx hx')
  · rw [← hP]
    exact two_rows d τ hL hu hρ
  · rintro rfl hz guard
    rw [← hP]
    exact singular τ d hg hv hz hr hL hne guard
end Pressure

theorem grid_exclusion {n t v r J : ℕ} (hn : 3 ≤ n) (ht : 0 < t) (hv : 0 < v)
    (loss : Prefix n t v r J) (closed : Filtered n t v r J) : ¬ Grid n (v+1) t r := by
  intro grid
  obtain ⟨s,p,hr,he,hp⟩ := fits_nonzero_terms (block_of_grid grid)
  let d : Expansion v n t := ⟨s,p,he,hp⟩
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero t := ⟨ht.ne'⟩
  let _ : NeZero v := ⟨hv.ne'⟩
  have hg := Expansion.rational_generic v
  obtain ⟨e,hs,orient⟩ := Square.orient d variableAt hn hg
  obtain ⟨_,_,_,_,_,H⟩ := Pressure.survives e variableAt hg hn hv (hs.le.trans hr) loss orient
  exact closed _ _ _ _ _ H

end Sudriter.ProjectionMoments
