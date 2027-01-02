module
public import Sudriter.ProjectionMoments.Pivots

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule Matrix
open scoped Classical

variable {a b n r u v k m : ℕ}

structure Strip (P : Submodule K (Vec (Fin b))) (u : ℕ) where
  inc : Mat b u
  pr : Mat u b
  pi : pr * inc = 1
  mem : ∀ w, inc *ᵥ w ∈ P
  fix : ∀ w ∈ P, inc *ᵥ pr *ᵥ w = w

theorem strip (P : Submodule K (Vec (Fin b))) : Nonempty (Strip P (finrank K P)) := by
  let e := LinearEquiv.ofFinrankEq (R := K) (Vec (Fin (finrank K P))) (↥P)
    (by rw [finrank_pi,Fintype.card_fin])
  let f := P.subtype.comp e.toLinearMap
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (P.subtype_injective.comp e.injective))
  refine ⟨toLin'.symm f, toLin'.symm g,toLin'.injective ?_,?_,?_⟩
  · rw [toLin'_mul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hg,toLin'_one]
  · intro w
    rw [← toLin'_apply,LinearEquiv.apply_symm_apply]
    exact (e w).property
  · intro w hw
    obtain ⟨z,hz⟩ := e.surjective ⟨w,hw⟩
    rw [← toLin'_apply,← toLin'_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    have he : f z = w := congrArg Subtype.val hz
    rw [← he,show g (f z) = z from LinearMap.congr_fun hg z]

namespace Strip
variable {P : Submodule K (Vec (Fin b))} (p : Strip P u)

def put (a : ℕ) := right a p.incᵀ

lemma cancel (X : Mat a u) : p.put a X * p.prᵀ = X := by
  change X * p.incᵀ * p.prᵀ = X
  rw [Matrix.mul_assoc,← transpose_mul,p.pi,transpose_one,Matrix.mul_one]

lemma put_rank (X : Mat a u) : (p.put a X).rank = X.rank :=
  le_antisymm (rank_mul_le_left X p.incᵀ) ((congrArg Matrix.rank (p.cancel X)).symm.le.trans
    (rank_mul_le_left _ _))

def cut (d : Scheme n a b r) : Scheme n a u r :=
  ⟨d.x.comp (p.put a),d.y.comp (left p.prᵀ n),d.z⟩

lemma full {d : Scheme n a b r} (h : d.Full) : (p.cut d).Full := by
  intro X _ Y Z
  change _ = ∑ i, d.x (p.put a X) i * d.y (p.prᵀ * Y) i * d.z Z i
  rw [← h _ mem_top,← Matrix.mul_assoc,p.cancel]

lemma kills {S : Submodule K (Mat b n)} (p : Strip (ann S) u)
    {Y : Mat b n} (hY : Y ∈ S) (X : Mat a u) : p.put a X * Y = 0 := by
  have he : Yᵀ * p.inc = 0 := by
    apply mulVec_injective
    funext w
    rw [← mulVec_mulVec, mem_ann.mp (p.mem w) Y hY,zero_mulVec]
  change X * p.incᵀ * Y = 0
  rw [Matrix.mul_assoc,show p.incᵀ * Y = 0 by simpa using congrArg transpose he,Matrix.mul_zero]

lemma contains {S : Submodule K (Mat b n)} (p : Strip (ann S) u) {X : Mat a b}
    (hX : ∀ Y ∈ S, X * Y = 0) : ∃ U, p.put a U = X := by
  refine ⟨X * p.prᵀ,?_⟩
  change X * p.prᵀ * p.incᵀ = X
  apply transpose_injective
  rw [transpose_mul,transpose_mul,transpose_transpose,transpose_transpose]
  apply mulVec_injective
  funext w
  rw [← mulVec_mulVec,← mulVec_mulVec]
  apply p.fix
  apply mem_ann.mpr
  intro Y hY
  rw [mulVec_mulVec,← transpose_mul,hX Y hY,transpose_zero,zero_mulVec]

end Strip

def Floor (n a b r m : ℕ) : Prop :=
  ∀ d : Scheme n a b r, d.Full → ∀ X, X.rank = 1 → m ≤ (active (d.x X)).card

lemma Floor.basic (n a b r : ℕ) : Floor n a b r n := by
  intro d h X hX
  simpa only [hX,mul_one] using h.weight X

lemma Floor.flip (h : Floor n a b r m) : Floor n b a r m := by
  intro d hd X hx
  exact h d.flip hd.flip Xᵀ (X.rank_transpose.trans hx)

def stripFloor (n u m : ℕ) := if u = 1 then m else min (2*n) m

lemma floor_strip {P : Submodule K (Vec (Fin b))} (p : Strip P u)
    {d : Scheme n a b r} (h : d.Full) (hm : Floor n a b r m) (X : Mat a u) (hx : X ≠ 0) :
    stripFloor n u m ≤ (active ((p.cut d).x X)).card := by
  have hr := rank_bound X
  have hp := mt (rank_zero_iff X).mp hx
  by_cases h1 : X.rank = 1
  · have H := hm d h _ ((p.put_rank X).trans h1)
    exact le_trans (show stripFloor n u m ≤ m by unfold stripFloor; split <;> omega) H
  · have H := (p.full h).weight X
    have := Nat.mul_le_mul_left n (show 2 ≤ X.rank by omega)
    rw [mul_comm n 2] at this
    unfold stripFloor
    rw [ite_eq_right (by omega : u ≠ 1)]
    omega

/-- Select either strip first. Its pivots are added to the deletion set
before applying the loss estimate to the other strip. -/
theorem pivot_count {S : Submodule K (Mat b n)} {d : Scheme n a b r}
    (h : d.Full) (I : Finset (Fin r)) (hs : S = away I d.y)
    (p : Strip (ann S) u) (q : Strip (ann (tr S)) v)
    (H : Finset (Fin r)) (p₁ : Mat a b →ₗ[K] Mat a b) (p₂ : Mat a n →ₗ[K] Mat a n)
    (e₁ : ∀ X, ∃ U, p₁ X = X - p.put a U)
    (e₂ : ∀ Z, ∃ U, p₂ Z = Z - q.put a U)
    (hk : ∀ i ∈ H, i ∉ I → (∀ X, d.x (p₁ X) i = 0) ∨ (∀ Z, d.z (p₂ Z)ᵀ i = 0)) :
    Realizes a S Hᶜ.card := by
  let z' := (transposeLinearEquiv (Fin a) (Fin n) K K).toLinearMap.comp
    (p₂.comp (transposeLinearEquiv _ _ K K).toLinearMap)
  let d' : Scheme a b n r := ⟨d.y,d.z.comp z',d.x.comp p₁⟩
  apply keep_realizes d' Hᶜ
  · intro Y hy Z X
    have hx : p₁ X * Y = X * Y := by
      obtain ⟨U,hu⟩ := e₁ X
      rw [hu,Matrix.sub_mul,p.kills hy,sub_zero]
    have hz : Y * z' Z = Y * Z := by
      apply transpose_injective
      obtain ⟨U,hu⟩ := e₂ Zᵀ
      rw [transpose_mul,transpose_mul]
      change p₂ Zᵀ * Yᵀ = Zᵀ * Yᵀ
      rw [hu,Matrix.sub_mul,q.kills (Y := Yᵀ) (mem_tr.mpr hy) U,sub_zero]
    change _ = ∑ i, d.y Y i * d.z (z' Z) i * d.x (p₁ X) i
    refine Eq.trans ?_ (h.rot Y mem_top (z' Z) (p₁ X))
    rw [trace_mul_cycle,trace_mul_cycle Y,hx,
      Matrix.mul_assoc,Matrix.mul_assoc X Y (z' Z),hz]
  · intro Y hy Z X i hi
    have hi' : i ∈ H := by simpa using hi
    change d.y Y i * d.z (z' Z) i * d.x (p₁ X) i = 0
    by_cases hI : i ∈ I
    · have h0 := disjoint_left.mp (mem_away.mp (hs ▸ hy : Y ∈ away I d.y)) hI
      rw [not_not.mp (mt mem_active.mpr h0),zero_mul,zero_mul]
    rcases hk i hi' hI with h₁ | h₂
    · rw [h₁,mul_zero]
    · rw [show d.z (z' Z) i = 0 from h₂ Zᵀ,mul_zero,zero_mul]

end Sudriter.ProjectionMoments
