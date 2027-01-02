module
public import Sudriter.ProjectionMoments.Jet

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors MovingSkew
open scoped Classical Pointwise

variable {F I : Type} [Field F] [Fintype I] [CharP F 2] {v n : ℕ}
    {U V N : Submodule F (I → F)}

namespace Jet
variable (J : Jet v U V N)
include J

lemma quadrics (hn : 3 ≤ finrank F U) (hz : 0 < finrank F (conductor U V)) :
    let n := finrank F U
    n*(n+1)/2 + finrank F (conductor U V) ≤ finrank F ↥(U*V) + 1 := by
  intro n
  have he : (U*U)*conductor U V ≤ U*V := by
    rw [mul_assoc]
    exact Submodule.mul_le.mpr fun u hu w hw => mul_mem_mul hu
      ((show U*conductor U V ≤ V from Submodule.mul_le.mpr fun a ha _ hx => hx a ha) hw)
  have h : 0 < n*(n+1)/2 := by
    change 3 ≤ n at hn
    have := Nat.mul_le_mul_right (n+1) hn
    omega
  have H := supportGrowth (U := U*U) hz (j := n*(n+1)/2-1)
    (fun _ hx hne => (Nat.sub_lt h Nat.one_pos).trans_le (J.square_dim hx hne U le_rfl))
  have := Submodule.finrank_mono he
  omega

/-- Differentiate the two output words ax and ux. Their derivatives are
still output words. The terms involving the derivative of x cancel. -/
lemma commute (l : Fin v) {a u x b : I → F} (ha : a ∈ U) (hu : u ∈ U)
    (hx : x ∈ conductor U N) (hb : b ∈ V) :
    dotE (a*x) ((J.δ l).vec u * b) = dotE ((J.δ l).vec a * x) (u*b) := by
  have h1 := J.inside (mul_mem_mul ha hb) _ (J.stable l _ (hx u hu))
  have h2 := J.inside (mul_mem_mul hu hb) _ (J.stable l _ (hx a ha))
  rw [Char2Der.vec_mul,dotE_add_left] at h1 h2
  have e (c d x b : I → F) : dotE (c*x) (d*b) = dotE (d*x) (c*b) := by
    apply sum_congr rfl
    intro i _
    simp only [Pi.mul_apply]
    ring
  rw [e u a] at h1
  rw [e]
  exact add_right_cancel (h1.trans h2.symm)

def collect (A : Fin n → I → F) (V : Submodule F (I → F)) :
    (Fin n → V) →ₗ[F] (I → F) :=
  ∑ i, (diagMul (A i)).comp (V.subtype.comp (LinearMap.proj i))

omit J [Fintype I] [CharP F 2] in
lemma collect_apply (A : Fin n → I → F) (b : Fin n → V) :
    collect A V b = ∑ i, A i * (b i).val := by
  simp [collect,LinearMap.sum_apply,diagMul_apply]

/-- Every relation evaluates into the annihilator of the whole transferred
space in each partial. This proof works also if the moving row projection
of the punctured space fails to be onto. -/
lemma relations (A : Fin n → I → F) (ha : ∀ i, A i ∈ U)
    (b : Fin n → V) (hb : collect A V b = 0) (l : Fin v) :
    collect ((J.δ l).vec ∘ A) V b ∈ orthE (U * conductor U N) := by
  rw [collect_apply]
  intro w hw
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro a ha' x hx
    rw [Expansion.pair_sum]
    simp_rw [Function.comp_apply,fun i => J.commute l ha' (ha i) hx (b i).property]
    rw [← Expansion.pair_sum,← collect_apply,hb,dotE_zero_right]
  · intro x y hx hy
    rw [dotE_add_left,hx,hy,zero_add]

lemma recover_sum (A : Fin n → I → F) (ha : ∀ i, A i ∈ U) (b : Fin n → V)
    (he : ∀ l, collect ((J.δ l).vec ∘ A) V b ∈ orthE N) (i : I) :
    (∑ j, A j i • (b j).val) = 0 := by
  have h := J.kill i _ he
  have e : (fun l => collect ((J.δ l).vec ∘ A) V b) =
      ∑ j, (fun l => (J.δ l).vec (A j) * (b j).val) := by
    funext l; rw [collect_apply,Finset.sum_apply]; rfl
  rw [e,map_sum] at h
  simp_rw [fun j => J.recover i _ (ha j) _ (b j).property] at h
  exact h

theorem transfer :
    let E := U * conductor U N
    finrank F U * finrank F V + v * finrank F E ≤ finrank F ↥(U*V) + v * finrank F N := by
  intro E
  let A := U.subtype ∘ Module.finBasis F U
  have ha (i) : A i ∈ U := (Module.finBasis F U i).property
  have hai : LinearIndependent F A := (Module.finBasis F U).linearIndependent.map' _ U.ker_subtype
  let T := collect A V
  have ht : T.range ≤ U*V := by
    rintro _ ⟨b,rfl⟩
    rw [collect_apply]
    exact Submodule.sum_mem _ fun i _ => mul_mem_mul (ha i) (b i).property
  let H := orthE N
  let G := orthE E
  have hle : H ≤ G := fun _ h _ he => h _ ((show E ≤ N from
    Submodule.mul_le.mpr fun a ha' _ hx => hx a ha') he)
  let L : T.ker →ₗ[F] (Fin v → ↥(G.map H.mkQ)) :=
    LinearMap.pi fun l =>
      (H.mkQ.comp ((collect ((J.δ l).vec ∘ A) V).comp T.ker.subtype)).codRestrict _
        (fun b => ⟨_,J.relations _ ha b.val b.property l,rfl⟩)
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    have he (l) : collect ((J.δ l).vec ∘ A) V b.val ∈ H :=
      (Submodule.Quotient.mk_eq_zero H).mp (congrArg Subtype.val (congrFun hb l))
    have hr (k : I) : ∑ i, (b.val i).val k • A i = 0 := by
      funext j
      have hh := congrFun (J.recover_sum A ha b.val he j) k
      simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,mul_comm] using hh
    exact Subtype.ext (funext fun i => Subtype.ext (funext fun k =>
      Fintype.linearIndependent_iff.mp hai _ (hr k) i))
  have hu := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hu
  have hh := T.finrank_range_add_finrank_ker
  rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  have hm := Submodule.finrank_mono ht
  have hg := quotient_dim hle
  have he : finrank F (G.map H.mkQ) + finrank F E = finrank F N := by
    have h₁ := finrank_add_finrank_orthE N
    have h₂ := finrank_add_finrank_orthE E
    unfold G H at *
    omega
  have hmul := congrArg (v * ·) he
  rw [mul_add] at hmul
  omega
end Jet
end Sudriter.ProjectionMoments
