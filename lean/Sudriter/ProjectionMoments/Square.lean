module
public import Sudriter.ProjectionMoments.Frame

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors
open scoped Matrix Classical Pointwise

namespace Square
open Expansion
variable {F : Type} [Field F] [CharP F 2] {n t v : ℕ}

theorem chart (d : Expansion v n t) (τ : Fin v → F) (hg : Generic τ) :
    Nonempty (Jet v (d.U τ) (d.V τ) (N F d)) := by
  obtain ⟨δ,hδ⟩ := hg
  refine ⟨δ,d.unstack τ,?_,d.inside τ,?_,?_,fun i _ hu _ hb => d.jet τ δ hδ i hu hb⟩
  · intro i
    obtain ⟨j,hj⟩ := d.active τ ⟨δ,hδ⟩ i
    exact ⟨_,d.memA τ j,hj⟩
  · intro l w hw
    obtain ⟨c,_,H⟩ := span_derivative (δ l) (W F d) hw
    have hz (x) : (δ l).vec (W F d x) = 0 := funext fun _ => (δ l).map_f2Cast _
    simpa [hz,N] using H
  · intro i w hw
    have he (l) (x) : pairing (W F d x) (w l) = 0 := hw l _ (mem_rows _)
    simp only [unstack,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,
      LinearMap.proj_apply,he,zero_smul,sum_const_zero]

variable (d : Expansion 1 n n) (τ : Fin 1 → F)

/-- Exchange both input slots and reverse their two block indices.
The first chart of this expansion is the second chart of the original. -/
def reverse : Expansion 1 n n where
  s := d.s
  p i := ⟨fun p => (d.p i).y (p.1.rev,p.2),fun p => (d.p i).x (p.1.rev,p.2),
    fun p => (d.p i).z p.swap⟩
  exactSum := by
    funext ⟨l,i⟩ ⟨k,j⟩ ⟨a,b⟩
    have e := congrFun (congrFun (congrFun d.exactSum (k.rev,j)) (l.rev,i)) (b,a)
    by_cases h : k = l <;>
      simpa [block,h,Ne.symm,Pi.single_apply,expand,mul_comm,and_comm,eq_comm] using e
  nz i hi := by
    obtain ⟨ha,hb,hc⟩ := d.nz i hi
    refine ⟨fun e => hb ?_,fun e => ha ?_,fun h => hc (funext fun p => congrFun h p.swap)⟩
    · funext p
      simpa using congrFun e (p.1.rev,p.2)
    · funext p
      simpa using congrFun e (p.1.rev,p.2)

lemma right_span : span F (Set.range (d.B τ 0)) = d.V τ := by
  unfold V
  congr 1
  ext x
  exact ⟨fun ⟨i,h⟩ => ⟨(0,i),h⟩,fun ⟨⟨l,i⟩,h⟩ => ⟨i,by rwa [Subsingleton.elim (0 : Fin 1) l]⟩⟩

lemma swapU : (reverse d).U τ = d.V τ := by
  rw [← right_span,U]
  have e : (reverse d).A τ = d.B τ 0 := by
    funext i
    rw [A,Fintype.sum_unique]
    rfl
  rw [e]; rfl

lemma swapV : (reverse d).V τ = d.U τ := by
  rw [← right_span,U]
  have e : (reverse d).B τ 0 = d.A τ := by
    funext i
    rw [A,Fintype.sum_unique]
    rfl
  rw [e]; rfl

variable [NeZero n] [Infinite F]

theorem square (hn : 4 ≤ n) (hg : Generic τ)
    (left : Gluing.Upper (d.U τ) (d.V τ) n)
    (right : Gluing.Upper (d.V τ) (d.U τ) n) :
    n*(n+1)/2 ≤ finrank F ↥(d.U τ * d.V τ) := by
  obtain ⟨J⟩ := chart d τ hg
  obtain ⟨J'⟩ := chart (reverse d) τ hg
  have act := J'.act
  rw [swapU] at act
  obtain ⟨δ,hδ⟩ := hg
  let w := rowMap (W F d)
  have der (x) : (δ 0).vec (w x) = w ((δ 0).vec x) := by
    funext c
    change δ 0 (∑ i, W F d c i * x i) = ∑ i, W F d c i * δ 0 (x i)
    rw [map_sum]
    exact sum_congr rfl fun i _ => by
      rw [MovingSkew.Char2Der.leibniz,show δ 0 (W F d c i) = 0 from (δ 0).map_f2Cast _,
        zero_mul,zero_add]
  have hi : LinearIndependent F (fun p : Fin n × Fin n =>
      w (d.B τ 0 p.1 * (δ 0).vec (d.A τ p.2))) := by
    apply unit_independent (g := LinearMap.funLeft F F Prod.swap)
    rintro ⟨i,j⟩
    funext ⟨a,b⟩
    change dotE (W F d (b,a)) (d.B τ 0 i * (δ 0).vec (d.A τ j)) = _
    rw [d.diffA τ δ hδ,mul_comm,rawB]
    simp [Pi.single_apply,eq_comm,and_comm]
  have hv : finrank F (d.V τ) = n := by rw [dimV,one_mul]
  let C : MovingSkew.TangentCtx F d.Pos n := {
    hm := hn
    U := d.V τ
    V := d.U τ
    hdimU := hv
    hdimV := d.dimU τ
    hno_zd := fun b hb a ha e => (J.regular a ha b hb ((mul_comm _ _).trans e)).symm
    hactU := act
    hactV := J.act
    hleft_gen := fun L hL he u hu => (right L hL he u hu).trans_lt (by rw [dimU];omega)
    hright_gen := fun L hL he u hu => (left L hL he u hu).trans_lt (by omega)
    der := δ 0
    C_sp := Out n n
    W_Ω := w
    hW_der := der
    hW_kill := fun b hb a ha => by
      rw [mul_comm];exact funext fun _ => d.orthogonal τ (mem_rows _) ha hb
    uBase := d.B τ 0
    vBase := d.A τ
    huBase_mem := d.memB τ 0
    hvBase_mem := d.memA τ
    huBase_span := right_span d τ
    hvBase_span := rfl
    D := n*n
    hD := by rw [finrank_span_eq_card hi];simp
    hgap := by omega }
  have he : span F {z : d.Pos → F | ∃ b ∈ d.V τ, ∃ a ∈ d.U τ, z = b*a} ≤ d.U τ*d.V τ := by
    apply span_le.mpr
    rintro _ ⟨b,hb,a,ha,rfl⟩
    rw [mul_comm b a]
    exact Submodule.mul_mem_mul ha hb
  have hh : n+n.choose 2 ≤ finrank F ↥(d.U τ*d.V τ)+(n*n-n*n) :=
    C.moving_tangent_dim_bound.trans (Nat.add_le_add_right (Submodule.finrank_mono he) _)
  rw [Nat.choose_two_right] at hh
  rw [Nat.mul_sub,Nat.mul_one] at hh
  rw [Nat.mul_add,Nat.mul_one]
  have := Nat.mul_le_mul_left n (show 1 ≤ n by omega)
  omega

/-- Both charts have the same child prices in the square case. If the
reverse orientation has a large pair rank, use it for the entire profile. -/
theorem orient {v t : ℕ} (d : Expansion v n t) (τ : Fin v → F) (hn : 3 ≤ n)
    (hg : Generic τ) : ∃ d' : Expansion v n t, d'.s.card = d.s.card ∧
      (v = 1 → n = t → Gluing.Upper (d'.U τ) (d'.V τ) n →
        n*(n+1)/2 ≤ finrank F ↥(d'.U τ*d'.V τ)) := by
  by_cases h : v = 1 ∧ n = t
  · obtain ⟨rfl,rfl⟩ := h
    by_cases hr : Gluing.Upper (d.V τ) (d.U τ) n
    · refine ⟨d,rfl,fun _ _ hl => ?_⟩
      rcases (show n = 3 ∨ 4 ≤ n by omega) with h|h
      · subst n
        obtain ⟨J⟩ := chart d τ hg
        exact three_square J (d.dimU τ) (by rw [dimV,one_mul]) hl
      exact square d τ h hg hl hr
    refine ⟨reverse d,rfl,fun _ _ hl => ?_⟩
    rw [swapU,swapV] at hl
    exact (hr hl).elim
  exact ⟨d,rfl,fun hv ht => (h ⟨hv,ht⟩).elim⟩
end Square
end Sudriter.ProjectionMoments
