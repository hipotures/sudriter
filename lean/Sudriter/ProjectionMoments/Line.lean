module
public import Sudriter.ProjectionMoments.Rows

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer CoupledConductors
open scoped Matrix Classical Pointwise

namespace Pressure
open Expansion
variable {F : Type} [Field F] [CharP F 2] {v n : ℕ}
    (d : Expansion v n n) (τ : Fin v → F) [NeZero n]

def member (l : Fin v) (y : d.Pos → F) :=
  LinearMap.toMatrix' ((Expansion.coeff F d 0 l).comp ((diagMul y).comp (d.α τ)))

lemma member_apply (l : Fin v) (y : d.Pos → F) (u : Fin n → F) :
    member d τ l y *ᵥ u = d.evalB τ l y u := by
  rw [member,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,LinearMap.comp_apply,
    diagMul_apply,mul_comm];rfl

def pencilSpace (S : Submodule F (d.Pos → F)) :=
  span F (Set.range fun p : Fin v × S => member d τ p.1 p.2)

variable {S : Submodule F (d.Pos → F)}
def Along (B : Matrix (Fin n) (Fin n) F) (c : S →ₗ[F] (Fin v → F)) :=
  ∀ (y : S) (l : Fin v) (u : Fin n → F), d.evalB τ l y u = c y l • (B *ᵥ u)

lemma detect (hS : S ≤ d.Z τ) (reg : Regular (d.U τ) S) (y : S)
    (hy : ∀ l u, d.evalB τ l y u = 0) : y = 0 := by
  let u : Fin n → F := Pi.single (0 : Fin n) (1 : F)
  have ha : d.α τ u ∈ d.U τ := by rw [← α_range]; exact ⟨_,rfl⟩
  have hn : d.α τ u ≠ 0 := by
    intro he
    have H := (d.α_inj τ) (he.trans (map_zero _).symm)
    exact one_ne_zero (α := F) (by simpa [u] using congrFun H 0)
  have H := d.recoverB τ 0 (hS y.property _ ha)
  have he (l) := hy l u
  unfold evalB at he
  simp [he] at H
  exact Subtype.ext ((reg _ ha _ y.property H.symm).resolve_left hn)

lemma along_line (hS : S ≤ d.Z τ) (reg : Regular (d.U τ) S)
    {B : Matrix (Fin n) (Fin n) F} (hB : n ≤ B.rank)
    (h : pencilSpace d τ S ≤ F ∙ B) :
    ∃ c : S →ₗ[F] (Fin v → F), Function.Injective c ∧ Along d τ B c := by
  obtain ⟨u,hu⟩ := (bijective_square hB).2 (Pi.single 0 1)
  let c : S →ₗ[F] (Fin v → F) := LinearMap.pi fun l =>
    (LinearMap.proj 0).comp ((Expansion.coeff F d 0 l).comp ((diagMul (d.α τ u)).comp S.subtype))
  have hc : Along d τ B c := by
    intro y l w
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (h (show member d τ l y ∈ pencilSpace d τ S
      from subset_span ⟨(l,y),rfl⟩))
    have He (a) : d.evalB τ l y a = r • (B *ᵥ a) := by
      rw [← member_apply,← hr,Matrix.smul_mulVec]
    have he : c y l = r := by
      change d.evalB τ l y u 0 = r
      rw [He,show B *ᵥ u = _ from hu]; simp
    rw [he,He]
  refine ⟨c,(injective_iff_map_eq_zero _).mpr ?_,hc⟩
  intro y hy
  exact detect d τ hS reg y (by simp [hc _ _ _,hy])

/-- Contracting an output word times a conductor word against a moving
row and a derivative of a raw input recovers a pencil entry. -/
lemma contract_word (hS : S ≤ d.Z τ) (y : S) (i a j : Fin n) (l : Fin v) (u : Fin n → F) :
    dotE (X F d l.succ i) (d.α τ u * (W F d (a,j) * y.val)) =
    if i = a then d.evalB τ l y u j else 0 := by
  have hm := hS y.property (d.α τ u) (by rw [← α_range];exact ⟨u,rfl⟩)
  have he : dotE (X F d l.succ i) (d.α τ u * (W F d (a,j) * y.val)) =
      dotE (W F d (a,j)) (X F d l.succ i * (d.α τ u * y.val)) := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.mul_apply];ring
  rw [he,← d.recoverB τ 0 hm]
  simp only [mul_sum,mul_smul_comm,pair_sum,dotE_smul_right,rawB,Prod.mk.injEq]
  simp [ite_and,evalB]

def tests (S : Submodule F (d.Pos → F)) : (Out n n → S) →ₗ[F] (d.Pos → F) :=
  ∑ p, (diagMul (W F d p)).comp (S.subtype.comp (LinearMap.proj p))

lemma tests_eval (hS : S ≤ d.Z τ) {B : Matrix (Fin n) (Fin n) F}
    {c : S →ₗ[F] (Fin v → F)} (hc : Along d τ B c)
    (f : Out n n → S) (i : Fin n) (l : Fin v) (u : Fin n → F) :
    dotE (X F d l.succ i) (d.α τ u * tests d S f) =
    ∑ j, (B *ᵥ u) j * c (f (i,j)) l := by
  simp only [tests,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    Submodule.subtype_apply,diagMul_apply,mul_sum,pair_sum,Fintype.sum_prod_type,
    contract_word d τ hS,hc _ _ _,Pi.smul_apply,smul_eq_mul]
  simp [mul_comm]

lemma tests_inj (hS : S ≤ d.Z τ) {B : Matrix (Fin n) (Fin n) F} (hB : n ≤ B.rank)
    {c : S →ₗ[F] (Fin v → F)} (hi : Function.Injective c) (hc : Along d τ B c) :
    Function.Injective (tests d S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext ⟨i,j⟩
  apply hi
  rw [Pi.zero_apply,map_zero]
  funext l
  obtain ⟨u,hu⟩ := (bijective_square hB).2 (Pi.single j 1)
  have H := tests_eval d τ hS hc f i l u
  simpa [hf,show B *ᵥ u = _ from hu,Pi.single_apply,ite_mul,dotE_zero_right] using H.symm

def raw (F : Type) [Field F] [CharP F 2] (d : Expansion v n n) :=
  rowMap (fun p : Fin n × Fin (v+1) => X F d p.2 p.1)

lemma raw_dim : finrank F (raw F d).range = n*(v+1) := by
  have hi : LinearIndependent F (fun p : Fin n × Fin (v+1) => X F d p.2 p.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c he p
    have H := congrArg (fun w => dotE (W F d (p.1,0)) (w * Y F d p.2 0)) he
    simp only [sum_mul,smul_mul_assoc,pair_sum,dotE_smul_right,Expansion.raw,
      Prod.mk.injEq,zero_mul,dotE_zero_right] at H
    simpa [Fintype.sum_prod_type,ite_and] using H
  rw [raw,rows_dim,finrank_span_eq_card hi]
  simp

lemma restricted (hS : S ≤ d.Z τ) {B : Matrix (Fin n) (Fin n) F}
    {c : S →ₗ[F] (Fin v → F)} (hc : Along d τ B c)
    (u : Fin n → F) :
    ((tests d S).range.map (diagMul (d.α τ u))).map (raw F d) ≤
      copies (Fin n) ((LinearMap.pi fun l : Fin (v+1) => Fin.cases
        (∑ k, τ k • ((LinearMap.proj k).comp c)) (fun k => (LinearMap.proj k).comp c) l).range) := by
  rintro _ ⟨_,⟨_,⟨f,rfl⟩,rfl⟩,rfl⟩ i
  refine ⟨∑ j, (B *ᵥ u) j • f (i,j),?_⟩
  have e (k) := tests_eval d τ hS hc f i k u
  have h0 : dotE (d.A τ i) (d.α τ u * tests d S f) = 0 := by
    simp only [tests,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
      Submodule.subtype_apply,diagMul_apply,mul_sum,pair_sum]
    apply sum_eq_zero
    intro p _
    have hm := hS (f p).property (d.α τ u) (by rw [← α_range];exact ⟨u,rfl⟩)
    rw [mul_left_comm (d.α τ u),dot_move',mul_comm (d.A τ i),← dot_move']
    exact d.orthogonal τ (mem_rows p) (d.memA τ i) hm
  funext l
  simp only [LinearMap.pi_apply,raw,rowMap_apply,diagMul_apply]
  cases l using Fin.cases with
  | succ k =>
    rw [e]
    simp [map_sum]
  | zero =>
    rw [A,dotE_add_left,dotE_comm (∑ _, _),pair_sum] at h0
    simp_rw [dotE_smul_right] at h0
    simp_rw [dotE_comm _ (X F d _ _),e] at h0
    have H := CharTwo.add_eq_zero.mp h0
    rw [H]
    simp [map_sum,LinearMap.sum_apply,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem line_cost (hS : S ≤ d.Z τ) (reg : Regular (d.U τ) S)
    {B : Matrix (Fin n) (Fin n) F} (hB : n ≤ B.rank)
    (h : pencilSpace d τ S ≤ F ∙ B)
    (act : ∃ L ∈ d.U τ, ∀ k, L k ≠ 0) :
    finrank F S ≤ v ∧ n * (finrank F S*n + v + 1 - finrank F S) ≤ d.s.card := by
  obtain ⟨c,hi,hc⟩ := along_line d τ hS reg hB h
  have hz := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi,Fintype.card_fin] at hz
  obtain ⟨L,hL,hne⟩ := act
  rw [← α_range] at hL
  obtain ⟨u,rfl⟩ := hL
  let T := (tests d S).range.map (diagMul (d.α τ u))
  have hr := Submodule.finrank_mono (restricted d τ hS hc u)
  rw [copies_dim,Fintype.card_fin] at hr
  have hr' : finrank F (T.map (raw F d)) ≤ n*finrank F S :=
    hr.trans (Nat.mul_le_mul_left n (LinearMap.finrank_range_le _))
  have ht := map_dim T (raw F d)
  have he : finrank F T = n*n*finrank F S := by
    rw [show T = _ from rfl,map_inj _ _ (by
      intro x _ e
      exact funext fun i => (mul_eq_zero.mp (congrFun e i)).resolve_left (hne i)),
      LinearMap.finrank_range_of_inj (tests_inj d τ hS hB hi hc),finrank_pi_fintype]
    simp [Out]
  have hk := Submodule.finrank_mono (show T ⊓ (raw F d).ker ≤ (raw F d).ker from inf_le_right)
  have hd := (raw F d).finrank_range_add_finrank_ker
  rw [raw_dim,finrank_pi,Fintype.card_coe] at hd
  refine ⟨hz,?_⟩
  rw [Nat.mul_sub,Nat.mul_add,Nat.mul_add,show n*(finrank F S*n) = n*n*finrank F S by ring]
  rw [Nat.mul_add] at hd
  omega
end Pressure
end Sudriter.ProjectionMoments
