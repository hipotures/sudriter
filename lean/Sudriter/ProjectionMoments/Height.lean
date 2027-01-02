module
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments.Incidence
open MvPolynomial
open scoped Classical

variable {R A : Type} [CommRing R] [CommRing A] {m d : ℕ}

def trunc (q : Ideal R) (k : ℕ) :
    MvPolynomial (Fin m) R →+* MvPolynomial (Fin m) (R ⧸ q) :=
  eval₂Hom (C.comp (Ideal.Quotient.mk q)) (fun i => if i.val < k then 0 else X i)

@[simp] lemma trunc_X (q : Ideal R) (k : ℕ) (i : Fin m) :
    trunc q k (X i) = if i.val < k then 0 else X i := by simp [trunc]
@[simp] lemma trunc_C (q : Ideal R) (k : ℕ) (x : R) :
    trunc (m := m) q k (C x) = C (Ideal.Quotient.mk q x) := by simp [trunc]

lemma trunc_step (q : Ideal R) (k : ℕ) :
    trunc (m := m) q (k+1) =
      (eval₂Hom C (fun i : Fin m => if i.val < k+1 then 0 else X i)).comp (trunc q k) := by
  apply ringHom_ext
  · intro r; simp
  intro i
  simp only [RingHom.comp_apply,trunc_X]
  by_cases hi : i.val < k
  · simp [hi,show i.val < k+1 by omega]
  simp [hi]

/-- At the vertex of a cone, setting one more variable to zero gives
a strict inclusion for every variable visible over the chosen prime. -/
lemma variable_chain (f : A →+* MvPolynomial (Fin m) R)
    (q : Ideal R) [q.IsPrime] {x : R} (hx : x ∉ q)
    (lift : ∀ j, ∃ a, f a = C x * X j) :
    m ≤ (q.comap ((eval 0).comp f)).height := by
  let p := fun k => RingHom.ker ((trunc q k).comp f)
  have hc : ∀ k ≤ m, (k : ℕ∞) ≤ (p k).height := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : p k < p (k+1) := by
        apply lt_of_le_not_ge
        · intro a ha
          change trunc q k (f a) = 0 at ha
          change trunc q (k+1) (f a) = 0
          rw [trunc_step,RingHom.comp_apply,ha,map_zero]
        intro h
        let j : Fin m := ⟨k,hk⟩
        obtain ⟨a,ha⟩ := lift j
        have h1 : a ∈ p (k+1) := by
          change trunc q (k+1) (f a) = 0
          simp [ha,j]
        have h0 : trunc q k (f a) = 0 := h h1
        rw [ha,map_mul,trunc_C,trunc_X,ite_eq_right_iff.mpr (by simp [j])] at h0
        have hn : Ideal.Quotient.mk q x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hx
        exact mul_ne_zero (show C _ ≠ (0 : MvPolynomial (Fin m) (R ⧸ q)) by simpa using hn)
          (X_ne_zero _) h0
      have h₀ : (p k).IsPrime := RingHom.ker_isPrime _
      have h₁ : (p (k+1)).IsPrime := RingHom.ker_isPrime _
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih (by omega)) 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hs)
  have he : trunc (m := m) q m = (C.comp (Ideal.Quotient.mk q)).comp (eval 0) := by
    apply ringHom_ext
    · intro r; simp
    · intro i; simp [i.isLt]
  apply (hc m le_rfl).trans
  apply Ideal.height_mono
  intro a ha
  change trunc q m (f a) = 0 at ha
  rw [he,RingHom.comp_apply,RingHom.comp_apply] at ha
  change eval 0 (f a) ∈ q
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((C_injective _ _) (ha.trans (map_zero C).symm))

lemma origin (F : Type) [Field F] :
    let p : Ideal (MvPolynomial (Fin m) F) := Ideal.span (Set.range X)
    p.IsPrime ∧ m ≤ p.height := by
  intro p
  have he : p = (⊥ : Ideal F).comap ((eval 0).comp (RingHom.id _)) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      simp
    intro a ha
    have H (b : MvPolynomial (Fin m) F) : b - C (eval 0 b) ∈ p := by
      induction b using induction_on with
      | C x => simp
      | add x y hx hy =>
        rw [map_add,map_add,add_sub_add_comm];exact p.add_mem hx hy
      | mul_X x i _ =>
        simp only [map_mul,eval_X,Pi.zero_apply,mul_zero,map_zero,sub_zero]
        exact p.mul_mem_left _ (Ideal.subset_span ⟨i,rfl⟩)
    simpa only [show eval 0 a = 0 from ha,map_zero,sub_zero] using H a
  rw [he]
  exact ⟨inferInstance,variable_chain _ _ (show (1 : F) ∉ (⊥ : Ideal F) by simp)
    (fun j => ⟨X j,by simp⟩)⟩

lemma below (p : Ideal R) [p.IsPrime] (h : (d : ℕ∞) + 1 ≤ p.height) :
    ∃ q : Ideal R, q.IsPrime ∧ q < p ∧ (d : ℕ∞) ≤ q.height := by
  by_contra! h'
  exact not_lt_of_ge (Ideal.height_le_iff.mpr h') ((ENat.add_one_le_iff (by simp)).mp h)

variable {I : Type} (x : I → R)

def cone (x : I → R) (m : ℕ) := Algebra.adjoin R
  (Set.range fun p : I × Fin m => (C (x p.1) * X p.2 : MvPolynomial (Fin m) R))

instance [Finite I] [IsNoetherianRing R] : IsNoetherianRing (cone x m) := by
  have : Algebra.FiniteType R (cone x m) := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  exact Algebra.FiniteType.isNoetherianRing R _

def proj (x : I → R) (m : ℕ) : cone x m →+* R :=
  (eval 0).comp (cone x m).val.toRingHom

lemma proj_C (r : R) : proj x m (algebraMap R (cone x m) r) = r :=
  eval_C r

lemma increase (p : Ideal R) [p.IsPrime] (h : d+1 ≤ p.height)
    (hx : p = Ideal.span (Set.range x)) :
    ((m+d+1 : ℕ) : ℕ∞) ≤ (p.comap (proj x m)).height := by
  have strict {q p : Ideal R} (hq : q < p) : q.comap (proj x m) < p.comap (proj x m) := by
    refine lt_of_le_not_ge (Ideal.comap_mono hq.le) fun he => hq.not_ge ?_
    intro r hr
    rw [← proj_C (m := m) x r] at hr ⊢
    exact he hr
  have aux (k : ℕ) (q : Ideal R) [q.IsPrime] (h : (k : ℕ∞) ≤ q.height) (lt : q < p) :
      ((m+k : ℕ) : ℕ∞) ≤ (q.comap (proj x m)).height := by
    induction k generalizing q with
    | zero =>
      obtain ⟨i,hi⟩ : ∃ i, x i ∉ q := by
        by_contra! hh
        apply lt.not_ge
        rw [hx]
        exact Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hh i)
      rw [Nat.add_zero]
      exact variable_chain (cone x m).val.toRingHom q hi
        (fun j => ⟨⟨_,Algebra.subset_adjoin ⟨(i,j),rfl⟩⟩,rfl⟩)
    | succ k ih =>
      rw [Nat.cast_succ] at h
      obtain ⟨a,ha,haq,ha'⟩ := below _ h
      rw [← Nat.add_assoc,Nat.cast_succ]
      exact (add_le_add_left (ih a ha' (haq.trans lt)) 1).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime (strict haq))
  obtain ⟨q,hq,hqp,hq'⟩ := below _ h
  rw [Nat.cast_succ]
  exact (add_le_add_left (aux d q hq' hqp) 1).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime (strict hqp))

def coord (p : I × Fin (m+1)) : cone x m :=
  Fin.cases (algebraMap R (cone x m) (x p.1))
    (fun j => ⟨_,Algebra.subset_adjoin ⟨(p.1,j),rfl⟩⟩) p.2

def weight (j : Fin (m+1)) : MvPolynomial (Fin m) R := Fin.cases 1 X j

lemma coord_val (i : I) (j : Fin (m+1)) :
    (coord x (i,j)).val = C (x i) * weight j := by
  cases j using Fin.cases <;> simp [coord,weight,MvPolynomial.algebraMap_eq]

lemma cone_origin :
    (Ideal.span (Set.range x)).comap (proj x m) = Ideal.span (Set.range (coord (m := m) x)) := by
  let Q := Ideal.span (Set.range (coord (m := m) x))
  let g := Ideal.Quotient.mk Q
  let g' := g.comp ((algebraMap R (cone x m)).comp (proj x m))
  have H (a : cone x m) : g a = g' a := by
    obtain ⟨a,ha⟩ := a
    induction ha using Algebra.adjoin_induction with
    | mem a h =>
      obtain ⟨⟨i,j⟩,rfl⟩ := h
      have hh : g (coord x (i,j.succ)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_,rfl⟩)
      change g (coord x (i,j.succ)) = g (algebraMap R _ (eval 0 (C (x i) * X j)))
      simp [hh]
    | algebraMap r =>
      change g (algebraMap R _ r) = g (algebraMap R _ (proj x m (algebraMap R _ r)))
      rw [proj_C]
    | add a b ha hb ia ib =>
      exact (map_add g (⟨a,ha⟩ : cone x m) ⟨b,hb⟩).trans
        ((congrArg₂ (· + ·) ia ib).trans (map_add g' _ _).symm)
    | mul a b ha hb ia ib =>
      exact (map_mul g (⟨a,ha⟩ : cone x m) ⟨b,hb⟩).trans
        ((congrArg₂ (· * ·) ia ib).trans (map_mul g' _ _).symm)
  apply le_antisymm
  · have hh : Ideal.span (Set.range x) ≤ Q.comap (algebraMap R _) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Ideal.subset_span ⟨(i,0),rfl⟩
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (H a).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (show algebraMap R _ (proj x m a) ∈ Q from hh ha))
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change eval 0 (coord x (i,j)).val ∈ Ideal.span (Set.range x)
    rw [coord_val,map_mul,eval_C]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i,rfl⟩)
end Sudriter.ProjectionMoments.Incidence
