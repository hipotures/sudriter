module
public import Sudriter.ProjectionMoments.Height

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments.Incidence
open MvPolynomial
open scoped Classical

/-! Use the heights at the vertices of two successive affine cones.
A hyperplane cuts the height by at most one. A positive final height
provides a prime strictly below the vertex, hence a nonzero solution in
an integral domain. No generic-position assumption enters this argument. -/

variable {F I R : Type} [Field F] [Fintype I] [CommRing R] {d e m n t v r : ℕ}

def form (σ : F →+* R) (x : I → R) (b : I → F) := ∑ i, σ (b i) * x i

structure Vertex (x : I → R) (d : ℕ) : Prop where
  prime : (Ideal.span (Set.range x)).IsPrime
  large : (d : ℕ∞) ≤ (Ideal.span (Set.range x)).height

omit [Fintype I] in
theorem Vertex.raise {x : I → R} (h : Vertex x (d+1)) :
    Vertex (coord (m := m) x) (m+d+1) := by
  have := h.prime
  constructor
  · rw [← cone_origin];infer_instance
  rw [← cone_origin]
  exact increase x _ (by simpa using h.large) rfl

lemma form_mem (σ : F →+* R) (x : I → R) (b : I → F) :
    form σ x b ∈ Ideal.span (Set.range x) :=
  Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩))

lemma map_form {A : Type} [CommRing A] (σ : F →+* R) (x : I → R) (b : I → F)
    (f : R →+* A) : form (f.comp σ) (f ∘ x) b = f (form σ x b) := by
  simp [form]

variable [IsNoetherianRing R]

def cuts (σ : F →+* R) (x : I → R) (b : Fin e → I → F) :=
  Ideal.span (Set.range fun j => form σ x (b j))

theorem Vertex.cut {x : I → R} (h : Vertex x (d+e)) (σ : F →+* R) (b : Fin e → I → F) :
    Vertex (Ideal.Quotient.mk (cuts σ x b) ∘ x) d := by
  let p := Ideal.span (Set.range x)
  let s := Set.range fun j => form σ x (b j)
  let Q := cuts σ x b
  have hp : p.IsPrime := h.prime
  have hs : s ⊆ p := by rintro _ ⟨i,rfl⟩;exact form_mem _ _ _
  have he : Set.encard s ≤ (e : ℕ∞) := by
    have H := Set.encard_image_le (fun j => form σ x (b j)) Set.univ
    simpa [s] using H
  have hd : (d : ℕ∞) + e ≤ (p.map (Ideal.Quotient.mk Q)).height + e := by
    rw [← Nat.cast_add]
    exact h.large.trans ((Ideal.height_le_height_add_encard_of_subset s hs).trans
      (add_le_add_right he _))
  have heq : p.map (Ideal.Quotient.mk Q) = Ideal.span (Set.range (Ideal.Quotient.mk Q ∘ x)) := by
    rw [Set.range_comp,← Ideal.map_span]
  constructor
  · rw [← heq]
    exact Ideal.isPrime_map_quotientMk_of_isPrime (Ideal.span_le.mpr hs)
  rw [← heq]
  exact (ENat.add_le_add_iff_right (by simp : (e : ℕ∞) ≠ ⊤)).mp hd

omit [IsNoetherianRing R] in
lemma cut_zero (σ : F →+* R) (x : I → R) (b : Fin e → I → F) (i : Fin e) :
    let f := Ideal.Quotient.mk (cuts σ x b)
    form (f.comp σ) (f ∘ x) (b i) = 0 := by
  intro f
  rw [map_form]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

omit [IsNoetherianRing R] in
lemma Vertex.nonzero {x : I → R} (h : Vertex x 1) :
    ∃ q : Ideal R, q.IsPrime ∧ ∃ i, Ideal.Quotient.mk q (x i) ≠ 0 := by
  have := h.prime
  obtain ⟨q,hq,hq',_⟩ := below (d := 0) _ (by simpa using h.large :
    ((0 : ℕ) : ℕ∞) + 1 ≤ (Ideal.span (Set.range x)).height)
  refine ⟨q,hq,?_⟩
  by_contra! hh
  exact hq'.not_ge (Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact Ideal.Quotient.eq_zero_iff_mem.mp (hh i)))

omit [IsNoetherianRing R] in
lemma extend_zero {x : I → R} (σ : F →+* R) (b : I → F) (hx : form σ x b = 0)
    (j : Fin (m+1)) :
    form ((algebraMap R (cone x m)).comp σ) (fun i => coord x (i,j)) b = 0 := by
  apply Subtype.ext
  change (cone x m).val (form _ _ _) = (cone x m).val 0
  simp only [form,map_sum,map_mul,map_zero,RingHom.comp_apply]
  have h (i) : (cone x m).val (coord x (i,j)) = C (x i) * weight j := coord_val _ _ _
  simp_rw [h]
  change ∑ i, C (σ (b i)) * (C (x i) * weight j) = 0
  simp_rw [← mul_assoc,← Finset.sum_mul,← map_mul,← map_sum]
  rw [show ∑ i, σ (b i) * x i = 0 from hx,map_zero,zero_mul]

omit [Fintype I] [IsNoetherianRing R] in
lemma exchange {x : I → R} (i k : I) (j l : Fin (m+1)) :
    coord x (i,j) * coord x (k,l) = coord x (k,j) * coord x (i,l) := by
  apply Subtype.ext
  change (coord _ _).val * (coord _ _).val = (coord _ _).val * (coord _ _).val
  simp only [coord_val]
  ring

def Cross (x : Fin n × Fin t → R) :=
  ∀ i j k l, x (i,j)*x (k,l) = x (k,j)*x (i,l)

lemma stage (b : Fin e → Fin n × Fin (t+1) → F) (hn : 0 < n) (h : d+e = n+t) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsNoetherianRing R) (σ : F →+* R)
      (x : Fin n × Fin (t+1) → R), Vertex x d ∧ Cross x ∧ ∀ i, form σ x (b i) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    let x := X (R := F) (σ := Fin (n+1))
    have hx : Vertex x (n+1) := ⟨(origin F).1,(origin F).2⟩
    let y := coord (m := t) x
    have hy : Vertex y (d+e) := by rw [show d+e = t+n+1 by omega];exact hx.raise
    let σ := (algebraMap _ (cone x t)).comp (C (σ := Fin (n+1)) (R := F))
    let f := Ideal.Quotient.mk (cuts σ y b)
    have hR : IsNoetherianRing (cone x t) := inferInstance
    refine ⟨_,_,isNoetherianRing_of_surjective _ _ f Ideal.Quotient.mk_surjective,f.comp σ,f ∘ y,hy.cut σ b,?_,
      cut_zero σ y b⟩
    intro i j k l
    simp only [Function.comp_apply,← map_mul]
    exact congrArg f (exchange _ _ _ _)

def Triple (x : Fin v × Fin n × Fin t → R) :=
  ∀ a i j b k l, x (a,i,j)*x (b,k,l) = x (a,k,j)*x (b,i,l)

omit [Fintype I] [IsNoetherianRing R] in
lemma triple {x : Fin n × Fin t → R} (h : Cross x) :
    Triple (fun p : Fin (v+1) × Fin n × Fin t => coord x (p.2,p.1)) := by
  intro a i j b k l
  apply Subtype.ext
  change (coord _ _).val * (coord _ _).val = (coord _ _).val * (coord _ _).val
  simp only [coord_val]
  calc
    _ = C (x (i,j)*x (k,l)) * (weight a * weight b) := by rw [map_mul]; ring
    _ = _ := by rw [h,map_mul];ring

lemma finish (b : Fin e → I → F) {x : I → R} (σ : F →+* R) (h : Vertex x d)
    (lt : e < d) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (f : R →+* A),
      (∃ i, f (x i) ≠ 0) ∧ ∀ i, form (f.comp σ) (f ∘ x) (b i) = 0 := by
  let g := Ideal.Quotient.mk (cuts σ x b)
  have hc : Vertex x (1+e) := ⟨h.prime,le_trans (by exact_mod_cast (show 1+e ≤ d by omega)) h.large⟩
  obtain ⟨q,hq,i,hi⟩ := (hc.cut σ b).nonzero
  let f := Ideal.Quotient.mk q
  refine ⟨_,_,inferInstance,f.comp g,⟨i,hi⟩,fun i => ?_⟩
  change form (f.comp (g.comp σ)) (f ∘ (g ∘ x)) (b i) = 0
  rw [map_form,show form (g.comp σ) (g ∘ x) (b i) = 0 from cut_zero σ x b i,map_zero]

theorem incidence (b : Fin e → Fin n × Fin t → F) (c : Fin r → Fin v × Fin n × Fin t → F)
    (hn : 0 < n) (ht : 0 < t) (hv : 0 < v) (he : e ≤ n+t-2) (hr : e+r < n+t+v-2) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (σ : F →+* A)
      (z : Fin v × Fin n × Fin t → A), Triple z ∧ (∃ p, z p ≠ 0) ∧
        (∀ l i, form σ (fun p => z (l,p)) (b i) = 0) ∧ ∀ i, form σ z (c i) = 0 := by
  obtain _ | t := t
  · omega
  obtain _ | v := v
  · omega
  obtain ⟨R,_,_,σ,x,hx,hcross,hzero⟩ :=
    stage (d := n+t-e-1+1) b hn (by omega)
  let y := coord (m := v) x
  let z := fun p : Fin (v+1) × Fin n × Fin (t+1) => y (p.2,p.1)
  have heq : Set.range z = Set.range y := by
    ext a
    constructor
    · rintro ⟨p,rfl⟩;exact ⟨_,rfl⟩
    · rintro ⟨p,rfl⟩;exact ⟨(p.2,p.1),rfl⟩
  have hz : Vertex z (v+(n+t-e-1)+1) := by
    have H := hx.raise (m := v)
    exact ⟨by rw [heq];exact H.prime,by rw [heq];exact H.large⟩
  let τ := (algebraMap R (cone x v)).comp σ
  obtain ⟨A,_,ha,f,hnz,hf⟩ := finish c τ hz (by omega)
  refine ⟨A,_,ha,f.comp τ,f ∘ z,?_,hnz,?_,hf⟩
  · intro a i j b k l
    simp only [Function.comp_apply,← map_mul]
    exact congrArg f (triple hcross a i j b k l)
  · intro l i
    change form (f.comp τ) (f ∘ fun p => coord x (p,l)) (b i) = 0
    rw [map_form,extend_zero σ (b i) (hzero i),map_zero]

end Sudriter.ProjectionMoments.Incidence
