module
public import Sudriter.ProjectionMoments.Children

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule Matrix OutputTransfer
open scoped Classical

variable {a b n r k l : ℕ} {S : Submodule K (Mat a b)} {d : Scheme n a b r}

lemma Scheme.On.y_inj (h : d.On S) (hc : Concise S) : Function.Injective d.y := by
  apply (injective_iff_map_eq_zero _).mpr
  intro Y hY
  ext i j
  have he : Y.col j ∈ ann (tr S) := by
    apply mem_ann_tr.mpr
    intro X hx
    have H := h.zero_product hx (Y := Y) (mem_away.mpr (by simp [hY,active]))
    exact (mul_col _ _ _).symm.trans (by rw [H]; rfl)
  rw [hc.2,mem_bot] at he
  exact congrFun he i

lemma basic_bounds (hn : 0 < n) (hc : Concise S) (h : Realizes n S r) :
    finrank K S ≤ r ∧ b*n ≤ r ∧ a*n ≤ r := by
  obtain ⟨d,h⟩ := h
  have H := LinearMap.finrank_le_finrank_of_injective (h.injective hn)
  have Y := LinearMap.finrank_le_finrank_of_injective (h.y_inj hc)
  have Z := LinearMap.finrank_le_finrank_of_injective ((d.on_flip S h).y_inj hc.flip)
  rw [finrank_pi,Fintype.card_fin] at H
  rw [dim_mat,finrank_pi,Fintype.card_fin] at Y Z
  exact ⟨H,Y,Z⟩

lemma fresh {V : Type} [AddCommGroup V] [Module K V] (f : V →ₗ[K] Vec (Fin r))
    (hf : Function.Injective f) (g : Mat a b →ₗ[K] V) (hg : Function.Injective g) :
    ∃ (I : Finset (Fin r)) (p : V →ₗ[K] V), I.card = a*b ∧
      (∀ v, ∃ X, p v = v - g X) ∧ (∀ i ∈ I, ∀ v, f (p v) i = 0) := by
  have he : supported ∅ (f.comp g) = ⊥ := by
    apply eq_bot_iff.mpr
    intro X hx
    apply (hf.comp hg)
    change f (g X) = f (g 0)
    rw [map_zero,map_zero]
    exact funext fun i => not_not.mp (mt mem_active.mpr
      (fun hi => notMem_empty _ (mem_supported.mp hx hi)))
  obtain ⟨I,p,_,hi,hp,hk⟩ := select (k := a*b) ∅ f g (by rw [he];simp)
  exact ⟨I,p,by simpa using hi,hp,fun i hI => hk i hI (notMem_empty _)⟩

lemma left_injective {L : Mat a b} {R : Mat b a} (e : R * L = 1) (n : ℕ) :
    Function.Injective (left L n) := by
  intro X Y h
  change L * X = L * Y at h
  simpa only [← Matrix.mul_assoc,e,Matrix.one_mul] using congrArg (R * ·) h

lemma right_injective {L : Mat a b} {R : Mat b a} (e : L * R = 1) (n : ℕ) :
    Function.Injective (right n L) := by
  intro X Y h
  change X * L = Y * L at h
  simpa only [Matrix.mul_assoc,e,Matrix.mul_one] using congrArg (· * R) h

lemma remove_y (h : d.On S) (hc : Concise S) (g : Mat k l →ₗ[K] Mat b n)
    (hg : Function.Injective g) :
    ∃ (p : Mat b n →ₗ[K] Mat b n) (I : Finset (Fin r)), I.card + k*l = r ∧
    (∀ Y, ∃ X, p Y = Y - g X) ∧ ∀ i, i ∉ I → ∀ Y, d.y (p Y) i = 0 := by
  obtain ⟨J,p,hJ,e,hk⟩ := fresh d.y (h.y_inj hc) g hg
  have := card_le_univ J
  rw [Fintype.card_fin] at this
  exact ⟨p,Jᶜ,by rw [card_compl,Fintype.card_fin]; omega,e,
    fun i hi => hk i (by simpa using hi)⟩

lemma complement_pair {P : Submodule K (Vec (Fin a))} (p : Strip P k)
    (q : Strip (orthE P) l) : p.incᵀ * q.inc = 0 := by
  ext i j
  have he := q.mem (Pi.single j 1) _ (p.mem (Pi.single i 1))
  rw [mulVec_single_one,mulVec_single_one] at he
  exact he

lemma splitting (hn : 0 < n) : ∃ P : Submodule K (Vec (Fin n)),
    Nonempty (Strip P 1) ∧ Nonempty (Strip (orthE P) (n-1)) := by
  let i : Fin n := ⟨0,hn⟩
  let P := K ∙ (Pi.single i 1 : Vec (Fin n))
  have hd : finrank K P = 1 := finrank_span_singleton
    (fun h => by have := congrFun h i; simp at this)
  have he := finrank_add_finrank_orthE P
  rw [Fintype.card_fin,hd] at he
  have hs := strip P
  have ht := strip (orthE P)
  rw [hd] at hs
  rw [Nat.eq_sub_of_add_eq' he] at ht
  exact ⟨P,hs,ht⟩

/-- Drop a repetition by selecting pivots for one whole output row. -/
theorem drop_repeat (hn : 1 < n) (hc : Concise S) (h : Realizes n S r) :
    ∃ t, t + b = r ∧ Realizes (n-1) S t := by
  obtain ⟨d,h⟩ := h
  obtain ⟨P,⟨p⟩,⟨q⟩⟩ := splitting (by omega : 0 < n)
  obtain ⟨f,I,hi,hf,hk⟩ := remove_y h hc (right b p.incᵀ)
    (right_injective (R := p.prᵀ) (by rw [← transpose_mul,p.pi,transpose_one]) _)
  let d' : Scheme (n-1) a b r :=
    ⟨d.x, d.y.comp (f.comp (right b q.pr)), d.z.comp (left q.inc a)⟩
  refine ⟨I.card,by simpa using hi,keep_realizes d' I ?_ ?_⟩
  · intro X hx Y Z
    refine Eq.trans ?_ (h X hx (f (Y * q.pr)) (q.inc * Z))
    obtain ⟨U,hu⟩ := hf (Y * q.pr)
    change f _ = _ - U * p.incᵀ at hu
    rw [hu,Matrix.mul_assoc X (_ - _),← Matrix.mul_assoc _ q.inc Z,Matrix.sub_mul,
      Matrix.mul_assoc Y,Matrix.mul_assoc U,complement_pair p q,q.pi,Matrix.mul_one,
      Matrix.mul_zero,sub_zero,← Matrix.mul_assoc]
  · intro X _ Y Z i hi'
    change _ * d.y (f (Y * q.pr)) i * _ = 0
    rw [hk i hi',mul_zero,zero_mul]

/-- A whole hyperplane of columns lies in the test space. Delete the
complementary labels before compressing to this grid. -/
theorem drop_column (hc : Concise S) (h : Realizes n S r)
    {P : Submodule K (Vec (Fin b))} (p : Strip P 1) (q : Strip (orthE P) (b-1))
    (hs : ∀ X : Mat a (b-1), q.put a X ∈ S) :
    ∃ t, t+n = r ∧ Grid n a (b-1) t := by
  obtain ⟨d,h⟩ := h
  obtain ⟨f,I,hi,hf,hk⟩ := remove_y h hc (left p.inc n) (left_injective p.pi _)
  let d' : Scheme n a (b-1) r :=
    ⟨d.x.comp (q.put a),d.y.comp (f.comp (left q.prᵀ n)),d.z⟩
  refine ⟨I.card,by simpa using hi,keep_realizes d' I ?_ ?_⟩
  · intro X _ Y Z
    refine Eq.trans ?_ (h _ (hs X) (f (q.prᵀ * Y)) Z)
    obtain ⟨U,hu⟩ := hf (q.prᵀ * Y)
    change f _ = _ - p.inc * U at hu
    have he : q.incᵀ * p.inc = 0 := by simpa using congrArg transpose (complement_pair p q)
    rw [hu,Matrix.mul_sub,← Matrix.mul_assoc,q.cancel]
    change _ = ((X * Y - X * q.incᵀ * (p.inc * U)) * Z).trace
    rw [Matrix.mul_assoc X q.incᵀ,← Matrix.mul_assoc q.incᵀ,he,Matrix.zero_mul,
      Matrix.mul_zero,sub_zero]
  · intro X _ Y Z i hi'
    change _ * d.y (f (q.prᵀ * Y)) i * _ = 0
    rw [hk i hi',mul_zero,zero_mul]

end Sudriter.ProjectionMoments
