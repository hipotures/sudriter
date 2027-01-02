module
public import Sudriter.ProjectionMoments.Compress
public import Sudriter.ProjectionMoments.Griesmer

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule Matrix
open scoped Classical

variable {a b n r k u m : ℕ} {S : Submodule K (Mat a b)}

def keep (I : Finset (Fin r)) : Vec (Fin r) →ₗ[K] Vec (Fin I.card) :=
  LinearMap.funLeft K K (Subtype.val ∘ (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm)

lemma keep_sum (I : Finset (Fin r)) (x y z : Vec (Fin r))
    (kill : ∀ i, i ∉ I → x i * y i * z i = 0) :
    ∑ i, x i * y i * z i = ∑ i, keep I x i * keep I y i * keep I z i := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe I)
  rw [← sum_subset (subset_univ I) (fun i _ => kill i),
    sum_subtype I (fun i => Iff.rfl)]
  exact Fintype.sum_equiv e _ _ fun i => by simp [keep,e]

lemma keep_realizes (d : Scheme n a b r) (I : Finset (Fin r)) (h : d.On S)
    (kill : ∀ X ∈ S, ∀ Y Z i, i ∉ I → d.x X i * d.y Y i * d.z Z i = 0) :
    Realizes n S I.card := by
  refine ⟨⟨(keep I).comp d.x,(keep I).comp d.y,(keep I).comp d.z⟩,?_⟩
  intro X hx Y Z
  exact (h X hx Y Z).trans (keep_sum _ _ _ _ (kill X hx Y Z))

def supported (I : Finset (Fin r)) (f : Mat a b →ₗ[K] Vec (Fin r)) := away Iᶜ f

lemma mem_supported {I : Finset (Fin r)} {f : Mat a b →ₗ[K] Vec (Fin r)} {X : Mat a b} :
    X ∈ supported I f ↔ active (f X) ⊆ I := by
  simp [supported,mem_away,Finset.disjoint_left,Finset.subset_iff]
  exact ⟨fun h _ hne => Classical.byContradiction fun hn => hne (h hn),
    fun h _ hn => Classical.byContradiction fun hne => hn (h hne)⟩

lemma price_supported {d : Scheme n a b r} (h : d.Full) (I : Finset (Fin r)) :
    Realizes n (supported I d.x) I.card := by
  apply keep_realizes d I (fun X _ => h X mem_top)
  intro X hX Y Z i hi
  rw [not_not.mp (mt mem_active.mpr (mt (fun h => mem_supported.mp hX h) hi)),zero_mul,zero_mul]

/-- Every admissible dimension is checked. No monotonicity of the price in
the dimension of the supported space is needed. -/
def LossBound (n a b m w L : ℕ) : Prop :=
  ∀ k ≤ a*b, griesmer k m ≤ w →
    (∃ S : Submodule K (Mat a b), finrank K S = k ∧ Realizes n S w) → k ≤ L

lemma loss_bound {d : Scheme n a b r} (h : d.Full) (I : Finset (Fin r))
    (floor : ∀ X, X ≠ 0 → m ≤ (active (d.x X)).card)
    (hl : LossBound n a b m I.card k) : finrank K (supported I d.x) ≤ k := by
  let S := supported I d.x
  apply hl _ (S.finrank_le.trans_eq (dim_mat _ _)) _ ⟨_,rfl,price_supported h I⟩
  apply griesmer_bound (d.x.comp S.subtype) I le_rfl
  intro X hX
  have he : I.filter (fun i => d.x X.val i ≠ 0) = active (d.x X.val) := by
    ext i
    exact ⟨fun hi => mem_active.mpr (mem_filter.mp hi).2,fun hi =>
      mem_filter.mpr ⟨mem_supported.mp X.property hi,mem_active.mp hi⟩⟩
  exact (floor X.val (fun e => hX (Subtype.ext e))).trans_eq (congrArg Finset.card he.symm)

lemma loss_one {f : Mat a b →ₗ[K] Vec (Fin r)} {X : Mat a b} (hx : X ≠ 0)
    (floor : ∀ Y, Y ≠ 0 → m ≤ (active (f Y)).card) (hw : (active (f X)).card < 2*m) :
    finrank K (supported (active (f X)) f) ≤ 1 := by
  let S := supported (active (f X)) f
  let x : S := ⟨X,mem_supported.mpr le_rfl⟩
  exact one_word (f.comp S.subtype) x (fun e => hx (congrArg Subtype.val e))
    (fun Y hY => floor Y.val (fun e => hY (Subtype.ext e)))
    (fun Y => mem_supported.mp Y.property) hw

/-- Select exactly k surviving coordinates and correct every input by a
linear combination of strip elements to cancel those labels. -/
theorem select {V : Type} [AddCommGroup V] [Module K V]
    (I : Finset (Fin r)) (f : V →ₗ[K] Vec (Fin r)) (g : Mat a b →ₗ[K] V)
    (hk : k + finrank K (supported I (f.comp g)) ≤ a*b) :
    ∃ (J : Finset (Fin r)) (p : V →ₗ[K] V), I ⊆ J ∧ J.card = I.card+k ∧
    (∀ v, ∃ X, p v = v - g X) ∧ (∀ i ∈ J, i ∉ I → ∀ v, f (p v) i = 0) := by
  let l := restrictWord Iᶜ (f.comp g)
  have he := l.finrank_range_add_finrank_ker
  rw [dim_mat] at he
  change k + finrank K l.ker ≤ _ at hk
  obtain ⟨idx,hidx⟩ := SkewAugmentation.exists_surj_coords l.range k (by omega)
  let t : Fin k → Fin r := fun j => (idx j).val
  let q := (LinearMap.funLeft K K t).comp f
  have hs : Function.Surjective (q.comp g) := by
    intro w
    obtain ⟨⟨v, X,rfl⟩,e⟩ := hidx w
    exact ⟨X,e⟩
  obtain ⟨s,hs'⟩ := (q.comp g).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let T := univ.image t
  have inj : Function.Injective t := by
    intro i j h
    obtain ⟨X,e⟩ := hs (Pi.single i 1)
    have ee : (Pi.single i 1 : Vec (Fin k)) j = 1 := by
      rw [← e]
      change f (g X) (t j) = 1
      rw [← h]
      exact (congrFun e i).trans (Pi.single_eq_same _ _)
    by_contra hn
    simp [Ne.symm hn] at ee
  have hd : Disjoint I T := by
    apply disjoint_left.mpr
    intro i hi ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact mem_compl.mp (idx j).property hi
  refine ⟨I ∪ T, LinearMap.id - g.comp (s.comp q),subset_union_left,?_,
    fun v => ⟨s (q v),rfl⟩,?_⟩
  · rw [card_union_of_disjoint hd,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro i hi hi' v
    obtain ⟨j,_,rfl⟩ := mem_image.mp ((mem_union.mp hi).resolve_left hi')
    change f (v - g (s (q v))) (t j) = 0
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    exact (congrFun (LinearMap.congr_fun hs' (q v)) j).symm

end Sudriter.ProjectionMoments
