module
public import Sudriter.ProjectionMoments.Moment
public import Sudriter.ProjectionMoments.Capacity

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule OutputTransfer
open scoped Matrix Classical

variable {a b n r : ℕ}

def left (X : Mat a b) (n : ℕ) : Mat b n →ₗ[K] Mat a n where
  toFun Y := X * Y
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

def right (n : ℕ) (X : Mat a b) : Mat n a →ₗ[K] Mat n b where
  toFun Y := Y * X
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

lemma mul_col (X : Mat a b) (Y : Mat b n) (i : Fin n) :
    (X * Y).col i = X.mulVecLin (Y.col i) := rfl

lemma rank_nullity (X : Mat a b) : X.rank + finrank K X.mulVecLin.ker = b := by
  have e := X.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at e
  exact e

lemma left_ker_dim (X : Mat a b) (n : ℕ) :
    finrank K (left X n).ker = n * finrank K X.mulVecLin.ker := by
  let P := X.mulVecLin.ker
  have he : (assemble n P).range = (left X n).ker := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      apply LinearMap.mem_ker.mpr
      ext i j
      exact congrFun (LinearMap.mem_ker.mp (x j).property) i
    · intro Y hY
      have hy : X * Y = 0 := LinearMap.mem_ker.mp hY
      exact ⟨fun j => ⟨Y.col j,LinearMap.mem_ker.mpr
        ((mul_col X Y j).symm.trans (by rw [hy]; rfl))⟩,rfl⟩
  have hi : Function.Injective (assemble n P) := fun _ _ h => funext fun j =>
    Subtype.ext (funext fun i => congrArg (fun M : Mat b n => M i j) h)
  rw [← he,LinearMap.finrank_range_of_inj hi,finrank_pi_fintype]
  simp [P]

lemma trace_nonzero (X : Mat a b) (h : ∀ Y : Mat b a, (X * Y).trace = 0) : X = 0 := by
  ext i j
  simpa only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul,Matrix.zero_apply]
    using h (Matrix.single j i 1)

lemma bit (x : K) (h : x ≠ 0) : x = 1 :=
  (show ∀ x : K, x ≠ 0 → x = 1 by decide) x h

def restrictWord (I : Finset (Fin r)) (f : Mat a b →ₗ[K] Vec (Fin r)) :=
  (LinearMap.funLeft K K (Subtype.val : ↥I → Fin r)).comp f

lemma away_dim (I : Finset (Fin r)) (f : Mat a b →ₗ[K] Vec (Fin r)) :
    a*b ≤ I.card + finrank K (away I f) := by
  have h := (restrictWord I f).finrank_range_add_finrank_ker
  have h' := (restrictWord I f).range.finrank_le
  rw [finrank_pi,Fintype.card_coe] at h'
  rw [dim_mat] at h
  exact h.ge.trans (Nat.add_le_add_right h' _)

lemma active_sum (u v w : Vec (Fin r)) :
    ∑ i, u i * v i * w i = ∑ i : ↥(active u), v i * w i := by
  rw [← sum_subtype (active u) (fun i => Iff.rfl) (fun i => v i * w i)]
  calc
    _ = ∑ i ∈ active u, u i * v i * w i := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ h
      rw [not_not.mp (mt mem_active.mpr h),zero_mul,zero_mul]
    _ = _ := sum_congr rfl fun _ h => by rw [bit _ (mem_active.mp h),one_mul]

namespace Scheme
variable {d : Scheme n a b r} {S : Submodule K (Mat a b)}

lemma On.contract (h : d.On S) {X : Mat a b} (hX : X ∈ S) (Y : Mat b n) (Z : Mat n a) :
    (X * Y * Z).trace =
    dotE (restrictWord (active (d.x X)) d.y Y) (restrictWord (active (d.x X)) d.z Z) := by
  rw [h X hX,active_sum]
  rfl

lemma On.zero_product (h : d.On S) {X : Mat a b} (hX : X ∈ S) {Y : Mat b n}
    (hy : Y ∈ away (active (d.x X)) d.y) : X * Y = 0 := by
  apply trace_nonzero
  intro Z
  rw [h.contract hX, show restrictWord (active (d.x X)) d.y Y = 0 from LinearMap.mem_ker.mp hy,
    dotE_zero_left]

lemma On.weight (h : d.On S) {X : Mat a b} (hX : X ∈ S) :
    n*X.rank ≤ (active (d.x X)).card := by
  have H := away_dim (active (d.x X)) d.y
  have e : away (active (d.x X)) d.y ≤ (left X n).ker :=
    fun _ hy => LinearMap.mem_ker.mpr (h.zero_product hX hy)
  have he := Submodule.finrank_mono e
  rw [left_ker_dim] at he
  have := congrArg (n * ·) (rank_nullity X)
  rw [mul_add,mul_comm n b] at this
  omega

/-- Sylvester's inequality on the active positions, proved by mapping the
kernel of left multiplication into the orthogonal of the third words. -/
theorem On.sylvester (h : d.On S) {X : Mat a b} (hX : X ∈ S) :
    b*n + n*a ≤ (active (d.x X)).card + n*X.rank +
      finrank K (away (active (d.x X)) d.y) + finrank K (away (active (d.x X)) d.z) := by
  let I := active (d.x X)
  let F := restrictWord I d.y
  let G := restrictWord I d.z
  let P := (left X n).ker
  have ort : P.map F ≤ orthE G.range := by
    rintro _ ⟨Y,hY,rfl⟩
    apply mem_orthE.mpr
    rintro _ ⟨Z,rfl⟩
    have e : X * Y = 0 := LinearMap.mem_ker.mp hY
    have eq := h.contract hX Y Z
    rw [e,Matrix.zero_mul,Matrix.trace_zero] at eq
    exact (dotE_comm _ _).trans eq.symm
  have he := (Nat.add_le_add_right (Submodule.finrank_mono ort) (finrank K G.range)).trans_eq
    (by rw [add_comm]; exact finrank_add_finrank_orthE G.range : _ = Fintype.card ↥I)
  have hi := image_dim P F
  have hk := Submodule.finrank_mono (show P ⊓ F.ker ≤ F.ker from inf_le_right)
  have hg := G.finrank_range_add_finrank_ker
  rw [Fintype.card_coe] at he
  rw [dim_mat] at hg
  have hp : finrank K P = n * finrank K X.mulVecLin.ker := left_ker_dim X n
  have := congrArg (n * ·) (rank_nullity X)
  rw [mul_add,mul_comm n b] at this
  change b*n+n*a ≤ I.card+n*X.rank+finrank K F.ker+finrank K G.ker
  omega

lemma On.injective (h : d.On S) (hn : 0 < n) :
    Function.Injective (d.x.comp S.subtype) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X hx
  have he := h.weight X.property
  change d.x X.val = 0 at hx
  rw [hx,show active (0 : Vec (Fin r)) = ∅ by simp [active],card_empty] at he
  exact Subtype.ext ((rank_zero_iff X.val).mp ((Nat.mul_eq_zero.mp
    (Nat.eq_zero_of_le_zero he)).resolve_left hn.ne'))

lemma Full.weight {d : Scheme n a b r} (h : d.Full) (X : Mat a b) :
    n*X.rank ≤ (active (d.x X)).card :=
  On.weight h (mem_top (x := X))

lemma Full.injective {d : Scheme n a b r} (h : d.Full) (hn : 0 < n) :
    Function.Injective d.x :=
  fun _ _ e => congrArg Subtype.val (On.injective h hn (a₁ := ⟨_,mem_top⟩)
    (a₂ := ⟨_,mem_top⟩) e)
end Scheme

lemma partners_eq (j : ℕ) (u : Vec (Fin r)) (f : Mat a b →ₗ[K] Vec (Fin r)) :
    partners j u f = population (away (active u) f) j := by
  simp only [population,mem_away,partners]

lemma partners_transpose (j : ℕ) (u : Vec (Fin r)) (f : Mat a b →ₗ[K] Vec (Fin r)) :
    partners j u (f.comp (Matrix.transposeLinearEquiv _ _ K K).toLinearMap) = partners j u f := by
  apply card_bij' (fun X _ => Xᵀ) (fun X _ => Xᵀ)
  · intro X hX
    obtain ⟨h,h'⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨mem_rankSet.mpr (X.rank_transpose.trans (mem_rankSet.mp h)),h'⟩
  · intro X hX
    obtain ⟨h,h'⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨mem_rankSet.mpr (X.rank_transpose.trans (mem_rankSet.mp h)),h'⟩
  · intros; rfl
  · intros; rfl

theorem low_rank_count (S : Submodule K (Mat a b)) (h : ∀ X ∈ S, X.rank ≤ 1) :
    population S 1 = 2^finrank K S - 1 := by
  let T := univ.filter (· ∈ S)
  have hc : T.card = 2 ^ finrank K S := by
    rw [← binary_card (↥S), Fintype.card_subtype]
  rw [← hc,← card_erase_of_mem (show (0 : Mat a b) ∈ T by simp [T])]
  apply congrArg Finset.card
  ext X
  simp only [mem_filter,mem_rankSet,mem_erase,T,mem_univ,true_and,Ne,← rank_zero_iff]
  by_cases hx : X ∈ S
  · have := h X hx
    simp [hx]; omega
  · simp [hx]

theorem reverse_pairs {d : Scheme n n n r} (h : d.Full) : Reverse d.x d.y d.z := by
  intro X hx
  let I := active (d.x X)
  have he := Scheme.On.sylvester h (mem_top (x := X))
  have hr : n*n+n - I.card ≤ finrank K (away I d.y) + finrank K (away I d.z) := by
    have hr : n * X.rank + n ≤ n*n := by
      by_cases hn : n = 0
      · simp [hn]
      · have : X.rank + 1 = n := by omega
        simpa [mul_add] using (congrArg (n * ·) this).le
    unfold I
    omega
  rw [partners_eq,partners_eq]
  refine (pairFloor_le hr).trans (le_of_eq ?_)
  rw [low_rank_count (away I d.y) ?_,low_rank_count (away I d.z) ?_]
  · intro Z hZ
    have hz : Z * X = 0 :=
      Scheme.On.zero_product h.rot.rot (mem_top (x := Z))
        (mem_away.mpr (mem_away.mp hZ).symm)
    have := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
    rw [Fintype.card_fin] at this
    omega
  · intro Y hY
    have := Matrix.rank_add_rank_le_card_of_mul_eq_zero
      (Scheme.On.zero_product h (mem_top (x := X)) hY)
    rw [Fintype.card_fin] at this
    omega

end Sudriter.ProjectionMoments
