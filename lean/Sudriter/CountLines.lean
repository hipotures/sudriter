module
public import Sudriter.SupportLines
@[expose] public section
noncomputable section
namespace Sudriter.Higher
open Finset Module Submodule
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]


omit [Fintype A] [Fintype C] in
theorem sameLine {U V W : Submodule K (Vec B)} (d : finrank K U = 4)
    (_v : U ≤ V) (_w : U ≤ W) (dv : finrank K V ≤ 5) (dw : finrank K W ≤ 5)
    (e : U < V ⊓ W) : V = W := by
  have large := Submodule.finrank_lt_finrank_of_lt e
  have a := eq_of_le_of_finrank_le (show V ⊓ W ≤ V from inf_le_left) (by omega)
  have b := eq_of_le_of_finrank_le (show V ⊓ W ≤ W from inf_le_right) (by omega)
  exact a.symm.trans b

def extSpace (s : Positions) (p : ℕ → Product A B C) (U : Submodule K (Vec B)) (h : Vec A) :=
  U ⊔ WSpace s p h

omit [Fintype C] in
theorem translated (s : Positions) (p : ℕ → Product A B C) {U : Submodule K (Vec B)}
    (d : finrank K U = 4) (x y : Vec A)
    (out : U < extSpace s p U x)
    (small : ∀ h ∈ ({x,y,y-x} : Finset (Vec A)), finrank K (extSpace s p U h) ≤ 5) :
    WSpace s p y ≤ extSpace s p U x := by
  let V := extSpace s p U
  have all (h : Vec A) : U ≤ V h := le_sup_left
  have inV (h : Vec A) : WSpace s p h ≤ V h := le_sup_right
  have dx := small x (by simp)
  have dy := small y (by simp)
  have dz := small (y-x) (by simp)
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  by_contra outside
  obtain ⟨is,act⟩ := mem_filter.mp (show i ∈ active s p y from hi)
  have miss : dot x (p i).x = 0 := by
    by_contra hx
    exact outside (inV x (subset_span (Set.mem_image_of_mem _ (mem_filter.mpr ⟨is,hx⟩))))
  have hit : i ∈ active s p (y-x) := by
    refine mem_filter.mpr ⟨is,?_⟩
    simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]
    change dot y (p i).x - dot x (p i).x ≠ 0
    rwa [miss,sub_zero]
  have larger : U < V y ⊓ V (y-x) := by
    refine lt_of_le_not_ge (le_inf (all _) (all _)) (fun le => outside (all x (le ?_)))
    exact ⟨inV y (subset_span (Set.mem_image_of_mem _ hi)),
      inV (y-x) (subset_span (Set.mem_image_of_mem _ hit))⟩
  have eq := sameLine d (all _) (all _) dy dz larger
  have inc : V x ≤ V y := by
    apply sup_le (all _)
    have sub := spaceSub s p y (y-x)
    rw [sub_sub_cancel] at sub
    exact sub.trans (sup_le (inV y) ((inV (y-x)).trans eq.ge))
  have eq' := sameLine d (all _) (all _) dx dy (by rwa [inf_eq_left.mpr inc])
  exact outside (eq'.ge (inV y (subset_span (Set.mem_image_of_mem _ hi))))

/-- With eleven light elements including zero, every occupied line gives
a subspace of dimension at least three, by intersection with a translate.
Two distinct such lines would share a plane in the original support. -/
theorem nine (s : Positions) (p : ℕ → Product A B C) {r : ℕ}
    (hs : s.card ≤ r) {U : Submodule K (Vec B)} {G : Submodule K (Vec A)}
    (data : LineData (expand s p) U G r) (S : Finset (Vec A))
    (sub : ∀ h ∈ S, h ∈ G) (small : ∀ h ∈ S, finrank K (extSpace s p U h) ≤ 5) :
    S.card ≤ 10 := by
  by_contra! big
  let V := extSpace s p U
  have du := data.2.2.1
  have dg := data.2.1
  have has (x) : U ≤ V x := le_sup_left
  have mem (x) : WSpace s p x ≤ V x := le_sup_right
  have cardSub (Z : Finset (Vec A)) (D : Submodule K (Vec A)) (inc : ∀ z ∈ Z, z ∈ D) :
      Z.card ≤ 2 ^ finrank K D := by
    have le := Fintype.card_le_of_injective (fun z : Z => (⟨z.val,inc z.val z.property⟩ : D))
      (fun x y eq => Subtype.ext (congrArg (fun z : D => (z.val : Vec A)) eq))
    simpa [Module.card_eq_pow_finrank (K:=K) (V:=D),ZMod.card,K] using le
  have narrow : finrank K (keep s p G U) < 2 := by
    by_contra! lo
    have bound := data.2.2.2.1 _ (show keep s p G U ≤ G from inf_le_left) lo
    have upper := rowsInside s p U (keep s p G U)
      (fun h hh => ((memKeep s p G U h).mp hh).2)
    exact (by decide : ¬7 ≤ 6) (bound.trans (upper.trans (insideSix s p hs data)))
  have many (x) (hx : x ∈ S) (out : U < V x) : 3 ≤ finrank K (keep s p G (V x)) := by
    let D := S.image fun y => y-x
    have size : D.card = S.card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have whole := cardSub (S ∪ D) G (by
      intro z hz
      rcases mem_union.mp hz with h|h
      · exact sub z h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact G.sub_mem (sub y hy) (sub x hx))
    rw [dg] at whole
    have count := card_union_add_card_inter S D
    have bound := cardSub (S ∩ D) (keep s p G (V x)) (by
      intro z hz
      obtain ⟨h,hh⟩ := mem_inter.mp hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
      refine (memKeep _ _ _ _ _).mpr ⟨sub _ h,?_⟩
      have sy := translated s p du x y out (by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl|rfl <;> apply small <;> assumption)
      exact (spaceSub s p y x).trans (sup_le sy (mem x)))
    by_contra! bad
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (show finrank K (keep s p G (V x)) ≤ 2 by omega)
    omega
  obtain ⟨x,hx,out⟩ : ∃ x ∈ S, U < V x := by
    by_contra! all
    have bound := cardSub S (keep s p G U) (by
      intro x hx
      exact (memKeep _ _ _ _ _).mpr ⟨sub _ hx,(mem x).trans (by by_contra bad; exact all x hx (lt_of_le_not_ge (has _) bad))⟩)
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show finrank K (keep s p G U) ≤ 1 by omega)
    omega
  have covered (y) (hy : y ∈ S) : WSpace s p y ≤ V x := by
    by_cases inside : V y ≤ U
    · exact (mem y).trans (inside.trans (has x))
    have large := many y hy (lt_of_le_not_ge (has y) inside)
    have large' := many x hx out
    by_cases eq : V x = V y
    · exact eq.ge.trans' (mem y)
    have cap : keep s p G (V x) ⊓ keep s p G (V y) ≤ keep s p G U := by
      intro z hz
      obtain ⟨hg,xz⟩ := (memKeep _ _ _ _ _).mp hz.1
      have yz := ((memKeep _ _ _ _ _).mp hz.2).2
      have smallInf : V x ⊓ V y ≤ U := by
        by_contra bad
        exact eq (sameLine du (has x) (has y) (small x hx) (small y hy)
          (lt_of_le_not_ge (le_inf (has _) (has _)) bad))
      exact (memKeep _ _ _ _ _).mpr ⟨hg,(le_inf xz yz).trans smallInf⟩
    have top : keep s p G (V x) ⊔ keep s p G (V y) ≤ G := sup_le inf_le_left inf_le_left
    have botDim := finrank_mono cap
    have topDim := finrank_mono top
    have both := finrank_sup_add_finrank_inf_eq (keep s p G (V x)) (keep s p G (V y))
    omega
  have complete : G ≤ keep s p G (V x) := by
    have bound := cardSub S (keep s p G (V x))
      (fun y hy => (memKeep _ _ _ _ _).mpr ⟨sub y hy,covered y hy⟩)
    have dim : finrank K G ≤ finrank K (keep s p G (V x)) := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show finrank K (keep s p G (V x)) ≤ 3 by omega)
      omega
    exact (eq_of_le_of_finrank_le (show keep s p G (V x) ≤ G from inf_le_left) dim).ge
  exact properLine s p hs data (V x) out (small x hx)
    (fun h hh => ((memKeep _ _ _ _ _).mp (complete hh)).2)

end Sudriter.Higher
