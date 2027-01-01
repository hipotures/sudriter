module
public import Sudriter.ConditionalPrices
@[expose] public section
noncomputable section
namespace Sudriter.Higher
open Finset Module Submodule
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]


omit [Fintype A] [Fintype B] [Fintype C] in
theorem trim {T : TensorF2 A B C} {r : ℕ} (h : Fits T r) :
    ∃ s p, s.card ≤ r ∧ T = expand s p ∧ ∀ i ∈ s, (p i).y ≠ 0 ∧ (p i).z ≠ 0 := by
  obtain ⟨s,p,hs,rfl⟩ := h
  let v := s.filter fun i => (p i).y ≠ 0 ∧ (p i).z ≠ 0
  refine ⟨v,p,(card_le_card (filter_subset _ _)).trans hs,?_,fun i hi => (mem_filter.mp hi).2⟩
  funext a b c
  symm
  apply sum_subset (filter_subset _ _)
  intro i hi hv
  by_cases e : (p i).y = 0
  · simp [e]
  have z : (p i).z = 0 := by_contra fun z => hv (mem_filter.mpr ⟨hi,e,z⟩)
  simp [z]

def Basic (T : TensorF2 A B C) (r : ℕ) :=
  codeMinimum T (r+1) ∨
  ((∀ h : Labels A, 2 ≤ finrank K (supportAt T h)) ∧
   (layer T 2).card < energyFloor r (2^(r-Fintype.card A)))

omit [Fintype C] in
theorem basicNo {T : TensorF2 A B C} {r : ℕ} (b : Basic T r) : Exclusion T r := by
  intro fits
  rcases b with b|⟨dist,small⟩
  · exact (Nat.not_succ_le_self r) (codeMinimumBound b fits)
  obtain ⟨s,p,hs,rfl⟩ := fits
  obtain ⟨u,sub,sz⟩ := Infinite.exists_superset_card_eq s r hs
  let w := wordsOf s p
  have far (h : Labels A) : 2 ≤ (w h).card := (dist h).trans (contraction s p h.val)
  have eq (h : Labels A) : active s p h.val ∩ u = w h :=
    inter_eq_left.mpr ((filter_subset _ _).trans sub)
  have ch := activationChart s u p (fun h hn => by
    change 0 < (active s p (⟨h,hn⟩ : Labels A).val ∩ u).card
    rw [eq]
    exact lt_of_lt_of_le (by decide : 0 < 2) (far _))
  rw [funext eq,sz] at ch
  obtain ⟨c⟩ := ch
  let E := u.powersetCard 1
  let load := fun i => (E.filter fun x => c.syn x = i).card
  have mass : (∑ i, load i) = E.card :=
    (card_eq_sum_card_fiberwise (s:=E) (t:=univ) (f:=c.syn) (fun _ _ => mem_univ _)).symm
  have low := balancedEnergy univ load
  rw [mass,card_univ,Fintype.card_fin,show E.card = r by simp [E,card_powersetCard,sz]] at low
  have hi := chartCharge c E (fun _ hx => (mem_powersetCard.mp hx).1)
    (fun h => if (w h).card = 2 then (w h).powersetCard 1 else ∅) (by
      intro h x y hx hy he
      have a := (mem_powersetCard.mp hx).2
      have b := (mem_powersetCard.mp hy).2
      have d := diffSize x y
      rw [← he] at d
      have := far h
      simp only [show (w h).card = 2 by omega,ite_true]
      rw [he]
      refine mem_powersetCard.mpr ⟨fun i hi => mem_symmDiff.mpr (.inl ⟨hi,?_⟩),a⟩
      intro hiy
      have := card_pos.mpr (show (x ∩ y).Nonempty from ⟨i,mem_inter.mpr ⟨hi,hiy⟩⟩)
      omega)
  have cost : (∑ h, (if (w h).card = 2 then (w h).powersetCard 1 else ∅).card)
      ≤ 2 * (layer (expand s p) 2).card := by
    rw [layer,card_filter,mul_sum]
    apply sum_le_sum
    intro h _
    by_cases two : (w h).card = 2
    · have r2 : finrank K (supportAt (expand s p) h) = 2 :=
        le_antisymm ((contraction s p h.val).trans two.le) (dist h)
      simp [two,r2,card_powersetCard]
    simp [two]
  have both := hi.trans cost
  change 2 * (∑ i, (load i).choose 2) ≤ _ at both
  omega

/-- An output section after a projection. The rank lower bound for
the section applies to the span of the surviving products. -/
def Section (T : TensorF2 A B C) (U : Submodule K (Vec B)) (m : ℕ) :=
  ∃ (L : MatrixF2 B C →ₗ[K] MatrixF2 B C) (n : ℕ) (pick : Fin n → A),
    (∀ y z, ∃ a b, L (simple y z) = simple a b) ∧
    (∀ y ∈ U, ∀ z, L (simple y z) = 0) ∧
    (∀ h, colSpan (Contraction T h) ≤ U → L (Contraction T h) = 0) ∧
    Exclusion (projected T L pick) m

theorem sectionBound (s : Positions) (p : ℕ → Product A B C)
    (U : Submodule K (Vec B)) {m : ℕ} (cert : Section (expand s p) U m)
    (G : Submodule K (Vec A)) (onU : ∀ h ∈ G, colSpan (Contraction (expand s p) h) ≤ U) :
    ∃ H : Submodule K (Vec A), H ≤ G ∧
      finrank K G + (m+1) + (hitsInside s p U).card ≤ s.card + finrank K H ∧
      finrank K (rowSpace (H.map (cm (expand s p)))) ≤ (hitsInside s p U).card := by
  obtain ⟨L,n,pick,prod,kill,vanish,excluded⟩ := cert
  let P := fun i => simple (p i).y (p i).z
  apply insideDimension s p _ (filter_subset _ _) L
    (fun i hi => kill _ (mem_filter.mp hi).2 _) G (fun h hh => vanish _ (onU h hh)) (m+1)
  rw [familySpan,map_span]
  by_contra! h
  apply excluded
  have fits := productSpanFits (projected (expand s p) L pick)
    (L '' (P '' (s : Set ℕ))) (by
      rintro _ ⟨_,⟨i,_,rfl⟩,rfl⟩
      exact prod _ _) (by
        intro d
        rw [← map_span]
        apply Submodule.mem_map_of_mem
        have eq : expand s p (pick d) = ∑ i ∈ s, (p i).x (pick d) • P i := by
          funext j k
          simp [P,simple,expand,mul_assoc]
        rw [eq]
        exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _
          (subset_span (Set.mem_image_of_mem _ hi))))
  obtain ⟨v,q,sz,e⟩ := fits
  exact ⟨v,q,sz.trans (Nat.le_of_lt_succ h),e⟩

theorem positionLimit (s : Positions) (p : ℕ → Product A B C)
    {r : ℕ} (hs : s.card ≤ r) {U : Submodule K (Vec B)} {m : ℕ}
    (b : Section (expand s p) U m) : (hitsInside s p U).card + (m+1) ≤ r := by
  obtain ⟨H,sub,dim,_⟩ := sectionBound s p U b ⊥ (by
    intro h hh
    rw [show h = 0 by simpa using hh]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp [Contraction]
    exact U.zero_mem)
  have := finrank_mono sub
  omega

/- Sylvester's inequality for two lists of vectors with common indices. -/
omit [Fintype A] [Fintype B] in
theorem sylvester (W : Positions) (y : ℕ → Vec B) (z : ℕ → Vec C)
    (M : MatrixF2 B C) (eq : M = ∑ i ∈ W, simple (y i) (z i)) :
    finrank K (familySpan W y) + finrank K (familySpan W z) ≤
      finrank K (colSpan M) + W.card := by
  let Y : Matrix B ↥W K := Matrix.of fun j i => y i.val j
  let Z : Matrix C ↥W K := Matrix.of fun k i => z i.val k
  have factor : Y * Z.transpose = Matrix.of M := by
    ext j k
    simp [Y,Z,Matrix.mul_apply,eq,simple,Function.swap]
    exact Finset.sum_attach W (fun t => y t j * z t k)
  have h := Matrix.rank_mul_ge Y Z.transpose
  rw [factor,Matrix.rank_transpose,Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols,Fintype.card_coe] at h
  have yr : Set.range Y.col = y '' (W : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.property,rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩
  have zr : Set.range Z.col = z '' (W : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.property,rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩
  rw [yr,zr] at h
  exact h

end Sudriter.Higher
