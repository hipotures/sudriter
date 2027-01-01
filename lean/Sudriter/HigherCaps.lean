module
public import Sudriter.CountLines
public import Sudriter.RadialCharge
@[expose] public section
noncomputable section
namespace Sudriter.Higher
open Finset Module Submodule
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]


/-- Either use the raw number of rank-four masks or sum local bounds.
The alternative for a regular group contains only finite data on T
and exclusions of explicit projections. -/
def lowCap (T : TensorF2 A B C) (r bound : ℕ) :=
  (layer T 4).card ≤ bound ∨
  ∃ price : Submodule K (Vec B) → ℕ, (∑ U ∈ spaces T 4, price U) ≤ bound ∧
  ∀ U ∈ spaces T 4, (block T 4 U).card ≤ price U ∨
    9 ≤ price U ∧ ∃ G, LineData T U G r ∧ ∀ h ∈ block T 4 U, h.val ∈ G

theorem lowCount (s : Positions) (p : ℕ → Product A B C) {r bound : ℕ}
    (hs : s.card ≤ r) (cap : lowCap (expand s p) r bound) :
    (paid s p 4 1).card ≤ bound := by
  let T := expand s p
  let F := paid s p 4 1
  have sub : F ⊆ layer T 4 := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  rcases cap with raw|⟨price,total,groups⟩
  · exact (card_le_card sub).trans raw
  apply le_trans _ total
  rw [card_eq_sum_card_fiberwise (s:=F) (t:=spaces T 4) (f:=supportAt T)
    (fun h hh => mem_image_of_mem _ (sub hh))]
  apply sum_le_sum
  intro U hu
  let H := F.filter fun h => supportAt T h = U
  have inc : H ⊆ block T 4 U := by
    intro h hh
    exact mem_filter.mpr ⟨sub (mem_filter.mp hh).1,(mem_filter.mp hh).2⟩
  rcases groups U hu with raw|⟨enough,G,data,ok⟩
  · exact (card_le_card inc).trans raw
  let S := insert (0 : Vec A) (H.image Subtype.val)
  have size : S.card = H.card + 1 := by
    have ne : (0 : Vec A) ∉ H.image Subtype.val := by
      intro hx
      obtain ⟨h,_,eq⟩ := mem_image.mp hx
      exact h.property eq
    rw [show S = _ from rfl,card_insert_of_notMem ne,card_image_of_injective _ Subtype.val_injective]
  have contained (h) (hh : h ∈ S) : h ∈ G := by
    rcases mem_insert.mp hh with rfl|e
    · exact G.zero_mem
    obtain ⟨g,hg,rfl⟩ := mem_image.mp e
    exact ok g (inc hg)
  have light (h) (hh : h ∈ S) : finrank K (extSpace s p U h) ≤ 5 := by
    rcases mem_insert.mp hh with rfl|e
    · have z : active s p 0 = ∅ := by simp [active,dot]
      have w : WSpace s p 0 ≤ U := by
        apply span_le.mpr
        rintro _ ⟨i,hi,rfl⟩
        exact (notMem_empty i (z ▸ (show i ∈ active s p 0 from hi))).elim
      rw [extSpace,sup_eq_left.mpr w,data.2.2.1]
      decide
    obtain ⟨g,hg,rfl⟩ := mem_image.mp e
    have le : U ≤ WSpace s p g.val := by
      rw [← (mem_filter.mp hg).2]
      exact contracted_le s p g.val
    rw [extSpace,sup_eq_right.mpr le]
    exact (mem_filter.mp (mem_filter.mp hg).1).2.2
  have card := nine s p hs data S contained light
  change H.card ≤ _
  omega

def fullCap (T : TensorF2 A B C) (r bound : ℕ) :=
  (layer T 4).card ≤ bound ∨ ∃ μ, overlap T 4 μ ∧ rate T 4 r 4 1 ∧
    (r*μ/4 ≤ bound ∨ ((spaces T 4).card ≤ bound ∧
      ∀ U ∈ spaces T 4, (block T 4 U).card ≤ 1 ∨
        ((∀ t, 7 ≤ t → t ≤ r → forbiddenSize T r U t) ∧
        ∀ g ∈ block T 4 U, ∀ h ∈ block T 4 U, g ≠ h →
          7 ≤ finrank K (supportAt (flipBC T) g ⊔ supportAt (flipBC T) h : Submodule K (Vec C)))))

theorem fullCount (s : Positions) (p : ℕ → Product A B C) {r bound : ℕ}
    (hs : s.card ≤ r) (nz : ∀ i ∈ s, (p i).y ≠ 0) (cap : fullCap (expand s p) r bound) :
    (paid s p 4 0).card ≤ bound := by
  let T := expand s p
  let F := paid s p 4 0
  have sub : F ⊆ layer T 4 := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  rcases cap with raw|⟨μ,over,b,small⟩
  · exact (card_le_card sub).trans raw
  have z := charge s p hs nz over b
  rw [one_mul] at z
  rcases small with small|⟨small,blockCap⟩
  · exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr ((mul_comm _ _).le.trans z) |>.trans small
  have inj : Set.InjOn (supportAt T) F := by
    intro g hg h hh eq
    by_contra ne
    let U := supportAt T g
    have u : U ∈ spaces T 4 := mem_image_of_mem _ (sub hg)
    have gg : g ∈ block T 4 U := mem_filter.mpr ⟨sub hg,rfl⟩
    have hp : h ∈ block T 4 U := mem_filter.mpr ⟨sub hh,eq.symm⟩
    rcases blockCap U u with unique|⟨bad,sep⟩
    · exact ne (card_le_one.mp unique _ gg _ hp)
    let I := hitsInside s p U
    have row (x : Labels A) (hx : x ∈ F) (e : supportAt T x = U) :
        supportAt (flipBC T) x ≤ familySpan I (fun i => (p i).z) := by
      unfold T
      rw [flipExpand]
      apply (contracted_le s (flipTerms p) x.val).trans
      apply span_mono
      apply Set.image_mono
      intro i hi
      have act : i ∈ wordsOf s p x := hi
      exact mem_filter.mpr ⟨(mem_filter.mp act).1,e ▸ supported s p hx i act⟩
    have lo := (sep g gg h hp ne).trans
      ((finrank_mono (sup_le (row g hg rfl) (row h hh eq.symm))).trans (familyBound _ _))
    obtain ⟨m,proj,conflict⟩ := bad _ lo ((card_le_card (filter_subset _ _)).trans hs)
    rcases conflict with conflict|⟨D,onU,large⟩
    · exact conflict.not_ge (positionLimit s p hs proj)
    obtain ⟨H,st,dim,hi⟩ := sectionBound s p U proj D onU
    exact (large H st (dim.trans (Nat.add_le_add_right hs _))).not_ge hi
  change F.card ≤ _
  rw [← card_image_of_injOn inj]
  exact (card_le_card (Finset.image_mono (supportAt T) sub)).trans small

structure Evidence (T : TensorF2 A B C) (r : ℕ) where
  dist : ∀ h : Labels A, 4 ≤ finrank K (supportAt T h)
  skip : ∀ h : Labels A, finrank K (supportAt T h) ≠ 5
  l : ℕ
  z : ℕ
  u : ℕ
  f : ℕ
  left : fullCap T r l
  right : fullCap (flipBC T) r z
  low : lowCap T r u
  price : costs T 6 r f
  strict : WeightDual.margin (Fintype.card A) r (l+z) (u+z+f)

set_option maxHeartbeats 900000 in
theorem sound {T : TensorF2 A B C} {r : ℕ} (a : Evidence T r) : Exclusion T r := by
  intro fits
  obtain ⟨s,p,hs,rfl,nz⟩ := trim fits
  have l := fullCount s p hs (fun i hi => (nz i hi).1) a.left
  have z := fullCount s (flipTerms p) hs (fun i hi => (nz i hi).2) (bound:=a.z)
    (by rw [← flipExpand]; exact a.right)
  have u := lowCount s p hs a.low
  have cost := tightBound s p hs a.price
  let w := wordsOf s p
  have far (h : Labels A) : 4 ≤ (w h).card := (a.dist h).trans (contraction s p h.val)
  apply WeightDual.close s p hs far _ _ a.strict
  · apply le_trans _ (Nat.add_le_add l z)
    simp only [paid,weightCount,card_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro h _
    have flip := supportRankFlip (expand s p) h
    rw [flipExpand] at flip
    have hi : finrank K (supportAt (expand s p) h) ≤ (wordsOf s p h).card := contraction _ _ _
    have sz := sizes s p h
    have dist := a.dist h
    have skip := a.skip h
    split_ifs <;> omega
  apply le_trans _ (Nat.add_le_add (Nat.add_le_add u z) cost)
  simp only [paid,weightCount,card_filter,mul_sum,← sum_add_distrib,chosen,layer,filter_filter]
  apply sum_le_sum
  intro h _
  have flip := supportRankFlip (expand s p) h
  rw [flipExpand] at flip
  have hi : finrank K (supportAt (expand s p) h) ≤ (wordsOf s p h).card := contraction _ _ _
  have sz := sizes s p h
  have dist := a.dist h
  have skip := a.skip h
  split_ifs <;> omega

end Sudriter.Higher
