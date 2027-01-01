module
public import Sudriter.PriceSupport
@[expose] public section
noncomputable section
namespace Sudriter.Higher
open Finset Module Submodule
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]


def width (s : Positions) (p : ℕ → Product A B C) (h : Labels A) :=
  finrank K (familySpan (wordsOf s p h) (fun i => (p i).y))

def paid (s : Positions) (p : ℕ → Product A B C) (k e : ℕ) :=
  univ.filter fun h : Labels A => finrank K (supportAt (expand s p) h) = k ∧ width s p h ≤ k+e

def spaces (T : TensorF2 A B C) (k : ℕ) := (layer T k).image (supportAt T)
def block (T : TensorF2 A B C) (k : ℕ) (U : Submodule K (Vec B)) :=
  (layer T k).filter fun h => supportAt T h = U

theorem sizes (s : Positions) (p : ℕ → Product A B C) (h : Labels A) :
    let k := finrank K (supportAt (expand s p) h)
    k ≤ width s p h ∧ k ≤ width s (flipTerms p) h ∧
    width s p h + width s (flipTerms p) h ≤ k + (wordsOf s p h).card := by
  refine ⟨finrank_mono (contracted_le s p h.val),?_,?_⟩
  · rw [supportRankFlip,flipExpand]
    exact finrank_mono (contracted_le s (flipTerms p) h.val)
  exact sylvester (wordsOf s p h) (fun i => (p i).y) (fun i => (p i).z)
    (Contraction (expand s p) h.val) (reconstruct s p h.val)

omit [Fintype C] in
theorem supported (s : Positions) (p : ℕ → Product A B C) {h : Labels A}
    {k : ℕ} (hh : h ∈ paid s p k 0) : uses s p h := by
  obtain ⟨rank,hi⟩ := (mem_filter.mp hh).2
  have eq := eq_of_le_of_finrank_le (contracted_le s p h.val) (hi.trans rank.symm.le)
  intro j hj
  rw [supportAt,eq]
  exact subset_span (Set.mem_image_of_mem _ hj)

def overlap (T : TensorF2 A B C) (k μ : ℕ) :=
  ∀ y : Vec B, y ≠ 0 → ((spaces T k).filter fun U => y ∈ U).card ≤ μ

def forbiddenSize (T : TensorF2 A B C) (r : ℕ) (U : Submodule K (Vec B)) (t : ℕ) :=
  ∃ m, Section T U m ∧ (r < t+(m+1) ∨ ∃ G : Submodule K (Vec A),
    (∀ h ∈ G, colSpan (Contraction T h) ≤ U) ∧
    ∀ H : Submodule K (Vec A), H ≤ G → finrank K G + (m+1) + t ≤ r + finrank K H →
      t < finrank K (rowSpace (H.map (cm T))))

/-- Finite support check. F ranges over subsets of one equal-support
group. Taking the span of F preserves its joint opposite support. -/
def rate (T : TensorF2 A B C) (k r c d : ℕ) :=
  ∀ U ∈ spaces T k, ∀ F ⊆ block T k U, ∀ (R : Submodule K (Vec C)),
    (∀ h ∈ F, supportAt (flipBC T) h ≤ R) →
    ∀ t ≤ r, finrank K R ≤ t → c*F.card ≤ d*t ∨ forbiddenSize T r U t

theorem charge (s : Positions) (p : ℕ → Product A B C) {k r c d μ : ℕ}
    (hs : s.card ≤ r) (nz : ∀ i ∈ s, (p i).y ≠ 0)
    (cover : overlap (expand s p) k μ) (b : rate (expand s p) k r c d) :
    c*(paid s p k 0).card ≤ d*(r*μ) := by
  let T := expand s p
  let F := paid s p k 0
  let G := spaces T k
  let f := supportAt T
  have sub : F ⊆ layer T k := fun h hh => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh).2.1⟩
  have mass := card_eq_sum_card_fiberwise (s:=F) (t:=G) (f:=f)
    (fun h hh => mem_image_of_mem _ (sub hh))
  have per (U) (hu : U ∈ G) :
      c*(F.filter fun h => f h = U).card ≤ d*(hitsInside s p U).card := by
    let V := F.filter fun h => f h = U
    let I := hitsInside s p U
    let R := familySpan I (fun i => (p i).z)
    have inc : V ⊆ block T k U := by
      intro h hh
      obtain ⟨l,e⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨sub l,e⟩
    have row : ∀ h ∈ V, supportAt (flipBC T) h ≤ R := by
      intro h hh
      obtain ⟨l,e⟩ := mem_filter.mp hh
      unfold T
      rw [flipExpand]
      apply (contracted_le s (flipTerms p) h.val).trans
      apply span_mono
      apply Set.image_mono
      intro i hi
      have act : i ∈ wordsOf s p h := hi
      change i ∈ hitsInside s p U
      rw [← e]
      exact mem_filter.mpr ⟨(mem_filter.mp act).1,supported s p l i act⟩
    have sz : I.card ≤ r := (card_le_card (filter_subset _ _)).trans hs
    rcases b U hu V inc R row _ sz (familyBound _ _) with ok|⟨m,proj,bad⟩
    · exact ok
    rcases bad with bad|⟨D,onU,large⟩
    · exact (bad.not_ge (positionLimit s p hs proj)).elim
    obtain ⟨H,subH,lo,hi⟩ := sectionBound s p U proj D onU
    exact ((large H subH (lo.trans (Nat.add_le_add_right hs _))).not_ge hi).elim
  have total : ∑ U ∈ G, (hitsInside s p U).card ≤ r*μ := by
    simp only [hitsInside,card_filter]
    rw [sum_comm]
    refine le_trans ?_ (Nat.mul_le_mul_right μ hs)
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    simpa only [card_filter] using cover _ (nz i hi)
  change c * F.card ≤ _
  rw [mass,mul_sum]
  apply (sum_le_sum per).trans
  rw [← mul_sum]
  exact Nat.mul_le_mul_left d total

structure Auxiliary (T : TensorF2 A B C) (r : ℕ) where
  dist : ∀ h : Labels A, 3 ≤ finrank K (supportAt T h)
  μ : ℕ
  ν : ℕ
  a : overlap T 3 μ
  b : overlap (flipBC T) 3 ν
  left : rate T 3 r 6 7
  right : rate (flipBC T) 3 r 6 7
  tight : ℕ
  prices : costs T 4 r tight
  k : ℕ
  two : 2 ≤ k
  pos : Fintype.card A < r
  margin : 3*(7*r*μ/6 + 7*r*ν/6 + tight) + (k+1).choose 2 * (2^(r-Fintype.card A)-1) <
    k * (r.choose 2) + ((k+1).choose 2 - (k-2+1).choose 2) * r

theorem auxiliaryNo {T : TensorF2 A B C} {r : ℕ} (a : Auxiliary T r) : Exclusion T r := by
  intro fits
  obtain ⟨s,p,hs,rfl,nz⟩ := trim fits
  let w := wordsOf s p
  have far (h : Labels A) : 3 ≤ (w h).card := (a.dist h).trans (contraction s p h.val)
  have noTwo : weightCount w 2 = 0 := by
    apply card_eq_zero.mpr
    exact filter_false_of_mem (fun h _ => by have := far h; omega)
  have left := charge s p hs (fun i hi => (nz i hi).1) a.a a.left
  have right : 6*(paid s (flipTerms p) 3 0).card ≤ 7*(r*a.ν) := by
    apply charge s (flipTerms p) hs (fun i hi => (nz i hi).2) (μ:=a.ν)
    · rw [← flipExpand]; exact a.b
    rw [← flipExpand]; exact a.right
  have tight := tightBound s p hs a.prices
  have short : 2*weightCount w 3 + weightCount w 4 ≤
      (paid s p 3 0).card + (paid s (flipTerms p) 3 0).card + (chosen s p 4).card := by
    simp only [chosen,layer,paid,weightCount,filter_filter,card_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro h _
    have rank := a.dist h
    have hi : finrank K (supportAt (expand s p) h) ≤ (w h).card := contraction _ _ _
    have step := sizes s p h
    have flip := supportRankFlip (expand s p) h
    rw [flipExpand] at flip
    unfold w at *
    split_ifs <;> omega
  obtain ⟨u,sub,len⟩ := Infinite.exists_superset_card_eq s _ hs
  have inc (h : Labels A) : w h ⊆ u := (filter_subset _ _).trans sub
  have eq (h : Labels A) : active s p h.val ∩ u = w h := inter_eq_left.mpr (inc h)
  have ch := activationChart s u p (fun h hn => by
    change 0 < (active s p (⟨h,hn⟩ : Labels A).val ∩ u).card
    rw [eq]
    exact lt_of_lt_of_le (by decide : 0 < 3) (far _))
  rw [funext eq,len] at ch
  obtain ⟨c⟩ := ch
  have e := (splitEnergy c (fun h => le_trans (by decide : 2 ≤ 3) (far h))
    inc (a.k-2) a.k (by omega)).2
  rw [len,noTwo,show a.k-(a.k-2)=2 by have := a.two; omega] at e
  simp only [Nat.sub_zero,Nat.choose_zero_succ,mul_zero,zero_add] at e
  have m := a.margin
  rw [mul_assoc 7 r, mul_assoc 7 r] at m
  have l := (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr ((mul_comm _ _).le.trans left)
  have f := (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr ((mul_comm _ _).le.trans right)
  omega

end Sudriter.Higher
