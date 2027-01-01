module
public import Sudriter.BalancedCharge
@[expose] public section
noncomputable section
namespace Sudriter
open Module Finset
open scoped Classical
variable {A B C : Type} [Fintype A]

def differenceLabel (h g : Labels A) (ne : h ≠ g) : Labels A :=
  ⟨h.val - g.val,sub_ne_zero.mpr (fun e => ne (Subtype.ext e))⟩

theorem differenceWord (s : Positions) (p : ℕ → Product A B C)
    (h g : Labels A) (ne : h ≠ g) :
    wordsOf s p (differenceLabel h g ne) = symmDiff (wordsOf s p h) (wordsOf s p g) := by
  ext i
  have bit : ∀ a b : K, a-b ≠ 0 ↔ (a ≠ 0 ∧ ¬b ≠ 0) ∨ (b ≠ 0 ∧ ¬a ≠ 0) := by decide
  simp only [wordsOf,active,mem_symmDiff,mem_filter]
  simp only [differenceLabel,
    show dot (h.val-g.val) (p i).x = dot h.val (p i).x - dot g.val (p i).x by
      simp [dot,sub_mul,sum_sub_distrib],bit]
  tauto

theorem differenceIn (V : Submodule K (Vec A)) {h g : Labels A}
    (hh : h ∈ labelsIn V) (hg : g ∈ labelsIn V) (ne : h ≠ g) :
    differenceLabel h g ne ∈ labelsIn V :=
  mem_filter.mpr ⟨mem_univ _,V.sub_mem (mem_filter.mp hh).2 (mem_filter.mp hg).2⟩

theorem shiftCount (h : Labels A) (X Y : Finset (Labels A)) (out : h ∉ X)
    (maps : ∀ g ∈ X, ∀ ne : h ≠ g, differenceLabel h g ne ∈ Y) : X.card ≤ Y.card := by
  apply le_trans _ (card_image_le (s:=Y) (f:=fun g => g.val))
  apply card_le_card_of_injOn (fun g : Labels A => h.val - g.val)
  · intro g hg
    have ne : h ≠ g := by rintro rfl; contradiction
    exact mem_image.mpr ⟨_,maps g hg ne,rfl⟩
  exact fun _ _ _ _ e => Subtype.ext (sub_right_injective e)

theorem eightOfFifteen (V : Submodule K (Vec A)) (size : (labelsIn V).card = 15)
    (P : Labels A → Prop) [DecidablePred P] (h : Labels A) (hh : h ∈ labelsIn V) (ph : P h)
    (toggle : ∀ g, ∀ ne : h ≠ g, P (differenceLabel h g ne) ↔ ¬P g) :
    ((labelsIn V).filter P).card = 8 := by
  let X := (labelsIn V).filter P
  let Y := (labelsIn V).filter fun g => ¬P g
  have hx : h ∈ X := mem_filter.mpr ⟨hh,ph⟩
  have one : Y.card ≤ X.card := by
    apply shiftCount h _ _ (by simp [Y,ph])
    intro g hg ne
    obtain ⟨gv,pg⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨differenceIn V hh gv ne,(toggle g ne).mpr pg⟩
  have two : (X.erase h).card ≤ Y.card := by
    apply shiftCount h _ _ (notMem_erase _ _)
    intro g hg ne
    obtain ⟨gv,pg⟩ := mem_filter.mp (mem_erase.mp hg).2
    exact mem_filter.mpr ⟨differenceIn V hh gv ne,fun e => (toggle g ne).mp e pg⟩
  rw [card_erase_of_mem hx] at two
  have both : X.card + Y.card = 15 := (card_filter_add_card_filter_not _).trans size
  change X.card = 8
  omega

theorem eightPerCoordinate (s : Positions) (p : ℕ → Product A B C)
    (V : Submodule K (Vec A)) (size : (labelsIn V).card = 15) (i : ℕ)
    (hi : i ∈ (labelsIn V).biUnion (wordsOf s p)) :
    ((labelsIn V).filter fun h => i ∈ wordsOf s p h).card = 8 := by
  obtain ⟨h,hh,ph⟩ := mem_biUnion.mp hi
  apply eightOfFifteen V size (fun h => i ∈ wordsOf s p h) h hh ph
  intro g ne
  simp [differenceWord,mem_symmDiff,ph]

theorem totalFourWeights (s : Positions) (p : ℕ → Product A B C)
    (V : Submodule K (Vec A)) (size : (labelsIn V).card = 15) :
    (∑ h ∈ labelsIn V, (wordsOf s p h).card) = 8 * ((labelsIn V).biUnion (wordsOf s p)).card := by
  let u := (labelsIn V).biUnion (wordsOf s p)
  calc
    _ = ∑ h ∈ labelsIn V, (u.filter fun i => i ∈ wordsOf s p h).card := by
      apply sum_congr rfl
      intro h hh
      have sub : wordsOf s p h ⊆ u := subset_biUnion_of_mem (wordsOf s p) hh
      rw [show (u.filter fun i => i ∈ wordsOf s p h) = wordsOf s p h by
        ext; simp only [mem_filter]; exact and_iff_right_of_imp (fun hi => sub hi)]
    _ = ∑ i ∈ u, ((labelsIn V).filter fun h => i ∈ wordsOf s p h).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ = _ := by
      rw [mul_comm,← smul_eq_mul,← sum_const]
      exact sum_congr rfl (eightPerCoordinate s p V size)

/-- A nonzero parity functional is balanced. -/
theorem parityCount (s : Positions) (p : ℕ → Product A B C)
    (V : Submodule K (Vec A)) (size : (labelsIn V).card = 15) :
    let odd := (labelsIn V).filter fun h => (wordsOf s p h).card % 2 = 1
    odd.card = 0 ∨ odd.card = 8 := by
  intro odd
  by_cases zero : odd.card = 0
  · exact .inl zero
  obtain ⟨h,hh⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨mem,ph⟩ := mem_filter.mp hh
  right
  apply eightOfFifteen V size (fun h => (wordsOf s p h).card % 2 = 1) h mem ph
  intro g ne
  rw [differenceWord]
  have := diffSize (wordsOf s p h) (wordsOf s p g)
  omega

/-- At least three nonzero words vanish at both chosen active positions.
Their coordinate difference is either identically zero or balanced. -/
theorem offBoth (s : Positions) (p : ℕ → Product A B C)
    (V : Submodule K (Vec A)) (size : (labelsIn V).card = 15)
    (i j : ℕ) (hi : i ∈ (labelsIn V).biUnion (wordsOf s p))
    (hj : j ∈ (labelsIn V).biUnion (wordsOf s p)) :
    3 ≤ ((labelsIn V).filter fun h => i ∉ wordsOf s p h ∧ j ∉ wordsOf s p h).card := by
  let w := wordsOf s p
  let G := labelsIn V
  let P := fun h => ¬(i ∈ w h ↔ j ∈ w h)
  have different : (G.filter P).card ≤ 8 := by
    by_cases zero : (G.filter P).card = 0
    · omega
    obtain ⟨h,hh⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    obtain ⟨mem,ph⟩ := mem_filter.mp hh
    apply le_of_eq (eightOfFifteen V size P h mem ph _)
    intro g ne
    simp only [P,w,differenceWord,mem_symmDiff] at ph ⊢
    by_cases a : i ∈ wordsOf s p h <;> by_cases b : j ∈ wordsOf s p h <;>
      by_cases c : i ∈ wordsOf s p g <;> by_cases d : j ∈ wordsOf s p g <;>
      simp [a,b,c,d] at ph ⊢
  let Z := G.filter fun h => i ∉ w h ∧ j ∉ w h
  have count : (G.filter fun h => i ∈ w h).card + (G.filter fun h => j ∈ w h).card +
      (G.filter P).card + 2 * Z.card = G.card * 2 := by
    rw [← smul_eq_mul G.card,← sum_const]
    simp only [Z,card_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro h _
    unfold P
    by_cases a : i ∈ w h <;> by_cases b : j ∈ w h <;> simp [a,b]
  have a : (G.filter fun h => i ∈ w h).card = 8 := eightPerCoordinate s p V size i hi
  have b : (G.filter fun h => j ∈ w h).card = 8 := eightPerCoordinate s p V size j hj
  change G.card = 15 at size
  change 3 ≤ Z.card
  omega

theorem twoForcesLoss (s : Positions) (p : ℕ → Product A B C)
    (V : Submodule K (Vec A)) (size : (labelsIn V).card = 15)
    (far : ∀ h : Labels A, 2 ≤ (wordsOf s p h).card) :
    let Z := (labelsIn V).filter fun h => (wordsOf s p h).card = 2
    let H := (labelsIn V).filter fun h => 4 < (wordsOf s p h).card
    0 < Z.card → 4 ≤ Z.card + H.card := by
  intro Z H pos
  let G := labelsIn V
  let w := wordsOf s p
  obtain ⟨h,hh⟩ := card_pos.mp pos
  obtain ⟨mem,ph⟩ := mem_filter.mp hh
  obtain ⟨i,j,_,pair⟩ := card_eq_two.mp ph
  have sub : w h ⊆ G.biUnion w := subset_biUnion_of_mem w mem
  change w h = {i,j} at pair
  let D := G.filter fun g => i ∉ w g ∧ j ∉ w g
  have three : 3 ≤ D.card := offBoth s p V size i j (sub (by simp [pair])) (sub (by simp [pair]))
  have out : h ∉ D := by simp [D,pair]
  have one : (D.filter fun g => (w g).card = 2).card ≤ (Z.erase h).card := by
    apply card_le_card
    intro g hg
    obtain ⟨gd,wg⟩ := mem_filter.mp hg
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_filter.mpr ⟨(mem_filter.mp gd).1,wg⟩⟩
  have two : (D.filter fun g => ¬(w g).card = 2).card ≤ H.card := by
    apply shiftCount h _ _ (by simp [out])
    intro g hg ne
    obtain ⟨gd,wg⟩ := mem_filter.mp hg
    obtain ⟨gv,a,b⟩ := mem_filter.mp gd
    refine mem_filter.mpr ⟨differenceIn V mem gv ne,?_⟩
    rw [differenceWord]
    have dis : w h ∩ w g = ∅ := by
      ext k
      simp only [mem_inter,pair,mem_insert,mem_singleton,notMem_empty,iff_false]
      grind
    have d := diffSize (w h) (w g)
    rw [dis,card_empty] at d
    have lower : 2 ≤ (w g).card := far g
    change 4 < (symmDiff (w h) (w g)).card
    have sz : (w h).card = 2 := ph
    omega
  rw [card_erase_of_mem hh] at one
  have := card_filter_add_card_filter_not (s:=D) (fun g => (w g).card = 2)
  omega

/-- The arithmetic of the four-dimensional binary spectrum. L is the
actual length, z and o count twos and odd words, t counts heavy words,
H is their total weight and M the largest. -/
theorem fourArithmetic (L z o t H M : ℕ)
    (parity : o = 0 ∨ o = 8) (paired : 0 < z → 4 ≤ z + t)
    (constant : z = 0 → o = 0 → t = 0 → 8*L = 60)
    (mass : 8*L + 2*z + 4*t ≤ 60 + H)
    (oddMass : 8*L + o + 4*t ≤ 60 + H + t)
    (length : M ≤ L) (evenMax : o = 0 → M%2 = 0) (upper : H ≤ t*M)
    (pair : H + (t-1)*(M + (if z > 0 then 2 else if o > 0 then 3 else 4))
        ≤ M + (t-1)*(2*L)) :
    (7 ≤ L → 1 ≤ t) ∧ (8 ≤ L → 0 < z → 3 ≤ t) ∧ (9 ≤ L → z = 0 → 5 ≤ t) := by
  refine ⟨?_,?_,?_⟩
  · intro l
    by_contra! h
    have e : t = 0 := by omega
    rw [e,zero_mul] at upper
    omega
  · intro l pos
    by_contra! h
    rw [ite_eq_left pos] at pair
    rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with e|e|e <;>
      rw [e] at upper pair <;> norm_num at upper pair <;> omega
  · intro l zero
    by_contra! h
    rw [ite_eq_right (by omega : ¬z > 0)] at pair
    rcases show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega with e|e|e|e|e <;>
      rw [e] at upper pair <;> split at pair <;> norm_num at upper pair <;> omega

theorem heavyTotal {I : Type} (S : Finset I) (w : I → ℕ) (L δ : ℕ)
    (size : ∀ i ∈ S, w i ≤ L)
    (dist : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → w i + w j + δ ≤ 2*L) :
    ∃ M ≤ L, (M = 0 ∨ ∃ h ∈ S, M = w h) ∧
      (∑ i ∈ S, w i) ≤ S.card*M ∧
      (∑ i ∈ S, w i) + (S.card-1)*(M+δ) ≤ M + (S.card-1)*(2*L) := by
  by_cases empty : S = ∅
  · exact ⟨0,by simp [empty]⟩
  obtain ⟨h,hh,largest⟩ := exists_max_image S w (nonempty_iff_ne_empty.mpr empty)
  refine ⟨w h,size h hh,.inr ⟨h,hh,rfl⟩,?_,?_⟩
  · rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum largest
  have b : (∑ i ∈ S.erase h, (w i + (w h+δ))) ≤ ∑ _i ∈ S.erase h, 2*L := by
    apply sum_le_sum
    intro i hi
    rw [← add_assoc]
    exact dist i (mem_erase.mp hi).2 h hh (mem_erase.mp hi).1
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_erase_of_mem hh] at b
  rw [← sum_erase_add _ _ hh]
  omega

variable [Fintype B] [Fintype C]

theorem fourSpectrum (s : Positions) (p : ℕ → Product A B C)
    (V : Submodule K (Vec A)) (size : (labelsIn V).card = 15)
    (far : ∀ h : Labels A, 2 ≤ (wordsOf s p h).card) :
    let z := ((labelsIn V).filter fun h => (wordsOf s p h).card = 2).card
    let t := ((labelsIn V).filter fun h => 4 < (wordsOf s p h).card).card
    let l := need (expand s p) V
    (7 ≤ l → 1 ≤ t) ∧ (8 ≤ l → 0 < z → 3 ≤ t) ∧ (9 ≤ l → z = 0 → 5 ≤ t) := by
  intro z t l
  let G := labelsIn V
  let w := wordsOf s p
  let a := fun h => (w h).card
  let u := G.biUnion w
  let L := u.card
  let S := G.filter fun h => 4 < a h
  let H := ∑ h ∈ S, a h
  let o := (G.filter fun h => a h % 2 = 1).card
  let δ := if z > 0 then 2 else if o > 0 then 3 else 4
  have sub (h) (hh : h ∈ G) : w h ⊆ u := subset_biUnion_of_mem w hh
  have length : l ≤ L := by
    apply needBound s p far
    intro h hh
    by_cases zero : h = 0
    · simp [zero,active,dot]
    exact sub ⟨h,zero⟩ (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have twos (h) (hh : h ∈ G) (eq : a h = 2) : 0 < z :=
    card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,eq⟩⟩
  have odds (h) (hh : h ∈ G) (eq : a h % 2 = 1) : 0 < o :=
    card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,eq⟩⟩
  have dist (i) (hi : i ∈ S) (j) (hj : j ∈ S) (ne : i ≠ j) : a i + a j + δ ≤ 2*L := by
    have iv := (mem_filter.mp hi).1
    have jv := (mem_filter.mp hj).1
    let h := differenceLabel i j ne
    have hv := differenceIn V iv jv ne
    have bound : δ ≤ a h := by
      have lo : 2 ≤ a h := far h
      have := twos h hv
      have := odds h hv
      unfold δ
      split_ifs <;> omega
    change δ ≤ (wordsOf s p (differenceLabel i j ne)).card at bound
    rw [differenceWord] at bound
    have b : (w i ∪ w j).card ≤ L := card_le_card (union_subset (sub i iv) (sub j jv))
    have := card_union_add_card_inter (w i) (w j)
    have := diffSize (w i) (w j)
    change δ ≤ (symmDiff (w i) (w j)).card at bound
    unfold a
    omega
  obtain ⟨M,ml,mx,upper,pair⟩ := heavyTotal S a L δ
    (fun h hh => card_le_card (sub h (mem_filter.mp hh).1)) dist
  have evenMax : o = 0 → M%2 = 0 := by
    intro zero
    rcases mx with rfl|⟨h,hh,rfl⟩
    · decide
    have := odds h (mem_filter.mp hh).1
    omega
  have total : ∑ h ∈ G, a h = 8*L := totalFourWeights s p V size
  have all : G.card = 15 := size
  have constant : z = 0 → o = 0 → t = 0 → 8*L = 60 := by
    intro zero even none
    rw [← total]
    have eq (h) (hh : h ∈ G) : a h = 4 := by
      have big : 4 < a h → 0 < t := fun e => card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,e⟩⟩
      have lo : 2 ≤ a h := far h
      have := twos h hh
      have := odds h hh
      omega
    rw [sum_congr rfl eq,sum_const,smul_eq_mul,all]
  have mass : 8*L + 2*z + 4*t ≤ 60 + H := by
    change 8*L + 2*(G.filter fun h => a h = 2).card + 4*S.card ≤ 60 + H
    rw [← total,show 60 = ∑ _h ∈ G, 4 by simp [all]]
    simp only [H,S,sum_filter,card_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro h _
    split_ifs <;> omega
  have oddMass : 8*L + o + 4*t ≤ 60 + H + t := by
    change 8*L + o + 4*S.card ≤ 60 + H + S.card
    rw [← total,show 60 = ∑ _h ∈ G, 4 by simp [all]]
    simp only [o,H,S,sum_filter,card_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro h _
    split_ifs <;> omega
  have result := fourArithmetic L z o t H M (parityCount s p V size)
    (twoForcesLoss s p V size far) constant mass oddMass ml evenMax upper pair
  exact ⟨fun h => result.1 (h.trans length),fun h => result.2.1 (h.trans length),
    fun h => result.2.2 (h.trans length)⟩
end Sudriter
