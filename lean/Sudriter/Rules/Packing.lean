module
public import Sudriter.Rules.Contraction
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
namespace Sudriter
open Finset Module
variable {A B C : Type} [Fintype A] [Fintype B]

/-- After puncturing at most k coordinates, a mask and at most one flipped
coordinate can still be recovered uniquely. The distance follows from the
minimum matrix rank over all nonzero contractions. -/
theorem packing (T : TensorF2 A B C) (r k : ℕ)
    (distance : ∀ h : Vec A, h ≠ 0 →
      k + 3 ≤ finrank K (colSpan (Contraction T h)))
    (space : ∀ m ≤ r - k, 2^m < 2^(Fintype.card A) * (m + 1)) :
    Exclusion T r := by
  classical
  rintro ⟨s, p, hs, rfl⟩
  obtain ⟨u, us, hu⟩ := exists_subset_card_eq (min_le_left s.card (r - k))
  let encode : (Vec A × Option ↥u) → (↥u → K) :=
    fun z i => dot z.1 (p i).x + if z.2 = some i then 1 else 0
  have inj : Function.Injective encode := by
    rintro ⟨h, a⟩ ⟨g, b⟩ he
    have eq : h = g := by
      by_contra ne
      have lo := (distance (h - g) (sub_ne_zero.mpr ne)).trans
        (contraction s p (h - g))
      let idx : Option ↥u → ℕ := fun o => (o.map Subtype.val).getD 0
      have sub : active s p (h - g) ⊆ insert (idx a) (insert (idx b) (s \ u)) := by
        intro i hi
        obtain ⟨mem, nz⟩ := mem_filter.mp hi
        by_cases inside : i ∈ u
        · let j : ↥u := ⟨i, inside⟩
          by_cases ha : a = some j
          · simp [ha, idx, j]
          by_cases hb : b = some j
          · simp [hb, idx, j]
          have e := congrFun he j
          simp only [encode, ha, hb, ite_false, add_zero] at e
          exfalso
          apply nz
          change dot (h - g) (p j).x = 0
          unfold dot at *
          simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, e, sub_self]
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨mem, inside⟩))
      have hi := lo.trans (card_le_card sub)
      have h1 := card_insert_le (idx a) (insert (idx b) (s \ u))
      have h2 := card_insert_le (idx b) (s \ u)
      rw [card_sdiff_of_subset us] at h2
      omega
    subst g
    have same : a = b := by
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some j => simpa [encode] using congrFun he j
      | some j =>
        by_contra ne
        have en : b ≠ some j := Ne.symm ne
        simpa [encode, en] using congrFun he j
    rw [same]
  have count := Fintype.card_le_of_injective encode inj
  have contradiction := space u.card (by omega)
  simp only [Vec, K, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
    Fintype.card_coe, ZMod.card] at count
  exact contradiction.not_ge count

/-- In a syndrome class with m pairs the ordered collisions number
    m(m−1). Two copies of the class fit in those slots plus two spares. -/
theorem syndromeCollisions {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (pairs : Finset X) (bins : Finset Y) (syn : X → Y)
    (maps : ∀ x ∈ pairs, syn x ∈ bins) :
    2 * pairs.card ≤ 2 * bins.card +
      ∑ x ∈ pairs, ((pairs.filter fun y => syn y = syn x).erase x).card := by
  let cost := fun x => ((pairs.filter fun y => syn y = syn x).erase x).card
  have localBound : ∀ b ∈ bins, 2 * (pairs.filter fun y => syn y = b).card ≤
      2 + ∑ x ∈ pairs with syn x = b, cost x := by
    intro b _
    let t := pairs.filter fun y => syn y = b
    have eq : ∀ x ∈ t, cost x = t.card - 1 := by
      intro x hx
      unfold cost
      rw [(mem_filter.mp hx).2]
      exact card_erase_of_mem hx
    change 2 * t.card ≤ 2 + ∑ x ∈ t, cost x
    rw [sum_congr rfl eq, sum_const, smul_eq_mul]
    by_cases small : t.card ≤ 1
    · omega
    have bound := Nat.mul_le_mul_right (t.card - 1) (show 2 ≤ t.card by omega)
    omega
  have total := sum_le_sum localBound
  have size := card_eq_sum_card_fiberwise (s := pairs) (t := bins) (f := syn) maps
  rw [← mul_sum, ← size, sum_add_distrib, sum_const, smul_eq_mul,
      sum_fiberwise_of_maps_to maps cost, Nat.mul_comm bins.card 2] at total
  exact total

/-- Pair-packing inequality for a binary activation code. Pair syndromes
    live outside the zero and singleton bins. A collision of distinct
    pairs gives a weight-four word. Its first pair fixes its second pair,
    so each word pays for at most six ordered collisions. -/
theorem pairPacking {Y H : Type} [DecidableEq Y]
    (s : Finset ℕ) (bins : Finset Y) (syn : Finset ℕ → Y)
    (words : Finset H) (act : H → Finset ℕ) (J : ℕ)
    (maps : ∀ x ∈ s.powersetCard 2, syn x ∈ bins)
    (collision : ∀ x ∈ s.powersetCard 2, ∀ y ∈ s.powersetCard 2,
      y ≠ x → syn y = syn x → ∃ h ∈ words, x ⊆ act h ∧ act h \ x = y)
    (weight : ∀ h ∈ words, act h ⊆ s ∧ (act h).card = 4)
    (load : ∀ i ∈ s, (words.filter fun h => i ∈ act h).card ≤ J) :
    4 * (s.card.choose 2) ≤ 4 * bins.card + 3 * (s.card * J) := by
  let pairs := s.powersetCard 2
  have lower := syndromeCollisions pairs bins syn maps
  have upper : (∑ x ∈ pairs, ((pairs.filter fun y => syn y = syn x).erase x).card)
      ≤ 6 * words.card := by
    calc
      _ ≤ ∑ x ∈ pairs, (words.filter fun h => x ⊆ act h).card := by
        apply sum_le_sum
        intro x hx
        refine le_trans (card_le_card ?_) (card_image_le
          (s := words.filter fun h => x ⊆ act h) (f := fun h => act h \ x))
        intro y hy
        obtain ⟨ne,mem⟩ := mem_erase.mp hy
        obtain ⟨hit,eq⟩ := mem_filter.mp mem
        obtain ⟨h,hh,sub,rest⟩ := collision x hx y hit ne eq
        exact mem_image.mpr ⟨h,mem_filter.mpr ⟨hh,sub⟩,rest⟩
      _ = ∑ h ∈ words, (pairs.filter fun x => x ⊆ act h).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ ∑ _ ∈ words, 6 := by
        apply sum_le_sum
        intro h hh
        have sub : (pairs.filter fun x => x ⊆ act h) ⊆ (act h).powersetCard 2 := by
          intro x hx
          obtain ⟨pair,inc⟩ := mem_filter.mp hx
          exact mem_powersetCard.mpr ⟨inc,(mem_powersetCard.mp pair).2⟩
        apply le_trans (card_le_card sub)
        rw [card_powersetCard,(weight h hh).2]
        decide
      _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
  have incidence : 4 * words.card ≤ s.card * J := by
    calc
      _ = ∑ h ∈ words, (s.filter fun i => i ∈ act h).card := by
        have eq : ∀ h ∈ words, (s.filter fun i => i ∈ act h).card = 4 := by
          intro h hh
          rw [filter_mem_eq_inter,inter_eq_right.mpr (weight h hh).1,(weight h hh).2]
        rw [sum_congr rfl eq,sum_const,smul_eq_mul,Nat.mul_comm]
      _ = ∑ i ∈ s, (words.filter fun h => i ∈ act h).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ ∑ _ ∈ s, J := sum_le_sum load
      _ = _ := by rw [sum_const,smul_eq_mul]
  have size : pairs.card = s.card.choose 2 := card_powersetCard 2 s
  omega

/-- Equal pair syndromes give a nonzero activation word supported on
    the union. Distance four forces equality and uniquely recovers the
    second member of the ordered collision. -/
theorem pairCollision (s : Finset ℕ) (p : ℕ → Product A B C) (h : Vec A)
    (x y : Finset ℕ) (hx : x.card = 2) (hy : y.card = 2)
    (distance : 4 ≤ finrank K (colSpan (Contraction (expand s p) h)))
    (support : active s p h ⊆ x ∪ y) :
    (active s p h).card = 4 ∧ x ⊆ active s p h ∧ active s p h \ x = y := by
  have lo := distance.trans (contraction s p h)
  have hi := card_le_card support
  have size := card_union_add_card_inter x y
  have eq := eq_of_subset_of_card_le support (by omega)
  have sub : x ⊆ active s p h := by rw [eq]; exact subset_union_left
  refine ⟨by omega,sub,eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    obtain ⟨hit,out⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (support hit)).resolve_left out
  · rw [card_sdiff_of_subset sub]
    omega

/-- In a weight-four word at distance four, both factors of every
    active summand occur in the corresponding contraction supports. -/
theorem pairSupports [Fintype C] (s : Finset ℕ) (p : ℕ → Product A B C)
    (h : Vec A) (weight : (active s p h).card = 4)
    (left : 4 ≤ finrank K (colSpan (Contraction (expand s p) h)))
    (right : 4 ≤ finrank K (colSpan (fun k j => Contraction (expand s p) h j k)))
    (i : ℕ) (hi : i ∈ active s p h) :
    (p i).y ∈ colSpan (Contraction (expand s p) h) ∧
    (p i).z ∈ colSpan (fun k j => Contraction (expand s p) h j k) := by
  let q : ℕ → Product A C B := fun n => ⟨(p n).x,(p n).z,(p n).y⟩
  have swap : Contraction (expand s q) h = fun k j => Contraction (expand s p) h j k := by
    funext k j
    simp [q,Contraction,expand,mul_right_comm]
  have same : active s q h = active s p h := rfl
  constructor
  · have bound : (active s p h).card ≤ finrank K (colSpan (Contraction (expand s p) h)) :=
      weight.le.trans left
    rw [Submodule.eq_of_le_of_finrank_le (contracted_le s p h) ((familyBound _ _).trans bound)]
    exact Submodule.subset_span (Set.mem_image_of_mem _ hi)
  · rw [← swap] at right ⊢
    have bound : (active s q h).card ≤ finrank K (colSpan (Contraction (expand s q) h)) := by
      rw [same,weight]
      exact right
    rw [Submodule.eq_of_le_of_finrank_le (contracted_le s q h) ((familyBound _ _).trans bound)]
    exact Submodule.subset_span (Set.mem_image_of_mem _ (show i ∈ active s q h from hi))

/-- Opcode 18. The two distance conditions use the column ranks of a
    matrix and its transpose. Each vote table contains all rank-four
    masks with the named pair of nonzero factors in their supports. -/
theorem pairPackingExclusion [Fintype C] (T : TensorF2 A B C) (r J : ℕ)
    (distance : ∀ h : Vec A, h ≠ 0 →
      4 ≤ finrank K (colSpan (Contraction T h)) ∧
      4 ≤ finrank K (colSpan (fun k j => Contraction T h j k)))
    (votes : Vec B → Vec C → Finset (Vec A))
    (covers : ∀ y z, y ≠ 0 → z ≠ 0 → ∀ h, h ≠ 0 →
      finrank K (colSpan (Contraction T h)) = 4 →
      y ∈ colSpan (Contraction T h) → z ∈ colSpan (fun k j => Contraction T h j k) →
      h ∈ votes y z)
    (limit : ∀ y z, y ≠ 0 → z ≠ 0 → (votes y z).card ≤ J)
    (gap : 4 * (r.choose 2 + r + 1) > 4 * 2 ^ (r - Fintype.card A) + 3 * (r * J)) :
    Exclusion T r := by
  classical
  rintro ⟨s₀,p,hs₀,e⟩
  let s := s₀.filter fun i => (p i).y ≠ 0 ∧ (p i).z ≠ 0
  have normalized : T = expand s p := by
    rw [e]
    funext a b c
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi out
    by_cases hy : (p i).y = 0
    · simp [hy]
    have hz : (p i).z = 0 := by
      by_contra ne
      exact out (mem_filter.mpr ⟨hi,hy,ne⟩)
    simp [hz]
  rw [normalized] at distance covers
  have hs : s.card ≤ r := (card_le_card (filter_subset _ _)).trans hs₀
  obtain ⟨u,sub,hu⟩ := Infinite.exists_superset_card_eq s r hs
  -- The extra coordinates in u carry zero activation bits.
  let f : Vec A →ₗ[K] Vec ↥u := {
    toFun := fun h i => if i.val ∈ s then dot h (p i.val).x else 0
    map_add' := by
      intro h g
      funext i
      by_cases m : i.val ∈ s <;> simp [m,dot,add_mul,sum_add_distrib]
    map_smul' := by
      intro a h
      funext i
      by_cases m : i.val ∈ s <;> simp [m,dot,smul_eq_mul,mul_sum,mul_assoc] }
  have bit : ∀ h i, i ∈ active s p h → ∀ hi : i ∈ u, f h ⟨i,hi⟩ ≠ 0 := by
    intro h i hit hi
    obtain ⟨mem,nz⟩ := mem_filter.mp hit
    change (if i ∈ s then dot h (p i).x else 0) ≠ 0
    rwa [ite_eq_left mem]
  have far : ∀ h : Vec A, h ≠ 0 → 4 ≤ (active s p h).card :=
    fun h nz => (distance h nz).1.trans (contraction s p h)
  have inj : Function.Injective f := by
    intro h g eq
    by_contra ne
    have lo := far (h-g) (sub_ne_zero.mpr ne)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (active s p (h-g)).card by omega)
    apply bit _ _ hi (sub (mem_filter.mp hi).1)
    rw [map_sub,eq,sub_self]
    rfl
  let U := LinearMap.range f
  let _ : Finite (Vec ↥u ⧸ U) := Finite.of_surjective _ (Submodule.mkQ_surjective U)
  let _ : Fintype (Vec ↥u ⧸ U) := Fintype.ofFinite _
  have size : Fintype.card (Vec ↥u ⧸ U) = 2 ^ (r - Fintype.card A) := by
    have dim := U.finrank_quotient_add_finrank
    have code : finrank K U = Fintype.card A :=
      (LinearMap.finrank_range_of_inj inj).trans (finrank_pi K)
    have ambient : finrank K (Vec ↥u) = r := by
      rw [finrank_pi,Fintype.card_coe,hu]
    rw [code,ambient] at dim
    rw [Module.card_eq_pow_finrank (K := K),ZMod.card]
    congr 1
    omega
  let err := fun (x : Finset ℕ) (i : ↥u) => if i.val ∈ x then (1 : K) else 0
  let syn := fun x => U.mkQ (err x)
  have collide : ∀ x y : Finset ℕ, x ⊆ u → y ⊆ u → x ≠ y → syn x = syn y →
      ∃ h : Vec A, h ≠ 0 ∧ active s p h ⊆ x ∪ y := by
    intro x y xs ys ne eq
    obtain ⟨h,he⟩ := (Submodule.Quotient.eq U).mp eq
    change f h = err x - err y at he
    refine ⟨h,?_,?_⟩
    · intro zero
      rw [zero,map_zero] at he
      have same := sub_eq_zero.mp he.symm
      apply ne
      ext i
      by_cases hi : i ∈ u
      · have val := congrFun same ⟨i,hi⟩
        by_cases ix : i ∈ x <;> by_cases iy : i ∈ y <;> simp [err,ix,iy] at val ⊢
      · exact iff_of_false (fun hx => hi (xs hx)) (fun hy => hi (ys hy))
    · intro i hit
      by_contra out
      apply bit _ _ hit (sub (mem_filter.mp hit).1)
      rw [he]
      have ix : i ∉ x := fun hx => out (mem_union.mpr (Or.inl hx))
      have iy : i ∉ y := fun hy => out (mem_union.mpr (Or.inr hy))
      simp [err,ix,iy]
  have separate : ∀ x y : Finset ℕ, x ⊆ u → y ⊆ u → x.card + y.card < 4 →
      syn x = syn y → x = y := by
    intro x y xs ys small eq
    by_contra ne
    obtain ⟨h,nz,inc⟩ := collide x y xs ys ne eq
    have lo := (far h nz).trans (card_le_card inc)
    have count := card_union_add_card_inter x y
    omega
  let single := insert (∅ : Finset ℕ) (u.powersetCard 1)
  have short : ∀ x ∈ single, x ⊆ u ∧ x.card ≤ 1 := by
    intro x hx
    rcases mem_insert.mp hx with rfl | m
    · simp
    obtain ⟨inc,one⟩ := mem_powersetCard.mp m
    exact ⟨inc,one.le⟩
  have distinct : Set.InjOn syn (↑single : Set (Finset ℕ)) := by
    intro x hx y hy
    obtain ⟨xs,a⟩ := short x hx
    obtain ⟨ys,b⟩ := short y hy
    exact separate x y xs ys (by omega)
  let bins := univ \ single.image syn
  have room : bins.card + (r+1) = 2 ^ (r - Fintype.card A) := by
    have taken : (single.image syn).card = r+1 := by
      rw [card_image_of_injOn distinct]
      unfold single
      rw [card_insert_of_notMem (by simp),card_powersetCard,hu,Nat.choose_one_right]
    unfold bins
    rw [← taken,card_sdiff_add_card_eq_card (subset_univ _),card_univ,size]
  have maps : ∀ x ∈ u.powersetCard 2, syn x ∈ bins := by
    intro x hx
    obtain ⟨xs,a⟩ := mem_powersetCard.mp hx
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hit
    obtain ⟨y,hy,eq⟩ := mem_image.mp hit
    obtain ⟨ys,b⟩ := short y hy
    have same := separate y x ys xs (by omega) eq
    rw [same] at b
    omega
  let words := univ.filter fun h : Vec A => h ≠ 0 ∧ (active s p h).card = 4
  have total := pairPacking u bins syn words (active s p) J maps (by
    intro x hx y hy ne eq
    obtain ⟨xs,a⟩ := mem_powersetCard.mp hx
    obtain ⟨ys,b⟩ := mem_powersetCard.mp hy
    obtain ⟨h,nz,inc⟩ := collide x y xs ys ne.symm eq.symm
    obtain ⟨four,rest⟩ := pairCollision s p h x y a b (distance h nz).1 inc
    exact ⟨h,mem_filter.mpr ⟨mem_univ _,nz,four⟩,rest⟩) (by
    intro h hh
    exact ⟨fun _ hi => sub (mem_filter.mp hi).1,(mem_filter.mp hh).2.2⟩) (by
    intro i _
    by_cases hi : i ∈ s
    · obtain ⟨_,ny,nz⟩ := mem_filter.mp hi
      apply le_trans (card_le_card ?_) (limit _ _ ny nz)
      intro h hit
      obtain ⟨hh,activeHit⟩ := mem_filter.mp hit
      obtain ⟨_,nonzero,four⟩ := mem_filter.mp hh
      obtain ⟨left,right⟩ := distance h nonzero
      have exactRank := le_antisymm ((contraction s p h).trans four.le) left
      obtain ⟨x,y⟩ := pairSupports s p h four left right i activeHit
      exact covers _ _ ny nz h nonzero exactRank x y
    · simp [active,hi])
  rw [hu] at total
  omega
end Sudriter
