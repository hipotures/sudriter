module
public import Sudriter.Coverage
public import Sudriter.TriplePrices
@[expose] public section

/-!
Shared first-factor counts in binary tensor decompositions. Prices refer
to original positions even if a projection could be decomposed differently.
The finite evidence is separate from the search for prices.
-/
noncomputable section
namespace Sudriter.Shared
open Finset
open scoped Classical
variable {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
variable {T : TensorF2 A B C} {r : ℕ} {φ : Block.Map A D E}

structure Prices (T : TensorF2 A B C) [Fintype A] [Fintype B] [Fintype C] where
  rows : Finset ℕ
  tests : ℕ → Inverse.Test A
  price : ℕ → ℕ
  valid : ∀ j ∈ rows, Inverse.compatible T (tests j)

def demand (w : Prices T) := ∑ j ∈ w.rows, w.price j * Inverse.demand T (w.tests j)
def load (w : Prices T) (v : Vec A) := ∑ j ∈ w.rows, w.price j * Inverse.load (w.tests j) v

theorem charges (s : Finset ℕ) (p : ℕ → Product A B C) (eq : expand s p = T)
    (w : Prices T) : demand w ≤ ∑ i ∈ s, load w (p i).x := by
  subst T
  unfold load demand
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (Inverse.localBound s p _ (w.valid j hj))

def clash (T : TensorF2 A B C) (r : ℕ) (x y : Vec A) :=
  ∃ (w : Prices T) (peak : ℕ), (∀ v, load w v ≤ peak) ∧
    (r-2)*peak < demand w ∧ load w x = 0 ∧ load w y = 0

theorem unique (s : Finset ℕ) (p : ℕ → Product A B C) (eq : expand s p = T)
    (cap : s.card ≤ r) {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s)
    (ban : clash T r (p i).x (p j).x) : i = j := by
  obtain ⟨w,peak,lim,gap,u,v⟩ := ban
  by_contra h
  have lj : j ∈ s.erase i := mem_erase.mpr ⟨Ne.symm h,hj⟩
  have cost := charges s p eq w
  rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ lj,u,v,zero_add,zero_add] at cost
  apply gap.not_ge
  apply cost.trans
  apply le_trans (sum_le_card_nsmul _ _ peak (fun k _ => lim (p k).x))
  rw [card_erase_of_mem lj,card_erase_of_mem hi,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by omega)

def labels (φ : Block.Map A D E) (s : Finset ℕ) (p : ℕ → Product A B C) :=
  (s.filter fun i => 1 < Block.cost φ (p i).x).image fun i => (p i).x

def candidate (T : TensorF2 A B C) (r : ℕ) (φ : Block.Map A D E) (H : Finset (Vec A)) :=
  H.card ≤ r ∧ (∀ x ∈ H, 1 < Block.cost φ x) ∧
  (Block.flat T φ).rank ≤ r + ∑ x ∈ H, (Block.cost φ x - 1) ∧
  ∀ x ∈ H, ∀ y ∈ H, clash T r x y → x = y

def singleton (T : TensorF2 A B C) (r : ℕ) (φ : Block.Map A D E) :=
  ∀ x, 1 < Block.cost φ x → clash T r x x

theorem necessary (s : Finset ℕ) (p : ℕ → Product A B C) (eq : expand s p = T)
    (cap : s.card ≤ r) (one : singleton T r φ) : candidate T r φ (labels φ s p) := by
  let I := s.filter fun i => 1 < Block.cost φ (p i).x
  have sub : I ⊆ s := filter_subset _ _
  have inj : Set.InjOn (fun i => (p i).x) (I : Set ℕ) := by
    intro i hi j hj h
    change (p i).x = (p j).x at h
    have ban := one (p i).x (mem_filter.mp hi).2
    exact unique s p eq cap (sub hi) (sub hj) (by rw [← h]; exact ban)
  refine ⟨card_image_le.trans ((card_le_card sub).trans cap),?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  · rw [← eq,labels,sum_image inj]
    apply (Block.lower s p φ).trans
    have cost : ∑ i ∈ s, Block.cost φ (p i).x ≤
        ∑ i ∈ s, (1 + if 1 < Block.cost φ (p i).x then Block.cost φ (p i).x - 1 else 0) := by
      exact sum_le_sum fun i _ => by split <;> omega
    rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at cost
    exact cost.trans (Nat.add_le_add_right cap _)
  · intro x hx y hy ban
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [unique s p eq cap (sub hi) (sub hj) ban]

def counts (s : Finset ℕ) (p : ℕ → Product A B C) (x : Vec A) :=
  (s.filter fun i => (p i).x = x).card

omit [Fintype B] [Fintype C] in
theorem regroup (s : Finset ℕ) (p : ℕ → Product A B C) (w : Vec A → ℕ) :
    ∑ i ∈ s, w (p i).x = ∑ x, counts s p x * w x := by
  symm
  calc
    _ = ∑ x, ∑ i ∈ s with (p i).x = x, w (p i).x := by
      apply sum_congr rfl
      intro x _
      unfold counts
      rw [← smul_eq_mul,← sum_const]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = _ := sum_fiberwise s (fun i => (p i).x) _

def within (lo hi m : Vec A → ℕ) := ∀ x, lo x ≤ m x ∧ m x ≤ hi x

def upper (lo hi w : Vec A → ℕ) (r b : ℕ) :=
  (∑ x, lo x * w x) + (r - ∑ x, lo x) * b + ∑ x, (hi x - lo x) * (w x - b)

theorem boxBound {lo hi m : Vec A → ℕ} (box : within lo hi m)
    (length : ∑ x, m x ≤ r) (w : Vec A → ℕ) (b : ℕ) :
    ∑ x, m x * w x ≤ upper lo hi w r b := by
  let k := fun x => m x - lo x
  have eq (x) : lo x + k x = m x := Nat.add_sub_of_le (box x).1
  have total : (∑ x, lo x) + (∑ x, k x) ≤ r := by
    rw [← sum_add_distrib,sum_congr rfl (fun x _ => eq x)]
    exact length
  have per (x) : m x * w x ≤ lo x * w x + k x * b + (hi x - lo x) * (w x - b) := by
    conv_lhs => rw [← eq x,add_mul]
    rw [add_assoc]
    apply Nat.add_le_add_left
    apply (Nat.mul_le_mul_left (k x) (show w x ≤ b + (w x - b) by omega)).trans
    rw [mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (box x).2 _)) _
  apply (sum_le_sum (s:=univ) (fun x _ => per x)).trans
  unfold upper
  rw [sum_add_distrib,sum_add_distrib,← sum_mul]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right b (by omega)) _) _

inductive Tree (T : TensorF2 A B C) (r : ℕ) : (Vec A → ℕ) → (Vec A → ℕ) → Prop where
  | price {lo hi} (w : Prices T) (b : ℕ) (gap : upper lo hi (load w) r b < demand w) :
      Tree T r lo hi
  | split {lo hi} (x : Vec A) (k : ℕ)
      (left : Tree T r lo (Function.update hi x k))
      (right : Tree T r (Function.update lo x (k+1)) hi) : Tree T r lo hi

theorem treeSound {lo hi : Vec A → ℕ} (tree : Tree T r lo hi)
    (s : Finset ℕ) (p : ℕ → Product A B C) (eq : expand s p = T)
    (cap : s.card ≤ r) (box : within lo hi (counts s p)) : False := by
  induction tree with
  | price w b gap =>
    have length : ∑ x, counts s p x ≤ r := by
      simpa using (regroup s p (fun _ => 1)).ge.trans (by simpa using cap)
    have cost := charges s p eq w
    rw [regroup s p (load w)] at cost
    exact gap.not_ge (cost.trans (boxBound box length _ _))
  | split x k _ _ left right =>
    by_cases h : counts s p x ≤ k
    · apply left
      intro u
      by_cases e : u = x
      · subst u
        exact ⟨(box x).1,by simpa using h⟩
      simpa [e] using box u
    · apply right
      intro u
      by_cases e : u = x
      · subst u
        exact ⟨by simpa using Nat.lt_of_not_ge h,(box x).2⟩
      simpa [e] using box u

def floorCount (H : Finset (Vec A)) (x : Vec A) := if x ∈ H then 1 else 0
def ceilCount (φ : Block.Map A D E) (r : ℕ) (H : Finset (Vec A)) (x : Vec A) :=
  if 1 < Block.cost φ x then floorCount H x else r

omit [Fintype D] in
theorem bounds (s : Finset ℕ) (p : ℕ → Product A B C) (eq : expand s p = T)
    (cap : s.card ≤ r) (one : singleton T r φ) :
    within (floorCount (labels φ s p)) (ceilCount φ r (labels φ s p)) (counts s p) := by
  intro x
  unfold ceilCount floorCount
  by_cases hx : 1 < Block.cost φ x
  · simp only [hx,↓reduceIte]
    by_cases h : x ∈ labels φ s p
    · simp only [h,↓reduceIte]
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have ii := (mem_filter.mp hi).1
      have e : s.filter (fun j => (p j).x = (p i).x) = {i} := by
        ext j
        simp only [mem_filter,mem_singleton]
        refine ⟨fun ⟨hj,hj'⟩ => unique s p eq cap hj ii ?_,?_⟩
        · rw [hj']
          exact one _ hx
        · rintro rfl
          exact ⟨ii,rfl⟩
      simp [counts,e]
    · have e : s.filter (fun j => (p j).x = x) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        obtain ⟨hj,e⟩ := mem_filter.mp hj
        exact h (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,e ▸ hx⟩,e⟩)
      simp [h,counts,e]
  · have hn : x ∉ labels φ s p := by
      intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact hx (mem_filter.mp hi).2
    simpa [hx,hn,counts] using (card_le_card (filter_subset (fun j => (p j).x = x) s)).trans cap

/-- A concrete coordinate map on A and a linear map on the other two
modes. Only preservation of simple products on those modes is needed. -/
structure Action (T : TensorF2 A B C) (φ : Block.Map A D E) where
  a : A → Vec A
  pair : MatrixF2 B C →ₗ[K] MatrixF2 B C
  y : Vec B → Vec C → Vec B
  z : Vec B → Vec C → Vec C
  simpleImage : ∀ b c, pair (simple b c) = simple (y b c) (z b c)
  charge : ∀ x, Block.cost φ (fun i => dot (a i) x) = Block.cost φ x
  preserves : ∀ i, pair (Contraction T (a i)) = T i

def move (g : Action T φ) (x : Vec A) : Vec A := fun i => dot (g.a i) x
def act (g : Action T φ) (q : Product A B C) : Product A B C :=
  ⟨move g q.x, g.y q.y q.z, g.z q.y q.z⟩

omit [Fintype B] [Fintype C] [Fintype D] in
theorem transport (s : Finset ℕ) (p : ℕ → Product A B C) (eq : expand s p = T)
    (g : Action T φ) : expand s (fun i => act g (p i)) = T := by
  subst T
  funext i
  rw [← g.preserves i,Higher.reconstruct,map_sum]
  funext j k
  simp only [Finset.sum_apply,g.simpleImage,simple,expand,act,move,active,sum_filter]
  apply sum_congr rfl
  intro n _
  split
  · rename_i h
    have e := (by decide : ∀ x : K, x ≠ 0 → x = 1) _ h
    rw [e,one_mul]
  · rename_i h
    simp [not_not.mp h]

omit [Fintype B] [Fintype C] [Fintype D] in
theorem transportedLabels (s : Finset ℕ) (p : ℕ → Product A B C) (g : Action T φ) :
    labels φ s (fun i => act g (p i)) = (labels φ s p).image (move g) := by
  have keep (x) : Block.cost φ (move g x) = Block.cost φ x := g.charge x
  simp only [labels,act,keep,image_image,Function.comp_def]

/-- Every path ends at a checked tree. No list of presumed orbit types is needed. -/
inductive Closed (T : TensorF2 A B C) (r : ℕ) (φ : Block.Map A D E) : Finset (Vec A) → Prop where
  | direct {H} (proof : Tree T r (floorCount H) (ceilCount φ r H)) : Closed T r φ H
  | via {H} (g : Action T φ) (next : Closed T r φ (H.image (move g))) : Closed T r φ H

omit [Fintype D] in
theorem closedSound (one : singleton T r φ) {H : Finset (Vec A)} (c : Closed T r φ H)
    (s : Finset ℕ) (p : ℕ → Product A B C) (eq : expand s p = T)
    (cap : s.card ≤ r) (same : labels φ s p = H) : False := by
  induction c generalizing p with
  | direct proof =>
    rw [← same] at proof
    exact treeSound proof s p eq cap (bounds s p eq cap one)
  | via g _ ih =>
    exact ih _ (transport s p eq g) (by rw [transportedLabels,same])

theorem sharedProducts (one : singleton T r φ)
    (cover : ∀ H, candidate T r φ H → Closed T r φ H) : Exclusion T r := by
  rintro ⟨s,p,cap,eq⟩
  exact closedSound one (cover _ (necessary s p eq.symm cap one)) s p eq.symm cap rfl

/-- Replay checks a self-conflict for every expensive label and covers a
superset of the candidates by the verified conflict graph. -/
structure Evidence (T : TensorF2 A B C) (r : ℕ) where
  D : Type
  E : Type
  [fd : Fintype D]
  [fe : Fintype E]
  phi : Block.Map A D E
  one : singleton T r phi
  cover : ∀ H, candidate T r phi H → Closed T r phi H

end Sudriter.Shared
