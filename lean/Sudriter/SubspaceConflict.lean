module
public import Sudriter.PencilDual
public import Sudriter.SharedProducts
@[expose] public section

/-!
Certified Subspace Conflict Refutation (`SubspaceConflict`, SDT v2 Opcode 36).

Unifies and generalizes `Multiplicity`, `TightCover`, `SharedProducts`, and `OrbitTransport`
to arbitrary subspace quotients `T / S` with verified symmetry orbit transport over
`S₃ ⋉ (GL_a × GL_b × GL_c)`.

Stage 1: Orbit-transported subspace quotient exclusions `Exclusion (T / S) c` yield
  - subspace count upper bounds `∑_{x ∈ S} m(x) ≤ r - (c + 1)`,
  - subspace count lower bounds `c + 1 ≤ ∑_{x ∉ S} m(x)`,
  - bans (`c + 1 ≥ r ⇒ m(x) = 0` for `x ∈ S`) and `u = 1` cliques (`c + 2 = r`).

Stage 2: Two zero-trust refutation finishers:
  - Mode A (`BoundedDual`): weighted dual combining `PencilDual.Cut` and transported
    subspace lower cuts under mixed `(lo, hi)` box bounds and arbitrary threshold `P ≥ 0`.
  - Mode B (`HighCostTree`): block-flattening high-cost surplus (`Block.lower`) closed by
    an explicit binary search tree over `H_φ` with `Branch`, `CliqueCover`, and `SubDual` nodes.
-/
noncomputable section
namespace Sudriter.SubspaceConflict
open Finset Module Submodule
open scoped Classical

/-! ### Stage 1: Subspace Quotient Maps and Orbit Transport -/

/-- Linear map induced by a row matrix `M : A' → A → K`. -/
def imageLin {A A' : Type} [Fintype A] (M : A' → A → K) : Vec A →ₗ[K] Vec A' where
  toFun := OrbitTransport.imageVec M
  map_add' x y := by
    funext i
    simp [OrbitTransport.imageVec, dot, mul_add, sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [OrbitTransport.imageVec, dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro a _
    ring

/-- Image of a subspace under a linear map given by its rows `M : A' → A → K`. -/
def imageSubspace {A A' : Type} [Fintype A]
    (M : A' → A → K) (S : Submodule K (Vec A)) : Submodule K (Vec A') :=
  S.map (imageLin M)

lemma mem_imageSubspace_of_mem {A A' : Type} [Fintype A]
    {M : A' → A → K} {S : Submodule K (Vec A)} {x : Vec A} (hx : x ∈ S) :
    OrbitTransport.imageVec M x ∈ imageSubspace M S :=
  Submodule.mem_map.mpr ⟨x, hx, rfl⟩

/-- A quotient row matrix killing every vector in `S` whose row space spans `S⊥`. -/
structure SubspaceQuotientMap {A D : Type} [Fintype A] [Fintype D]
    (S : Submodule K (Vec A)) (rows : D → A → K) : Prop where
  kill : ∀ x ∈ S, ∀ d, dot (rows d) x = 0
  complete : ∀ w : Vec A, (∀ x ∈ S, dot w x = 0) →
    ∃ c : D → K, ∀ a, w a = ∑ d, c d * rows d a

/-- Core subspace transport lemma: any linear map `T ↦ T'` sending `S ↦ imageSubspace M0 S`
    induces a trilinear map from the `S`-quotient of `T` to any quotient of `T'` killing
    `imageSubspace M0 S`. -/
theorem transport_subspace_quotient_fits
    {A B C A' B' C' D D' : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [Fintype A'] [Fintype B'] [Fintype C']
    [Fintype D] [Fintype D']
    {T : TensorF2 A B C} {T' : TensorF2 A' B' C'}
    {M0 : A' → A → K} {M1 : B' → B → K} {M2 : C' → C → K}
    (sym : OrbitTransport.map3 M0 M1 M2 T = T')
    {S : Submodule K (Vec A)} {rowsX : D → A → K} {rowsY : D' → A' → K}
    (qS : SubspaceQuotientMap S rowsX)
    (qY : ∀ x ∈ S, ∀ d', dot (rowsY d') (OrbitTransport.imageVec M0 x) = 0)
    {r : ℕ}
    (h : Fits (Substitution T rowsX) r) :
    Fits (Substitution T' rowsY) r := by
  have orth : ∀ d' : D', ∀ x ∈ S, dot (fun a => ∑ i, rowsY d' i * M0 i a) x = 0 := by
    intro d' x hx
    calc
      dot (fun a => ∑ i, rowsY d' i * M0 i a) x
          = ∑ a, ∑ i, rowsY d' i * M0 i a * x a := by simp [dot, sum_mul]
      _ = ∑ i, ∑ a, rowsY d' i * (M0 i a * x a) := by
          rw [sum_comm]
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro a _
          ring
      _ = ∑ i, rowsY d' i * dot (M0 i) x := by simp [dot, mul_sum]
      _ = dot (rowsY d') (OrbitTransport.imageVec M0 x) := rfl
      _ = 0 := qY x hx d'
  let L : D' → D → K := fun d' => Classical.choose (qS.complete _ (orth d'))
  have hL : ∀ d' a, (∑ i, rowsY d' i * M0 i a) = ∑ d, L d' d * rowsX d a :=
    fun d' => Classical.choose_spec (qS.complete _ (orth d'))
  have eqSub : Substitution T' rowsY = OrbitTransport.map3 L M1 M2 (Substitution T rowsX) := by
    funext d' j k
    rw [← sym]
    simp only [Substitution, Contraction, OrbitTransport.map3, mul_sum]
    have lhs_rw :
        (∑ i, ∑ a, ∑ b, ∑ c, rowsY d' i * (M0 i a * M1 j b * M2 k c * T a b c)) =
        ∑ a, ∑ b, ∑ c, (∑ i, rowsY d' i * M0 i a) * M1 j b * M2 k c * T a b c := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      have s1 :
          (∑ i, ∑ b, ∑ c, rowsY d' i * (M0 i a * M1 j b * M2 k c * T a b c)) =
          ∑ b, ∑ i, ∑ c, rowsY d' i * (M0 i a * M1 j b * M2 k c * T a b c) := sum_comm
      rw [s1]
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      simp only [sum_mul]
      apply sum_congr rfl
      intro i _
      ring
    rw [lhs_rw]
    simp_rw [hL]
    have rhs_rw :
        (∑ d, ∑ b, ∑ c, ∑ a, L d' d * M1 j b * M2 k c * (rowsX d a * T a b c)) =
        ∑ a, ∑ b, ∑ c, (∑ d, L d' d * rowsX d a) * M1 j b * M2 k c * T a b c := by
      have s1 : ∀ d,
          (∑ b, ∑ c, ∑ a, L d' d * M1 j b * M2 k c * (rowsX d a * T a b c)) =
          ∑ a, ∑ b, ∑ c, L d' d * M1 j b * M2 k c * (rowsX d a * T a b c) := by
        intro d
        have inner : ∀ b,
            (∑ c, ∑ a, L d' d * M1 j b * M2 k c * (rowsX d a * T a b c)) =
            ∑ a, ∑ c, L d' d * M1 j b * M2 k c * (rowsX d a * T a b c) :=
          fun _ => sum_comm
        simp_rw [inner]
        exact sum_comm
      simp_rw [s1]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      have s2 :
          (∑ d, ∑ b, ∑ c, L d' d * M1 j b * M2 k c * (rowsX d a * T a b c)) =
          ∑ b, ∑ d, ∑ c, L d' d * M1 j b * M2 k c * (rowsX d a * T a b c) := sum_comm
      rw [s2]
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      simp only [sum_mul]
      apply sum_congr rfl
      intro d _
      ring
    rw [rhs_rw]
  rw [eqSub]
  exact OrbitTransport.map3_fits L M1 M2 h

/-- A subspace on one of the three tensor modes. -/
abbrev SubspaceDir (A B C : Type) := Σ m : OrbitTransport.Axis, Submodule K (Vec (OrbitTransport.Mode A B C m))

/-- Quotient row maps on each mode for arbitrary subspaces. -/
structure SubspaceQuotFamily (A B C : Type) [Fintype A] [Fintype B] [Fintype C] where
  D : (m : OrbitTransport.Axis) → Submodule K (Vec (OrbitTransport.Mode A B C m)) → Type
  [fD : ∀ m S, Fintype (D m S)]
  rows : (m : OrbitTransport.Axis) → (S : Submodule K (Vec (OrbitTransport.Mode A B C m))) →
    D m S → OrbitTransport.Mode A B C m → K
  valid : ∀ m S, @SubspaceQuotientMap _ _ _ (fD m S) S (rows m S)

attribute [local instance] SubspaceQuotFamily.fD

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def subQuotFits (T : TensorF2 A B C) (qf : SubspaceQuotFamily A B C)
    (r : ℕ) (d : SubspaceDir A B C) : Prop :=
  Fits (Substitution (OrbitTransport.orient T d.1) (qf.rows d.1 d.2)) r

def subQuotExclusion (T : TensorF2 A B C) (qf : SubspaceQuotFamily A B C)
    (r : ℕ) (d : SubspaceDir A B C) : Prop :=
  ¬ subQuotFits T qf r d

/-- A single certified linear transport step between subspaces `(m₁, S₁)` and `(m₂, S₂)`,
    covering all nine mode pairs and both orderings of the remaining two modes (all of `S₃`). -/
inductive SubspaceSymStep (T : TensorF2 A B C) :
    SubspaceDir A B C → SubspaceDir A B C → Prop where
  | direct {d₁ d₂ : SubspaceDir A B C}
      (M0 : OrbitTransport.Mode A B C d₁.1 → OrbitTransport.Mode A B C d₂.1 → K)
      (M1 : OrbitTransport.Left A B C d₁.1 → OrbitTransport.Left A B C d₂.1 → K)
      (M2 : OrbitTransport.Right A B C d₁.1 → OrbitTransport.Right A B C d₂.1 → K)
      (sym : OrbitTransport.map3 M0 M1 M2 (OrbitTransport.orient T d₂.1) =
        OrbitTransport.orient T d₁.1)
      (img : imageSubspace M0 d₂.2 ≤ d₁.2) :
      SubspaceSymStep T d₁ d₂
  | swapped {d₁ d₂ : SubspaceDir A B C}
      (M0 : OrbitTransport.Mode A B C d₁.1 → OrbitTransport.Mode A B C d₂.1 → K)
      (M1 : OrbitTransport.Left A B C d₁.1 → OrbitTransport.Right A B C d₂.1 → K)
      (M2 : OrbitTransport.Right A B C d₁.1 → OrbitTransport.Left A B C d₂.1 → K)
      (sym : OrbitTransport.map3 M0 M1 M2 (fun u w v => OrbitTransport.orient T d₂.1 u v w) =
        OrbitTransport.orient T d₁.1)
      (img : imageSubspace M0 d₂.2 ≤ d₁.2) :
      SubspaceSymStep T d₁ d₂

private theorem substitution_swapLast {U V W D : Type} [Fintype U]
    {S : TensorF2 U V W} {rows : D → U → K} {r : ℕ}
    (h : Fits (Substitution S rows) r) :
    Fits (Substitution (fun u w v => S u v w) rows) r := by
  have eq : Substitution (fun u w v => S u v w) rows =
      fun d w v => Substitution S rows d v w := by
    funext d w v
    simp [Substitution, Contraction]
  rw [eq]
  exact swapLast h

theorem SubspaceSymStep.preserve_fits {T : TensorF2 A B C} {qf : SubspaceQuotFamily A B C}
    {d₁ d₂ : SubspaceDir A B C} {r : ℕ}
    (step : SubspaceSymStep T d₁ d₂) (h : subQuotFits T qf r d₂) :
    subQuotFits T qf r d₁ := by
  cases step with
  | direct M0 M1 M2 sym img =>
    have q₂ := qf.valid d₂.1 d₂.2
    have q₁ : ∀ x ∈ d₂.2, ∀ d,
        dot (qf.rows d₁.1 d₁.2 d) (OrbitTransport.imageVec M0 x) = 0 := by
      intro x hx d
      exact (qf.valid d₁.1 d₁.2).kill _ (img (mem_imageSubspace_of_mem hx)) d
    exact transport_subspace_quotient_fits sym q₂ q₁ h
  | swapped M0 M1 M2 sym img =>
    have q₂ := qf.valid d₂.1 d₂.2
    have q₁ : ∀ x ∈ d₂.2, ∀ d,
        dot (qf.rows d₁.1 d₁.2 d) (OrbitTransport.imageVec M0 x) = 0 := by
      intro x hx d
      exact (qf.valid d₁.1 d₁.2).kill _ (img (mem_imageSubspace_of_mem hx)) d
    exact transport_subspace_quotient_fits sym q₂ q₁ (substitution_swapLast h)

theorem SubspaceSymStep.transport_exclusion {T : TensorF2 A B C} {qf : SubspaceQuotFamily A B C}
    {d₁ d₂ : SubspaceDir A B C} {r : ℕ}
    (step : SubspaceSymStep T d₁ d₂) (ex : subQuotExclusion T qf r d₁) :
    subQuotExclusion T qf r d₂ :=
  fun h => ex (step.preserve_fits h)

/-- Certified orbit reachability for subspace exclusions with lower bound `c + 1`. -/
inductive SubspaceReachable (T : TensorF2 A B C)
    (reps : Set (SubspaceDir A B C × ℕ)) : SubspaceDir A B C → ℕ → Prop where
  | base {d c} : (d, c) ∈ reps → SubspaceReachable T reps d c
  | step {d₁ d₂ c} : SubspaceReachable T reps d₁ c → SubspaceSymStep T d₁ d₂ →
      SubspaceReachable T reps d₂ c

theorem SubspaceReachable.exclusion {T : TensorF2 A B C} {qf : SubspaceQuotFamily A B C}
    {reps : Set (SubspaceDir A B C × ℕ)}
    (validReps : ∀ p ∈ reps, subQuotExclusion T qf p.2 p.1)
    {d : SubspaceDir A B C} {c : ℕ} (reach : SubspaceReachable T reps d c) :
    subQuotExclusion T qf c d := by
  induction reach with
  | base hp => exact validReps _ hp
  | step _ s ih => exact s.transport_exclusion ih

/-! ### Subspace Counting Bounds from Quotient Exclusions -/

omit [Fintype C] in
/-- Deleting all rank-one terms whose first factor lies in `S` drops the tensor rank
    of `Substitution T rows` whenever `rows` kills `S`. -/
theorem substitution_drop_subspace {D : Type}
    (s : Finset ℕ) (p : ℕ → Product A B C)
    (S : Submodule K (Vec A)) (rows : D → A → K)
    (kill : ∀ x ∈ S, ∀ d, dot (rows d) x = 0) :
    Fits (Substitution (expand s p) rows)
      (s \ s.filter (fun i => (p i).x ∈ S)).card := by
  let cut := s.filter fun i => (p i).x ∈ S
  let idB : B → B → K := fun b b' => if b = b' then 1 else 0
  have hQ : Quotient (expand s p) rows idB = Substitution (expand s p) rows := by
    funext d j k
    simp only [Quotient, Substitution, Contraction, idB]
    apply sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      have hne : j ≠ b := hbj.symm
      simp [hne]
    · intro hj; exact (hj (mem_univ j)).elim
  rw [← hQ]
  refine quotient_drop s cut p rows idB ?_
  intro n hn
  left
  exact kill (p n).x (mem_filter.mp hn).2

omit [Fintype C] in
/-- Core subspace count bound: `Exclusion (T / S) c` implies
    `∑_{x ∈ S} m(x) + (c + 1) ≤ s.card` and `c + 1 ≤ ∑_{x ∉ S} m(x)`. -/
theorem subspace_count_ub {D : Type}
    (s : Finset ℕ) (p : ℕ → Product A B C)
    (S : Submodule K (Vec A)) (rows : D → A → K) (c : ℕ)
    (kill : ∀ x ∈ S, ∀ d, dot (rows d) x = 0)
    (ex : Exclusion (Substitution (expand s p) rows) c) :
    (s.filter fun i => (p i).x ∈ S).card + (c + 1) ≤ s.card := by
  have hfits := substitution_drop_subspace s p S rows kill
  have hsub : s.filter (fun i => (p i).x ∈ S) ⊆ s := filter_subset _ _
  have hcard : (s \ s.filter (fun i => (p i).x ∈ S)).card =
      s.card - (s.filter (fun i => (p i).x ∈ S)).card := card_sdiff_of_subset hsub
  have hgt : c < (s \ s.filter (fun i => (p i).x ∈ S)).card := by
    by_contra hle
    have hle' : (s \ s.filter (fun i => (p i).x ∈ S)).card ≤ c := Nat.le_of_not_lt hle
    obtain ⟨w, q, hw, heq⟩ := hfits
    exact ex ⟨w, q, hw.trans hle', heq⟩
  have hle_s : (s.filter (fun i => (p i).x ∈ S)).card ≤ s.card := card_le_card hsub
  omega

omit [Fintype B] [Fintype C] in
/-- Rewriting `(s.filter fun i => (p i).x ∈ S).card` in terms of `Shared.counts`. -/
lemma sum_counts_mem (s : Finset ℕ) (p : ℕ → Product A B C) (S : Submodule K (Vec A)) :
    (∑ x : Vec A, if x ∈ S then Shared.counts s p x else 0) =
      (s.filter fun i => (p i).x ∈ S).card := by
  have hreg := Shared.regroup s p (fun x => if x ∈ S then 1 else 0)
  have hlhs : (∑ i ∈ s, if (p i).x ∈ S then 1 else 0) =
      (s.filter fun i => (p i).x ∈ S).card := (Finset.card_filter _ _).symm
  rw [hlhs] at hreg
  rw [hreg]
  apply sum_congr rfl
  intro x _
  split_ifs <;> simp

omit [Fintype B] [Fintype C] in
/-- Rewriting `(s.filter fun i => (p i).x ∉ S).card` in terms of `Shared.counts`. -/
lemma sum_counts_not_mem (s : Finset ℕ) (p : ℕ → Product A B C) (S : Submodule K (Vec A)) :
    (∑ x : Vec A, if x ∉ S then Shared.counts s p x else 0) =
      (s.filter fun i => (p i).x ∉ S).card := by
  have hreg := Shared.regroup s p (fun x => if x ∉ S then 1 else 0)
  have hlhs : (∑ i ∈ s, if (p i).x ∉ S then 1 else 0) =
      (s.filter fun i => (p i).x ∉ S).card := (Finset.card_filter _ _).symm
  rw [hlhs] at hreg
  rw [hreg]
  apply sum_congr rfl
  intro x _
  split_ifs <;> simp

/-- Certified subspace lower bound on mode `A`: `S` has quotient exclusion at cap `c`,
    meaning `R(T / S) ≥ c + 1`. -/
structure SubspaceBound (A B C : Type) [Fintype A] [Fintype B] [Fintype C]
    (T : TensorF2 A B C) (qf : SubspaceQuotFamily A B C)
    (reps : Set (SubspaceDir A B C × ℕ)) where
  S : Submodule K (Vec A)
  cap : ℕ
  reach : SubspaceReachable T reps ⟨.a, S⟩ cap

/-- Every transported subspace bound constrains `∑_{x ∈ S} m(x) ≤ r - (cap + 1)`. -/
theorem SubspaceBound.sum_mem_le
    {T : TensorF2 A B C} {qf : SubspaceQuotFamily A B C}
    {reps : Set (SubspaceDir A B C × ℕ)}
    (validReps : ∀ p ∈ reps, subQuotExclusion T qf p.2 p.1)
    (b : SubspaceBound A B C T qf reps)
    {s : Finset ℕ} {p : ℕ → Product A B C} {r : ℕ}
    (eq : expand s p = T) (cap_r : s.card ≤ r) :
    (∑ x : Vec A, if x ∈ b.S then Shared.counts s p x else 0) + (b.cap + 1) ≤ r := by
  have hex : Exclusion (Substitution (expand s p) (qf.rows .a b.S)) b.cap := by
    rw [eq]
    exact b.reach.exclusion validReps
  let _ := qf.fD .a b.S
  have hub := subspace_count_ub s p b.S (qf.rows .a b.S) b.cap (qf.valid .a b.S).kill hex
  rw [sum_counts_mem]
  omega

/-- Every transported subspace bound yields a subspace lower cut `b.cap + 1 ≤ ∑_{x ∉ S} m(x)`. -/
theorem SubspaceBound.lower_cut
    {T : TensorF2 A B C} {qf : SubspaceQuotFamily A B C}
    {reps : Set (SubspaceDir A B C × ℕ)}
    (validReps : ∀ p ∈ reps, subQuotExclusion T qf p.2 p.1)
    (b : SubspaceBound A B C T qf reps)
    {s : Finset ℕ} {p : ℕ → Product A B C}
    (eq : expand s p = T) :
    b.cap + 1 ≤ ∑ i ∈ s, (if (p i).x ∉ b.S then 1 else 0) := by
  have hex : Exclusion (Substitution (expand s p) (qf.rows .a b.S)) b.cap := by
    rw [eq]
    exact b.reach.exclusion validReps
  let _ := qf.fD .a b.S
  have hub := subspace_count_ub s p b.S (qf.rows .a b.S) b.cap (qf.valid .a b.S).kill hex
  have hpart : (s.filter fun i => (p i).x ∈ b.S).card +
      (s.filter fun i => (p i).x ∉ b.S).card = s.card := by
    rw [Finset.card_filter, Finset.card_filter, ← sum_add_distrib]
    calc
      (∑ i ∈ s, ((if (p i).x ∈ b.S then 1 else 0) + (if (p i).x ∉ b.S then 1 else 0)))
          = ∑ _i ∈ s, 1 := by
            apply sum_congr rfl
            intro i _
            by_cases h : (p i).x ∈ b.S <;> simp [h]
      _ = s.card := by simp
  have hfilt : (s.filter fun i => (p i).x ∉ b.S).card =
      ∑ i ∈ s, (if (p i).x ∉ b.S then 1 else 0) := Finset.card_filter _ _
  omega

/-- Per-vector upper bound from a transported subspace bound: `x ∈ S ⇒ m(x) ≤ r - (cap + 1)`. -/
theorem SubspaceBound.count_le
    {T : TensorF2 A B C} {qf : SubspaceQuotFamily A B C}
    {reps : Set (SubspaceDir A B C × ℕ)}
    (validReps : ∀ p ∈ reps, subQuotExclusion T qf p.2 p.1)
    (b : SubspaceBound A B C T qf reps)
    {s : Finset ℕ} {p : ℕ → Product A B C} {r : ℕ}
    (eq : expand s p = T) (cap_r : s.card ≤ r)
    {x : Vec A} (hx : x ∈ b.S) :
    Shared.counts s p x ≤ r - (b.cap + 1) := by
  have hsum := b.sum_mem_le validReps eq cap_r
  have hle : Shared.counts s p x ≤ ∑ y : Vec A, if y ∈ b.S then Shared.counts s p y else 0 := by
    have h1 := Finset.single_le_sum
      (f := fun y : Vec A => if y ∈ b.S then Shared.counts s p y else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ x)
    simpa [hx] using h1
  omega

/-- Pairwise conflict inside a `u = 1` subspace (`r - (cap + 1) ≤ 1`):
    for any distinct `x, y ∈ S`, `m(x) + m(y) ≤ 1`. -/
theorem SubspaceBound.pair_sum_le_one
    {T : TensorF2 A B C} {qf : SubspaceQuotFamily A B C}
    {reps : Set (SubspaceDir A B C × ℕ)}
    (validReps : ∀ p ∈ reps, subQuotExclusion T qf p.2 p.1)
    (b : SubspaceBound A B C T qf reps)
    {s : Finset ℕ} {p : ℕ → Product A B C} {r : ℕ}
    (eq : expand s p = T) (cap_r : s.card ≤ r)
    (hu1 : r - (b.cap + 1) ≤ 1)
    {x y : Vec A} (hx : x ∈ b.S) (hy : y ∈ b.S) (hne : x ≠ y) :
    Shared.counts s p x + Shared.counts s p y ≤ 1 := by
  have hsum := b.sum_mem_le validReps eq cap_r
  have hsub : ({x, y} : Finset (Vec A)) ⊆ univ := subset_univ _
  have hle : (∑ z ∈ ({x, y} : Finset (Vec A)), if z ∈ b.S then Shared.counts s p z else 0) ≤
      ∑ z : Vec A, if z ∈ b.S then Shared.counts s p z else 0 :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne] at hle
  simp only [hx, hy, ↓reduceIte] at hle
  omega

/-! ### Stage 2, Mode A: `BoundedDual` (Generalized Multiplicity with Mixed Box Bounds) -/

/-- A cut inside `BoundedDual`: either any `PencilDual.Cut` (Contraction, 2-Slice Pencil,
    arbitrary `p × q` Block/Koszul flattening, InverseTriple) or a transported Subspace cut. -/
inductive DualCut (T : TensorF2 A B C) (qf : SubspaceQuotFamily A B C)
    (reps : Set (SubspaceDir A B C × ℕ)) where
  | pencil (c : PencilDual.Cut A B C) (valid : c.valid T)
  | subspace (b : SubspaceBound A B C T qf reps)

/-- Lower-bound demand `D_j` of a `DualCut`. -/
def DualCut.demand {T : TensorF2 A B C} {qf : SubspaceQuotFamily A B C}
    {reps : Set (SubspaceDir A B C × ℕ)} : DualCut T qf reps → ℕ
  | .pencil c _ => c.demand T
  | .subspace b => b.cap + 1

/-- Per-vector load `load_j(x)` of a `DualCut`. -/
def DualCut.load {T : TensorF2 A B C} {qf : SubspaceQuotFamily A B C}
    {reps : Set (SubspaceDir A B C × ℕ)} : DualCut T qf reps → Vec A → ℕ
  | .pencil c _, x => c.load x
  | .subspace b, x => if x ∉ b.S then 1 else 0

theorem DualCut.lower {T : TensorF2 A B C} {qf : SubspaceQuotFamily A B C}
    {reps : Set (SubspaceDir A B C × ℕ)}
    (validReps : ∀ p ∈ reps, subQuotExclusion T qf p.2 p.1)
    (c : DualCut T qf reps)
    {s : Finset ℕ} {p : ℕ → Product A B C} (eq : expand s p = T) :
    c.demand ≤ ∑ i ∈ s, c.load (p i).x := by
  cases c with
  | pencil cut hvalid =>
    rw [← eq] at hvalid
    simpa [DualCut.demand, DualCut.load, ← eq] using PencilDual.Cut.lower s p cut hvalid
  | subspace b =>
    exact b.lower_cut validReps eq

/-- Mode A witness (`BoundedDual`): weighted `DualCut`s with threshold `price ≥ 0` refuting
    any decomposition whose multiplicities lie in `[lo, hi]`. -/
structure BoundedDual (T : TensorF2 A B C) (qf : SubspaceQuotFamily A B C)
    (reps : Set (SubspaceDir A B C × ℕ)) (r : ℕ)
    (lo hi : Vec A → ℕ) where
  rows : Finset ℕ
  cuts : ℕ → DualCut T qf reps
  weight : ℕ → ℕ
  price : ℕ
  gap : Shared.upper lo hi
    (fun x => ∑ j ∈ rows, weight j * (cuts j).load x) r price <
    ∑ j ∈ rows, weight j * (cuts j).demand

/-- **Mode A Soundness (`boundedDual_sound`)**: any decomposition inside `[lo, hi]`
    contradicts a valid `BoundedDual` witness (using `Shared.regroup` + `Shared.boxBound`). -/
theorem boundedDual_sound
    {T : TensorF2 A B C} {qf : SubspaceQuotFamily A B C}
    {reps : Set (SubspaceDir A B C × ℕ)} {r : ℕ}
    {lo hi : Vec A → ℕ}
    (validReps : ∀ p ∈ reps, subQuotExclusion T qf p.2 p.1)
    (d : BoundedDual T qf reps r lo hi)
    {s : Finset ℕ} {p : ℕ → Product A B C}
    (eq : expand s p = T) (cap_r : s.card ≤ r)
    (box : Shared.within lo hi (Shared.counts s p)) : False := by
  let W : Vec A → ℕ := fun x => ∑ j ∈ d.rows, d.weight j * (d.cuts j).load x
  have hdem : ∑ j ∈ d.rows, d.weight j * (d.cuts j).demand ≤ ∑ x : Vec A, Shared.counts s p x * W x := by
    calc
      ∑ j ∈ d.rows, d.weight j * (d.cuts j).demand
          ≤ ∑ j ∈ d.rows, d.weight j * ∑ i ∈ s, (d.cuts j).load (p i).x :=
            sum_le_sum fun j _ => Nat.mul_le_mul_left _ ((d.cuts j).lower validReps eq)
      _ = ∑ i ∈ s, W (p i).x := by
            simp only [W, mul_sum]
            rw [sum_comm]
      _ = ∑ x : Vec A, Shared.counts s p x * W x := Shared.regroup s p W
  have hlen : ∑ x : Vec A, Shared.counts s p x ≤ r := by
    have hreg := Shared.regroup s p (fun _ => 1)
    simpa using hreg.symm.le.trans (by simpa using cap_r)
  have hbox := Shared.boxBound box hlen W d.price
  exact d.gap.not_ge (hdem.trans hbox)

/-! ### Stage 2, Mode B: `HighCostTree` (Block Flattening + Subspace Conflict Tree) -/

/-- Excess cost `cost_φ(x) - 1` above 1 on a block map `φ`. -/
def excess {D E : Type} [Fintype D] [Fintype E] (φ : Block.Map A D E) (x : Vec A) : ℕ :=
  Block.cost φ x - 1

/-- High-cost vertices `H_φ = { x | cost_φ(x) ≥ 2 }`. -/
def highCost {D E : Type} [Fintype D] [Fintype E] (φ : Block.Map A D E) : Finset (Vec A) :=
  univ.filter fun x => 1 < Block.cost φ x

/-- Block-flattening surplus inequality: `rk(flat T φ) ≤ r + ∑_{x ∈ H_φ} m(x) * exc(x)`. -/
theorem block_surplus {D E : Type} [Fintype D] [Fintype E]
    (φ : Block.Map A D E) {s : Finset ℕ} {p : ℕ → Product A B C} {r : ℕ}
    (cap_r : s.card ≤ r) :
    (Block.flat (expand s p) φ).rank ≤
      r + ∑ x ∈ highCost φ, Shared.counts s p x * excess φ x := by
  have hlow := Block.lower s p φ
  have hsplit : ∑ i ∈ s, Block.cost φ (p i).x ≤
      s.card + ∑ i ∈ s, excess φ (p i).x := by
    have hpt : ∀ i ∈ s, Block.cost φ (p i).x ≤ 1 + excess φ (p i).x := by
      intro i _; unfold excess; omega
    calc
      ∑ i ∈ s, Block.cost φ (p i).x ≤ ∑ i ∈ s, (1 + excess φ (p i).x) := sum_le_sum hpt
      _ = s.card + ∑ i ∈ s, excess φ (p i).x := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have hreg := Shared.regroup s p (excess φ)
  have hfilt : ∑ x : Vec A, Shared.counts s p x * excess φ x =
      ∑ x ∈ highCost φ, Shared.counts s p x * excess φ x := by
    symm
    apply sum_subset (subset_univ _)
    intro x _ hnot
    have hle1 : Block.cost φ x ≤ 1 := by
      have : ¬(1 < Block.cost φ x) := fun h => hnot (mem_filter.mpr ⟨mem_univ x, h⟩)
      omega
    have he0 : excess φ x = 0 := by unfold excess; omega
    simp [he0]
  omega

/-- Pairwise conflict predicate certified by transported `u = 1` subspaces:
    two vectors `x, y` conflict if they both lie in a single transported subspace `S`
    with `r - (cap + 1) ≤ 1`. -/
def conflicts (T : TensorF2 A B C) (qf : SubspaceQuotFamily A B C)
    (reps : Set (SubspaceDir A B C × ℕ)) (r : ℕ) (x y : Vec A) : Prop :=
  ∃ b : SubspaceBound A B C T qf reps, r - (b.cap + 1) ≤ 1 ∧ x ∈ b.S ∧ y ∈ b.S

/-- A clique `C` where every pair (including self-pairs `x = y`) is certified by `conflicts`
    contributes at most `max_{x ∈ C} exc(x)` to `∑_{x ∈ C} m(x) * exc(x)`. -/
theorem clique_excess_le {D E : Type} [Fintype D] [Fintype E]
    {T : TensorF2 A B C} {qf : SubspaceQuotFamily A B C}
    {reps : Set (SubspaceDir A B C × ℕ)} {r : ℕ}
    (validReps : ∀ p ∈ reps, subQuotExclusion T qf p.2 p.1)
    {s : Finset ℕ} {p : ℕ → Product A B C}
    (eq : expand s p = T) (cap_r : s.card ≤ r)
    (φ : Block.Map A D E) (C : Finset (Vec A)) (M : ℕ)
    (hM : ∀ x ∈ C, excess φ x ≤ M)
    (hunit : ∀ x ∈ C, Shared.counts s p x ≤ 1)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → conflicts T qf reps r x y) :
    ∑ x ∈ C, Shared.counts s p x * excess φ x ≤ M := by
  by_cases hpos : ∃ x ∈ C, 0 < Shared.counts s p x
  · obtain ⟨x0, hx0C, hx0pos⟩ := hpos
    have hx0_eq1 : Shared.counts s p x0 = 1 := by
      have hle := hunit x0 hx0C
      omega
    have hother0 : ∀ y ∈ C, y ≠ x0 → Shared.counts s p y = 0 := by
      intro y hyC hne
      obtain ⟨b, hu1, hyS, hx0S⟩ := hpair y hyC x0 hx0C hne
      have hsum := b.pair_sum_le_one validReps eq cap_r hu1 hyS hx0S hne
      omega
    have hsum_single : ∑ x ∈ C, Shared.counts s p x * excess φ x =
        Shared.counts s p x0 * excess φ x0 := by
      rw [Finset.sum_eq_single x0]
      · intro y hyC hne
        rw [hother0 y hyC hne, zero_mul]
      · intro hnot; exact (hnot hx0C).elim
    rw [hsum_single, hx0_eq1, one_mul]
    exact hM x0 hx0C
  · have hzero : ∀ x ∈ C, Shared.counts s p x = 0 := by
      intro x hx
      by_contra hne
      exact hpos ⟨x, hx, Nat.pos_of_ne_zero hne⟩
    have h0 : ∑ x ∈ C, Shared.counts s p x * excess φ x = 0 := by
      apply sum_eq_zero
      intro x hx
      simp [hzero x hx]
    rw [h0]
    exact Nat.zero_le M

/-- Binary search tree over `H_φ` maintaining per-vector bounds `(lo, hi)`:
    - `branch v`: splits on `m(v) = 0` vs `m(v) ≥ 1`, enforcing `hi'(v) = 1` and `hi'(y) = 0`
      for all `y ≠ v` conflicting with `v` whenever `v` is itself in a `u = 1` subspace.
    - `cliqueCover`: covers all remaining unpicked active vertices `(lo = 0, hi > 0)` in `H_φ`
      by certified conflict cliques whose total upper bound strictly falls below `F - r`.
    - `subDual`: closes the current `(lo, hi)` box via Mode A (`BoundedDual`). -/
inductive HighCostTree {D E : Type} [Fintype D] [Fintype E]
    (T : TensorF2 A B C) (qf : SubspaceQuotFamily A B C)
    (reps : Set (SubspaceDir A B C × ℕ)) (r : ℕ) (φ : Block.Map A D E) :
    (Vec A → ℕ) → (Vec A → ℕ) → Prop where
  | branch {lo hi : Vec A → ℕ} (v : Vec A)
      (hi_with : Vec A → ℕ)
      (hhi_with : ∀ y,
        (hi y ≤ hi_with y) ∨
        (y = v ∧ conflicts T qf reps r v v ∧ 1 ≤ hi_with y) ∨
        (y ≠ v ∧ conflicts T qf reps r v y))
      (with_v : HighCostTree T qf reps r φ (Function.update lo v (max (lo v) 1)) hi_with)
      (without_v : HighCostTree T qf reps r φ lo (Function.update hi v 0)) :
      HighCostTree T qf reps r φ lo hi
  | cliqueCover {lo hi : Vec A → ℕ}
      (cliques : Finset ℕ) (C : ℕ → Finset (Vec A)) (capC : ℕ → ℕ)
      (hcap : ∀ k ∈ cliques, ∀ x ∈ C k, excess φ x ≤ capC k)
      (hunit : ∀ k ∈ cliques, ∀ x ∈ C k, hi x ≤ 1 ∨ conflicts T qf reps r x x)
      (hpair : ∀ k ∈ cliques, ∀ x ∈ C k, ∀ y ∈ C k, x ≠ y → conflicts T qf reps r x y)
      (hcover : ∀ x ∈ highCost φ, lo x = 0 → 0 < hi x → ∃ k ∈ cliques, x ∈ C k)
      (hgap : r + (∑ x ∈ (highCost φ).filter (fun x => 0 < lo x), hi x * excess φ x) +
          (∑ k ∈ cliques, capC k) < (Block.flat T φ).rank) :
      HighCostTree T qf reps r φ lo hi
  | subDual {lo hi : Vec A → ℕ} (dual : BoundedDual T qf reps r lo hi) :
      HighCostTree T qf reps r φ lo hi

/-- **Mode B Soundness (`highCostTree_sound`)**: structural induction on `HighCostTree`. -/
theorem highCostTree_sound {D E : Type} [Fintype D] [Fintype E]
    {T : TensorF2 A B C} {qf : SubspaceQuotFamily A B C}
    {reps : Set (SubspaceDir A B C × ℕ)} {r : ℕ} {φ : Block.Map A D E}
    (validReps : ∀ p ∈ reps, subQuotExclusion T qf p.2 p.1)
    {lo hi : Vec A → ℕ} (tree : HighCostTree T qf reps r φ lo hi)
    {s : Finset ℕ} {p : ℕ → Product A B C}
    (eq : expand s p = T) (cap_r : s.card ≤ r)
    (box : Shared.within lo hi (Shared.counts s p)) : False := by
  induction tree with
  | @branch lo hi v hi_with hhi_with _ _ ih_with ih_without =>
    by_cases hv : Shared.counts s p v = 0
    · apply ih_without
      intro y
      by_cases hyv : y = v
      · subst hyv
        exact ⟨(box y).1, by simp [hv]⟩
      · simpa [hyv] using box y
    · have hv1 : 1 ≤ Shared.counts s p v := Nat.pos_of_ne_zero hv
      apply ih_with
      intro y
      constructor
      · by_cases hyv : y = v
        · subst hyv
          simp only [Function.update_self]
          exact max_le (box y).1 hv1
        · simpa [hyv] using (box y).1
      · rcases hhi_with y with hle | ⟨rfl, hself, h1⟩ | ⟨hne, hconf⟩
        · exact (box y).2.trans hle
        · obtain ⟨b, hu1, hvS, _⟩ := hself
          have hle1 : Shared.counts s p y ≤ 1 := (b.count_le validReps eq cap_r hvS).trans hu1
          exact hle1.trans h1
        · obtain ⟨b, hu1, hvS, hyS⟩ := hconf
          have hsum := b.pair_sum_le_one validReps eq cap_r hu1 hvS hyS (Ne.symm hne)
          have hy0 : Shared.counts s p y = 0 := by omega
          rw [hy0]
          exact Nat.zero_le _
  | @cliqueCover lo hi cliques C capC hcap hunit hpair hcover hgap =>
    have hsurp := block_surplus (p := p) φ cap_r
    rw [eq] at hsurp
    -- Partition `highCost φ` into `picked` (`lo x > 0`) and `rest` (`lo x = 0`).
    let picked := (highCost φ).filter fun x => 0 < lo x
    let rest := (highCost φ).filter fun x => lo x = 0
    have hpart : ∑ x ∈ highCost φ, Shared.counts s p x * excess φ x =
        (∑ x ∈ picked, Shared.counts s p x * excess φ x) +
        (∑ x ∈ rest, Shared.counts s p x * excess φ x) := by
      have hdisj : Disjoint picked rest := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (mem_filter.mp hx1).2
        have h2 := (mem_filter.mp hx2).2
        omega
      have hunion : picked ∪ rest = highCost φ := by
        ext x
        simp only [picked, rest, mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hx
          by_cases h0 : lo x = 0
          · exact Or.inr ⟨hx, h0⟩
          · exact Or.inl ⟨hx, Nat.pos_of_ne_zero h0⟩
      rw [← hunion, Finset.sum_union hdisj]
    have hpicked_le : ∑ x ∈ picked, Shared.counts s p x * excess φ x ≤
        ∑ x ∈ picked, hi x * excess φ x :=
      sum_le_sum fun x _ => Nat.mul_le_mul_right _ (box x).2
    -- Every `x ∈ rest` with nonzero count lies in `cliques.biUnion C`.
    have hrest_le : ∑ x ∈ rest, Shared.counts s p x * excess φ x ≤
        ∑ k ∈ cliques, capC k := by
      let U := cliques.biUnion C
      have hsub_sum : ∑ x ∈ rest, Shared.counts s p x * excess φ x ≤
          ∑ x ∈ U, Shared.counts s p x * excess φ x := by
        have h1 : ∑ x ∈ rest, Shared.counts s p x * excess φ x =
            ∑ x ∈ rest.filter (fun x => x ∈ U), Shared.counts s p x * excess φ x := by
          symm
          apply sum_subset (filter_subset _ _)
          intro x hx hnot
          have hxH : x ∈ highCost φ := (mem_filter.mp hx).1
          have hxlo : lo x = 0 := (mem_filter.mp hx).2
          have hxnotU : x ∉ U := fun h => hnot (mem_filter.mpr ⟨hx, h⟩)
          have hhi0 : hi x = 0 := by
            by_contra hpos
            obtain ⟨k, hk, hxC⟩ := hcover x hxH hxlo (Nat.pos_of_ne_zero hpos)
            exact hxnotU (mem_biUnion.mpr ⟨k, hk, hxC⟩)
          have hm0 : Shared.counts s p x = 0 := Nat.le_zero.mp (hhi0 ▸ (box x).2)
          simp [hm0]
        rw [h1]
        exact sum_le_sum_of_subset (fun x hx => (mem_filter.mp hx).2)
      have hbiUnion_le : ∑ x ∈ U, Shared.counts s p x * excess φ x ≤
          ∑ k ∈ cliques, ∑ x ∈ C k, Shared.counts s p x * excess φ x := by
        have hgen : ∀ (ks : Finset ℕ),
            ∑ x ∈ ks.biUnion C, Shared.counts s p x * excess φ x ≤
              ∑ k ∈ ks, ∑ x ∈ C k, Shared.counts s p x * excess φ x := by
          intro ks
          induction ks using Finset.induction_on with
          | empty => simp
          | @insert k ks' hk ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hk]
            have h1 := Finset.sum_union_inter (s₁ := C k) (s₂ := ks'.biUnion C)
              (f := fun x => Shared.counts s p x * excess φ x)
            omega
        exact hgen cliques
      have hcliques_le : ∑ k ∈ cliques, ∑ x ∈ C k, Shared.counts s p x * excess φ x ≤
          ∑ k ∈ cliques, capC k := by
        apply sum_le_sum
        intro k hk
        refine clique_excess_le validReps eq cap_r φ (C k) (capC k) (hcap k hk) ?_ (hpair k hk)
        intro x hxC
        rcases hunit k hk x hxC with hhi1 | hself
        · exact (box x).2.trans hhi1
        · obtain ⟨b, hu1, hxS, _⟩ := hself
          exact (b.count_le validReps eq cap_r hxS).trans hu1
      exact hsub_sum.trans (hbiUnion_le.trans hcliques_le)
    change ∑ x ∈ picked, Shared.counts s p x * excess φ x ≤
        ∑ x ∈ (highCost φ).filter (fun x => 0 < lo x), hi x * excess φ x at hpicked_le
    omega
  | @subDual lo hi dual =>
    exact boundedDual_sound validReps dual eq cap_r box

/-! ### Complete `SubspaceConflict` Evidence & Soundness Theorem -/

/-- Valid initial per-vector upper bound `hi` derived from transported subspace bounds. -/
def validUpper (T : TensorF2 A B C) (qf : SubspaceQuotFamily A B C)
    (reps : Set (SubspaceDir A B C × ℕ)) (r : ℕ) (hi : Vec A → ℕ) : Prop :=
  ∀ x : Vec A, r ≤ hi x ∨
    ∃ b : SubspaceBound A B C T qf reps, x ∈ b.S ∧ r - (b.cap + 1) ≤ hi x

lemma initial_box
    {T : TensorF2 A B C} {qf : SubspaceQuotFamily A B C}
    {reps : Set (SubspaceDir A B C × ℕ)} {r : ℕ} {hi : Vec A → ℕ}
    (validReps : ∀ p ∈ reps, subQuotExclusion T qf p.2 p.1)
    (hhi : validUpper T qf reps r hi)
    {s : Finset ℕ} {p : ℕ → Product A B C}
    (eq : expand s p = T) (cap_r : s.card ≤ r) :
    Shared.within (fun _ => 0) hi (Shared.counts s p) := by
  intro x
  refine ⟨Nat.zero_le _, ?_⟩
  rcases hhi x with hr | ⟨b, hxS, hle⟩
  · have hcx : Shared.counts s p x ≤ s.card := card_le_card (filter_subset _ _)
    exact hcx.trans (cap_r.trans hr)
  · exact (b.count_le validReps eq cap_r hxS).trans hle

/-- Conclusion of a `SubspaceConflict` certificate: Mode A (`BoundedDual`) or Mode B (`HighCostTree`). -/
inductive Conclusion (T : TensorF2 A B C) (qf : SubspaceQuotFamily A B C)
    (reps : Set (SubspaceDir A B C × ℕ)) (r : ℕ) (hi : Vec A → ℕ) : Prop where
  | boundedDual (d : BoundedDual T qf reps r (fun _ => 0) hi) :
      Conclusion T qf reps r hi
  | highCostTree (D E : Type) (instD : Fintype D) (instE : Fintype E) (φ : Block.Map A D E)
      (tree : @HighCostTree A B C _ _ _ D E instD instE T qf reps r φ (fun _ => 0) hi) :
      Conclusion T qf reps r hi

/-- Complete zero-trust evidence for `SubspaceConflict` (Opcode 36) on mode `A`. -/
structure Evidence (T : TensorF2 A B C) (r : ℕ) where
  qf : SubspaceQuotFamily A B C
  reps : Set (SubspaceDir A B C × ℕ)
  validReps : ∀ p ∈ reps, subQuotExclusion T qf p.2 p.1
  hi : Vec A → ℕ
  validHi : validUpper T qf reps r hi
  conclusion : Conclusion T qf reps r hi

/-- **Main Soundness Theorem for `SubspaceConflict` (Opcode 36)**. -/
theorem sound {T : TensorF2 A B C} {r : ℕ} (e : Evidence T r) : Exclusion T r := by
  rintro ⟨s, p, cap_r, heq⟩
  have hbox := initial_box e.validReps e.validHi heq.symm cap_r
  cases e.conclusion with
  | boundedDual d =>
    exact boundedDual_sound e.validReps d heq.symm cap_r hbox
  | highCostTree D E instD instE φ tree =>
    let _ := instD
    let _ := instE
    exact highCostTree_sound e.validReps tree heq.symm cap_r hbox

end Sudriter.SubspaceConflict
