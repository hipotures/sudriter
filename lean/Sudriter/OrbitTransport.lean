module
public import Sudriter.Rules.Quotient
public import Sudriter.Rules.Concision
@[expose] public section

/-!
Certified orbit transport for mandatory hyperplane covers of binary tensors.

An invertible linear symmetry (including any axis permutation in S₃) maps
quotient subproblems into linearly equivalent quotient subproblems without
increasing tensor rank. Consequently, refuting one representative per orbit
and verifying reachability of every odd-parity direction in a nonzero
contraction hyperplane suffices to refute the parent tensor.
-/
noncomputable section
namespace Sudriter.OrbitTransport
open Finset
open scoped Classical

/-- Simultaneous linear action on all three modes of a binary tensor. -/
def map3 {A B C A' B' C' : Type} [Fintype A] [Fintype B] [Fintype C]
    (M0 : A' → A → K) (M1 : B' → B → K) (M2 : C' → C → K)
    (T : TensorF2 A B C) : TensorF2 A' B' C' :=
  fun i j k => ∑ a, ∑ b, ∑ c, M0 i a * M1 j b * M2 k c * T a b c

/-- Image of a coordinate vector under a linear map given by its rows. -/
def imageVec {A A' : Type} [Fintype A] (M : A' → A → K) (x : Vec A) : Vec A' :=
  fun i => dot (M i) x

theorem map3_expand {A B C A' B' C' : Type} [Fintype A] [Fintype B] [Fintype C]
    (M0 : A' → A → K) (M1 : B' → B → K) (M2 : C' → C → K)
    (s : Finset ℕ) (p : ℕ → Product A B C) :
    map3 M0 M1 M2 (expand s p) =
      expand s (fun n => ⟨imageVec M0 (p n).x, imageVec M1 (p n).y, imageVec M2 (p n).z⟩) := by
  funext i j k
  simp only [map3, expand, imageVec, dot, mul_sum, sum_mul]
  have swap1 : ∀ a b,
      (∑ c, ∑ n ∈ s, M0 i a * M1 j b * M2 k c * ((p n).x a * (p n).y b * (p n).z c)) =
      ∑ n ∈ s, ∑ c, M0 i a * M1 j b * M2 k c * ((p n).x a * (p n).y b * (p n).z c) :=
    fun _ _ => sum_comm
  simp_rw [swap1]
  have swap2 : ∀ a,
      (∑ b, ∑ n ∈ s, ∑ c, M0 i a * M1 j b * M2 k c * ((p n).x a * (p n).y b * (p n).z c)) =
      ∑ n ∈ s, ∑ b, ∑ c, M0 i a * M1 j b * M2 k c * ((p n).x a * (p n).y b * (p n).z c) :=
    fun _ => sum_comm
  simp_rw [swap2]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]
  have rhs_swap : ∀ b,
      (∑ a, ∑ c, M0 i a * M1 j b * M2 k c * ((p n).x a * (p n).y b * (p n).z c)) =
      ∑ c, ∑ a, M0 i a * M1 j b * M2 k c * ((p n).x a * (p n).y b * (p n).z c) :=
    fun _ => sum_comm
  simp_rw [rhs_swap]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  ring

/-- A trilinear map never increases tensor rank. -/
theorem map3_fits {A B C A' B' C' : Type} [Fintype A] [Fintype B] [Fintype C]
    (M0 : A' → A → K) (M1 : B' → B → K) (M2 : C' → C → K)
    {T : TensorF2 A B C} {r : ℕ} (h : Fits T r) :
    Fits (map3 M0 M1 M2 T) r := by
  obtain ⟨s, p, hs, rfl⟩ := h
  exact ⟨s, _, hs, map3_expand M0 M1 M2 s p⟩

/-- A quotient row matrix killing `x` whose row space spans `x⊥`. -/
structure QuotientMap {A D : Type} [Fintype A] [Fintype D]
    (x : Vec A) (rows : D → A → K) : Prop where
  kill : ∀ d, dot (rows d) x = 0
  complete : ∀ w : Vec A, dot w x = 0 →
    ∃ c : D → K, ∀ a, w a = ∑ d, c d * rows d a

/-- Core transport lemma: any linear map `T ↦ T'` sending `x ↦ M0 x` induces
    a trilinear map from the `x`-quotient of `T` to the `(M0 x)`-quotient of `T'`. -/
theorem transport_quotient_fits
    {A B C A' B' C' D D' : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [Fintype A'] [Fintype B'] [Fintype C']
    [Fintype D] [Fintype D']
    {T : TensorF2 A B C} {T' : TensorF2 A' B' C'}
    {M0 : A' → A → K} {M1 : B' → B → K} {M2 : C' → C → K}
    (sym : map3 M0 M1 M2 T = T')
    {x : Vec A} {rowsX : D → A → K} {rowsY : D' → A' → K}
    (qx : QuotientMap x rowsX)
    (qy : ∀ d', dot (rowsY d') (imageVec M0 x) = 0)
    {r : ℕ}
    (h : Fits (Substitution T rowsX) r) :
    Fits (Substitution T' rowsY) r := by
  have orth : ∀ d' : D', dot (fun a => ∑ i, rowsY d' i * M0 i a) x = 0 := by
    intro d'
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
      _ = dot (rowsY d') (imageVec M0 x) := rfl
      _ = 0 := qy d'
  let L : D' → D → K := fun d' => Classical.choose (qx.complete _ (orth d'))
  have hL : ∀ d' a, (∑ i, rowsY d' i * M0 i a) = ∑ d, L d' d * rowsX d a :=
    fun d' => Classical.choose_spec (qx.complete _ (orth d'))
  have eqSub : Substitution T' rowsY = map3 L M1 M2 (Substitution T rowsX) := by
    funext d' j k
    rw [← sym]
    simp only [Substitution, Contraction, map3, mul_sum]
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
  exact map3_fits L M1 M2 h

/-- The three tensor modes. -/
inductive Axis where
  | a
  | b
  | c

def Mode (A B C : Type) : Axis → Type
  | .a => A
  | .b => B
  | .c => C

def Left (A B _C : Type) : Axis → Type
  | .a => B
  | .b => A
  | .c => A

def Right (_A B C : Type) : Axis → Type
  | .a => C
  | .b => C
  | .c => B

instance instFintypeMode {A B C : Type} [Fintype A] [Fintype B] [Fintype C] :
    ∀ m : Axis, Fintype (Mode A B C m)
  | .a => inferInstanceAs (Fintype A)
  | .b => inferInstanceAs (Fintype B)
  | .c => inferInstanceAs (Fintype C)

instance instFintypeLeft {A B C : Type} [Fintype A] [Fintype B] [Fintype C] :
    ∀ m : Axis, Fintype (Left A B C m)
  | .a => inferInstanceAs (Fintype B)
  | .b => inferInstanceAs (Fintype A)
  | .c => inferInstanceAs (Fintype A)

instance instFintypeRight {A B C : Type} [Fintype A] [Fintype B] [Fintype C] :
    ∀ m : Axis, Fintype (Right A B C m)
  | .a => inferInstanceAs (Fintype C)
  | .b => inferInstanceAs (Fintype C)
  | .c => inferInstanceAs (Fintype B)

/-- Oriented view placing mode `m` first. -/
def orient {A B C : Type} (T : TensorF2 A B C) :
    (m : Axis) → TensorF2 (Mode A B C m) (Left A B C m) (Right A B C m)
  | .a => T
  | .b => fun b a c => T a b c
  | .c => fun c a b => T a b c

/-- A nonzero direction on one of the three tensor modes. -/
abbrev Dir (A B C : Type) := Σ m : Axis, { x : Vec (Mode A B C m) // x ≠ 0 }

/-- Quotient row maps on each mode. -/
structure QuotFamily (A B C : Type) [Fintype A] [Fintype B] [Fintype C] where
  D : Axis → Type
  [fD : ∀ m, Fintype (D m)]
  rows : (m : Axis) → Vec (Mode A B C m) → D m → Mode A B C m → K
  valid : ∀ (m : Axis) (x : Vec (Mode A B C m)), x ≠ 0 → QuotientMap x (rows m x)

attribute [local instance] QuotFamily.fD

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def quotFits (T : TensorF2 A B C) (qf : QuotFamily A B C) (r : ℕ) (d : Dir A B C) : Prop :=
  Fits (Substitution (orient T d.1) (qf.rows d.1 d.2.1)) r

def quotExclusion (T : TensorF2 A B C) (qf : QuotFamily A B C) (r : ℕ) (d : Dir A B C) : Prop :=
  ¬ quotFits T qf r d

/-- A single certified linear transport step from `d₁` to `d₂`, covering all
    nine mode pairs and both orderings of the remaining two modes (all of S₃). -/
inductive SymStep (T : TensorF2 A B C) : Dir A B C → Dir A B C → Prop where
  | direct {d₁ d₂ : Dir A B C}
      (M0 : Mode A B C d₁.1 → Mode A B C d₂.1 → K)
      (M1 : Left A B C d₁.1 → Left A B C d₂.1 → K)
      (M2 : Right A B C d₁.1 → Right A B C d₂.1 → K)
      (sym : map3 M0 M1 M2 (orient T d₂.1) = orient T d₁.1)
      (img : imageVec M0 d₂.2.1 = d₁.2.1) :
      SymStep T d₁ d₂
  | swapped {d₁ d₂ : Dir A B C}
      (M0 : Mode A B C d₁.1 → Mode A B C d₂.1 → K)
      (M1 : Left A B C d₁.1 → Right A B C d₂.1 → K)
      (M2 : Right A B C d₁.1 → Left A B C d₂.1 → K)
      (sym : map3 M0 M1 M2 (fun u w v => orient T d₂.1 u v w) = orient T d₁.1)
      (img : imageVec M0 d₂.2.1 = d₁.2.1) :
      SymStep T d₁ d₂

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

theorem SymStep.preserve_fits {T : TensorF2 A B C} {qf : QuotFamily A B C}
    {d₁ d₂ : Dir A B C} {r : ℕ}
    (step : SymStep T d₁ d₂) (h : quotFits T qf r d₂) :
    quotFits T qf r d₁ := by
  cases step with
  | direct M0 M1 M2 sym img =>
    have q₂ := qf.valid d₂.1 d₂.2.1 d₂.2.2
    have q₁ : ∀ d, dot (qf.rows d₁.1 d₁.2.1 d) (imageVec M0 d₂.2.1) = 0 := by
      rw [img]
      exact (qf.valid d₁.1 d₁.2.1 d₁.2.2).kill
    exact transport_quotient_fits sym q₂ q₁ h
  | swapped M0 M1 M2 sym img =>
    have q₂ := qf.valid d₂.1 d₂.2.1 d₂.2.2
    have q₁ : ∀ d, dot (qf.rows d₁.1 d₁.2.1 d) (imageVec M0 d₂.2.1) = 0 := by
      rw [img]
      exact (qf.valid d₁.1 d₁.2.1 d₁.2.2).kill
    exact transport_quotient_fits sym q₂ q₁ (substitution_swapLast h)

theorem SymStep.transport_exclusion {T : TensorF2 A B C} {qf : QuotFamily A B C}
    {d₁ d₂ : Dir A B C} {r : ℕ}
    (step : SymStep T d₁ d₂) (ex : quotExclusion T qf r d₁) :
    quotExclusion T qf r d₂ :=
  fun h => ex (step.preserve_fits h)

/-- Finite orbit reachability from a set of certified representatives. -/
inductive Reachable (T : TensorF2 A B C) (reps : Set (Dir A B C)) : Dir A B C → Prop where
  | base {d} : d ∈ reps → Reachable T reps d
  | step {d₁ d₂} : Reachable T reps d₁ → SymStep T d₁ d₂ → Reachable T reps d₂

theorem Reachable.exclusion {T : TensorF2 A B C} {qf : QuotFamily A B C}
    {reps : Set (Dir A B C)} {r : ℕ}
    (validReps : ∀ d ∈ reps, quotExclusion T qf r d)
    {d : Dir A B C} (reach : Reachable T reps d) :
    quotExclusion T qf r d := by
  induction reach with
  | base hd => exact validReps _ hd
  | step _ s ih => exact s.transport_exclusion ih

private theorem dot_zero_right {U : Type} [Fintype U] (h : Vec U) : dot h 0 = 0 := by
  change ∑ i, h i * (0 : K) = 0
  simp

/-- Complete orbit-transport evidence for a mandatory cover on axis A. -/
structure Evidence (T : TensorF2 A B C) (r : ℕ) where
  qf : QuotFamily A B C
  h : Vec A
  nz : ∃ j k, Contraction T h j k ≠ 0
  reps : Set (Dir A B C)
  validReps : ∀ d ∈ reps, quotExclusion T qf (r - 1) d
  cover : ∀ (x : Vec A) (hx : dot h x ≠ 0),
    Reachable T reps ⟨.a, ⟨x, by
      intro h0
      subst h0
      exact hx (dot_zero_right h)⟩⟩

theorem sound {T : TensorF2 A B C} {r : ℕ} (e : Evidence T r) : Exclusion T r := by
  refine mandatoryCover T r e.h e.nz (e.qf.rows .a) ?_ ?_
  · intro x hx
    have xnz : x ≠ 0 := by
      intro h0
      subst h0
      exact hx (dot_zero_right e.h)
    exact (e.qf.valid .a x xnz).kill
  · intro x hx
    exact (e.cover x hx).exclusion e.validReps

end Sudriter.OrbitTransport
