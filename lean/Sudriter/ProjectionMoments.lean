module
public import Sudriter.ProjectionMoments.Pressure
public import Sudriter.ProjectionMoments.Table

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments

/-! # SDT v2 opcode 45, ProjectionMoments

The input is a checked binary rectangle and a proof of the numerical
closure tests. A grid bound is derived by induction, including every
smaller grid used in the loss test. The subspace recursion then uses
only those bounds. A slot can close by an empty spectrum, the first
moment or the reverse-pair second moment.

The main proof dependencies follow the sections of the audit.

* §§2–4. `Grid` and `Children` connect the rectangle to the trace form.
  `Chart`, `Point` and `Frame` supply the subspace estimates in `Cost`.
  `Table` derives the numerical recurrence. `Pressure` assembles the
  full-grid tests from `Segre`, `Kernel`, `Rows`, `Singular` and `Star`.
* §5. `Options` combines compression, the strip losses and both pivot
  orders. `Spectrum` iterates the rank-one weight floor.
* §6. `Characters` derives the character sums, `Capacity` counts partners
  and `Moment` supplies both moment inequalities used by `Spectrum`.

The arithmetic uses natural numbers and signed integers of unbounded
precision. The proof concerns the mathematical checks after decoding.
-/

/-- A derivation of a grid lower bound. Rotation and transposition
supply all orders of the three dimensions. In a step from r to r+1
every positive support price uses a smaller repetition count. -/
inductive GridCheck : ℕ → ℕ → ℕ → ℕ → Prop where
  | zero {n a b : ℕ} : GridCheck n a b 0
  | flat {n a b : ℕ} (hn : 0 < n) : GridCheck n a b (a*b)
  | rotate {n a b L : ℕ} (h : GridCheck a b n L) : GridCheck n a b L
  | transpose {n a b L : ℕ} (h : GridCheck n b a L) : GridCheck n a b L
  | weaken {n a b L k : ℕ} (h : GridCheck n a b L) (hk : k ≤ L) : GridCheck n a b k
  | restrict {n a b L x : ℕ} (h : GridCheck n x b L) (hx : x ≤ a) : GridCheck n a b L
  | step {n t v J r : ℕ} (hn : 3 ≤ n) (ht : 0 < t) (hv : 0 < v) (hj : J < n)
      (prev : GridCheck n (v+1) t r) (child : ℕ → ℕ)
      (lower : ∀ i, 1 ≤ i → i ≤ J → GridCheck (n-i) (v+1) t (child i))
      (price : ∀ i, 1 ≤ i → i ≤ J → 0 < child i ∧ r < child i+i*t+v*i)
      (closed : Filtered n t v r J) : GridCheck n (v+1) t (r+1)

theorem grid_correct : Correct GridCheck := by
  intro n a b L h
  induction h with
  | zero => exact fun _ _ => Nat.zero_le _
  | flat hn => exact fun _ h => grid_flat h hn
  | rotate _ ih => exact fun _ h => ih _ h.rot
  | transpose _ ih => exact fun _ h => ih _ h.flip
  | weaken _ hk ih => exact fun _ h => hk.trans (ih _ h)
  | restrict _ hx ih => exact fun _ h => ih _ (grid_lower h hx)
  | @step n t v J r hn ht hv _ _ child _ price closed ih ihChild =>
    have loss : Prefix n t v r J := fun i hl hu =>
      ⟨_,(price i hl hu).1,ihChild i hl hu,(price i hl hu).2⟩
    intro s h
    rcases (ih _ h).eq_or_lt with he|hlt
    · subst s
      exact (grid_exclusion hn ht hv loss closed h).elim
    exact hlt

theorem cost_correct : Valid (Cost GridCheck) := cost_valid grid_correct

/-- Only the arithmetic predicates of this module enter the leaf.
In particular no refutation of an auxiliary tensor is assumed. -/
inductive Closed : ℕ → ℕ → ℕ → ℕ → Prop where
  | grid {n a b L r : ℕ} (h : GridCheck n a b L) (hr : r < L) : Closed n a b r
  | slot {n a b r : ℕ} (g : Table.Grids) (bound : Table.Checked GridCheck g)
      (h : SlotClose (Table.priced g) n a b r) : Closed n a b r
  | rotate {n a b r : ℕ} (h : Closed a b n r) : Closed n a b r
  | transpose {n a b r : ℕ} (h : Closed n b a r) : Closed n a b r

variable {n a b t v r : ℕ}

theorem Closed.excludes (h : Closed n a b r) : ¬ Grid n a b r := by
  induction h with
  | grid g hr => exact fun hg => hr.not_ge (grid_correct g _ hg)
  | slot _ bound h => exact slot_sound (Table.valid grid_correct bound) h
  | rotate _ ih => exact fun hg => ih hg.rot
  | transpose _ ih => exact fun hg => ih hg.flip

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {T : TensorF2 A B C}

/-- The error space contributes to the checked output dimension.
Only the remaining output loss can be subtracted from the cap. -/
structure Evidence (T : TensorF2 A B C) (cap : ℕ) where
  v : ℕ
  n : ℕ
  t : ℕ
  rectangle : CoupledConductors.Rectangle T v n t
  certificate : rectangle.bonus ≤ cap → Closed n (v+1) t (cap-rectangle.bonus)

theorem bonus_exclusion (R : CoupledConductors.Rectangle T v n t) (h : r < R.bonus) :
    Exclusion T r := fun fits => h.not_ge (R.reduce fits).1

theorem sound (e : Evidence T r) : Exclusion T r := by
  intro fits
  obtain ⟨h,hgrid⟩ := e.rectangle.reduce fits
  exact (e.certificate h).excludes (grid_of_block hgrid)

end Sudriter.ProjectionMoments
