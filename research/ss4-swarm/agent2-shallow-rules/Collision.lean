import Std

/-!
Arithmetic core of the SS4 quotient certificate. Geometry and finite-field
census hypotheses are supplied separately. The integer "ordered" counts each
unordered collision twice. This draft uses no Mathlib imports.
-/

namespace SS4

def mass : List Nat → Nat
  | [] => 0
  | n :: ns => n + mass ns

def ordered : List Nat → Nat
  | [] => 0
  | n :: ns => n * (n - 1) + ordered ns

theorem binBound (m : Nat) : 4*m ≤ m*(m-1)+6 := by
  match m with
  | 0 | 1 | 2 => decide
  | n + 3 =>
    have h : n+3-1 = n+2 := by omega
    rw [h, Nat.add_mul, Nat.mul_add n n 2]
    omega

theorem energyBound (bins : List Nat) :
    4 * mass bins ≤ ordered bins + 6 * bins.length := by
  induction bins with
  | nil => decide
  | cons n ns ih =>
    have b := binBound n
    simp only [mass, ordered, List.length_cons]
    omega

theorem shortBound (L s : Nat) (active : 9 ≤ L) (size : s ≤ 15)
    (weights : 8 * L ≤ 4 * s + (15 - s) * L) : s ≤ 12 := by
  by_cases h : s ≤ 12
  · exact h
  have two : 15 - s ≤ 2 := by omega
  have small := Nat.mul_le_mul_right (L-4) two
  have split : (15-s)*L = (15-s)*(L-4) + (15-s)*4 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 4 ≤ L)]
  omega

theorem impossible (bins : List Nat) (length : bins.length = 128)
    (errors : mass bins = 277) (words : Nat) (count : ordered bins = 6 * words)
    (upper : words ≤ 56) : False := by
  have h := energyBound bins
  omega

theorem offDiagonal (bins : List Nat) (length : bins.length = 128)
    (errors : mass bins = 277) (s t u h L M : Nat)
    (collisions : ordered bins = 6 * (s + t + u))
    (active1 : 9 ≤ L) (active2 : 9 ≤ M) (size1 : s ≤ 15) (size2 : t ≤ 15)
    (weight1 : 8 * L ≤ 4 * s + (15 - s) * L)
    (weight2 : 8 * M ≤ 4 * t + (15 - t) * M)
    (projection : h + 16 ≤ 23)
    (incidences : 4 * u ≤ 8 * h + 4 * (23 - h)) : False := by
  have h1 := shortBound L s active1 size1 weight1
  have h2 := shortBound M t active2 size2 weight2
  exact impossible bins length errors (s+t+u) collisions (by omega)

theorem otherDirections (bins : List Nat) (length : bins.length = 128)
    (errors : mass bins = 277) (s u : Nat)
    (collisions : ordered bins = 6 * (s + u))
    (geometry : (s = 0 ∧ 4 * u ≤ 23 * 8) ∨ (s ≤ 16 ∧ 4 * u ≤ 23 * 4)) :
    False := by
  exact impossible bins length errors (s+u) collisions (by omega)

theorem quotientStep (root : Nat) (quotient : Fin 1023 → Nat)
    (drop : root ≤ 24 → ∃ x, quotient x + 1 ≤ root)
    (checked : ∀ x, 24 ≤ quotient x) : 25 ≤ root := by
  by_cases h : 25 ≤ root
  · exact h
  obtain ⟨x, hx⟩ := drop (by omega)
  have := checked x
  omega

theorem projectedSupportCap (inside outside : Nat)
    (positions : inside + outside = 25) (outsideRank : 17 ≤ outside)
    (kernel : outside ≤ 18 → 9 ≤ inside) : inside ≤ 6 := by
  omega

theorem singlePuncture (bins : List Nat) (length : bins.length = 256)
    (errors : mass bins = 301) : 90 ≤ ordered bins := by
  have bound : ∀ bs : List Nat, 2 * mass bs ≤ ordered bs + 2 * bs.length := by
    intro bs
    induction bs with
    | nil => decide
    | cons n ns ih =>
      have b : 2*n ≤ n*(n-1)+2 := by
        match n with
        | 0 | 1 => decide
        | k+2 =>
          have h : k+2-1 = k+1 := by omega
          rw [h, Nat.add_mul, Nat.mul_add k k 1]
          omega
      simp only [mass, ordered, List.length_cons]
      omega
  have b := bound bins
  omega

theorem excludeTwentyFive (regular exceptional fives : Nat)
    (singleton : exceptional ≤ 1)
    (incidences : 4 * regular ≤ 2 * 25)
    (groups : 2 * (regular + exceptional) + fives ≤ 32)
    (orderedCollisions : 25 * 90 ≤ 6 * (25 * (regular + exceptional) + 5 * fives)) :
    False := by
  omega

end SS4
