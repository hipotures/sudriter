module
public import Sudriter.ProjectionMoments.GaussianDefs

@[expose] public section
namespace Sudriter.ProjectionMoments
open Finset

def above (a k i : ℕ) := if k ≤ i then gaussian (a-k) (i-k) else 0
def coeff (a j i : ℕ) : ℤ := mobius (j-i) * gaussian (a-i) (j-i)
def character (a b j k : ℕ) : ℤ :=
  ∑ i ∈ range (j+1), coeff a j i * (gaussian (a-k) i * (2:ℤ)^(b*i))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem inversion_table :
    ∀ a j k : Fin 8, k.val ≤ a.val → j.val ≤ a.val →
      (∑ i ∈ range (j.val+1), coeff a j i * above a k i) =
      if k.val = j.val then 1 else 0 := by decide +kernel

theorem inversion {a j k : ℕ} (ha : a ≤ 7) (hj : j ≤ a) (hk : k ≤ a) :
    (∑ i ∈ range (j+1), coeff a j i * above a k i) = if k = j then 1 else 0 := by
  exact inversion_table ⟨a,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ hk hj

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem zero_table :
    ∀ a b j : Fin 8, j.val ≤ a.val →
      character a b j 0 = number a b j := by decide +kernel

theorem character_zero {a b j : ℕ} (ha : a ≤ 7) (hb : b ≤ 7) (hj : j ≤ a) :
    character a b j 0 = number a b j :=
  zero_table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨j,by omega⟩ hj

end Sudriter.ProjectionMoments
