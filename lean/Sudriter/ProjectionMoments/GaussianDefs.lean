module
public import Sudriter.Core

@[expose] public section
namespace Sudriter.ProjectionMoments
open Finset

/-- Ordered independent binary lists of length `i` in dimension `a`. -/
def listsCount (a i : ℕ) : ℕ := ∏ l ∈ range i, (2 ^ a - 2 ^ l)

/-- Gaussian binomial at two. For `i > a` the numerator contains a zero factor. -/
def gaussian (a i : ℕ) : ℕ := listsCount a i / listsCount i i

/-- Count by column space and a surjection onto it. -/
def number (a b j : ℕ) : ℕ := gaussian a j * listsCount b j

/-- Möbius coefficient of an interval of binary subspaces of relative dimension `d`. -/
def mobius (d : ℕ) : ℤ := (-1) ^ d * 2 ^ (d.choose 2)

end Sudriter.ProjectionMoments
