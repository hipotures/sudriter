module
public import Sudriter.HigherCaps
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- The oriented replay checks the census, both price tables, support
projections and the integer transform before accepting SDT leaf 23. -/
theorem higherRankPricing {T : TensorF2 A B C} {r : ℕ} (e : Higher.Evidence T r) :
    Exclusion T r := Higher.sound e
end Sudriter
