module
public import Sudriter.RadiusBounds
@[expose] public section
noncomputable section
namespace Sudriter.Radius
open Higher Finset Module Submodule
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- Retain all complements of pairs and count errors of radius two. -/
abbrev DoubleEvidence (T : TensorF2 A B C) (r : ℕ) := Evidence T r 2 2

end Sudriter.Radius
