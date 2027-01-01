module
public import Sudriter.Rules.SubcodeSpectrum
@[expose] public section
noncomputable section
namespace Sudriter
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

inductive SubcodeSpectrumLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop where
  | axisA (e : SpectrumEvidence T r) : SubcodeSpectrumLeaf T r 22 0
  | axisB (e : SpectrumEvidence (fun b a c => T a b c) r) : SubcodeSpectrumLeaf T r 22 1
  | axisC (e : SpectrumEvidence (fun c a b => T a b c) r) : SubcodeSpectrumLeaf T r 22 2

theorem subcodeSpectrumTree {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : SubcodeSpectrumLeaf T r op axis) : ProofTree (Fits T r) := by
  refine ProofTree.clash (x:=1) (y:=0) ?_ (by decide)
  intro fits
  cases leaf with
  | axisA e => exact (subcodeSpectrum e fits).elim
  | axisB e => exact (subcodeSpectrum e (reverseAxes (swapLast (reverseAxes fits)))).elim
  | axisC e => exact (subcodeSpectrum e (swapLast (reverseAxes fits))).elim

theorem subcodeSpectrumRefutation {T : TensorF2 A B C} {r op axis : ℕ}
    (leaf : SubcodeSpectrumLeaf T r op axis) : Exclusion T r := refutation (subcodeSpectrumTree leaf)
end Sudriter
