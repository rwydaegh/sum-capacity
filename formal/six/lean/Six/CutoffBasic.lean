import Six.Operational
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Linear changes of centered finite words and a contraction in a
single direction. The two senders use the same linear map. -/

noncomputable section
namespace Six

open Letters.Channel InnerProductSpace
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The new word retains every original index and probability. -/
def Word.apply (x : Word n) (T : Space n →L[ℝ] Space n) : Word n where
  I := x.I
  p := x.p
  X := T ∘ x.X
  centered := by
    simp only [Function.comp_apply, ← map_smul, ← map_sum, x.centered, map_zero]

namespace CutLoss

/-- Multiply the coordinate along a unit vector by r. -/
def T (v : Space n) (r : ℝ) : Space n →L[ℝ] Space n :=
  ContinuousLinearMap.id ℝ _ + (r - 1) • rankOne ℝ v v

theorem T_apply (v : Space n) (r : ℝ) (x : Space n) :
    T v r x = x + (r - 1) • (⟪v, x⟫ • v) := rfl

end CutLoss
end Six
