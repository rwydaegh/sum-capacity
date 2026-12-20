import Six.OutputAxesActive
import Six.OutputAxesRest
import Six.OutputErrorPredict

/-! Resolve the clean readings in the physical high and low directions
of each block. The active pilot uses the signed rotation of precisely
the two coordinates that appear in the predictor. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel FrameLabel Frames Comparison PilotCharge MeanDegrade Finset
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)

local notation "D" => design d w j x v
local notation "S" => activeSet x d w j v
local notation "I" => Frames.active d w j
local notation "b" => EuclideanSpace.basisFun (Fin (PilotCharge.Design.dimK D)) ℝ

theorem directIndex_lo (i : I) :
    FrameLabel.direct d w j (directIndex d w j i) = lo i.val.val (!j) := by
  have hh : directIndex d w j i ∈ DirectSim.weak d w (!j) :=
    mem_filter.mpr ⟨mem_univ _,by rw [direct_index_tag,Bool.not_not]⟩
  have h := (DirectSim.weak_geometry d w (!j) _ hh).2.2
  rw [Bool.not_not,direct_index_block] at h
  exact h

theorem activeBasis_lo (i : I) (z : Space n) :
    ⟪activeBasis x d w j v i,project b S ((D).pilot z)⟫ =
      ⟪lo i.val.val (!j),z⟫ := by
  rw [activeBasis_inner,directIndex_lo]

theorem activeBasis_interference (i : I) (z : Space n) :
    ⟪activeBasis x d w j v i,project b S ((D).pilot z)⟫ =
      OutputError.cosine d w j i * ⟪hi i.val.val j,z⟫ -
      OutputError.sine d w j i * ⟪lo i.val.val j,z⟫ :=
  (activeBasis_lo x d w j v i z).trans (OutputError.interference_axis d w j i z)

theorem activeBasis_rest (i : I) (z : Space n) :
    ⟪activeBasis x d w j v i,project b S ((D).pilot z)⟫ =
      OutputError.cosine d w j i *
        (restSplit d w j ((design d w (!j) x v).part z)).1 (Fintype.equivFin I i) -
      OutputError.sine d w j i * ⟪lo i.val.val j,z⟫ := by
  rw [restSplit_left]
  exact activeBasis_interference x d w j v i z

end Six.OutputSecond
