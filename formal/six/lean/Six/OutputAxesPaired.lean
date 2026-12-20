import Six.OutputAxesInverse
import Six.OutputErrorProjectCost

/-! The selected private coordinates only discard unpaired lines,
so their squared residual is bounded by the recorded private power. -/

noncomputable section
namespace Six.OutputSecond
open Letters Letters.Channel FrameLabel Frames Comparison PilotCharge
  MeasureTheory ProbabilityTheory OutputError.Pilot FineRotation
open scoped ENNReal

variable {n : ℕ} (y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference) (k : Constants)
    (s : Labels y k (design d w j y v))
    {i u : Row} (h : PilotCharge.Record y k (design d w j y v) s v i u)

local notation "F" => design d w j y v
local notation "B" => pairedPart d w j
local notation "A" => activePart y d w j v
local notation "J" => errorLetter y k F s
local notation "η" => hotJoint y k F s h
local notation "γ" => stdGaussian (Space (Fintype.card (parts d w j)))
local notation "L" => diag (restBasis d w j) (OutputError.sine d w j)

theorem paired_cost :
    (∫ z, ‖B (J z)‖^2 ∂η) ≤
      ∫ z, partEnergy y k F s (FrameCleanRef.shared d w j)ᶜ z ∂PilotCharge.law y k F := by
  have he := letter_lp y k F s h
  have hp := he.continuousLinearMap_comp (B).toContinuousLinearMap
  have ha := he.continuousLinearMap_comp (A).toContinuousLinearMap
  rw [← private_cost y y d w j v k s h]
  apply integral_mono hp.norm.integrable_sq ha.norm.integrable_sq
  intro z
  exact (paired_length d w j (J z)).trans_eq
    (congrArg (·^2) (activePart_norm y d w j v (J z)).symm)

theorem paired_zero :
    (∫ z, L (B z) ∂γ) = 0 := by
  let R := (L).comp (B).toContinuousLinearMap
  have hi : Integrable id γ := IsGaussian.integrable_id
  change (∫ z, R (id z) ∂γ) = 0
  rw [R.integral_comp_comm hi]
  simp only [id_eq,integral_id_stdGaussian,map_zero]

end Six.OutputSecond
