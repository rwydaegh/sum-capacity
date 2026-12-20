import Six.MeanCovResidualPosterior
import Six.MeanCovResidualRows
import Six.DirectSimCentered
import Six.HighRestore

/-! The shared error in the original high reading is the image of the
posterior residual on the opposite direct frame. Its second moment in
each direction is bounded using the posterior covariance estimate. -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim HighShared Real
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment
local notation "m" => Fintype.card (parts d w (!j))

variable (ξ : T.disclosure.experiment.Ω → Space n) (a c : ℝ)

private theorem add_difference {h q : ℕ} (L : Space q →ₗ[ℝ] Space h) (s : ℝ)
    (x y : Space q) (a b : Space h) :
    a + b + s • L y = a + s • L x + b - s • L (x-y) := by
  rw [map_sub,smul_sub]
  abel

set_option maxHeartbeats 450000 in
theorem high_decomposition (ω : (e).Ω) :
    (T.originalPair ξ a c ω).2 =
      highSignal d w j a c (x.X ((e).msg ω)) +
        highSignal d w j a 0 (√k.θ • ξ ω) - warmNoise d w j c (T.directResidual ω) := by
  rw [HighShared.single d w j x v a c]
  simp only [originalPair,pilotWord,map_add]
  exact add_difference ((insertion d w (!j)).comp (restriction d w j)) c
    ((F).part (x.X ((e).msg ω))) (T.directMean ω)
    (highSignal d w j a 0 (x.X ((e).msg ω))) (highSignal d w j a 0 (√k.θ • ξ ω))

theorem shared_residual_lp :
    MemLp (fun ω => warmNoise d w j c (T.directResidual ω)) 2 (e).law :=
  ((T.residual_lp.continuousLinearMap_comp
    (restriction d w j).toContinuousLinearMap).continuousLinearMap_comp
      (insertion d w (!j)).toContinuousLinearMap).const_smul c

set_option maxHeartbeats 450000 in
theorem shared_residual_bound (ht : t.δ ≤ 1) (u : Space m) :
    (∫ ω, ⟪u,warmNoise d w j c (T.directResidual ω)⟫^2 ∂(e).law) ≤ c^2 * ‖u‖^2 := by
  let L : Space (F).dimV →L[ℝ] Space m :=
    (insertion d w (!j)).toContinuousLinearMap.comp (restriction d w j).toContinuousLinearMap
  have hh (z : Space (F).dimV) : ‖L z‖^2 ≤ ‖z‖^2 :=
    (HighShared.norm_sq d w (!j) (restriction d w j z)).trans_le (contract d w j z)
  have he := MeanCov.contract_direction L hh (T.direct_direction ht) u
  change (∫ ω, ⟪u,c • L (T.directResidual ω)⟫^2 ∂(e).law) ≤ _
  simp only [real_inner_smul_right,mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

end Six.FrameClean.Table
