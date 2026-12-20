import Six.OutputErrorTrial
import Six.OutputErrorPilot

/-! # The unperturbed precision interval on the original trials

Marginalizing the posterior symbol gives the posterior of the tag.
Thus both endpoint informations use exactly the same noisy pilot
and the same class mean as the predictor.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real PilotCharge
  Comparison FineRotation
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)

local notation "μ" => trials x k F s h (1-k.θ)
local notation "Y" => terminal x k F
local notation "T" => retained x F
local notation "X" => tagMean x k F s
local notation "K" => terminalPrior x k F s h (1-k.θ)

theorem clean_information (w : ℝ) :
    pilotInfo x k F s h w = disclosureInfo μ F.basis Y (Prod.fst ∘ T) X w := by
  let : Nonempty (Fin F.count) := Six.Label.nonempty_of_law (prior x k F 0)
  have he := condDistrib_comp («μ» := μ) (terminal_meas x k F).aemeasurable
    (retained_meas x F).aemeasurable measurable_fst
  refine integral_congr_ae ?_
  filter_upwards [he] with z hz
  change reading F.basis ((K) z).fst X w = reading F.basis
    (condDistrib (Prod.fst ∘ T) Y μ z) X w
  rw [hz,Kernel.map_apply _ measurable_fst]
  rfl

end Six.OutputError.Pilot
