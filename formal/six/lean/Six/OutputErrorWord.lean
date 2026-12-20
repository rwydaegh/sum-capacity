import Six.OutputErrorTrial
import Six.OutputErrorPilot
import Six.MeanDegradeInfo

/-! # The disclosed predictor on the word and label experiment

Use the original pilot, tag and posterior symbol draw from the word
table. The additional noise affects only the selected high pilot
coordinates. A separate fresh Gaussian reads the label mean.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real PilotCharge
  Comparison FineRotation
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)
    (S : Finset (Fin F.dimK))

local notation "E" => Space F.dimK
local notation "A" => Space F.dimV
local notation "Y" => Trial x F × E
local notation "B" => EuclideanSpace.basisFun (Fin F.dimK) ℝ
local notation "X" => tagMean x k F s
local notation "ρ" => Measure.prod (trials x k F s h (1-k.θ)) (stdGaussian E)
local notation "γ" => stdGaussian A

def noisy (g : ℝ) (z : Y) :=
  terminal x k F z.1 + diag B (fun l => if l ∈ S then √(d g) else 0) z.2

def tag (z : Y) : Tag x F := (retained x F z.1).1

local notation "H" => noisy x k F S v.g
local notation "J" => tag x F
local notation "P" => condDistrib J H ρ

theorem noisy_meas (g : ℝ) : Measurable (noisy x k F S g) :=
  ((terminal_meas x k F).comp measurable_fst).add ((diag B _).measurable.comp measurable_snd)

theorem tag_meas : Measurable J := ((retained_meas x F).comp measurable_fst).fst

def information (w : ℝ) := disclosureInfo ρ F.basis H J X w

def predictor (ξ : ℝ) := estimate P X (√(1+ξ/4))⁻¹

def observation (g ξ : ℝ) := disclosed X (noisy x k F S g) J (√(1+ξ/4))⁻¹

theorem predictor_meas (ξ : ℝ) : Measurable (predictor x k F s h S ξ) :=
  estimate_meas P (tagMean_meas x k F s h) (√(1+ξ/4))⁻¹

include h in
theorem observation_meas (g ξ : ℝ) : Measurable (observation x k F s S g ξ) := by
  have hm := tagMean_meas x k F s h
  exact ((noisy_meas x k F S g).comp measurable_fst).prodMk
    ((((hm.comp (tag_meas x F)).comp measurable_fst).const_smul (√(1+ξ/4))⁻¹).add measurable_snd)

theorem predictor_lp (ξ : ℝ) :
    MemLp (predictor x k F s h S ξ ∘ observation x k F s S v.g ξ) 2 ((ρ).prod γ) :=
  disclosed_lp ρ (noisy_meas x k F S v.g) (tag_meas x F) (tagMean_meas x k F s h)
    (MeanDegrade.tagMean_bound x k F s) (√(1+ξ/4))⁻¹

def pilotRisk (ξ : ℝ) :=
  ∫ z, ‖X (J z.1) - predictor x k F s h S ξ (observation x k F s S v.g ξ z)‖^2 ∂(ρ).prod γ

theorem risk_gap {ξ : ℝ} (hξ : 0 < ξ) :
    gap ξ * pilotRisk x k F s h S ξ ≤
      information x k F s h S (1+ξ/4) - information x k F s h S (1+3*ξ/4) :=
  disclosed_gap ρ F.basis (noisy_meas x k F S v.g) (tag_meas x F)
    (tagMean_meas x k F s h) (MeanDegrade.tagMean_bound x k F s) hξ

theorem risk_bound {ξ K score : ℝ}
    (hg : 0 < v.g) (hθ : 0 < k.θ) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (hx : v.g*v.r ≤ ξ/8)
    (hJ : i.J = bU x k F s 1 - bU x k F s (1+ξ))
    (hD : i.D₁ = ∫ y, deviation x k F s 1 y ∂law x k F)
    (hres : i.D₁ ≤ k.res * Comparison.residual v i j)
    (hK : 0 ≤ K) (hscore : score ≤ K * M v i j)
    (hchange : information x k F s h S (1+ξ/4) - information x k F s h S (1+3*ξ/4) ≤
      pilotInfo x k F s h (1+ξ/4) - pilotInfo x k F s h (1+3*ξ/4) + d v.g * score) :
    pilotRisk x k F s h S ξ ≤ meanRate ξ k.res K * (1+d v.g) * M v i j :=
  mean_error x k F s h hg hθ hξ hξ' hx hJ hD hres hK hscore hchange (risk_gap x k F s h S hξ)

end Six.OutputError.Pilot
