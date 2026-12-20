import Six.OutputErrorFibers
import Six.OutputErrorObserved
import Six.OutputErrorExtra
import Six.OutputErrorHeat

/-! # The fresh mean reading after the private unit reading

The charge is evaluated under the terminal posterior law. Conditioning
on the private block as well as the pilot is essential here.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real PilotCharge
  Comparison Six.OutputError.Gaussian FineInformation
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)

local notation "A" => Space F.dimV
local notation "C" => Tag x F × Fin F.count
local notation "γ" => stdGaussian A
local notation "K" => terminalPrior x k F s h (1-k.θ)
local notation "ν" => terminalLaw x k F s h (1-k.θ)
local notation "μ" => Measure.prod (trials x k F s h (1-k.θ)) γ
local notation "Q" => noisyPrior x k F s h
local notation "L" => postKernel x k F s h
local notation "G" => tagMean x k F s
local notation "H" => entropy (Measure.dirac (0 : A)) id

def trialGain (w : ℝ) :=
  2 * (entropyGiven μ (privateReading x k F) (trialMean x k F s w) - H)

theorem gain_pointwise {w : ℝ} (hw : 0 < w) :
    ∀ᵐ y ∂ν, 2 * (entropyGiven (Q y) (OutputError.clean F.symbol) (scaledTag x k F s w) - H) ≤
      2 * (sideInfo x k F s h w y).toReal := by
  have hp : Measurable (fun a : Tag x F => ((s a.1).post a.2).prob) :=
    measurable_from_prod_countable_left fun l =>
      (measurable_pi_apply l).comp h.measurable_post
  filter_upwards [terminal_factor x k F s h (1-k.θ)] with y hy
  let R := (K y).fst
  let D := draw L R F.dimV
  let T (z : C × A) := z.1.1
  have hm : Measurable T := measurable_fst.fst
  have hg := tagMean_meas x k F s h
  have hi : MemLp (G ∘ T) 2 D :=
    MemLp.of_bound (hg.comp hm).aestronglyMeasurable ‖F.symbol‖
      (ae_of_all _ fun z => MeanDegrade.tagMean_bound x k F s (T z))
  have hf := (info_cost F.symbol (tagPosterior x k F s) L R hp (postKernel_eq x k F s h)
    (Classical.choice (inferInstance : Nonempty (Estimator F.dimV))) hw).1
  have he : Q y = D := by
    rw [noisy_prior_apply]
    exact congrArg (fun m => m.prod γ) hy
  simp only [he]
  exact fresh_bound D (clean_meas F.symbol) hm hg hi hw hf

theorem gain_bound {ξ w : ℝ} (hθ : 0 < k.θ) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (hx : v.g*v.r ≤ 1) (hw : 0 < w) : trialGain x k F s h w ≤ addedCost x k F s h w := by
  obtain ⟨hi,he⟩ := average_given ν Q (clean_meas F.symbol) (scaled_meas x k F s h w)
    (scaled_lp x k F s h w)
  have hj : Integrable (fun y => 2 * (sideInfo x k F s h w y).toReal) ν := by
    have hu := (side_int x k F s h hθ hξ hξ' hx hw).div_const w
    exact hu.congr (ae_of_all _ fun y => by dsimp; field_simp)
  have hh := integral_mono_ae ((hi.sub' (integrable_const H)).const_mul 2) hj
    (gain_pointwise x k F s h hw)
  rw [integral_const_mul,integral_sub hi (integrable_const H),he,integral_const,probReal_univ,
    one_smul,← split_entropy x k F s h w] at hh
  exact hh

end Six.OutputError.Pilot
