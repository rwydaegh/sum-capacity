import Six.Basic
import Six.KLMoment
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Probability.CDF
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # The Jacobian of an increasing transport from a standard Gaussian

The distribution functions agree along a monotone transport to an atomless
law. We differentiate this equality almost everywhere. Absolute continuity
of the target permits us to evaluate the target derivative at the image
of a Gaussian point. No smoothness of the density is needed.
-/

noncomputable section
namespace Six.Talagrand

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

local notation "γ" => gaussianReal 0 1

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}

theorem cdf_transport (hf : Monotone f) (hp : MeasurePreserving f γ μ)
    (hac : μ ≪ γ) : cdf μ ∘ f = cdf γ := by
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have : NullSingletonClass μ := ⟨fun x => hac (measure_singleton x)⟩
  funext x
  simp only [Function.comp_apply, cdf_eq_real, measureReal_def]
  congr 1
  apply le_antisymm
  · rw [← measure_congr Iio_ae_eq_Iic, ← hp.measure_preimage measurableSet_Iio.nullMeasurableSet]
    exact measure_mono fun y hy => le_of_not_gt fun h => (not_lt_of_ge (hf h.le)) hy
  · rw [← hp.measure_preimage measurableSet_Iic.nullMeasurableSet]
    exact measure_mono fun _ hy => hf hy

private theorem ae_cdf_derivative (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∀ᵐ x, HasDerivAt (cdf ν) (ν.rnDeriv volume x).toReal x := by
  simpa only [measure_cdf] using (cdf ν).ae_hasDerivAt

theorem ae_jacobian (hf : Monotone f) (hp : MeasurePreserving f γ μ) (hac : μ ≪ γ) :
    ∀ᵐ x ∂γ, (μ.rnDeriv γ (f x)).toReal * gaussianPDFReal 0 1 (f x) * deriv f x =
      gaussianPDFReal 0 1 x := by
  have hg : γ ≪ volume := gaussianReal_absolutelyContinuous _ one_ne_zero
  have ha := hac.trans hg
  have htarget : ∀ᵐ y ∂μ, HasDerivAt (cdf μ)
      ((μ.rnDeriv γ y).toReal * gaussianPDFReal 0 1 y) y := by
    filter_upwards [ha (ae_cdf_derivative μ),
      ha (Measure.rnDeriv_mul_rnDeriv (κ := volume) hac), ha (rnDeriv_gaussianReal 0 1)]
      with y h1 h2 h3
    rw [← h2, Pi.mul_apply, h3, ENNReal.toReal_mul, toReal_gaussianPDF] at h1
    exact h1
  filter_upwards [hp.quasiMeasurePreserving.ae htarget, hg (ae_cdf_derivative γ),
    hg (rnDeriv_gaussianReal 0 1), hg hf.ae_differentiableAt] with x h1 h2 h3 h4
  have h := h1.comp x h4.hasDerivAt
  rw [cdf_transport hf hp hac] at h
  rw [h3, toReal_gaussianPDF] at h2
  exact h.unique h2

private theorem std_log_density (x : ℝ) :
    Real.log (gaussianPDFReal 0 1 x) =
      Real.log (Real.sqrt (2 * Real.pi))⁻¹ - x^2 / 2 := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Exact change of variables, before estimating the logarithm of the derivative. -/
theorem ae_log_jacobian (hf : Monotone f) (hp : MeasurePreserving f γ μ) (hac : μ ≪ γ) :
    ∀ᵐ x ∂γ, 0 < deriv f x ∧
      2 * llr μ γ (f x) = (f x)^2 - x^2 - 2 * Real.log (deriv f x) := by
  filter_upwards [ae_jacobian hf hp hac] with x hx
  have hn := ne_of_eq_of_ne hx (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  obtain ⟨hl, hd⟩ := mul_ne_zero_iff.mp hn
  refine ⟨lt_of_le_of_ne hf.deriv_nonneg (Ne.symm hd), ?_⟩
  have hh := congrArg Real.log hx
  rw [Real.log_mul hl hd, Real.log_mul (mul_ne_zero_iff.mp hl).1 (mul_ne_zero_iff.mp hl).2,
    std_log_density, std_log_density] at hh
  unfold llr
  linarith

theorem ae_cost_le (hf : Monotone f) (hp : MeasurePreserving f γ μ) (hac : μ ≪ γ) :
    ∀ᵐ x ∂γ, (f x - x)^2 ≤
      2 * (llr μ γ (f x) + deriv f x - x * f x + x^2 - 1) := by
  filter_upwards [ae_log_jacobian hf hp hac] with x hx
  linarith [hx.2, Real.log_le_sub_one_of_pos hx.1]

theorem cost_integrable (hp : MeasurePreserving f γ μ) (hk : klDiv μ γ ≠ ∞) :
    Integrable (fun x => (f x - x)^2) γ := by
  have hf₂ := (memLp_two_iff_integrable_sq hp.measurable.aestronglyMeasurable).mpr
    (hp.integrable_comp_of_integrable (KLMoment.integrable_sq hk))
  have hg₂ : MemLp id 2 γ := memLp_id_gaussianReal' _ (by norm_num)
  exact (hf₂.sub hg₂).integrable_sq

private theorem integral_gaussian_sq : (∫ x, x^2 ∂γ) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using h

/-- The extra term is nonpositive by Gaussian integration by parts.
This form isolates the step where singular increases of the transport
can make the inequality strict. -/
theorem integral_cost_le (hf : Monotone f) (hp : MeasurePreserving f γ μ)
    (hk : klDiv μ γ ≠ ∞) (hd : Integrable (deriv f) γ) :
    (∫ x, (f x - x)^2 ∂γ) ≤ 2 * ((klDiv μ γ).toReal +
      (∫ x, deriv f x ∂γ) - ∫ x, x * f x ∂γ) := by
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp hk
  have hl : Integrable (fun x => llr μ γ (f x)) γ := hp.integrable_comp_of_integrable hi
  have hlog : (∫ x, llr μ γ (f x) ∂γ) = (klDiv μ γ).toReal := by
    rw [toReal_klDiv_of_measure_eq hac (by simp)]
    have hm : AEStronglyMeasurable (llr μ γ) ((γ).map f) := by rw [hp.map_eq]; exact hi.1
    rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]
  have hf₂ := (memLp_two_iff_integrable_sq hp.measurable.aestronglyMeasurable).mpr
    (hp.integrable_comp_of_integrable (KLMoment.integrable_sq hk))
  have hg₂ : MemLp id 2 γ := memLp_id_gaussianReal' _ (by norm_num)
  have hc : Integrable (fun x => x * f x) γ := hg₂.integrable_mul hf₂
  have hs : Integrable (fun x : ℝ => x^2) γ := hg₂.integrable_sq
  have hld : Integrable (fun x => llr μ γ (f x) + deriv f x) γ := hl.add hd
  have hldc : Integrable (fun x => llr μ γ (f x) + deriv f x - x * f x) γ := hld.sub hc
  have hldcs : Integrable (fun x => llr μ γ (f x) + deriv f x - x * f x + x^2) γ := hldc.add hs
  have h₁ : Integrable (fun _ : ℝ => (1 : ℝ)) γ := integrable_const _
  have hb : (∫ x, (f x - x)^2 ∂γ) ≤
      ∫ x, 2 * (llr μ γ (f x) + deriv f x - x * f x + x^2 - 1) ∂γ :=
    integral_mono_ae (cost_integrable hp hk) ((hldcs.sub h₁).const_mul _) (ae_cost_le hf hp hac)
  rw [integral_const_mul, integral_sub hldcs h₁, integral_add hldc hs, integral_sub hld hc,
    integral_add hl hd, hlog, integral_gaussian_sq, integral_const, probReal_univ, one_smul,
    add_sub_cancel_right] at hb
  exact hb

end Six.Talagrand
