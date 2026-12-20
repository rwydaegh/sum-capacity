import Six.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-! Gaussian integration by parts for an increasing function. The derivative
only accounts for the absolutely continuous part of its increase. -/

noncomputable section
namespace Six.Stein
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology

private abbrev γ := gaussianReal 0 1
private abbrev φ := gaussianPDFReal 0 1

private theorem density_integrable {f : ℝ → ℝ} :
    Integrable f γ ↔ Integrable (fun x => φ x * f x) := by
  rw [γ, gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul, φ]

private theorem integrable_id : Integrable id γ :=
  (memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num)

private theorem negative_density_deriv (x : ℝ) :
    HasDerivAt (fun t => -φ t) (φ x * x) x := by
  simp only [φ, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  convert (((hasDerivAt_pow 2 x).neg.div_const 2).exp.const_mul (√(2*π))⁻¹).neg using 1
  norm_num
  ring

private theorem tail (x : ℝ) : (∫ t, (Ici x).indicator id t ∂γ) = φ x := by
  have ht : Tendsto (fun t => -φ t) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => -(t^2)/2) atTop atBot := by
      simpa only [neg_div, div_eq_mul_inv, mul_comm, neg_mul, mul_neg] using
        (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop_of_neg
          (by norm_num : -(2:ℝ)⁻¹ < 0)
    simpa only [φ, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Function.comp_def,
      mul_zero, neg_zero] using ((tendsto_exp_atBot.comp h).const_mul (√(2*π))⁻¹).neg
  have hi : Integrable (fun t => φ t * t) := density_integrable.mp integrable_id
  rw [γ, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, ← indicator_mul_right, id_eq]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  simpa only [sub_neg_eq_add, zero_add] using
    integral_Ioi_of_hasDerivAt_of_tendsto' (a := x) (fun t _ => negative_density_deriv t)
      hi.integrableOn ht

variable {T : ℝ → ℝ}

/-- Weight the derivative on the interval between zero and the sample. -/
private def weight (T : ℝ → ℝ) (p : ℝ × ℝ) :=
  p.1 * ((Ioc 0 p.1).indicator (deriv T) p.2 - (Ioc p.1 0).indicator (deriv T) p.2)

private theorem measurable_weight (T : ℝ → ℝ) : Measurable (weight T) := by
  unfold weight indicator
  have h₁ : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc 0 p.1} :=
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have h₂ : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc p.1 0} :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const (a := (0 : ℝ))))
  exact measurable_fst.mul ((Measurable.ite h₁ (by fun_prop) measurable_const).sub
    (Measurable.ite h₂ (by fun_prop) measurable_const))

private theorem weight_nonneg (hT : Monotone T) (t x : ℝ) : 0 ≤ weight T (t, x) := by
  have hd : 0 ≤ deriv T x := hT.deriv_nonneg
  simp only [weight, indicator, mem_Ioc]
  split_ifs with h₁ h₂
  · simp
  · rw [sub_zero]
    exact mul_nonneg (h₁.1.le.trans h₁.2) hd
  · rw [zero_sub]
    exact mul_nonneg_of_nonpos_of_nonpos (by grind) (neg_nonpos.mpr hd)
  · simp

private theorem weight_integrable (hT : Monotone T) (t : ℝ) :
    Integrable (fun x => weight T (t, x)) := by
  have hi := (hT.monotoneOn (uIcc 0 t)).intervalIntegrable_deriv
  exact ((hi.1.integrable_indicator measurableSet_Ioc).sub
    (hi.2.integrable_indicator measurableSet_Ioc)).const_mul t

private theorem weight_integral (hT : Monotone T) (t : ℝ) :
    (∫ x, weight T (t, x)) ≤ t * (T t - T 0) := by
  have hi := (hT.monotoneOn (uIcc 0 t)).intervalIntegrable_deriv
  have hb := (hT.monotoneOn (uIcc 0 t)).intervalIntegral_deriv_mem_uIcc
  unfold weight
  rw [integral_const_mul, integral_sub (hi.1.integrable_indicator measurableSet_Ioc)
    (hi.2.integrable_indicator measurableSet_Ioc), integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc]
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le (sub_nonneg.mpr (hT ht))] at hb
    exact mul_le_mul_of_nonneg_left hb.2 ht
  · rw [uIcc_of_ge (sub_nonpos.mpr (hT ht))] at hb
    exact mul_le_mul_of_nonpos_left hb.1 ht

private theorem weight_gaussian (T : ℝ → ℝ) (x : ℝ) :
    (∫ t, weight T (t, x) ∂γ) = φ x * deriv T x := by
  have he (t : ℝ) : weight T (t, x) =
      ((Ici x).indicator id t - t * (if x ≤ 0 then 1 else 0)) * deriv T x := by
    simp only [weight, indicator, mem_Ioc, mem_Ici, id_eq]
    split_ifs <;> first | ring1 | grind
  simp_rw [he]
  have hc : Integrable (fun t => t * (if x ≤ 0 then 1 else 0)) γ :=
    integrable_id.mul_const _
  rw [integral_mul_const, integral_sub (integrable_id.indicator measurableSet_Ici) hc,
    tail, integral_mul_const]
  simp [γ, integral_id_gaussianReal]

private theorem centered (hT : Monotone T) (hi : Integrable (fun x => (T x)^2) γ) :
    Integrable (fun t => t * (T t - T 0)) γ ∧
    (∫ t, t * (T t - T 0) ∂γ) = ∫ t, t * T t ∂γ := by
  have h₂ := (memLp_two_iff_integrable_sq hT.measurable.aestronglyMeasurable).mpr hi
  have hx : Integrable (fun t => t * T t) γ :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_mul h₂
  have hc : Integrable (fun t => t * T 0) γ := integrable_id.mul_const _
  simp_rw [mul_sub]
  refine ⟨hx.sub hc, ?_⟩
  rw [integral_sub hx hc, integral_mul_const]
  simp [γ, integral_id_gaussianReal]

private theorem weight_prod (hT : Monotone T) (hi : Integrable (fun x => (T x)^2) γ) :
    Integrable (weight T) (γ.prod volume) := by
  have hm : AEStronglyMeasurable (weight T) (γ.prod volume) :=
    (measurable_weight T).aestronglyMeasurable
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ (weight_integrable hT), ?_⟩
  refine (centered hT hi).1.mono' hm.norm.integral_prod_right' ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simpa only [Real.norm_of_nonneg (weight_nonneg hT t _)] using weight_integral hT t

/-- Gaussian integration by parts with the possible singular increase of
the monotone transport discarded. No smoothness of the transport is needed. -/
theorem bound (hT : Monotone T) (hi : Integrable (fun x => (T x)^2) (gaussianReal 0 1)) :
    Integrable (deriv T) (gaussianReal 0 1) ∧
    (∫ x, deriv T x ∂gaussianReal 0 1) ≤ ∫ x, x * T x ∂gaussianReal 0 1 := by
  have hp := weight_prod hT hi
  refine ⟨density_integrable.mpr ?_, ?_⟩
  · simpa only [weight_gaussian] using hp.integral_prod_right
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    calc
      _ = ∫ x, ∫ t, weight T (t, x) ∂γ := by simp only [weight_gaussian, smul_eq_mul, φ]
      _ = ∫ t, (∫ x, weight T (t, x)) ∂γ :=
        (integral_integral_swap (f := fun t x => weight T (t, x)) hp).symm
      _ ≤ ∫ t, t * (T t - T 0) ∂γ :=
        integral_mono hp.integral_prod_left (centered hT hi).1 (weight_integral hT)
      _ = _ := (centered hT hi).2

end Six.Stein
