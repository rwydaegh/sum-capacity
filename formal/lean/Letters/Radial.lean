import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! A lower tail estimate for the length of the chosen Gaussian list entry. -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace Letters.Radial

private theorem density_ratio {c : ℝ} (hc : 0 < c) :
    (∫ x : ℝ, exp ((log c - (c - 1) * x ^ 2) / 2) ∂gaussianReal 0 1) = 1 := by
  let v : ℝ≥0 := ⟨c⁻¹, by positivity⟩
  have hv : v ≠ 0 := ne_of_gt (show 0 < v from inv_pos.mpr hc)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine Eq.trans ?_ (integral_gaussianPDFReal_eq_one 0 hv)
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one,
    show (v : ℝ) = c⁻¹ from rfl]
  rw [show (log c - (c - 1) * x ^ 2) / 2 = log (√c) + (-(c - 1) * x ^ 2 / 2) by
        rw [log_sqrt hc.le]; ring,
    exp_add, exp_log (by positivity), ← div_eq_mul_inv (2 * π), sqrt_div (by positivity)]
  rw [mul_mul_mul_comm, ← exp_add]
  congr 1
  · rw [inv_div, div_eq_mul_inv, mul_comm]
  · congr 1
    field_simp
    ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The likelihood ratio for changing the Gaussian precision from one to c has mean one. -/
theorem normalized {c : ℝ} (hc : 0 < c) :
    (∫ v : E, exp ((Module.finrank ℝ E * log c - (c - 1) * ‖v‖ ^ 2) / 2)
      ∂stdGaussian E) = 1 := by
  rw [stdGaussian, integral_map (Measurable.aemeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (by fun_prop))]
  let f (_ : Fin (Module.finrank ℝ E)) (x : ℝ) := exp ((log c - (c - 1) * x ^ 2) / 2)
  have he (x : Fin (Module.finrank ℝ E) → ℝ) :
      ‖∑ i, x i • stdOrthonormalBasis ℝ E i‖ ^ 2 = ∑ i, (x i) ^ 2 := by
    rw [← (stdOrthonormalBasis ℝ E).equiv_apply_euclideanSpace (WithLp.toLp 2 x),
      LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]
  calc
    _ = ∫ x, ∏ i, f i (x i) ∂Measure.pi (fun _ ↦ gaussianReal 0 1) := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [he, f, ← exp_sum, ← Finset.sum_div, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
    _ = 1 := by
        rw [integral_fintype_prod_eq_prod f]
        simp only [f, density_ratio hc, Finset.prod_const_one]

private theorem exponent_bound {s n r : ℝ} (hs : 0 < s) (hr : 0 ≤ r)
    (h : s * r < s * √n - 1) (hn : 0 ≤ n) :
    let c := s * √n / (s * √n - 1)
    1 / (2 * s ^ 2) ≤ (n * log c - (c - 1) * r ^ 2) / 2 := by
  let d := s * √n
  have hd : 0 < d - 1 := (mul_nonneg hs.le hr).trans_lt h
  have hd' : 0 < d := by linarith
  have hc : 0 < d / (d - 1) := by positivity
  have hl := one_sub_inv_le_log_of_pos hc
  change 1 / (2 * s ^ 2) ≤ (n * log (d / (d - 1)) - (d / (d - 1) - 1) * r ^ 2) / 2
  have h1 : d / (d - 1) - 1 = (d - 1)⁻¹ := by field_simp; ring
  have h2 : 1 - (d / (d - 1))⁻¹ = d⁻¹ := by rw [inv_div]; field_simp; ring
  rw [h2] at hl
  rw [h1]
  have h3 : d ^ 2 = s ^ 2 * n := by unfold d; rw [mul_pow, sq_sqrt hn]
  have h4 : r ^ 2 ≤ ((d - 1) / s) ^ 2 := by
    apply pow_le_pow_left₀ hr _ 2
    rw [le_div_iff₀ hs, mul_comm]
    exact h.le
  calc
    _ = (n * d⁻¹ - (d - 1)⁻¹ * ((d - 1) / s) ^ 2) / 2 := by
      field_simp
      nlinarith
    _ ≤ _ := by gcongr

/-- Probability of the chosen signal falling more than one below its nominal length. -/
theorem short_bound {s : ℝ} (hs : 0 < s) :
    (stdGaussian E).real {v | s * ‖v‖ < s * √(Module.finrank ℝ E) - 1} ≤ 2 * s ^ 2 := by
  let n : ℝ := Module.finrank ℝ E
  let d := s * √n
  by_cases hd : 0 < d - 1
  · let c := d / (d - 1)
    have hd' : 0 < d := by linarith
    have hc : 0 < c := div_pos hd' hd
    let f (v : E) := exp ((n * log c - (c - 1) * ‖v‖ ^ 2) / 2)
    have hmean : ∫ v, f v ∂stdGaussian E = 1 := normalized hc
    have hi : Integrable f (stdGaussian E) := by
      by_contra h
      rw [integral_undef h] at hmean
      exact zero_ne_one hmean
    have hm := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ (fun v => (exp_pos _).le)) hi (1 / (2 * s ^ 2))
    rw [hmean, one_div, inv_mul_le_iff₀ (by positivity), mul_one] at hm
    refine (measureReal_mono ?_).trans hm
    intro v hv
    have h := exponent_bound hs (norm_nonneg v) (n := n) hv (by unfold n; positivity)
    rw [one_div] at h
    exact h.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  · have he : {v : E | s * ‖v‖ < s * √(Module.finrank ℝ E) - 1} = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun v hv => hd ((mul_nonneg hs.le (norm_nonneg v)).trans_lt hv)
    rw [he, measureReal_empty]
    positivity

end Letters.Radial
