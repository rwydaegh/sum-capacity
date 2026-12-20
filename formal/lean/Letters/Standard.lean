import Letters.GaussianList
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Identify the Gaussian list density with Mathlib's standard Gaussian law.
The Fourier integral determines the characteristic function up to a constant.
At zero, normalization of the list density fixes that constant. -/

noncomputable section
namespace Letters.GaussianList
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem charFun_gaussian {u : ℝ} (hu : 0 < u) (t : E) :
    charFun (gaussian E u) t = Complex.exp (-(u : ℂ) * ‖t‖ ^ 2 / 2) := by
  let b : ℂ := ↑((2 * u)⁻¹ : ℝ)
  let c : ℂ := ((Real.pi : ℂ) / b) ^ (Module.finrank ℝ E / 2 : ℂ) / mass E u
  have hb : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  have h (w : E) :
      charFun (gaussian E u) w = c * Complex.exp (-(u : ℂ) * ‖w‖ ^ 2 / 2) := by
    rw [charFun_apply, gaussian, Empirical.output, integral_withDensity_eq_integral_toReal_smul
      (continuous_pdf u).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have he (v : E) : pdf u v • Complex.exp (⟪v, w⟫ * Complex.I) =
        Complex.exp (-b * ‖v‖ ^ 2 + Complex.I * ⟪w, v⟫) / mass E u := by
      rw [Complex.real_smul, pdf, Complex.ofReal_div, Complex.ofReal_exp,
        div_mul_eq_mul_div, ← Complex.exp_add, real_inner_comm v w]
      congr 2
      unfold b
      push_cast
      ring
    simp only [ENNReal.toReal_ofReal (pdf_pos hu _).le, he]
    unfold c
    rw [integral_div, GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb Complex.I w,
      Complex.I_sq, div_mul_eq_mul_div]
    have he' : -1 * (‖w‖ : ℂ) ^ 2 / (4 * b) = -(u : ℂ) * ‖w‖ ^ 2 / 2 := by
      unfold b
      push_cast
      have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      field_simp
      ring
    rw [he']
  let : IsProbabilityMeasure (gaussian E u) := gaussian_probability hu
  have hc : c = 1 := by simpa [charFun_zero] using (h 0).symm
  rw [h, hc, one_mul]

variable (E)

theorem gaussian_eq_map {u : ℝ} (hu : 0 < u) :
    gaussian E u = (stdGaussian E).map (Real.sqrt u • ·) := by
  let : IsProbabilityMeasure (gaussian E u) := gaussian_probability hu
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_gaussian hu, charFun_map_smul, charFun_stdGaussian, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Complex.ofReal_mul,
    mul_pow, ← Complex.ofReal_pow (Real.sqrt u), Real.sq_sqrt hu.le, neg_mul]

theorem gaussian_one : gaussian E 1 = stdGaussian E := by
  simpa using gaussian_eq_map E one_pos

end Letters.GaussianList
