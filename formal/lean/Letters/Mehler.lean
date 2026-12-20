import Letters.Standard

/-! The density of a correlated pair of Gaussian vectors with respect to the
product of its marginals. -/

noncomputable section
namespace Letters.Mehler
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mehler's kernel relative to standard Gaussian measure. -/
def K (t : ℝ) (x y : E) : ℝ :=
  ((Real.sqrt (1 - t ^ 2)) ^ Module.finrank ℝ E)⁻¹ *
    Real.exp ((2 * t * ⟪x, y⟫ - t ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) / (2 * (1 - t ^ 2)))

theorem K_pos {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (x y : E) : 0 < K t x y := by
  have : 0 < 1 - t ^ 2 := by nlinarith
  unfold K
  positivity

theorem K_symm (t : ℝ) (x y : E) : K t x y = K t y x := by
  rw [K, K, real_inner_comm x y, add_comm (‖x‖ ^ 2)]

theorem continuous_K (t : ℝ) : Continuous (fun p : E × E => K t p.1 p.2) := by
  unfold K
  fun_prop

open GaussianList

private theorem scale_mass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℝ} (hu : 0 < u) :
    mass E u = mass E 1 * Real.sqrt u ^ Module.finrank ℝ E := by
  have h : Real.sqrt u ^ Module.finrank ℝ E =
      u ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    congr 1
    ring
  rw [h, mass, mass, ← Real.mul_rpow (by positivity) hu.le, mul_one]

/-- At fixed first coordinate, the kernel changes the standard density
into that of the shifted Gaussian of variance `1 - t²`. -/
theorem pdf_mul_K {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (x y : E) :
    pdf 1 y * K t x y = pdf (1 - t ^ 2) (y - t • x) := by
  have hu : 0 < 1 - t ^ 2 := by nlinarith
  have h : -‖y‖ ^ 2 / (2 * 1) +
      (2 * t * ⟪x, y⟫ - t ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) / (2 * (1 - t ^ 2)) =
      -‖y - t • x‖ ^ 2 / (2 * (1 - t ^ 2)) := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm y x, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    ring
  rw [GaussianList.pdf, K, GaussianList.pdf, ← h, Real.exp_add, scale_mass E hu]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {t : ℝ}

theorem lintegral_fixed (ht : 0 < t) (ht1 : t < 1) (x : E) {f : E → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, f (t • x + Real.sqrt (1 - t ^ 2) • z) ∂stdGaussian E) =
      ∫⁻ y, ENNReal.ofReal (K t x y) * f y ∂stdGaussian E := by
  have hu : 0 < 1 - t ^ 2 := by nlinarith
  have ha : Measurable (fun z : E => f (t • x + z)) :=
    hf.comp (measurable_const.add measurable_id)
  have hk : Measurable (fun y : E => ENNReal.ofReal (K t x y)) :=
    ((continuous_K t).measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hfk : Measurable (fun y => ENNReal.ofReal (K t x y) * f y) := hk.mul hf
  have hb : Measurable (fun z : E => Real.sqrt (1 - t ^ 2) • z) := by fun_prop
  rw [← lintegral_map ha hb, ← gaussian_eq_map E hu, ← gaussian_one E, gaussian,
    gaussian, Empirical.output, Empirical.output,
    lintegral_withDensity_eq_lintegral_mul _ (continuous_pdf _).measurable.ennreal_ofReal ha,
    lintegral_withDensity_eq_lintegral_mul _ (continuous_pdf _).measurable.ennreal_ofReal
      hfk]
  simp only [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (pdf_pos one_pos _).le,
    pdf_mul_K ht ht1]
  simpa only [add_sub_cancel_left] using
    (lintegral_add_left_eq_self (μ := (volume : Measure E))
      (fun y => ENNReal.ofReal (pdf (1 - t ^ 2) (y - t • x)) * f y) (t • x))

/-- The joint law of a Gaussian input and its noisy copy. -/
theorem law (ht : 0 < t) (ht1 : t < 1) :
    MeasurePreserving (fun p : E × E => (p.1, t • p.1 + Real.sqrt (1 - t ^ 2) • p.2))
      ((stdGaussian E).prod (stdGaussian E))
      (((stdGaussian E).prod (stdGaussian E)).withDensity
        (fun p => ENNReal.ofReal (K t p.1 p.2))) := by
  have hm : Measurable (fun p : E × E => (p.1, t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)) :=
    by fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  have hf : Measurable (s.indicator (1 : E × E → ℝ≥0∞)) := measurable_one.indicator hs
  have hk := (continuous_K (E := E) t).measurable.ennreal_ofReal
  have hfm : Measurable (fun p : E × E =>
      (s.indicator 1 (p.1, t • p.1 + Real.sqrt (1 - t ^ 2) • p.2) : ℝ≥0∞)) := hf.comp hm
  rw [lintegral_map hf hm, lintegral_prod _ hfm.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hk hf, lintegral_prod _ (hk.mul hf).aemeasurable]
  refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
  exact lintegral_fixed ht ht1 x (hf.comp (measurable_const.prodMk measurable_id))

theorem integral_eq_ae (ht : 0 < t) (ht1 : t < 1) {f : E × E → ℝ}
    (hf : AEStronglyMeasurable f ((stdGaussian E).prod (stdGaussian E))) :
    (∫ p, f (p.1, t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)
      ∂(stdGaussian E).prod (stdGaussian E)) =
      ∫ p, K t p.1 p.2 * f p ∂(stdGaussian E).prod (stdGaussian E) := by
  have h := law (E := E) ht ht1
  have hm := hf.mono_ac (withDensity_absolutelyContinuous _
    (fun p => ENNReal.ofReal (K t p.1 p.2)))
  rw [← h.map_eq] at hm
  rw [← integral_map h.measurable.aemeasurable hm, h.map_eq,
    integral_withDensity_eq_integral_toReal_smul (continuous_K t).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (K_pos ht ht1 _ _).le, smul_eq_mul]

theorem integral_eq (ht : 0 < t) (ht1 : t < 1) {f : E × E → ℝ} (hf : Measurable f) :
    (∫ p, f (p.1, t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)
      ∂(stdGaussian E).prod (stdGaussian E)) =
      ∫ p, K t p.1 p.2 * f p ∂(stdGaussian E).prod (stdGaussian E) :=
  integral_eq_ae ht ht1 hf.aestronglyMeasurable

end Letters.Mehler
