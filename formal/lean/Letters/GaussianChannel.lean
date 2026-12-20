import Letters.Smoothed
import Letters.MarkFisher

/-! Exact smoothed entropies for isotropic Gaussian signals. A scaled
standard Gaussian also covers zero power. An independent label can specify
an arbitrary translation of the signal without changing the answer. -/

noncomputable section

namespace Letters.GaussianChannel

open MeasureTheory ProbabilityTheory GaussianList Smoothed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → E} {p : ℝ}

/-- The density of the noisy observation depends only on the signal law. -/
theorem density_map (μ : Measure Ω) (hX : Measurable X) :
    density (μ.map X) id = density μ X := by
  funext y
  have hm : Measurable (fun z : E => GaussianList.pdf 1 (y - id z)) :=
    (continuous_pdf 1).measurable.comp (measurable_const.sub measurable_id)
  unfold density
  rw [integral_map hX.aemeasurable hm.aestronglyMeasurable]
  rfl

/-- Adding standard Gaussian noise increases the variance by one. -/
theorem density_gaussian (hX : Measurable X) (hp : 0 ≤ p)
    (h : μ.map X = (stdGaussian E).map (fun z => Real.sqrt p • z)) :
    density μ X = GaussianList.pdf (1 + p) := by
  have hm : Measurable (fun z : E => Real.sqrt p • z) := measurable_id.const_smul _
  rw [← density_map μ hX, h, density_map _ hm]
  funext y
  have hu := unbiased (Real.sqrt p) y
  unfold ratio at hu
  rw [gaussian_one, integral_div, Real.sq_sqrt hp] at hu
  exact (div_eq_one_iff_eq (pdf_pos (by positivity : 0 < 1 + p) y).ne').mp hu

/-- Differential entropy of the centered Gaussian density, in nats. -/
theorem gaussian_entropy (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u : ℝ} (hu : 0 < u) :
    (∫ y : E, GaussianList.pdf u y * -Real.log (GaussianList.pdf u y)) =
      (Module.finrank ℝ E : ℝ) / 2 * (1 + Real.log (2 * Real.pi * u)) := by
  have hm : Measurable (fun z : E => Real.sqrt u • z) := measurable_id.const_smul _
  have hf : Measurable (fun y : E => -Real.log (GaussianList.pdf u y)) :=
    (continuous_pdf u).measurable.log.neg
  rw [← integral_gaussian hu (fun y : E => -Real.log (GaussianList.pdf u y)),
    gaussian_eq_map E hu, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  have he (z : E) : -Real.log (GaussianList.pdf u (Real.sqrt u • z)) =
      ‖z‖ ^ 2 / 2 + (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi * u) := by
    rw [GaussianList.pdf, Real.log_div (Real.exp_pos _).ne'
      (show mass E u ≠ 0 by unfold mass; positivity), Real.log_exp,
      mass, Real.log_rpow (by positivity), norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, Real.sq_sqrt hu.le]
    field_simp
    ring
  have hi : Integrable (fun z : E => ‖z‖ ^ 2) (stdGaussian E) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp IsGaussian.memLp_two_id
  simp_rw [he]
  rw [integral_add (hi.div_const 2) (integrable_const _), integral_div, MarkFisher.second,
    integral_const, probReal_univ, one_smul]
  ring

/-- The smoothed entropy, including the noise term. -/
theorem entropy_gaussian_explicit (hX : Measurable X) (hp : 0 ≤ p)
    (h : μ.map X = (stdGaussian E).map (fun z => Real.sqrt p • z)) :
    entropy μ X =
      (Module.finrank ℝ E : ℝ) / 2 * (1 + Real.log (2 * Real.pi * (1 + p))) := by
  unfold entropy
  rw [density_gaussian hX hp h]
  exact gaussian_entropy E (by positivity)

/-- The density-defined signal law requires positive variance. -/
theorem entropy_gaussianList (hX : Measurable X) (hp : 0 < p)
    (h : μ.map X = gaussian E p) :
    entropy μ X =
      (Module.finrank ℝ E : ℝ) / 2 * (1 + Real.log (2 * Real.pi * (1 + p))) :=
  entropy_gaussian_explicit hX hp.le (h.trans (gaussian_eq_map E hp))

/-- The gain in entropy over a silent input. -/
theorem entropy_gaussian (hX : Measurable X) (hp : 0 ≤ p)
    (h : μ.map X = (stdGaussian E).map (fun z => Real.sqrt p • z)) :
    entropy μ X = entropy (stdGaussian E) (fun _ => (0 : E)) +
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (1 + p) := by
  have hzero : (stdGaussian E).map (fun _ => (0 : E)) =
      (stdGaussian E).map (fun z => Real.sqrt 0 • z) := by simp
  rw [entropy_gaussian_explicit hX hp h,
    entropy_gaussian_explicit measurable_const le_rfl hzero, add_zero, mul_one,
    Real.log_mul (show 2 * Real.pi ≠ 0 by positivity) (show 1 + p ≠ 0 by positivity)]
  ring

variable [IsProbabilityMeasure μ] {W : Type*} [MeasurableSpace W] {L : Ω → W}

/-- The conditional signal law is constant for an independent label. -/
theorem entropyGiven_indep (hL : Measurable L) (hX : Measurable X) (hi : IndepFun X L μ) :
    entropyGiven μ L X = entropy μ X := by
  have : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have hk : condDistrib X L μ =ᵐ[μ.map L] Kernel.const W (μ.map X) := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hL hX
    rw [Measure.compProd_const]
    exact hi.symm.map_prod_eq_prod_map_map hL.aemeasurable hX.aemeasurable
  unfold entropyGiven conditional
  refine Eq.trans ?_ (show (∫ _w, entropy μ X ∂μ.map L) = entropy μ X by
    rw [integral_const, probReal_univ, one_smul])
  apply integral_congr_ae
  filter_upwards [hk] with w hw
  rw [hw, Kernel.const_apply]
  unfold entropy
  rw [density_map μ hX]

theorem entropyGiven_gaussian (hL : Measurable L) (hX : Measurable X)
    (hi : IndepFun X L μ) (hp : 0 ≤ p)
    (h : μ.map X = (stdGaussian E).map (fun z => Real.sqrt p • z)) :
    entropyGiven μ L X = entropy (stdGaussian E) (fun _ => (0 : E)) +
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (1 + p) := by
  rw [entropyGiven_indep hL hX hi, entropy_gaussian hX hp h]

/-- A known shift disappears even when the signal has zero power. -/
theorem entropyGiven_gaussian_add (hL : Measurable L) (hX : Measurable X)
    (hi : IndepFun X L μ) (hp : 0 ≤ p)
    (h : μ.map X = (stdGaussian E).map (fun z => Real.sqrt p • z))
    {f : W → E} (hf : Measurable f) :
    entropyGiven μ L (fun ω => X ω + f (L ω)) = entropy (stdGaussian E) (fun _ => (0 : E)) +
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (1 + p) := by
  rw [entropyGiven_translate hL hX hf, entropyGiven_gaussian hL hX hi hp h]

end Letters.GaussianChannel
