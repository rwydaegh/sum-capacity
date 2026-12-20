import Six.HeatBlocks
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The diagonal Gaussian reference in an arbitrary orthonormal basis.
We compute its density, then evaluate the divergence of a noisy word
in standard noise coordinates. -/

noncomputable section

namespace Six.HeatBlocks

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Entropy
open Finset Real FineRotation FineDiagonal
open scoped ENNReal RealInnerProductSpace

variable {ι κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (B : κ → ℝ)

def rootMap := FineRotation.diag e (fun i => √(B i))

def inverseRoot := FineRotation.diag e (fun i => (√(B i))⁻¹)

theorem inv_rootMap (hB : ∀ i, 0 < B i) (x : E) :
    inverseRoot e B (rootMap e B x) = x := by
  apply e.repr.injective
  ext i
  simp only [OrthonormalBasis.repr_apply_apply, inverseRoot, rootMap, diag_inner,
    inv_mul_cancel_left₀ (sqrt_pos.mpr (hB i)).ne']

theorem rootMap_inv (hB : ∀ i, 0 < B i) (x : E) :
    rootMap e B (inverseRoot e B x) = x := by
  apply e.repr.injective
  ext i
  simp only [OrthonormalBasis.repr_apply_apply, inverseRoot, rootMap, diag_inner,
    mul_inv_cancel_left₀ (sqrt_pos.mpr (hB i)).ne']

private theorem det_rootMap : LinearMap.det (rootMap e B).toLinearMap = ∏ i, √(B i) := by
  classical
  have he : LinearMap.toMatrix e.toBasis e.toBasis (rootMap e B).toLinearMap =
      Matrix.diagonal (fun i => √(B i)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, e.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    change ⟪e i, FineRotation.diag e (fun i => √(B i)) (e j)⟫ = _
    rw [diag_inner, e.inner_eq_ite]
    by_cases h : i = j <;> simp [h]
  rw [← LinearMap.det_toMatrix e.toBasis, he, Matrix.det_diagonal]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

def gaussian : Measure E := (γ).map (rootMap e B)

instance gaussian_probability : IsProbabilityMeasure (gaussian e B) :=
  (Measure.isProbabilityMeasure_map_iff (rootMap e B).continuous.aemeasurable).mpr inferInstance

def gaussianPdf (y : E) := (∏ i, √(B i))⁻¹ * GaussianList.pdf 1 (inverseRoot e B y)

private theorem det_pos (hB : ∀ i, 0 < B i) : 0 < ∏ i, √(B i) :=
  prod_pos fun i _ => sqrt_pos.mpr (hB i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem density_pos (hB : ∀ i, 0 < B i) (y : E) : 0 < gaussianPdf e B y :=
  mul_pos (inv_pos.mpr (det_pos B hB)) (GaussianList.pdf_pos one_pos _)

theorem gaussian_density (hB : ∀ i, 0 < B i) :
    gaussian e B = volume.withDensity (fun y => ENNReal.ofReal (gaussianPdf e B y)) := by
  let f (y : E) := ENNReal.ofReal (GaussianList.pdf 1 (inverseRoot e B y))
  have hm : Measurable f :=
    ((GaussianList.continuous_pdf 1).comp (inverseRoot e B).continuous).measurable.ennreal_ofReal
  have hd : (volume : Measure E).map (rootMap e B) =
      ENNReal.ofReal ((∏ i, √(B i))⁻¹) • volume := by
    have hu := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (f := (rootMap e B).toLinearMap) ((det_rootMap e B).trans_gt (det_pos B hB)).ne'
    rw [det_rootMap, abs_of_pos (inv_pos.mpr (det_pos B hB))] at hu
    exact hu
  have hg : gaussian e B = ((volume : Measure E).map (rootMap e B)).withDensity f := by
    ext s hs
    have h := (rootMap e B).continuous.measurable
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_map (hm.indicator hs) h,
      gaussian, Measure.map_apply h hs, ← GaussianList.gaussian_one, GaussianList.gaussian,
      Empirical.output, withDensity_apply _ (hs.preimage h), ← lintegral_indicator (hs.preimage h)]
    apply lintegral_congr
    intro x
    simp [f, Set.indicator, inv_rootMap e B hB]
    rfl
  rw [hg, hd, withDensity_smul_measure, ← withDensity_smul _ hm]
  congr 1
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, gaussianPdf, f,
    ENNReal.ofReal_mul (inv_pos.mpr (det_pos B hB)).le]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem gaussian_loss (hB : ∀ i, 0 < B i) (y : E) :
    -log (gaussianPdf e B y) = ((Module.finrank ℝ E : ℝ) * log (2 * π) +
      ∑ i, (log (B i) + ⟪e i, y⟫^2 / B i)) / 2 := by
  have he : ‖inverseRoot e B y‖ ^ 2 = ∑ i, ⟪e i, y⟫^2 / B i := by
    rw [← e.sum_sq_inner_right]
    refine sum_congr rfl fun i _ => ?_
    rw [inverseRoot, diag_inner, mul_pow, inv_pow, sq_sqrt (hB i).le, div_eq_inv_mul]
  have hl : log (∏ i, √(B i)) = ∑ i, log (B i)/2 := by
    rw [log_prod (fun i _ => (sqrt_pos.mpr (hB i)).ne')]
    exact sum_congr rfl fun i _ => log_sqrt (hB i).le
  rw [gaussianPdf, log_mul (inv_pos.mpr (det_pos B hB)).ne' (GaussianList.pdf_pos one_pos _).ne',
    log_inv, hl, GaussianList.pdf, log_div (exp_pos _).ne'
      (by unfold GaussianList.mass; positivity), log_exp, GaussianList.mass, mul_one,
    log_rpow (by positivity), he, sum_add_distrib, ← sum_div]
  simp only [mul_one]
  ring

section Letters

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : Law α) (x : α → E) (Q S : κ → ℝ)

private def unitLaw : Measure E := (q.dist.prod γ).map fun w => x w.1 + w.2

private theorem unit_meas : Measurable (fun w : α × E => x w.1 + w.2) :=
  ((measurable_of_finite x).comp measurable_fst).add measurable_snd

private instance unit_prob : IsProbabilityMeasure (unitLaw q x) :=
  (Measure.isProbabilityMeasure_map_iff (unit_meas x).aemeasurable).mpr inferInstance

private theorem unit_density :
    unitLaw q x = volume.withDensity (fun y => ENNReal.ofReal (pdf q x y)) := by
  have he : Smoothed.density q.dist x = pdf q x := by
    funext y
    change _ = ∑ i, atom q x i y
    simp only [GaussianBlock.atom_eq, Smoothed.density, Law.integral_dist, smul_eq_mul]
  rw [unitLaw, Smoothed.observation_law (measurable_of_finite x), he]

private theorem unit_axis (k : κ) :
    Integrable (fun y => ⟪e k, y⟫ ^ 2) (unitLaw q x) ∧
    (∫ y, ⟪e k, y⟫ ^ 2 ∂unitLaw q x) = energy e q x k + 1 := by
  have hm : Measurable (fun y : E => ⟪e k, y⟫ ^ 2) := by fun_prop
  have hi : Integrable (fun w => ⟪e k, x w.1 + w.2⟫ ^ 2) (q.dist.prod γ) := by
    have hu := hm.comp (unit_meas x)
    refine (integrable_prod_iff hu.aestronglyMeasurable).mpr ⟨?_, Integrable.of_finite⟩
    filter_upwards with i
    exact (((memLp_const (x i)).add (IsGaussian.memLp_two_id (μ := γ))).const_inner
      (𝕜 := ℝ) (e k)).integrable_sq
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable (unit_meas x).aemeasurable).mpr hi, ?_⟩
  rw [unitLaw, integral_map (unit_meas x).aemeasurable hm.aestronglyMeasurable,
    integral_prod _ hi, Law.integral_dist]
  exact observation_second e q x k

private theorem unit_cross (hB : ∀ i, 0 < B i) :
    Integrable (fun y => -log (gaussianPdf e B y)) (unitLaw q x) ∧
    (∫ y, -log (gaussianPdf e B y) ∂unitLaw q x) =
      ((Module.finrank ℝ E : ℝ)*log (2 * π) +
        ∑ i, (log (B i) + (energy e q x i + 1) / B i)) / 2 := by
  have hi (i : κ) : Integrable (fun y => log (B i) + ⟪e i, y⟫ ^ 2 / B i) (unitLaw q x) :=
    (integrable_const _).add ((unit_axis e q x i).1.div_const _)
  have he := integrable_finsetSum univ (fun i _ => hi i)
  simp_rw [gaussian_loss e B hB]
  refine ⟨((integrable_const _).add he).div_const _, ?_⟩
  rw [integral_div, integral_add (integrable_const _) he, integral_finsetSum _ (fun i _ => hi i),
    integral_const, probReal_univ, one_smul]
  simp_rw [integral_add (integrable_const _) ((unit_axis e q x _).1.div_const _),
    integral_div, (unit_axis e q x _).2, integral_const, probReal_univ, one_smul]

private theorem unit_kl (hB : ∀ i, 0 < B i) :
    klDiv (unitLaw q x) (gaussian e B) =
      ENNReal.ofReal (((Module.finrank ℝ E : ℝ)*log (2 * π) +
        ∑ i, (log (B i) + (energy e q x i + 1) / B i)) / 2 - entropy q x) := by
  let μ := unitLaw q x
  have hμ : μ = volume.withDensity (fun y => ENNReal.ofReal (pdf q x y)) := unit_density q x
  have hac : μ ≪ volume := by rw [hμ]; exact withDensity_absolutelyContinuous _ _
  have hx : Measurable (pdf q x) := by
    unfold Entropy.pdf Score.density Score.component
    fun_prop
  have hf : Measurable (fun y => ENNReal.ofReal (gaussianPdf e B y)) := by
    have hc : Continuous (gaussianPdf e B) :=
      continuous_const.mul ((GaussianList.continuous_pdf 1).comp (inverseRoot e B).continuous)
    exact hc.measurable.ennreal_ofReal
  have hn : ∀ᵐ y : E, ENNReal.ofReal (gaussianPdf e B y) ≠ 0 :=
    ae_of_all _ fun y => (ENNReal.ofReal_pos.mpr (density_pos e B hB y)).ne'
  have ha : μ ≪ gaussian e B := by
    rw [gaussian_density e B hB]
    exact hac.trans (withDensity_absolutelyContinuous' hf.aemeasurable hn)
  have hd : μ.rnDeriv volume =ᵐ[volume] fun y => ENNReal.ofReal (pdf q x y) := by
    rw [hμ]
    exact Measure.rnDeriv_withDensity volume hx.ennreal_ofReal
  have he : llr μ (gaussian e B) =ᵐ[μ]
      fun y => -log (gaussianPdf e B y) - loss q x y := by
    apply hac.ae_le
    filter_upwards [hd, Measure.rnDeriv_withDensity_right μ volume hf.aemeasurable hn
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)] with y hy hy'
    rw [gaussian_density e B hB]
    change log ((μ.rnDeriv (volume.withDensity
      (fun z => ENNReal.ofReal (gaussianPdf e B z))) y).toReal) = _
    rw [hy', hy, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (density_pos e B hB y).le, ENNReal.toReal_ofReal (pdf_pos q x y).le,
      log_mul (inv_ne_zero (density_pos e B hB y).ne') (pdf_pos q x y).ne', log_inv,
      loss, sub_neg_eq_add]
  have hl : Integrable (loss q x) μ := by
    rw [hμ, integrable_withDensity_iff_integrable_smul' hx.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (pdf_pos q x _).le]
      using integrable_pdf_loss q x x
  have hl' : (∫ y, loss q x y ∂μ) = entropy q x := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hx.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (pdf_pos q x _).le, entropy]
  have hi := unit_cross e B q x hB
  change klDiv μ _ = _
  rw [klDiv_of_ac_of_integrable ha ((hi.1.sub hl).congr he.symm), integral_congr_ae he,
    probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_sub hi.1 hl, hi.2, hl']

/-- The diagonal-noise reading of a finite letter. -/
def law := (q.dist.prod γ).map fun w => x w.1 + rootMap e S w.2

instance law_probability : IsProbabilityMeasure (law e q x S) :=
  (Measure.isProbabilityMeasure_map_iff (((measurable_of_finite x).comp measurable_fst).add
    ((rootMap e S).continuous.measurable.comp measurable_snd)).aemeasurable).mpr inferInstance

private theorem scale_kl (hs : ∀ i, 0 < S i) (hB : ∀ i, 0 < B i) :
    klDiv (law e q x S) (gaussian e B) =
      klDiv (unitLaw q (centers e x S)) (gaussian e (fun i => B i / S i)) := by
  let L : E ≃ᵐ E :=
    ⟨⟨rootMap e S, inverseRoot e S, inv_rootMap e S hs, rootMap_inv e S hs⟩,
      (rootMap e S).continuous.measurable, (inverseRoot e S).continuous.measurable⟩
  have hg : (gaussian e (fun i => B i / S i)).map L = gaussian e B := by
    rw [gaussian, gaussian, Measure.map_map L.measurable (rootMap e _).continuous.measurable]
    congr 1
    funext y
    change rootMap e S (rootMap e (fun i => B i / S i) y) = rootMap e B y
    apply e.repr.injective
    ext i
    simp only [OrthonormalBasis.repr_apply_apply, rootMap, diag_inner, sqrt_div (hB i).le,
      ← mul_assoc, mul_div_cancel₀ _ (sqrt_pos.mpr (hs i)).ne']
  have hu : (unitLaw q (centers e x S)).map L = law e q x S := by
    rw [unitLaw, Measure.map_map L.measurable (unit_meas _), law]
    congr 1
    funext w
    change rootMap e S (inverseRoot e S (x w.1) + w.2) = _
    rw [map_add, rootMap_inv e S hs]
  rw [Channel.kl_rearrange (unitLaw q (centers e x S)) _ L, hg, hu]

/-- The diagonal reference formula equals the doubled KL divergence
of the actual observation. The reference offset may have either sign. -/
theorem D_kl (hs : ∀ i, 0 < S i) (hQ : ∀ i, 0 < Q i + S i) :
    klDiv (law e q x S) (gaussian e (fun i => Q i + S i)) =
      ENNReal.ofReal (D e q x Q S / 2) := by
  rw [scale_kl e _ q x S hs hQ, unit_kl e _ q _ (fun i => div_pos (hQ i) (hs i))]
  have he (i : κ) : log ((Q i + S i) / S i) +
      (energy e q (centers e x S) i + 1) / ((Q i + S i) / S i) =
      (log (Q i + S i) + (energy e q x i + S i) / (Q i + S i) - 1) - log (S i) + 1 := by
    have hu := hs i
    have hv := hQ i
    rw [energy_centers e q x S i hu, log_div hv.ne' hu.ne']
    field_simp
    ring
  have hn : (∑ _i : κ, (1 : ℝ)) = Module.finrank ℝ E := by
    simp [Module.finrank_eq_card_basis e.toBasis]
  simp_rw [D, H, he, sum_add_distrib, sum_sub_distrib, hn]
  congr 1
  ring

end Letters

end Six.HeatBlocks
