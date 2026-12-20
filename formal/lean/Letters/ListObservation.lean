import Letters.Standard
import Letters.Fano
import Mathlib.MeasureTheory.Group.LIntegral

/-! The joint law used in the list cost bound is the law obtained by
sampling the list, a uniform index and independent Gaussian noise. -/

noncomputable section
namespace Letters.GaussianList
open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Retain the list and observe the noisy entry, without revealing the index. -/
def observe (l : ℝ) (p : (ι → E) × ι × E) : (ι → E) × E :=
  (p.1, p.2.2 + l • p.1 p.2.1)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private theorem ratio_meas (l : ℝ) (v : E) : Measurable (ratio l v) := by
  change Measurable (fun y : E => pdf 1 (y - l • v) / pdf (1 + l ^ 2) y)
  have hs : Continuous (fun y : E => y - l • v) := continuous_id.sub continuous_const
  have hn : Measurable (fun y : E => pdf 1 (y - l • v)) :=
    ((continuous_pdf (E := E) 1).comp hs).measurable
  exact hn.div (continuous_pdf (E := E) (1 + l ^ 2)).measurable

theorem translate (l : ℝ) (v : E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g, f (g + l • v) ∂gaussian E 1) =
      ∫⁻ y, ENNReal.ofReal (ratio l v y) * f y ∂gaussian E (1 + l ^ 2) := by
  have hm : Measurable (fun y => ENNReal.ofReal (ratio l v y) * f y) :=
    (ratio_meas l v).ennreal_ofReal.mul hf
  have hg : Measurable (fun g : E => f (g + l • v)) :=
    hf.comp (measurable_id.add_const (l • v))
  rw [gaussian, gaussian, Empirical.output, Empirical.output,
    lintegral_withDensity_eq_lintegral_mul _ (continuous_pdf _).measurable.ennreal_ofReal
      hg,
    lintegral_withDensity_eq_lintegral_mul _ (continuous_pdf _).measurable.ennreal_ofReal hm]
  simp only [Pi.mul_apply, ← mul_assoc,
    ← ENNReal.ofReal_mul (pdf_pos (E := E) (by positivity : 0 < 1 + l ^ 2) _).le]
  have he (y : E) : pdf (1 + l ^ 2) y * ratio l v y = pdf 1 (y - l • v) :=
    mul_div_cancel₀ _ (pdf_pos (by positivity : 0 < 1 + l ^ 2) y).ne'
  simp only [he]
  simpa only [add_sub_cancel_right] using
    (lintegral_add_right_eq_self (μ := (volume : Measure E))
      (fun y => ENNReal.ofReal (pdf 1 (y - l • v)) * f y) (l • v))

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem measurable_observe (l : ℝ) : Measurable (observe (ι := ι) (E := E) l) := by
  have he : Measurable (fun p : (ι → E) × ι => p.1 p.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  exact measurable_fst.prodMk ((measurable_snd.comp measurable_snd).add
    ((he.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).const_smul l))

private theorem mixture (l : ℝ) (k : ι) (V : ι → E)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f (p.2 + l • V p.1) ∂(Fano.uniform ι).prod (gaussian E 1)) =
      ∫⁻ y, ENNReal.ofReal ((iid E l k).ratio V y) * f y ∂gaussian E (1 + l ^ 2) := by
  let : Nonempty ι := ⟨k⟩
  let : IsProbabilityMeasure (gaussian E 1) := gaussian_probability one_pos
  have hp : Measurable (fun p : ι × E => f (p.2 + l • V p.1)) :=
    hf.comp (measurable_snd.add (((measurable_of_countable V).comp measurable_fst).const_smul l))
  rw [lintegral_prod _ hp.aemeasurable, Fano.uniform, lintegral_smul_measure, smul_eq_mul,
    lintegral_count, tsum_fintype]
  have he (y : E) : ENNReal.ofReal ((iid E l k).ratio V y) * f y =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (ratio l (V i) y) * f y := by
    change ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ratio l (V i) y) * f y = _
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun i _ => (ratio_pos l (V i) y).le),
      mul_assoc, Finset.sum_mul]
  simp only [he]
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_finsetSum _
    (f := fun i y => ENNReal.ofReal (ratio l (V i) y) * f y)
    (fun i _ => (ratio_meas l (V i)).ennreal_ofReal.mul hf)]
  exact congrArg ((Fintype.card ι : ℝ≥0∞)⁻¹ * ·)
    (Finset.sum_congr rfl fun i _ => translate l (V i) hf)

/-- The three factors sample the iid list, the uniform index and the noise.
The auxiliary index k used to bound the variance has no effect on this law. -/
theorem iid_observation (l : ℝ) (k : ι) :
    ((Measure.pi (fun _ : ι => stdGaussian E)).prod
      ((Fano.uniform ι).prod (stdGaussian E))).map (observe l) = (iid E l k).joint := by
  let : Nonempty ι := ⟨k⟩
  let : IsProbabilityMeasure (gaussian E 1) := gaussian_probability one_pos
  let : IsProbabilityMeasure (gaussian E (1 + l ^ 2)) := gaussian_probability (by positivity)
  rw [← gaussian_one E]
  ext s hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  have hf : Measurable (s.indicator (1 : (ι → E) × E → ℝ≥0∞)) := measurable_one.indicator hs
  have hr := (iid E l k).measurable_ratio.ennreal_ofReal
  have ho : Measurable (fun p : (ι → E) × ι × E => (s.indicator 1 (observe l p) : ℝ≥0∞)) :=
    hf.comp (measurable_observe l)
  rw [lintegral_map hf (measurable_observe l),
    lintegral_prod _ ho.aemeasurable,
    Empirical.Ensemble.joint, Empirical.output,
    lintegral_withDensity_eq_lintegral_mul _ hr hf,
    lintegral_prod _ (hr.mul hf).aemeasurable]
  refine lintegral_congr_ae (ae_of_all _ fun V => ?_)
  have hv : Measurable (fun y : E => (s.indicator 1 (V, y) : ℝ≥0∞)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  exact mixture l k V hv

end Letters.GaussianList
