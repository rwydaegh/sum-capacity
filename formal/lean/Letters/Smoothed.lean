import Letters.Entropy
import Letters.Standard
import Letters.Quantize
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Gaussian smoothing and the reduction to finite inputs

Work with the same sample and the same independent noise at every precision.
A tangent to the exponential bounds the negative log mixture density by a
quadratic. This gives an integrable bound on the sample space even if the
input distribution has no density and no moments above order two.

We then pass the finite-coupling bound of Letters.Entropy to the limit.
The theorem `continuity` gives the quantitative bound for the actual noisy
observations. The theorem `quantized_observation` applies a single sequence of
finite alphabets to every linear combination and every conditioning label.
-/

noncomputable section

namespace Letters.Smoothed

open MeasureTheory ProbabilityTheory Filter GaussianList
open scoped ENNReal Topology ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : Ω → E}

/-- Lebesgue density of the noisy observation. -/
def density (μ : Measure Ω) (X : Ω → E) (y : E) : ℝ :=
  ∫ ω, pdf 1 (y - X ω) ∂μ

/-- Differential entropy in nats. -/
def entropy (μ : Measure Ω) (X : Ω → E) : ℝ :=
  ∫ y, density μ X y * -Real.log (density μ X y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem mass_pos : 0 < mass E 1 :=
  Real.rpow_pos_of_pos (by positivity) _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem pdf_le (z : E) : pdf 1 z ≤ 1 / mass E 1 := by
  refine div_le_div_of_nonneg_right ?_ mass_pos.le
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))

variable [IsProbabilityMeasure μ]

omit [FiniteDimensional ℝ E] in
private theorem component_integrable [SecondCountableTopology E]
    (hX : Measurable X) (y : E) : Integrable (fun ω => pdf 1 (y - X ω)) μ := by
  refine (integrable_const (1 / mass E 1)).mono'
    ((continuous_pdf 1).measurable.comp (measurable_const.sub hX)).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (pdf_pos one_pos _).le]
  exact pdf_le _

theorem measurable_density (hX : Measurable X) : Measurable (density μ X) := by
  have hm : Measurable (fun p : E × Ω => pdf 1 (p.1 - X p.2)) :=
    (continuous_pdf 1).measurable.comp (measurable_fst.sub (hX.comp measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem density_pos (hX : Measurable X) (y : E) : 0 < density μ X y := by
  refine (integral_pos_iff_support_of_nonneg (fun _ => (pdf_pos one_pos _).le)
    (component_integrable hX y)).mpr ?_
  have h : Function.support (fun ω => pdf 1 (y - X ω)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (pdf_pos one_pos _).ne'
  rw [h, measure_univ]
  exact one_pos

omit [IsProbabilityMeasure μ] in
private theorem shifted (x : E) {s : Set E} (hs : MeasurableSet s) :
    stdGaussian E ((fun z => x + z) ⁻¹' s) =
      ∫⁻ y in s, ENNReal.ofReal (pdf 1 (y - x)) := by
  have h : Measurable (fun z => x + z) := by fun_prop
  rw [← gaussian_one, gaussian, Empirical.output,
    withDensity_apply _ (hs.preimage h),
    ← lintegral_indicator (hs.preimage h),
    ← lintegral_indicator hs, ← lintegral_add_left_eq_self
      (s.indicator fun y => ENNReal.ofReal (pdf 1 (y - x))) x]
  apply lintegral_congr
  intro z
  simp [Set.indicator]
  rfl

/-- The product construction realizes the proposed density, without any
moment hypothesis. -/
theorem observation_law (hX : Measurable X) :
    (μ.prod (stdGaussian E)).map (fun p => X p.1 + p.2) =
      volume.withDensity (fun y => ENNReal.ofReal (density μ X y)) := by
  have hm : Measurable (fun p : Ω × E => X p.1 + p.2) :=
    (hX.comp measurable_fst).add measurable_snd
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), withDensity_apply _ hs]
  change (∫⁻ ω, stdGaussian E ((fun z => X ω + z) ⁻¹' s) ∂μ) = _
  simp_rw [shifted _ hs, density, ofReal_integral_eq_lintegral_ofReal
    (component_integrable hX _) (ae_of_all _ fun _ => (pdf_pos one_pos _).le)]
  exact lintegral_lintegral_swap ((continuous_pdf 1).measurable.comp
    (measurable_snd.sub (hX.comp measurable_fst))).ennreal_ofReal.aemeasurable

/-- The same entropy as an expectation over the input and independent noise. -/
theorem entropy_eq (hX : Measurable X) :
    entropy μ X = ∫ p, -Real.log (density μ X (X p.1 + p.2)) ∂μ.prod (stdGaussian E) := by
  have hm : Measurable (fun y => -Real.log (density μ X y)) := (measurable_density (μ := μ) hX).log.neg
  have ho : Measurable (fun p : Ω × E => X p.1 + p.2) :=
    (hX.comp measurable_fst).add measurable_snd
  rw [← integral_map ho.aemeasurable hm.aestronglyMeasurable, observation_law hX,
    integral_withDensity_eq_integral_toReal_smul (measurable_density hX).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [entropy, ENNReal.toReal_ofReal (density_pos hX _).le, smul_eq_mul]

variable {B : Ω → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem tangent (y x : E) (b m : ℝ) (hb : ‖x‖ ^ 2 ≤ b) :
    (1 / mass E 1 * Real.exp (-‖y‖ ^ 2 - m)) * (m - b + 1) ≤ pdf 1 (y - x) := by
  have he : -‖y‖ ^ 2 - m + (m - b) ≤ -‖y - x‖ ^ 2 / (2 * 1) := by
    have hu := (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le y x) 2).trans add_sq_le
    linarith
  calc
    _ ≤ (1 / mass E 1 * Real.exp (-‖y‖ ^ 2 - m)) * Real.exp (m - b) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mul_nonneg
        (div_nonneg zero_le_one mass_pos.le) (Real.exp_pos _).le)
    _ = Real.exp (-‖y‖ ^ 2 - m + (m - b)) / mass E 1 := by rw [Real.exp_add]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr he) mass_pos.le

private theorem density_lower (hX : Measurable X) (hi : Integrable B μ)
    (hb : ∀ ω, ‖X ω‖ ^ 2 ≤ B ω) (y : E) :
    1 / mass E 1 * Real.exp (-‖y‖ ^ 2 - ∫ ω, B ω ∂μ) ≤ density μ X y := by
  let m := ∫ ω, B ω ∂μ
  let c := 1 / mass E 1 * Real.exp (-‖y‖ ^ 2 - m)
  have he : (∫ ω, c * (m - B ω + 1) ∂μ) = c := by
    rw [integral_const_mul, integral_add ((integrable_const m).sub' hi) (integrable_const _),
      integral_sub (integrable_const _) hi, integral_const, integral_const,
      probReal_univ, one_smul, one_smul]
    simp [m]
  refine he.symm.trans_le (integral_mono ?_ (component_integrable hX y)
    (fun ω => tangent _ _ _ _ (hb ω)))
  exact (((integrable_const m).sub' hi).add (integrable_const 1)).const_mul c

/-- A pointwise bound uniform over all inputs dominated in squared norm by B. -/
theorem log_bound (hX : Measurable X) (hi : Integrable B μ)
    (hb : ∀ ω, ‖X ω‖ ^ 2 ≤ B ω) (y : E) :
    |Real.log (density μ X y)| ≤ |Real.log (1 / mass E 1)| + ‖y‖ ^ 2 + ∫ ω, B ω ∂μ := by
  have hm : 0 < 1 / mass E 1 := div_pos one_pos mass_pos
  have hl := Real.log_le_log (mul_pos hm (Real.exp_pos _)) (density_lower hX hi hb y)
  rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  have hu : density μ X y ≤ 1 / mass E 1 := by
    simpa [density] using integral_mono (component_integrable (μ := μ) hX y)
      (integrable_const (1 / mass E 1)) (fun ω => pdf_le (y - X ω))
  have hm' : 0 ≤ ∫ ω, B ω ∂μ := integral_nonneg fun ω => (sq_nonneg _).trans (hb ω)
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [neg_le_abs (Real.log (1 / mass E 1))]
  · linarith [sq_nonneg ‖y‖, Real.log_le_log (density_pos hX y) hu,
      le_abs_self (Real.log (1 / mass E 1))]

private def bound (μ : Measure Ω) (B : Ω → ℝ) (p : Ω × E) : ℝ :=
  |Real.log (1 / mass E 1)| + 2 * (B p.1 + ‖p.2‖ ^ 2) + ∫ ω, B ω ∂μ

private theorem pointwise_bound (hX : Measurable X) (hi : Integrable B μ)
    (hb : ∀ ω, ‖X ω‖ ^ 2 ≤ B ω) (p : Ω × E) :
    ‖-Real.log (density μ X (X p.1 + p.2))‖ ≤ bound μ B p := by
  rw [norm_neg, Real.norm_eq_abs]
  refine (log_bound hX hi hb _).trans ?_
  have hu := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (X p.1) p.2) 2).trans add_sq_le
  unfold bound
  linarith [hb p.1]

private theorem noise_integrable : Integrable (fun z : E => ‖z‖ ^ 2) (stdGaussian E) :=
  (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp IsGaussian.memLp_two_id

private theorem integrable_bound (hi : Integrable B μ) :
    Integrable (bound μ B) (μ.prod (stdGaussian E)) :=
  ((integrable_const _).add (((hi.comp_fst _).add
    (noise_integrable.comp_snd μ)).const_mul 2)).add (integrable_const _)

private theorem loss_integrable (hX : Measurable X) (hi : Integrable B μ)
    (hb : ∀ ω, ‖X ω‖ ^ 2 ≤ B ω) :
    Integrable (fun p => -Real.log (density μ X (X p.1 + p.2))) (μ.prod (stdGaussian E)) := by
  have hm := (measurable_density (μ := μ) hX).comp
    ((hX.comp measurable_fst).add measurable_snd)
  exact (integrable_bound hi).mono' hm.log.neg.aestronglyMeasurable
    (ae_of_all _ (pointwise_bound hX hi hb))

/-- The density integral is absolutely convergent at finite second moment. -/
theorem integrable_entropy (hX : Measurable X) (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) :
    Integrable (fun y => density μ X y * -Real.log (density μ X y)) := by
  have hm : Measurable (fun y => -Real.log (density μ X y)) :=
    (measurable_density hX).log.neg
  have ho : Measurable (fun p : Ω × E => X p.1 + p.2) :=
    (hX.comp measurable_fst).add measurable_snd
  have ha := (integrable_map_measure hm.aestronglyMeasurable ho.aemeasurable).mpr
    (loss_integrable hX hi (fun _ => le_rfl))
  rw [observation_law hX, integrable_withDensity_iff_integrable_smul'
    (measurable_density hX).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at ha
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (density_pos hX _).le] using ha

variable {U : ℕ → Ω → E}

/-- The output density converges even at moving observation points. -/
theorem tendsto_density (hU : ∀ n, Measurable (U n))
    (ht : ∀ ω, Tendsto (fun n => U n ω) atTop (𝓝 (X ω)))
    {y : ℕ → E} {z : E} (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n => density μ (U n) (y n)) atTop (𝓝 (density μ X z)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1 / mass E 1)
    (fun n => (component_integrable (μ := μ) (hU n) (y n)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with ω
    rw [Real.norm_of_nonneg (pdf_pos one_pos _).le]
    exact pdf_le _
  · filter_upwards with ω
    exact (continuous_pdf 1).continuousAt.tendsto.comp (hy.sub (ht ω))

/-- Pointwise input convergence with a common integrable bound on squared
norms implies convergence of the smoothed differential entropies. -/
theorem tendsto_entropy (hX : Measurable X) (hU : ∀ n, Measurable (U n))
    (hi : Integrable B μ) (hb : ∀ n ω, ‖U n ω‖ ^ 2 ≤ B ω)
    (ht : ∀ ω, Tendsto (fun n => U n ω) atTop (𝓝 (X ω))) :
    Tendsto (fun n => entropy μ (U n)) atTop (𝓝 (entropy μ X)) := by
  simp_rw [entropy_eq hX, entropy_eq (hU _)]
  refine tendsto_integral_of_dominated_convergence (bound μ B)
    (fun n => (loss_integrable (hU n) hi (hb n)).aestronglyMeasurable)
    (integrable_bound hi) (fun n => ae_of_all _ (pointwise_bound (hU n) hi (hb n))) ?_
  filter_upwards with p
  exact ((tendsto_density (μ := μ) hU ht ((ht p.1).add
    (tendsto_const_nhds (x := p.2)))).log (density_pos hX _).ne').neg

/-- The expected bound on the loss depends affinely on the second moment.
It stays integrable on averaging over the label. -/
theorem entropy_bound (hX : Measurable X) (hi : Integrable B μ)
    (hb : ∀ ω, ‖X ω‖ ^ 2 ≤ B ω) :
    ‖entropy μ X‖ ≤ |Real.log (1 / mass E 1)| +
      2 * ((∫ ω, B ω ∂μ) + ∫ z, ‖z‖ ^ 2 ∂stdGaussian E) + ∫ ω, B ω ∂μ := by
  rw [entropy_eq hX]
  refine (norm_integral_le_of_norm_le (integrable_bound hi)
    (ae_of_all _ (pointwise_bound hX hi hb))).trans_eq ?_
  have hi₁ := hi.comp_fst (stdGaussian E)
  have hi₂ := (noise_integrable (E := E)).comp_snd μ
  have ha : Integrable (fun p => B p.1 + ‖p.2‖ ^ 2) (μ.prod (stdGaussian E)) := hi₁.add hi₂
  unfold bound
  have hc : Integrable (fun p => |Real.log (1 / mass E 1)| + 2 * (B p.1 + ‖p.2‖ ^ 2))
      (μ.prod (stdGaussian E)) := (integrable_const _).add (ha.const_mul _)
  rw [integral_add hc (integrable_const _),
    integral_add (integrable_const _) (ha.const_mul _), integral_const_mul,
    integral_add hi₁ hi₂, integral_fun_fst B, integral_fun_snd (fun z : E => ‖z‖ ^ 2)]
  simp

section Conditional

variable {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {K : Kernel W Ω} [IsMarkovKernel K]

/-- Average the differential entropy of the output under each conditional
input law. The kernel may be a regular conditional distribution. -/
def conditional (ν : Measure W) (K : Kernel W Ω) (X : Ω → E) : ℝ :=
  ∫ w, entropy (K w) X ∂ν

theorem measurable_entropy (K : Kernel W Ω) [IsMarkovKernel K] (hX : Measurable X) :
    Measurable (fun w => entropy (K w) X) := by
  have hm : Measurable (fun p : (W × E) × Ω => pdf 1 (p.1.2 - X p.2)) :=
    (continuous_pdf 1).measurable.comp
      ((measurable_snd.comp measurable_fst).sub (hX.comp measurable_snd))
  have hd : Measurable (fun p : W × E => density (K p.1) X p.2) :=
    (hm.stronglyMeasurable.integral_kernel_prod_right'
      (κ := K.comap Prod.fst measurable_fst)).measurable
  exact ((hd.mul hd.log.neg).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

omit [IsProbabilityMeasure ν] [IsMarkovKernel K] in
private theorem bound_integral (hi : Integrable B (K ∘ₘ ν)) (hb : ∀ ω, 0 ≤ B ω) :
    Integrable (fun w => ∫ ω, B ω ∂K w) ν := by
  have h := Measure.integrable_integral_norm_of_integrable_comp hi
  simpa only [Real.norm_of_nonneg (hb _)] using h

/-- Absolute integrability of the entropies over arbitrary labels. -/
theorem conditional_integrable (hX : Measurable X)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) (K ∘ₘ ν)) :
    Integrable (fun w => entropy (K w) X) ν := by
  have he := bound_integral hi (fun _ => sq_nonneg _)
  refine ((integrable_const |Real.log (1 / mass E 1)|).add
    ((he.add (integrable_const (∫ z, ‖z‖ ^ 2 ∂stdGaussian E))).const_mul 2) |>.add he).mono'
    (measurable_entropy K hX).aestronglyMeasurable ?_
  filter_upwards [Measure.ae_integrable_of_integrable_comp hi] with w hw
  exact entropy_bound hX hw (fun _ => le_rfl)

/-- The label may have an arbitrary distribution. Only the unconditional
second-moment bound is needed. -/
theorem tendsto_conditional (hX : Measurable X) (hU : ∀ n, Measurable (U n))
    (hi : Integrable B (K ∘ₘ ν)) (hb : ∀ n ω, ‖U n ω‖ ^ 2 ≤ B ω)
    (ht : ∀ ω, Tendsto (fun n => U n ω) atTop (𝓝 (X ω))) :
    Tendsto (fun n => conditional ν K (U n)) atTop (𝓝 (conditional ν K X)) := by
  have he := bound_integral hi (fun ω => (sq_nonneg _).trans (hb 0 ω))
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (measurable_entropy K (hU n)).aestronglyMeasurable)
    (((integrable_const |Real.log (1 / mass E 1)|).add
      ((he.add (integrable_const (∫ z, ‖z‖ ^ 2 ∂stdGaussian E))).const_mul 2)).add he) ?_ ?_
  · intro n
    filter_upwards [Measure.ae_integrable_of_integrable_comp hi] with w hw
    exact entropy_bound (hU n) hw (hb n)
  · filter_upwards [Measure.ae_integrable_of_integrable_comp hi] with w hw
    exact tendsto_entropy hX hU hw hb ht

end Conditional

section Labels

variable {W : Type*} [MeasurableSpace W] {L : Ω → W}

/-- Smoothed entropy given a label on the same probability space. -/
def entropyGiven (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → W) (X : Ω → E) : ℝ :=
  conditional (μ.map L) (condDistrib X L μ) id

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] {T : Ω → S}

/-- A common disintegration can be used for every function of the input pair. -/
theorem entropyGiven_comp (hL : Measurable L) (hT : Measurable T)
    {f : S → E} (hf : Measurable f) :
    entropyGiven μ L (f ∘ T) = conditional (μ.map L) (condDistrib T L μ) f := by
  apply integral_congr_ae
  filter_upwards [condDistrib_comp (μ := μ) hL.aemeasurable hT.aemeasurable hf] with w hw
  change entropy (condDistrib (f ∘ T) L μ w) id = entropy (condDistrib T L μ w) f
  rw [hw, Kernel.map_apply _ hf]
  have he : density ((condDistrib T L μ w).map f) id = density (condDistrib T L μ w) f := by
    funext y
    have hm : Measurable (fun z => pdf 1 (y - id z)) :=
      (continuous_pdf 1).measurable.comp (measurable_const.sub measurable_id)
    unfold density
    rw [integral_map hf.aemeasurable hm.aestronglyMeasurable]
    rfl
  unfold entropy
  rw [he]

variable {Y : Ω → E}

private theorem combination_bound (a b : ℝ) (x y : E) (n : ℕ) :
    ‖a • Quantize.quantizer n x + b • Quantize.quantizer n y‖ ^ 2 ≤
      2 * (‖a‖ ^ 2 * ‖x‖ ^ 2 + ‖b‖ ^ 2 * ‖y‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  refine add_sq_le.trans ?_
  rw [norm_smul, norm_smul, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (Quantize.norm_le n x) _)
      (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (Quantize.norm_le n y) _)
      (sq_nonneg _))) (by norm_num)

/-- A single sequence of finite input alphabets recovers every conditional
Gaussian output entropy, for all real gains and arbitrary measurable labels.
The users may be dependent. -/
theorem quantized_combination (hL : Measurable L) (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) (hj : Integrable (fun ω => ‖Y ω‖ ^ 2) μ)
    (a b : ℝ) :
    Tendsto (fun n => entropyGiven μ L (fun ω =>
      a • Quantize.quantizer n (X ω) + b • Quantize.quantizer n (Y ω)))
      atTop (𝓝 (entropyGiven μ L (fun ω => a • X ω + b • Y ω))) := by
  let T := fun ω => (X ω, Y ω)
  let f := fun p : E × E => a • p.1 + b • p.2
  let U := fun n (p : E × E) =>
    a • Quantize.quantizer n p.1 + b • Quantize.quantizer n p.2
  let B := fun p : E × E => 2 * (‖a‖ ^ 2 * ‖p.1‖ ^ 2 + ‖b‖ ^ 2 * ‖p.2‖ ^ 2)
  have hT : Measurable T := hX.prodMk hY
  have hf : Measurable f := by unfold f; fun_prop
  have hU (n : ℕ) : Measurable (U n) :=
    (((Quantize.quantizer n).measurable.comp measurable_fst).const_smul a).add
      (((Quantize.quantizer n).measurable.comp measurable_snd).const_smul b)
  have hB : Integrable B (condDistrib T L μ ∘ₘ μ.map L) := by
    rw [condDistrib_comp_map hL.aemeasurable hT.aemeasurable]
    have hm : Measurable B := by unfold B; fun_prop
    exact (integrable_map_measure hm.aestronglyMeasurable hT.aemeasurable).mpr
      (((hi.const_mul (‖a‖ ^ 2)).add (hj.const_mul (‖b‖ ^ 2))).const_mul 2)
  change Tendsto (fun n => entropyGiven μ L (U n ∘ T)) atTop (𝓝 (entropyGiven μ L (f ∘ T)))
  simp_rw [entropyGiven_comp hL hT hf, entropyGiven_comp hL hT (hU _)]
  refine tendsto_conditional hf hU hB (fun n p => combination_bound a b p.1 p.2 n) ?_
  intro p
  exact ((Quantize.tendsto_quantizer p.1).const_smul a).add
    ((Quantize.tendsto_quantizer p.2).const_smul b)

end Labels

section FiniteCoupling

/- The quantitative inequality for a finite input coupling was proved
in Letters.Entropy. Realize its probability vector by a finite observation
of the original sample, retaining the conditional law at every label. -/

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {R : Ω → ι}

/-- The probability vector of a finite observation. -/
def law (μ : Measure Ω) [IsProbabilityMeasure μ] (R : Ω → ι) : Entropy.Law ι where
  prob i := (μ.map R).real {i}
  nonneg _ := measureReal_nonneg
  total := by simp

private theorem expectation (hR : Measurable R) (u : ι → ℝ) :
    (∫ ω, u (R ω) ∂μ) = ∑ i, (law μ R).prob i * u i := by
  have hi : Integrable u (μ.map R) := Integrable.of_finite
  rw [← integral_map hR.aemeasurable hi.aestronglyMeasurable, integral_fintype hi]
  rfl

theorem finite_entropy (hR : Measurable R) (x : ι → E) :
    entropy μ (x ∘ R) = Entropy.entropy (law μ R) x := by
  have he : density μ (x ∘ R) = Entropy.pdf (law μ R) x := by
    funext y
    refine (expectation hR (fun i => pdf 1 (y - x i))).trans ?_
    unfold Entropy.pdf Score.density
    refine Finset.sum_congr rfl fun i _ => ?_
    change (law μ R).prob i * (Real.exp (-‖y - x i‖ ^ 2 / (2 * 1)) / mass E 1) =
      (law μ R).prob i / (Real.pi / (2 : ℝ)⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-(2 * 1)⁻¹ * ‖y - x i‖ ^ 2)
    rw [show -(2 * 1 : ℝ)⁻¹ * ‖y - x i‖ ^ 2 = -‖y - x i‖ ^ 2 / (2 * 1) by ring,
      show Real.pi / (2 : ℝ)⁻¹ = 2 * Real.pi * 1 by ring]
    unfold mass
    ring
  unfold entropy Entropy.entropy Entropy.loss
  rw [he]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem finite_cost (hR : Measurable R) (x y : ι → E) :
    (∫ ω, ‖(x ∘ R) ω - (y ∘ R) ω‖ ^ 2 ∂μ) = Entropy.cost (law μ R) x y :=
  expectation hR (fun i => ‖x i - y i‖ ^ 2)

variable {W : Type*} [MeasurableSpace W]

private theorem finite_continuity (ν : Measure W) [IsProbabilityMeasure ν]
    (K : Kernel W Ω) [IsMarkovKernel K] (hR : Measurable R) (x y : ι → E) :
    |conditional ν K (x ∘ R) - conditional ν K (y ∘ R)| ≤
      Real.sqrt (Module.finrank ℝ E) *
        Real.sqrt (∫ ω, ‖(x ∘ R) ω - (y ∘ R) ω‖ ^ 2 ∂(K ∘ₘ ν)) +
        (∫ ω, ‖(x ∘ R) ω - (y ∘ R) ω‖ ^ 2 ∂(K ∘ₘ ν)) / 2 := by
  have hi (z : ι → E) : Integrable (fun w => Entropy.entropy (law (K w) R) z) ν := by
    simp_rw [← finite_entropy hR z]
    exact conditional_integrable ((measurable_of_finite z).comp hR)
      (Integrable.of_finite (f := fun i => ‖z i‖ ^ 2) |>.comp_measurable hR)
  have hc : Integrable (fun ω => ‖(x ∘ R) ω - (y ∘ R) ω‖ ^ 2) (K ∘ₘ ν) :=
    Integrable.of_finite (f := fun i => ‖x i - y i‖ ^ 2) |>.comp_measurable hR
  have hd : Integrable (fun w => Entropy.cost (law (K w) R) x y) ν := by
    simp_rw [← finite_cost hR x y]
    exact bound_integral hc (fun _ => sq_nonneg _)
  have he : (∫ ω, ‖(x ∘ R) ω - (y ∘ R) ω‖ ^ 2 ∂(K ∘ₘ ν)) =
      ∫ w, Entropy.cost (law (K w) R) x y ∂ν := by
    rw [Measure.comp_eq_comp_const_apply] at hc ⊢
    rw [Kernel.integral_comp hc, Kernel.const_apply]
    simp_rw [finite_cost hR]
  unfold conditional
  simp_rw [he, finite_entropy hR]
  exact Entropy.conditional_continuity (fun w => law (K w) R)
    (fun _ => x) (fun _ => y) (hi x) (hi y) hd

end FiniteCoupling

section Continuity

open Quantize

variable {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {K : Kernel W Ω} [IsMarkovKernel K] {Y : Ω → E}

private theorem quantized_continuity (ν : Measure W) [IsProbabilityMeasure ν]
    (K : Kernel W Ω) [IsMarkovKernel K] (hX : Measurable X) (hY : Measurable Y) (n : ℕ) :
    |conditional ν K (quantizer n ∘ X) - conditional ν K (quantizer n ∘ Y)| ≤
      Real.sqrt (Module.finrank ℝ E) *
        Real.sqrt (∫ ω, ‖quantizer n (X ω) - quantizer n (Y ω)‖ ^ 2 ∂(K ∘ₘ ν)) +
        (∫ ω, ‖quantizer n (X ω) - quantizer n (Y ω)‖ ^ 2 ∂(K ∘ₘ ν)) / 2 := by
  let Q : SimpleFunc E E := quantizer n
  let : Fintype (Set.range Q) := Q.finite_range.fintype
  let R := Set.rangeFactorization Q
  have hm : Measurable R := Q.measurable.rangeFactorization
  exact finite_continuity ν K ((hm.comp hX).prodMk (hm.comp hY))
    (fun p => p.1.val) (fun p => p.2.val)

omit [IsProbabilityMeasure μ] in
private theorem tendsto_distance (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) (hj : Integrable (fun ω => ‖Y ω‖ ^ 2) μ) :
    Tendsto (fun n => ∫ ω, ‖quantizer n (X ω) - quantizer n (Y ω)‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n => ((((quantizer n).measurable.comp hX).sub
      ((quantizer n).measurable.comp hY)).norm.pow_const 2).aestronglyMeasurable)
    ((hi.add hj).const_mul 2) ?_ ?_
  · intro n
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    exact add_sq_le.trans (mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (Quantize.norm_le n _) _)
      (pow_le_pow_left₀ (norm_nonneg _) (Quantize.norm_le n _) _)) (by norm_num))
  · filter_upwards with ω
    exact ((tendsto_quantizer (X ω)).sub (tendsto_quantizer (Y ω))).norm.pow 2

private theorem quantized_limit (hX : Measurable X)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) (K ∘ₘ ν)) :
    Tendsto (fun n => conditional ν K (quantizer n ∘ X)) atTop (𝓝 (conditional ν K X)) :=
  tendsto_conditional hX (fun n => (quantizer n).measurable.comp hX) hi
    (fun n ω => pow_le_pow_left₀ (norm_nonneg _) (Quantize.norm_le n (X ω)) _)
    (fun ω => tendsto_quantizer (X ω))

/-- The quantitative continuity inequality for arbitrary conditional
couplings. A finite coupling approximates the two entropies and the original
mean squared distance simultaneously. -/
theorem conditional_continuity (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) (K ∘ₘ ν))
    (hj : Integrable (fun ω => ‖Y ω‖ ^ 2) (K ∘ₘ ν)) :
    |conditional ν K X - conditional ν K Y| ≤
      Real.sqrt (Module.finrank ℝ E) * Real.sqrt (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂(K ∘ₘ ν)) +
        (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂(K ∘ₘ ν)) / 2 := by
  have hd := tendsto_distance hX hY hi hj
  exact le_of_tendsto_of_tendsto
    (((quantized_limit hX hi).sub (quantized_limit hY hj)).abs)
    ((hd.sqrt.const_mul _).add (hd.div_const 2))
    (Eventually.of_forall (quantized_continuity ν K hX hY))

/-- Gaussian entropy continuity for any joint law of two finite-energy
signals and a label. Each entropy uses its own regular conditional
distribution. The distance is taken in the original coupling. -/
theorem entropyGiven_continuity {L : Ω → W} (hL : Measurable L) (hX : Measurable X)
    (hY : Measurable Y) (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ)
    (hj : Integrable (fun ω => ‖Y ω‖ ^ 2) μ) :
    |entropyGiven μ L X - entropyGiven μ L Y| ≤
      Real.sqrt (Module.finrank ℝ E) * Real.sqrt (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂μ) +
        (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂μ) / 2 := by
  let T := fun ω => (X ω, Y ω)
  have hT : Measurable T := hX.prodMk hY
  let K := condDistrib T L μ
  have he : K ∘ₘ μ.map L = μ.map T := condDistrib_comp_map hL.aemeasurable hT.aemeasurable
  have h₁ : Integrable (fun p => ‖p.1‖ ^ 2) (K ∘ₘ μ.map L) := by
    rw [he]
    exact (integrable_map_measure (by fun_prop) hT.aemeasurable).mpr hi
  have h₂ : Integrable (fun p => ‖p.2‖ ^ 2) (K ∘ₘ μ.map L) := by
    rw [he]
    exact (integrable_map_measure (by fun_prop) hT.aemeasurable).mpr hj
  have h := conditional_continuity measurable_fst measurable_snd h₁ h₂
  rw [he, integral_map hT.aemeasurable (by fun_prop)] at h
  change |entropyGiven μ L (Prod.fst ∘ T) - entropyGiven μ L (Prod.snd ∘ T)| ≤ _
  rw [entropyGiven_comp hL hT measurable_fst, entropyGiven_comp hL hT measurable_snd]
  exact h

end Continuity

section Observation

variable {W : Type*} [MeasurableSpace W] {L : Ω → W} {G Y : Ω → E}

/-- Independent noise stays independent of the input after conditioning
on a label coupled to the input. -/
private theorem conditional_pair (hL : Measurable L) (hX : Measurable X)
    (hG : Measurable G) (hind : IndepFun (fun ω => (L ω, X ω)) G μ) :
    condDistrib (fun ω => (X ω, G ω)) L μ =ᵐ[μ.map L]
      (condDistrib X L μ ×ₖ Kernel.const W (μ.map G)) := by
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hL (hX.prodMk hG) ?_
  refine Measure.ext_prod₃ fun {s t u} hs ht hu => ?_
  rw [Measure.map_apply (hL.prodMk (hX.prodMk hG)) (hs.prod (ht.prod hu)),
    Measure.compProd_apply_prod hs (ht.prod hu)]
  simp_rw [Kernel.prod_apply_prod, Kernel.const_apply]
  rw [lintegral_mul_const _ (Kernel.measurable_coe _ ht),
    ← Measure.compProd_apply_prod hs ht, compProd_map_condDistrib hL.aemeasurable hX.aemeasurable,
    Measure.map_apply (hL.prodMk hX) (hs.prod ht), Measure.map_apply hG hu,
    ← hind.measure_inter_preimage_eq_mul _ _ (hs.prod ht) hu]
  congr 1
  ext ω
  exact and_assoc.symm

/-- The actual observation has the claimed conditional density for almost
every value of the label. This does not require the sample space itself to
be standard Borel. -/
theorem conditional_law (hL : Measurable L) (hX : Measurable X)
    (hG : Measurable G) (hg : μ.map G = stdGaussian E)
    (hind : IndepFun (fun ω => (L ω, X ω)) G μ) :
    ∀ᵐ w ∂μ.map L, condDistrib (fun ω => X ω + G ω) L μ w =
      volume.withDensity (fun y => ENNReal.ofReal (density (condDistrib X L μ w) id y)) := by
  have ha : Measurable (fun p : E × E => p.1 + p.2) := by fun_prop
  filter_upwards [conditional_pair hL hX hG hind, condDistrib_comp (μ := μ)
    hL.aemeasurable (hX.prodMk hG).aemeasurable ha] with w hw hw'
  change condDistrib (fun ω => X ω + G ω) L μ w = _ at hw'
  rw [hw', Kernel.map_apply _ ha, hw, Kernel.prod_apply, Kernel.const_apply, hg]
  exact observation_law measurable_id

/-- Entropy integrand of an absolutely continuous law relative to volume. -/
def entropyIntegrand (ρ : Measure E) (y : E) : ℝ :=
  (ρ.rnDeriv volume y).toReal * -Real.log (ρ.rnDeriv volume y).toReal

/-- Conditional differential entropy from the Radon–Nikodym derivative of
the conditional law. Used here only for absolutely continuous outputs. -/
def differentialEntropyGiven (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω → W) (Y : Ω → E) : ℝ :=
  ∫ w, ∫ y, entropyIntegrand (condDistrib Y L μ w) y ∂volume ∂μ.map L

private theorem conditional_integrand (hL : Measurable L) (hX : Measurable X)
    (hG : Measurable G) (hg : μ.map G = stdGaussian E)
    (hind : IndepFun (fun ω => (L ω, X ω)) G μ) :
    ∀ᵐ w ∂μ.map L, entropyIntegrand (condDistrib (fun ω => X ω + G ω) L μ w) =ᵐ[volume]
      (fun y => density (condDistrib X L μ w) id y *
        -Real.log (density (condDistrib X L μ w) id y)) := by
  filter_upwards [conditional_law hL hX hG hg hind] with w hw
  filter_upwards [Measure.rnDeriv_withDensity volume
    (measurable_density (μ := condDistrib X L μ w) measurable_id).ennreal_ofReal] with y hy
  rw [entropyIntegrand, hw, hy, ENNReal.toReal_ofReal (density_pos measurable_id y).le]

/-- At finite input power both integrals defining conditional differential
entropy exist. The inner integrand is absolutely integrable for almost
every label, and the resulting entropies are integrable over the labels. -/
theorem integrable_differentialEntropyGiven_add (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) (hG : Measurable G) (hg : μ.map G = stdGaussian E)
    (hind : IndepFun (fun ω => (L ω, X ω)) G μ) :
    (∀ᵐ w ∂μ.map L, Integrable (entropyIntegrand (condDistrib (fun ω => X ω + G ω) L μ w))) ∧
    Integrable (fun w => ∫ y,
      entropyIntegrand (condDistrib (fun ω => X ω + G ω) L μ w) y) (μ.map L) := by
  have he := conditional_integrand hL hX hG hg hind
  have hi' : Integrable (fun x => ‖id x‖ ^ 2) (condDistrib X L μ ∘ₘ μ.map L) := by
    rw [condDistrib_comp_map hL.aemeasurable hX.aemeasurable]
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mpr hi
  constructor
  · filter_upwards [he, Measure.ae_integrable_of_integrable_comp hi'] with w hw hw'
    exact (integrable_entropy measurable_id hw').congr hw.symm
  · refine (conditional_integrable measurable_id hi').congr ?_
    filter_upwards [he] with w hw using integral_congr_ae hw.symm

theorem differentialEntropyGiven_add (hL : Measurable L) (hX : Measurable X)
    (hG : Measurable G) (hg : μ.map G = stdGaussian E)
    (hind : IndepFun (fun ω => (L ω, X ω)) G μ) :
    differentialEntropyGiven μ L (fun ω => X ω + G ω) = entropyGiven μ L X := by
  apply integral_congr_ae
  filter_upwards [conditional_integrand hL hX hG hg hind] with w hw using integral_congr_ae hw

/-- Gaussian entropy continuity for the two actual noisy signals, with
one standard Gaussian independent of the inputs and the label. -/
theorem continuity (hL : Measurable L) (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) (hj : Integrable (fun ω => ‖Y ω‖ ^ 2) μ)
    (hG : Measurable G) (hg : μ.map G = stdGaussian E)
    (hind : IndepFun (fun ω => (L ω, X ω, Y ω)) G μ) :
    |differentialEntropyGiven μ L (fun ω => X ω + G ω) -
      differentialEntropyGiven μ L (fun ω => Y ω + G ω)| ≤
      Real.sqrt (Module.finrank ℝ E) * Real.sqrt (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂μ) +
        (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂μ) / 2 := by
  have hx : IndepFun (fun ω => (L ω, X ω)) G μ :=
    hind.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) measurable_id
  have hy : IndepFun (fun ω => (L ω, Y ω)) G μ :=
    hind.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) measurable_id
  rw [differentialEntropyGiven_add hL hX hG hg hx, differentialEntropyGiven_add hL hY hG hg hy]
  exact entropyGiven_continuity hL hX hY hi hj

/-- Finite-input reduction for an observed channel with arbitrary labels.
The noise and labels remain fixed. Taking one gain equal to zero gives the
single-input terms as well. -/
theorem quantized_observation (hL : Measurable L) (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) (hj : Integrable (fun ω => ‖Y ω‖ ^ 2) μ)
    (hG : Measurable G) (hg : μ.map G = stdGaussian E)
    (hind : IndepFun (fun ω => (L ω, X ω, Y ω)) G μ) (a b : ℝ) :
    Tendsto (fun n => differentialEntropyGiven μ L (fun ω =>
      a • Quantize.quantizer n (X ω) + b • Quantize.quantizer n (Y ω) + G ω)) atTop
      (𝓝 (differentialEntropyGiven μ L (fun ω => a • X ω + b • Y ω + G ω))) := by
  have he (f : E → E) (hf : Measurable f) :
      differentialEntropyGiven μ L (fun ω => a • f (X ω) + b • f (Y ω) + G ω) =
        entropyGiven μ L (fun ω => a • f (X ω) + b • f (Y ω)) := by
    refine differentialEntropyGiven_add hL (by fun_prop) hG hg ?_
    have hm : Measurable (fun p : W × E × E => (p.1, a • f p.2.1 + b • f p.2.2)) := by
      fun_prop
    exact hind.comp hm measurable_id
  have h := he id measurable_id
  simp only [id_eq] at h
  simp_rw [h, he _ (Quantize.quantizer _).measurable]
  exact quantized_combination hL hX hY hi hj a b

end Observation

section Translations

/-- Translating the input translates the output density. Lebesgue measure is
translation invariant, so this leaves the entropy unchanged. -/
theorem entropy_add_const (μ : Measure Ω) (X : Ω → E) (c : E) :
    entropy μ (fun ω => X ω + c) = entropy μ X := by
  have he (y : E) : density μ (fun ω => X ω + c) y = density μ X (y - c) := by
    unfold density
    simp_rw [sub_add_eq_sub_sub_swap]
  unfold entropy
  simp_rw [he]
  exact integral_sub_right_eq_self (fun y => density μ X y * -Real.log (density μ X y)) c

omit [IsProbabilityMeasure μ] in
private theorem entropy_congr {Y : Ω → E} (h : X =ᵐ[μ] Y) : entropy μ X = entropy μ Y := by
  have he : density μ X = density μ Y := by
    funext y
    apply integral_congr_ae
    filter_upwards [h] with ω hω
    rw [hω]
  unfold entropy
  rw [he]

/-- A translation determined by the conditioning label leaves the entropy
unchanged. This includes state centering and subtraction of known signals. -/
theorem entropyGiven_translate {W : Type*} [MeasurableSpace W] {L : Ω → W}
    (hL : Measurable L) (hX : Measurable X) {f : W → E} (hf : Measurable f) :
    entropyGiven μ L (fun ω => X ω + f (L ω)) = entropyGiven μ L X := by
  let T := fun ω => (X ω, f (L ω))
  have hT : Measurable T := hX.prodMk (hf.comp hL)
  have ha : Measurable (fun p : E × E => p.1 + p.2) := by fun_prop
  change entropyGiven μ L ((fun p : E × E => p.1 + p.2) ∘ T) =
    entropyGiven μ L (Prod.fst ∘ T)
  rw [entropyGiven_comp hL hT ha, entropyGiven_comp hL hT measurable_fst]
  apply integral_congr_ae
  filter_upwards [condDistrib_comp (μ := μ) hL.aemeasurable hT.aemeasurable measurable_snd,
    condDistrib_comp_self (μ := μ) hL.aemeasurable hf] with w hw hw'
  have he : (condDistrib T L μ w).map Prod.snd = Measure.dirac (f w) := by
    rw [← Kernel.map_apply _ measurable_snd, ← hw, ← Kernel.deterministic_apply hf]
    exact hw'
  have hp : ∀ᵐ p ∂condDistrib T L μ w, p.2 = f w := by
    apply ae_of_ae_map (p := fun z => z = f w) measurable_snd.aemeasurable
    rw [he]
    simp
  refine Eq.trans (entropy_congr ?_) (entropy_add_const _ Prod.fst (f w))
  filter_upwards [hp] with p h using congrArg (p.1 + ·) h

end Translations

end Letters.Smoothed
