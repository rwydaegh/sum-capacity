import Letters.Channel
import Letters.GaussianChannel
import Letters.Localization
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! The two output losses in the affine identity are finite relative
entropies. The reference variance is fixed at the power budgets, independently
of the powers of the current state. -/

noncomputable section

namespace Letters.OutputDivergence

open MeasureTheory ProbabilityTheory InformationTheory GaussianList Smoothed Channel Sharp
open scoped ENNReal RealInnerProductSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → E} {Y : Θ → E}

private theorem sum_energy (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun w => ‖X w‖ ^ 2) μ) (hj : Integrable (fun w => ‖Y w‖ ^ 2) ν) :
    Integrable (fun w => ‖X w.1 + Y w.2‖ ^ 2) (μ.prod ν) := by
  have hx := (memLp_two_iff_integrable_sq_norm
    (hX.comp measurable_fst).aestronglyMeasurable).mpr (hi.comp_fst ν)
  have hy := (memLp_two_iff_integrable_sq_norm
    (hY.comp measurable_snd).aestronglyMeasurable).mpr (hj.comp_snd μ)
  exact (memLp_two_iff_integrable_sq_norm
    ((hX.comp measurable_fst).add (hY.comp measurable_snd)).aestronglyMeasurable).mp (hx.add hy)

private theorem sum_moment (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun w => ‖X w‖ ^ 2) μ) (hj : Integrable (fun w => ‖Y w‖ ^ 2) ν) :
    (∫ w, ‖X w.1 + Y w.2‖ ^ 2 ∂μ.prod ν) =
      (∫ s, ‖X s‖ ^ 2 ∂μ) + 2 * ⟪∫ s, X s ∂μ, ∫ t, Y t ∂ν⟫ + (∫ t, ‖Y t‖ ^ 2 ∂ν) := by
  have hx := ((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mpr hi).integrable
    (by norm_num)
  have hy := ((memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mpr hj).integrable
    (by norm_num)
  have hc : Integrable (fun w => ⟪X w.1, Y w.2⟫) (μ.prod ν) :=
    hx.op_fst_snd (by fun_prop) ⟨1, fun x y => by
      simpa only [one_mul] using norm_inner_le_norm (𝕜 := ℝ) x y⟩ hy
  have he : (∫ w, ⟪X w.1, Y w.2⟫ ∂μ.prod ν) = ⟪∫ s, X s ∂μ, ∫ t, Y t ∂ν⟫ :=
    integral_prod_bilin (innerSL ℝ) hx hy
  simp_rw [norm_add_sq_real]
  rw [integral_add ((hi.comp_fst ν).fun_add (hc.const_mul 2)) (hj.comp_snd μ),
    integral_add (hi.comp_fst ν) (hc.const_mul 2), integral_const_mul, he,
    integral_fun_fst (fun s => ‖X s‖ ^ 2), integral_fun_snd (fun t => ‖Y t‖ ^ 2),
    probReal_univ, probReal_univ, one_smul, one_smul]

private theorem noise_energy (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Integrable (fun z : E => ‖z‖ ^ 2) (stdGaussian E) :=
  (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp IsGaussian.memLp_two_id

/-- Compare the actual noisy output to an arbitrary isotropic Gaussian.
In particular, no inequality between the signal power and the reference
variance is required. -/
theorem divergence (hX : Measurable X) (hi : Integrable (fun w => ‖X w‖ ^ 2) μ)
    {B : ℝ} (hB : 0 < B) :
    let ρ := (μ.prod (stdGaussian E)).map (fun w => X w.1 + w.2)
    klDiv ρ (gaussian E B) ≠ ∞ ∧
      (klDiv ρ (gaussian E B)).toReal =
        (∫ y, ‖y‖ ^ 2 ∂ρ) / (2 * B) +
          (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi * B) - entropy μ X := by
  intro ρ
  have hm : Measurable (fun w : Ω × E => X w.1 + w.2) :=
    (hX.comp measurable_fst).add measurable_snd
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    hm.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (gaussian E B) := gaussian_probability hB
  have hρ : ρ = volume.withDensity (fun y => ENNReal.ofReal (density μ X y)) :=
    observation_law hX
  have hac : ρ ≪ volume := by rw [hρ]; exact withDensity_absolutelyContinuous _ _
  have hf := (continuous_pdf (E := E) B).measurable.ennreal_ofReal
  have hn : ∀ᵐ y : E, ENNReal.ofReal (GaussianList.pdf B y) ≠ 0 :=
    ae_of_all _ fun y => (ENNReal.ofReal_pos.mpr (pdf_pos hB y)).ne'
  have ha : ρ ≪ gaussian E B := hac.trans (withDensity_absolutelyContinuous' hf.aemeasurable hn)
  have hd : ρ.rnDeriv volume =ᵐ[volume] fun y => ENNReal.ofReal (density μ X y) := by
    rw [hρ]
    exact Measure.rnDeriv_withDensity volume (measurable_density hX).ennreal_ofReal
  let c := (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi * B)
  have he : llr ρ (gaussian E B) =ᵐ[ρ]
      fun y => ‖y‖ ^ 2 / (2 * B) + c - -Real.log (density μ X y) := by
    apply hac.ae_le
    filter_upwards [hd, Measure.rnDeriv_withDensity_right ρ volume hf.aemeasurable hn
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)] with y hy hy'
    change Real.log ((ρ.rnDeriv (volume.withDensity
      (fun z => ENNReal.ofReal (GaussianList.pdf B z))) y).toReal) = _
    rw [hy', hy, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (pdf_pos hB y).le, ENNReal.toReal_ofReal (density_pos hX y).le,
      Real.log_mul (inv_ne_zero (pdf_pos hB y).ne') (density_pos hX y).ne',
      Real.log_inv, GaussianList.pdf, Real.log_div (Real.exp_pos _).ne'
        (show mass E B ≠ 0 by unfold mass; positivity),
      Real.log_exp, mass, Real.log_rpow (by positivity)]
    unfold c
    ring
  have hy : Integrable (fun y : E => ‖y‖ ^ 2) ρ :=
    (integrable_map_measure (by fun_prop) hm.aemeasurable).mpr
      (sum_energy hX measurable_id hi (noise_energy E))
  have hl : Integrable (fun y => -Real.log (density μ X y)) ρ := by
    rw [hρ, integrable_withDensity_iff_integrable_smul'
      (measurable_density hX).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (density_pos hX _).le]
      using integrable_entropy hX hi
  have hl' : (∫ y, -Real.log (density μ X y) ∂ρ) = entropy μ X := by
    rw [hρ, integral_withDensity_eq_integral_toReal_smul (measurable_density hX).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (density_pos hX _).le, entropy]
  have hs := (hy.div_const (2 * B)).fun_add (integrable_const c)
  constructor
  · exact klDiv_ne_top ha ((hs.sub hl).congr he.symm)
  · rw [toReal_klDiv_of_measure_eq ha (by simp), integral_congr_ae he,
      integral_sub hs hl, integral_add (hy.div_const _) (integrable_const _),
      integral_div, integral_const, probReal_univ, one_smul, hl']

end General

variable {n : ℕ}

/-- The output distribution under the channel's product input law and
independent standard Gaussian noise. -/
def law (a : ℝ) (x y : Input n) : Measure (Space n) :=
  ((x.μ.prod y.μ).prod (stdGaussian (Space n))).map
    (fun w => x.X w.1.1 + a • y.X w.1.2 + w.2)

private theorem measurable_sum (a : ℝ) (x y : Input n) :
    Measurable (fun w : x.Ω × y.Ω => x.X w.1 + a • y.X w.2) :=
  (x.measurable_X.comp measurable_fst).add ((y.measurable_X.comp measurable_snd).const_smul a)

private theorem measurable_observation (a : ℝ) (x y : Input n) :
    Measurable (fun w : (x.Ω × y.Ω) × Space n => x.X w.1.1 + a • y.X w.1.2 + w.2) :=
  ((measurable_sum a x y).comp measurable_fst).add measurable_snd

instance law_probability (a : ℝ) (x y : Input n) : IsProbabilityMeasure (law a x y) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_observation a x y).aemeasurable).mpr
    inferInstance

private theorem scaled_energy (a : ℝ) (y : Input n) :
    Integrable (fun t => ‖a • y.X t‖ ^ 2) y.μ := by
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact y.energy.const_mul _

theorem signal_energy (a : ℝ) (x y : Input n) :
    Integrable (fun w => ‖x.X w.1 + a • y.X w.2‖ ^ 2) (x.μ.prod y.μ) :=
  sum_energy (Y := fun t => a • y.X t) x.measurable_X (y.measurable_X.const_smul a) x.energy (scaled_energy a y)

/-- The output second moment includes the full noise energy. -/
theorem law_moment (hn : 0 < n) (a : ℝ) (x y : Input n)
    (hx : (∫ s, x.X s ∂x.μ) = 0) (hy : (∫ t, y.X t ∂y.μ) = 0) :
    (∫ z, ‖z‖ ^ 2 ∂law a x y) = (n : ℝ) * (1 + x.power + a ^ 2 * y.power) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hz := sum_moment (measurable_sum a x y) measurable_id
    (signal_energy a x y) (noise_energy (Space n))
  simp only [id_eq, integral_id_stdGaussian, inner_zero_right, mul_zero, add_zero,
    MarkFisher.second, Space, finrank_euclideanSpace_fin] at hz
  have hs := sum_moment x.measurable_X
    (show Measurable (fun t => a • y.X t) from y.measurable_X.const_smul a)
    x.energy (scaled_energy a y)
  rw [hx, integral_smul, hy, smul_zero, inner_zero_right, mul_zero, add_zero] at hs
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul] at hs
  unfold law Input.power
  rw [integral_map (measurable_observation a x y).aemeasurable (by fun_prop), hz, hs]
  field_simp
  ring

/-- The output in units of its budget standard deviation. -/
def normalized (a : ℝ) (x y : Input n) (B : ℝ) : Measure (Space n) :=
  (law a x y).map (fun z => (Real.sqrt B)⁻¹ • z)

instance normalized_probability (a : ℝ) (x y : Input n) (B : ℝ) :
    IsProbabilityMeasure (normalized a x y B) :=
  (Measure.isProbabilityMeasure_map_iff (show Measurable
    (fun z : Space n => (Real.sqrt B)⁻¹ • z) by fun_prop).aemeasurable).mpr
    inferInstance

/-- The same change of units on both distributions preserves the divergence. -/
theorem normalized_kl (a : ℝ) (x y : Input n) {B : ℝ} (hB : 0 < B) :
    klDiv (normalized a x y B) (stdGaussian (Space n)) =
      klDiv (law a x y) (gaussian (Space n) B) := by
  let : IsProbabilityMeasure (gaussian (Space n) B) := gaussian_probability hB
  have hf : Measurable (fun z : Space n => (Real.sqrt B)⁻¹ • z) := by fun_prop
  have hg : Measurable (fun z : Space n => Real.sqrt B • z) := by fun_prop
  have hb := (Real.sqrt_pos.mpr hB).ne'
  unfold normalized
  apply le_antisymm
  · have h := klDiv_map_le (law a x y) (gaussian (Space n) B) hf
    have he : (gaussian (Space n) B).map (fun z => (Real.sqrt B)⁻¹ • z) =
        stdGaussian (Space n) := by
      rw [gaussian_eq_map _ hB, Measure.map_map hf hg]
      simp only [Function.comp_def, smul_smul, inv_mul_cancel₀ hb, one_smul, Measure.map_id']
    rwa [he] at h
  · have h := klDiv_map_le (normalized a x y B) (stdGaussian (Space n)) hg
    unfold normalized at h
    rw [Measure.map_map hg hf, ← gaussian_eq_map _ hB] at h
    simp only [Function.comp_def, smul_smul, mul_inv_cancel₀ hb, one_smul, Measure.map_id'] at h
    exact h

def loss (a : ℝ) (x y : Input n) (B : ℝ) : ℝ :=
  2 / (n : ℝ) * (klDiv (law a x y) (gaussian (Space n) B)).toReal

theorem loss_nonneg (a : ℝ) (x y : Input n) (B : ℝ) : 0 ≤ loss a x y B := by
  unfold loss
  positivity

theorem loss_eq (hn : 0 < n) (a : ℝ) (x y : Input n) {B : ℝ} (hB : 0 < B) :
    n * loss a x y B = 2 * (klDiv (normalized a x y B) (stdGaussian (Space n))).toReal := by
  have hn' : 0 < (n : ℝ) := by positivity
  rw [loss, normalized_kl a x y hB]
  field_simp

def noise (n : ℕ) := entropy (stdGaussian (Space n)) (fun _ => (0 : Space n))

/-- Doubled output entropy per use, relative to standard Gaussian noise. -/
def H (a : ℝ) (x y : Input n) := 2 / (n : ℝ) * (output a x y false false - noise n)

theorem noise_eq (n : ℕ) :
    noise n = (n : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) := by
  have hzero : (stdGaussian (Space n)).map (fun _ => (0 : Space n)) =
      (stdGaussian (Space n)).map (fun z => Real.sqrt 0 • z) := by simp
  rw [noise, GaussianChannel.entropy_gaussian_explicit measurable_const le_rfl hzero]
  simp [Space]

theorem output_eq (a : ℝ) (x y : Input n) :
    output a x y false false = entropy (x.μ.prod y.μ) (fun w => x.X w.1 + a • y.X w.2) :=
  GaussianChannel.entropyGiven_indep measurable_const (measurable_sum a x y)
    (indepFun_const_right _ ())

/-- The state powers enter linearly when the Gaussian variance is fixed. -/
theorem output_identity (hn : 0 < n) (a : ℝ) (x y : Input n)
    (hx : (∫ s, x.X s ∂x.μ) = 0) (hy : (∫ t, y.X t ∂y.μ) = 0)
    {B : ℝ} (hB : 0 < B) :
    klDiv (law a x y) (gaussian (Space n) B) ≠ ∞ ∧
      H a x y = Real.log B + ((1 + x.power + a ^ 2 * y.power) / B - 1) - loss a x y B := by
  have hn' : 0 < (n : ℝ) := by positivity
  obtain ⟨hf, he⟩ := divergence (measurable_sum a x y) (signal_energy a x y) hB
  refine ⟨hf, ?_⟩
  change (klDiv (law a x y) (gaussian (Space n) B)).toReal =
    (∫ z, ‖z‖ ^ 2 ∂law a x y) / (2 * B) + (Module.finrank ℝ (Space n) : ℝ) / 2 *
      Real.log (2 * Real.pi * B) - _ at he
  rw [law_moment hn a x y hx hy, show Module.finrank ℝ (Space n) = n by simp [Space],
    Real.log_mul (show 2 * Real.pi ≠ 0 by positivity) hB.ne'] at he
  rw [H, loss, he, output_eq, noise_eq]
  field_simp
  ring

theorem output_cap (hn : 0 < n) (a : ℝ) (x y : Input n)
    (hx : (∫ s, x.X s ∂x.μ) = 0) (hy : (∫ t, y.X t ∂y.μ) = 0) :
    H a x y ≤ Real.log (1 + x.power + a ^ 2 * y.power) := by
  have hp : 0 ≤ x.power := div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  have hq : 0 ≤ y.power := div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  have hB : 0 < 1 + x.power + a ^ 2 * y.power := by positivity
  rw [(output_identity hn a x y hx hy hB).2, div_self hB.ne', sub_self, add_zero]
  exact sub_le_self _ (loss_nonneg _ _ _ _)

/-- The private increment at one receiver less the entropy gain from
that user's signal at the other receiver. -/
def privateGain (a b : ℝ) (x y : Input n) :=
  row a x y true true - 2 / (n : ℝ) * (residual b y x - noise n)

def gap (g a b : ℝ) (x y : Input n) :=
  Price.L g - privateGain a b x y - privateGain b a y x

theorem S_eq (a b : ℝ) (x y : Input n) :
    (rows a b x y).S = H a x y + privateGain b a y x := by
  simp only [Rows.S, rows, H, privateGain, row]
  ring

theorem T_eq (a b : ℝ) (x y : Input n) :
    (rows a b x y).T = H b y x + privateGain a b x y :=
  S_eq b a y x

/-- Statewise affine identity at the budget powers. Signs of the two gains
may differ. No Gaussian assumption on either input is used. -/
theorem affine (hn : 0 < n) (x y : Input n)
    (hx : (∫ s, x.X s ∂x.μ) = 0) (hy : (∫ t, y.X t ∂y.μ) = 0)
    {a b g P Q : ℝ} (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (rows a b x y).S + (rows a b x y).T =
      Localization.Λ g P Q x.power y.power - loss a x y (B₁ g P Q) -
        loss b y x (B₂ g P Q) - gap g a b x y := by
  have hg : 0 ≤ g := ha ▸ sq_nonneg a
  have h₁ : 0 < B₁ g P Q := by unfold B₁; positivity
  have h₂ : 0 < B₂ g P Q := by unfold B₂; positivity
  rw [S_eq, T_eq, (output_identity hn a x y hx hy h₁).2,
    (output_identity hn b y x hy hx h₂).2, ha, hb,
    Localization.affine_ratios h₁ h₂, gap, Comparison.ref]
  unfold B₁ B₂
  ring

end Letters.OutputDivergence

