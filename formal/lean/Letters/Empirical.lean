import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Entropy cost of revealing the random list

Use the unconditional output law `ν` as reference measure. For the densities in
the vector construction, `L v y = p_v(y) / p(y)` and `ν(dy) = p(y) dy`. Thus
integrating `(L v y - 1)^2` against `ν` gives the chi-square divergence in the
paper. We allow zero densities and infinite expected chi-square divergence.
-/

noncomputable section

namespace Letters.Empirical

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal

variable {ι Ω S Y : Type*} [Fintype ι] [MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y}

/-- Scalar comparison, including the endpoint where the density vanishes. -/
theorem klFun_le_sq {x : ℝ} (hx : 0 ≤ x) : klFun x ≤ (x - 1) ^ 2 := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, klFun_zero]
    simp
  rw [klFun_apply]
  calc
    _ ≤ x * (x - 1) + 1 - x := by
      exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hx) le_rfl) le_rfl
    _ = _ := by ring

/-- Average of a nonempty finite list, as a function on its sample space. -/
def mean (X : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, X i ω

omit [MeasurableSpace Ω] in
theorem mean_nonneg {X : ι → Ω → ℝ} (h : ∀ i ω, 0 ≤ X i ω) (ω : Ω) :
    0 ≤ mean X ω :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun i _ => h i ω)

theorem integral_mean_eq_one [Nonempty ι] {X : ι → Ω → ℝ}
    (h : ∀ i, ∫ ω, X i ω ∂μ = 1) : ∫ ω, mean X ω ∂μ = 1 := by
  unfold mean
  rw [integral_const_mul, integral_finsetSum univ (fun i _ => integrable_of_integral_eq_one (h i))]
  simp [h, Fintype.card_ne_zero]

section Variance

variable [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}

/-- The covariance expansion has one surviving term for each diagonal index.
Pairwise independence is enough. -/
theorem variance_mean (k : ι) (hpair : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hlaw : ∀ i, IdentDistrib (X k) (X i) μ μ) (h2 : MemLp (X k) 2 μ) :
    variance (mean X) μ = variance (X k) μ / Fintype.card ι := by
  have hXi (i : ι) := (hlaw i).memLp_snd h2
  have hdiag (i : ι) : ∑ j, covariance (X i) (X j) μ = variance (X k) μ := by
    rw [sum_eq_single_of_mem i (mem_univ i), covariance_self (hXi i).aemeasurable]
    · exact (hlaw i).variance_eq.symm
    · exact fun j _ hji => (hpair hji.symm).covariance_eq_zero (hXi i) (hXi j)
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by
    let : Nonempty ι := ⟨k⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold mean
  rw [variance_const_mul, variance_fun_sum hXi]
  simp only [hdiag, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- Extended variance cannot become finite by averaging nonnegative entries
when one entry has infinite second moment. -/
theorem evariance_mean (k : ι) (hn : ∀ i ω, 0 ≤ X i ω)
    (hpair : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hlaw : ∀ i, IdentDistrib (X k) (X i) μ μ) :
    evariance (mean X) μ = evariance (X k) μ / Fintype.card ι := by
  let : Nonempty ι := ⟨k⟩
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  by_cases h2 : MemLp (X k) 2 μ
  · have hm : MemLp (mean X) 2 μ :=
      (memLp_finsetSum univ (fun i _ => (hlaw i).memLp_snd h2)).const_mul _
    rw [← ofReal_variance hm, variance_mean k hpair hlaw h2, ENNReal.ofReal_div_of_pos hc,
      ofReal_variance h2, ENNReal.ofReal_natCast]
  · have hm : ¬ MemLp (mean X) 2 μ := by
      intro h
      apply h2
      refine (h.const_mul (Fintype.card ι : ℝ)).mono'
        (hlaw k).aemeasurable_fst.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hn k ω), mean, ← mul_assoc, mul_inv_cancel₀ hc.ne',
        one_mul]
      exact single_le_sum (fun i _ => hn i ω) (mem_univ k)
    have hmeas : AEStronglyMeasurable (mean X) μ := by
      have hX (i : ι) := (hlaw i).aemeasurable_snd.aestronglyMeasurable
      unfold mean
      fun_prop
    rw [evariance_eq_top hmeas hm,
      evariance_eq_top (hlaw k).aemeasurable_fst.aestronglyMeasurable h2,
      ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)]

/-- At each fixed observation the density ratios have mean one over lists. -/
theorem centered_mean_sq (k : ι) (hn : ∀ i ω, 0 ≤ X i ω)
    (hpair : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hlaw : ∀ i, IdentDistrib (X k) (X i) μ μ) (hu : ∫ ω, X k ω ∂μ = 1) :
    ∫⁻ ω, ENNReal.ofReal ((mean X ω - 1) ^ 2) ∂μ =
      (∫⁻ ω, ENNReal.ofReal ((X k ω - 1) ^ 2) ∂μ) / Fintype.card ι := by
  let : Nonempty ι := ⟨k⟩
  have h := evariance_mean k hn hpair hlaw
  have hmean := integral_mean_eq_one (X := X) (fun i => (hlaw i).integral_eq.symm.trans hu)
  rwa [evariance_eq_lintegral_ofReal, evariance_eq_lintegral_ofReal, hmean, hu] at h

end Variance

/-- Chi-square divergence of a density relative to the reference law. -/
def chiSq (ν : Measure Y) (f : Y → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((f y - 1) ^ 2) ∂ν

private theorem lintegral_one {f : Y → ℝ} (hn : ∀ y, 0 ≤ f y)
    (hu : ∫ y, f y ∂ν = 1) : ∫⁻ y, ENNReal.ofReal (f y) ∂ν = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hu)
    (ae_of_all _ hn), hu, ENNReal.ofReal_one]

/-- The probability law defined by a density ratio. -/
def output (ν : Measure Y) (f : Y → ℝ) : Measure Y :=
  ν.withDensity (fun y => ENNReal.ofReal (f y))

theorem output_probability {f : Y → ℝ} (hn : ∀ y, 0 ≤ f y) (hu : ∫ y, f y ∂ν = 1) :
    IsProbabilityMeasure (output ν f) := by
  constructor
  rw [output, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_one hn hu]

private theorem kl_formula [IsFiniteMeasure ν] {f : Y → ℝ}
    (hm : Measurable f) (hn : ∀ y, 0 ≤ f y) (hprob : IsProbabilityMeasure (output ν f)) :
    klDiv (output ν f) ν = ∫⁻ y, ENNReal.ofReal (klFun (f y)) ∂ν := by
  have hac : output ν f ≪ ν := withDensity_absolutelyContinuous _ _
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity ν hm.ennreal_ofReal] with y hy
  rw [output, hy, ENNReal.toReal_ofReal (hn y)]

theorem klDiv_le_chiSq [IsFiniteMeasure ν] {f : Y → ℝ}
    (hm : Measurable f) (hn : ∀ y, 0 ≤ f y) (hu : ∫ y, f y ∂ν = 1) :
    klDiv (output ν f) ν ≤ chiSq ν f := by
  rw [kl_formula hm hn (output_probability hn hu)]
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (klFun_le_sq (hn y))

private theorem chi_swap [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → Y → ℝ} (hm : Measurable (Function.uncurry f)) :
    ∫⁻ ω, chiSq ν (f ω) ∂μ = ∫⁻ y, ∫⁻ ω, ENNReal.ofReal ((f ω y - 1) ^ 2) ∂μ ∂ν :=
  lintegral_lintegral_swap (f := fun ω y => ENNReal.ofReal ((f ω y - 1) ^ 2))
    ((hm.sub measurable_const).pow_const (2 : ℕ)).ennreal_ofReal.aemeasurable

/-- A list of random entries, and the channel density for each entry relative
to the unconditional output law. The list is indexed by any finite type. -/
structure Ensemble (ι S : Type*) [MeasurableSpace S] (μ : Measure Ω) (ν : Measure Y) where
  k : ι
  V : ι → Ω → S
  L : S → Y → ℝ
  measurable_V : ∀ i, Measurable (V i)
  measurable_L : Measurable (Function.uncurry L)
  nonneg : ∀ v y, 0 ≤ L v y
  normalized : ∀ v, ∫ y, L v y ∂ν = 1
  unbiased : ∀ᵐ y ∂ν, ∫ ω, L (V k ω) y ∂μ = 1
  pair : Pairwise fun i j => IndepFun (V i) (V j) μ
  same : ∀ i, IdentDistrib (V k) (V i) μ μ

namespace Ensemble

variable (e : Ensemble ι S μ ν)

/-- Conditional density given the list, for a uniform choice of transmitted index. -/
def ratio (ω : Ω) : Y → ℝ := mean (fun i => e.L (e.V i ω))

theorem ratio_nonneg (ω : Ω) (y : Y) : 0 ≤ e.ratio ω y :=
  mean_nonneg (fun i => e.nonneg (e.V i ω)) y

theorem ratio_normalized (ω : Ω) : ∫ y, e.ratio ω y ∂ν = 1 := by
  let : Nonempty ι := ⟨e.k⟩
  exact integral_mean_eq_one (fun i => e.normalized (e.V i ω))

omit [Fintype ι] in
theorem measurable_entry (i : ι) :
    Measurable (Function.uncurry fun ω y => e.L (e.V i ω) y) :=
  e.measurable_L.comp (((e.measurable_V i).comp measurable_fst).prodMk measurable_snd)

theorem measurable_ratio : Measurable (Function.uncurry e.ratio) := by
  have h (i : ι) : Measurable (fun z : Ω × Y => e.L (e.V i z.1) z.2) := e.measurable_entry i
  change Measurable (fun z : Ω × Y =>
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, e.L (e.V i z.1) z.2)
  fun_prop

theorem measurable_ratio_at (ω : Ω) : Measurable (e.ratio ω) :=
  e.measurable_ratio.comp (measurable_const.prodMk measurable_id)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Tonelli interchanges output and list integration. At each output we can
apply the scalar variance identity to the independent density ratios. -/
theorem expected_chiSq :
    ∫⁻ ω, chiSq ν (e.ratio ω) ∂μ =
      (∫⁻ ω, chiSq ν (e.L (e.V e.k ω)) ∂μ) / Fintype.card ι := by
  let : Nonempty ι := ⟨e.k⟩
  have hcard : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [chi_swap e.measurable_ratio, chi_swap (e.measurable_entry e.k), div_eq_mul_inv,
    ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hcard)]
  refine lintegral_congr_ae ?_
  filter_upwards [e.unbiased] with y hy
  have hymeas : Measurable (fun v => e.L v y) :=
    e.measurable_L.comp (measurable_id.prodMk measurable_const)
  exact centered_mean_sq (X := fun i ω => e.L (e.V i ω) y) e.k
    (fun i ω => e.nonneg (e.V i ω) y) (fun _ _ hij => (e.pair hij).comp hymeas hymeas)
    (fun i => (e.same i).comp hymeas) hy

/-- Expected relative entropy costs at most one entry's expected chi-square
divergence divided by the number of entries. -/
theorem expected_klDiv_le :
    ∫⁻ ω, klDiv (output ν (e.ratio ω)) ν ∂μ ≤
      (∫⁻ ω, chiSq ν (e.L (e.V e.k ω)) ∂μ) / Fintype.card ι := by
  rw [← e.expected_chiSq]
  exact lintegral_mono fun ω =>
    klDiv_le_chiSq (e.measurable_ratio_at ω) (e.ratio_nonneg ω) (e.ratio_normalized ω)

/-- Joint law of the list experiment and its observed output. -/
def joint : Measure (Ω × Y) := output (μ.prod ν) (Function.uncurry e.ratio)

theorem joint_fst : e.joint.fst = μ := by
  ext s hs
  rw [Measure.fst_apply hs, joint, output, withDensity_apply _ (measurable_fst hs),
    ← Set.prod_univ, setLIntegral_prod _ e.measurable_ratio.ennreal_ofReal.aemeasurable,
    Measure.restrict_univ]
  change ∫⁻ ω in s, ∫⁻ y, ENNReal.ofReal (e.ratio ω y) ∂ν ∂μ = μ s
  have h (ω : Ω) := lintegral_one (e.ratio_nonneg ω) (e.ratio_normalized ω)
  simp only [h, setLIntegral_const, one_mul]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem ratio_unbiased : ∀ᵐ y ∂ν, ∫ ω, e.ratio ω y ∂μ = 1 := by
  let : Nonempty ι := ⟨e.k⟩
  filter_upwards [e.unbiased] with y hy
  have hymeas : Measurable (fun v => e.L v y) :=
    e.measurable_L.comp (measurable_id.prodMk measurable_const)
  exact integral_mean_eq_one (X := fun i ω => e.L (e.V i ω) y)
    (fun i => ((e.same i).comp hymeas).integral_eq.symm.trans hy)

theorem joint_snd : e.joint.snd = ν := by
  ext t ht
  rw [Measure.snd_apply ht, joint, output, withDensity_apply _ (measurable_snd ht),
    ← Set.univ_prod, setLIntegral_prod_symm _ e.measurable_ratio.ennreal_ofReal.aemeasurable,
    Measure.restrict_univ]
  calc
    _ = ∫⁻ _ in t, (1 : ℝ≥0∞) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae e.ratio_unbiased] with y hy
      exact lintegral_one (fun ω => e.ratio_nonneg ω y) hy
    _ = ν t := by simp

theorem joint_probability : IsProbabilityMeasure e.joint := by
  constructor
  rw [← Measure.fst_univ, e.joint_fst, measure_univ]

/-- Mutual information defined by relative entropy of the joint law against
the product of its marginals. -/
def information : ℝ≥0∞ := klDiv e.joint (e.joint.fst.prod e.joint.snd)

/-- The density of the joint law against its product reference is precisely
the conditional ratio. Tonelli gives the conditional expression for information. -/
theorem information_eq_expected_klDiv :
    e.information = ∫⁻ ω, klDiv (output ν (e.ratio ω)) ν ∂μ := by
  rw [information, e.joint_fst, e.joint_snd, joint,
    kl_formula e.measurable_ratio (fun z => e.ratio_nonneg z.1 z.2) e.joint_probability,
    lintegral_prod (fun z => ENNReal.ofReal (klFun (Function.uncurry e.ratio z)))
      (measurable_klFun.comp e.measurable_ratio).ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun ω => ?_
  exact (kl_formula (e.measurable_ratio_at ω) (e.ratio_nonneg ω)
    (output_probability (e.ratio_nonneg ω) (e.ratio_normalized ω))).symm

theorem information_le :
    e.information ≤ (∫⁻ ω, chiSq ν (e.L (e.V e.k ω)) ∂μ) / Fintype.card ι := by
  rw [e.information_eq_expected_klDiv]
  exact e.expected_klDiv_le

/-- Doubled nats per coordinate in the paper, when `N * M = P`. -/
theorem normalized_information_le {N P : ℕ} (hP : N * Fintype.card ι = P)
    {C : ℝ≥0∞} (hC : ∫⁻ ω, chiSq ν (e.L (e.V e.k ω)) ∂μ ≤ C) :
    2 * e.information / N ≤ 2 * C / P := by
  calc
    _ ≤ 2 * (C / Fintype.card ι) / N :=
      ENNReal.div_le_div_right (mul_le_mul' le_rfl
        (e.information_le.trans (ENNReal.div_le_div_right hC _))) _
    _ = _ := by
      rw [← hP, Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
          (Or.inl (ENNReal.natCast_ne_top _))]
      ac_rfl

end Ensemble

end Letters.Empirical
