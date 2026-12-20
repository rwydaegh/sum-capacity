import Letters.ScalarMoments
import Letters.Projection
import Letters.Standard
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Projected output moments after clipping

Test the monomial cut off at height `P^(1/20)`. The KL estimate for bounded
tests costs `P^(-1/4)` times this height. Beyond the cutoff the noise must
dominate the clipped shift, so a Gaussian moment of order `5*j` suffices.
All constants are independent of the direction and the dimension. -/

noncomputable section
namespace Letters.OutputMoments
open MeasureTheory ProbabilityTheory InformationTheory Filter Asymptotics
open MomentRecovery ScalarMoments
open scoped ENNReal NNReal RealInnerProductSpace

section Tests

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D R : ℝ} {f : α → ℝ}

private theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : |y| ≤ D) (hd : D ≤ 1) :
    x * y ≤ klFun x + (y + D ^ 2) := by
  have he := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hy.trans hd))
  have hs : y ^ 2 ≤ D ^ 2 := sq_le_sq.mpr (hy.trans (le_abs_self D))
  rw [klFun_apply]
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    linarith [Real.exp_pos y]
  have hi := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y - Real.log x)) h.le
  rw [Real.exp_sub, Real.exp_log h, div_mul_cancel₀ _ h.ne'] at hi
  linarith

private theorem bounded_integrable (μ : Measure α) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ R) : Integrable f μ :=
  (integrable_const R).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)

private theorem test_upper (hf : Measurable f) (hb : ∀ x, |f x| ≤ D)
    (hd : D ≤ 1) (hk : klDiv μ ν ≤ ENNReal.ofReal (D ^ 2)) :
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) ≤ 2 * D ^ 2 := by
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk)
  have hc := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
  rw [ENNReal.toReal_ofReal (sq_nonneg _), toReal_klDiv_eq_integral_klFun hac] at hc
  have ht := (integrable_klFun_rnDeriv_iff hac).mpr hi
  have hu := bounded_integrable μ hf hb
  have hv := bounded_integrable ν hf hb
  have h := integral_mono ((integrable_toReal_rnDeriv_mul_iff hac).mpr hu)
    (ht.add (hv.add (integrable_const (D ^ 2))))
    (fun x => tangent ENNReal.toReal_nonneg (hb x) hd)
  rw [integral_toReal_rnDeriv_mul hac, integral_add' ht (hv.add (integrable_const _)),
    integral_add' hv (integrable_const _), integral_const, probReal_univ, one_smul] at h
  linarith

/-- Bounded tests against a reference law, with the square-root KL rate. -/
theorem bounded_test (hf : Measurable f) (hb : ∀ x, |f x| ≤ R) (hr : 0 < R)
    (hd : 0 < D) (hd' : D ≤ 1) (hk : klDiv μ ν ≤ ENNReal.ofReal (D ^ 2)) :
    |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ 2 * D * R := by
  let c := D / R
  have hc : 0 < c := div_pos hd hr
  have hb' (x : α) : |c * f x| ≤ D := by
    rw [abs_mul, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left (hb x) hc.le).trans_eq (div_mul_cancel₀ _ hr.ne')
  have hp := test_upper (measurable_const.mul hf) hb' hd' hk
  have hn := test_upper (measurable_const.mul hf).neg
    (fun x => (abs_neg _).le.trans (hb' x)) hd' hk
  simp only [Pi.neg_apply, Pi.mul_apply, integral_neg, integral_const_mul] at hp hn
  apply le_of_mul_le_mul_left _ hc
  rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, mul_sub]
  have h : c * (2 * D * R) = 2 * D ^ 2 := by unfold c; field_simp
  rw [h, abs_le]
  constructor <;> linarith

end Tests

section Coupling

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X U : Ω → ℝ} {Y : Ω' → ℝ} {D R : ℝ} {f : ℝ → ℝ}

/-- The clipping error only uses the event on which the scalar output changes. -/
theorem alteration (hx : Measurable X) (hu : Measurable U)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ R) :
    |(∫ ω, f (X ω) ∂μ) - (∫ ω, f (U ω) ∂μ)| ≤ 2 * R * μ.real {ω | X ω ≠ U ω} := by
  let A := {ω | X ω ≠ U ω}
  have hm : MeasurableSet A := (measurableSet_eq_fun hx hu).compl
  have hi := bounded_integrable μ (hf.comp hx) (fun ω => hb (X ω))
  have hj := bounded_integrable μ (hf.comp hu) (fun ω => hb (U ω))
  simp only [Function.comp_def] at hi hj
  rw [← integral_sub hi hj, ← Real.norm_eq_abs, ← integral_indicator_one hm,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((integrable_const (1 : ℝ)).indicator hm).const_mul _)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  by_cases ha : ω ∈ A
  · rw [Set.indicator_of_mem ha, Pi.one_apply]
    exact (abs_sub _ _).trans (by linarith [hb (X ω), hb (U ω)])
  · have he : X ω = U ω := not_ne_iff.mp ha
    rw [Set.indicator_of_notMem ha]
    simp [he]

/-- Comparison of a bounded test on the clipped output with its reference.
The KL hypothesis is on the original output. -/
theorem compare_test (hx : Measurable X) (hu : Measurable U) (hy : Measurable Y)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ R) (hr : 0 < R)
    (hd : 0 < D) (hd' : D ≤ 1) (ha : μ.real {ω | X ω ≠ U ω} ≤ D)
    (hk : klDiv (μ.map U) (ν.map Y) ≤ ENNReal.ofReal (D ^ 2)) :
    |(∫ ω, f (X ω) ∂μ) - (∫ ω, f (Y ω) ∂ν)| ≤ 4 * D * R := by
  let : IsProbabilityMeasure (μ.map U) :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (ν.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  have h := bounded_test hf hb hr hd hd' hk
  rw [integral_map hu.aemeasurable hf.aestronglyMeasurable,
    integral_map hy.aemeasurable hf.aestronglyMeasurable] at h
  have hc := (alteration (μ := μ) hx hu hf hb).trans
    (mul_le_mul_of_nonneg_left ha (by positivity))
  exact (abs_sub_le _ (∫ ω, f (U ω) ∂μ) _).trans (by linarith)

end Coupling

section Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ≥0}

def gaussianBound (n : ℕ) := 2 * Real.exp (3 / 2) * (n.factorial : ℝ)

/-- Absolute moments are bounded uniformly for all centered Gaussian
laws of variance at most three, including zero variance. -/
theorem gaussian_moment (hz : HasLaw Z (gaussianReal 0 v) μ) (hv : (v : ℝ) ≤ 3) (n : ℕ) :
    Integrable (fun ω => |Z ω| ^ n) μ ∧ (∫ ω, |Z ω| ^ n ∂μ) ≤ gaussianBound n := by
  have ip := hz.integrable_comp (integrable_exp_mul_gaussianReal 1)
  have im := hz.integrable_comp (integrable_exp_mul_gaussianReal (-1))
  let F (ω : Ω) := (Real.exp (1 * Z ω) + Real.exp (-1 * Z ω)) * (n.factorial : ℝ)
  have hi : Integrable F μ := (ip.add im).mul_const _
  have hb (ω : Ω) : |Z ω| ^ n ≤ F ω := by
    have hh := (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp
      (Real.pow_div_factorial_le_exp _ (abs_nonneg (Z ω)) n)
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rcases le_total 0 (Z ω) with h | h
    · rw [abs_of_nonneg h, one_mul]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h, neg_one_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have ht : Integrable (fun ω => |Z ω| ^ n) μ := by
    simp only [← Real.norm_eq_abs]
    refine hi.mono' ((measurable_norm.pow_const n).comp_aemeasurable hz.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simpa only [Real.norm_eq_abs] using hb ω
  refine ⟨ht, (integral_mono ht hi hb).trans ?_⟩
  simp only [Function.comp_def] at ip im
  unfold F gaussianBound
  rw [integral_mul_const, integral_add ip im]
  change (mgf Z μ 1 + mgf Z μ (-1)) * _ ≤ _
  rw [mgf_gaussianReal hz, mgf_gaussianReal hz]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [two_mul]
  exact add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))

end Gaussian

section Cutoff

variable {R C : ℝ} {j : ℕ}

def test (j : ℕ) (R x : ℝ) := if |x ^ j| ≤ R then x ^ j else 0

theorem test_measurable (j : ℕ) (R : ℝ) : Measurable (test j R) := by
  unfold test
  apply Measurable.ite _ (measurable_id.pow_const j) measurable_const
  simp only [← Real.norm_eq_abs]
  exact measurableSet_le (measurable_id.pow_const j).norm measurable_const

theorem test_le (j : ℕ) (hr : 0 ≤ R) (x : ℝ) : |test j R x| ≤ R := by
  unfold test
  split
  · assumption
  · rwa [abs_zero]

private theorem residual {x z : ℝ} (hs : |x - z| ≤ C) (hr : 0 < R)
    (hc : (2 * C) ^ j ≤ R) :
    |x ^ j - test j R x| ≤ (2 ^ (j * 5) / R ^ 4) * |z| ^ (j * 5) := by
  unfold test
  split
  · rw [sub_self, abs_zero]
    positivity
  next h =>
    rw [sub_zero, abs_pow]
    rw [abs_pow, not_le] at h
    have hc' : 0 ≤ C := (abs_nonneg _).trans hs
    have hx : 2 * C < |x| := by
      by_contra! hh
      exact h.not_ge ((pow_le_pow_left₀ (abs_nonneg x) hh j).trans hc)
    have hz : |x| ≤ 2 * |z| := by
      have hh := abs_add_le (x - z) z
      rw [sub_add_cancel] at hh
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← mul_pow, pow_mul]
    calc
      _ ≤ |x| ^ j * (|x| ^ j) ^ 4 := by gcongr
      _ = (|x| ^ j) ^ 5 := by ring
      _ ≤ _ := by gcongr

def tailBound (j : ℕ) := (2 : ℝ) ^ (j * 5) * gaussianBound (j * 5)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Z : Ω → ℝ} {v : ℝ≥0}

/-- For a bounded shift of Gaussian noise, bound the truncation error and
obtain integrability at the same time. The shift may depend on the noise. -/
theorem cutoff (hx : Measurable X) (hz : HasLaw Z (gaussianReal 0 v) μ) (hv : (v : ℝ) ≤ 3)
    (hs : ∀ᵐ ω ∂μ, |X ω - Z ω| ≤ C) (hr : 0 < R) (hc : (2 * C) ^ j ≤ R) :
    Integrable (fun ω => X ω ^ j) μ ∧
    |moment μ X j - (∫ ω, test j R (X ω) ∂μ)| ≤ tailBound j / R ^ 4 := by
  obtain ⟨hi, hb⟩ := gaussian_moment hz hv (j * 5)
  let a := (2 : ℝ) ^ (j * 5) / R ^ 4
  have ha : 0 ≤ a := by unfold a; positivity
  have he : ∀ᵐ ω ∂μ, ‖X ω ^ j - test j R (X ω)‖ ≤ a * |Z ω| ^ (j * 5) := by
    filter_upwards [hs] with ω hw
    rw [Real.norm_eq_abs]
    exact residual hw hr hc
  have hm : Measurable (fun ω => test j R (X ω)) := (test_measurable j R).comp hx
  have ht := bounded_integrable μ hm (fun ω => test_le j hr.le (X ω))
  have hd : Integrable (fun ω => X ω ^ j - test j R (X ω)) μ :=
    (hi.const_mul a).mono' ((hx.pow_const j).sub hm).aestronglyMeasurable he
  have hp : Integrable (fun ω => X ω ^ j) μ := by
    exact (hd.add ht).congr (ae_of_all _ fun _ => sub_add_cancel _ _)
  refine ⟨hp, ?_⟩
  rw [ScalarMoments.moment, ← integral_sub hp ht, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul a) he).trans ?_
  rw [integral_const_mul, tailBound, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left hb ha

end Cutoff

section Comparison

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X U Z : Ω → ℝ} {Y : Ω' → ℝ} {v w : ℝ≥0} {D R C : ℝ} {j : ℕ}

/-- A finite-scale moment estimate. Here `X` is the clipped output, `U`
is the unclipped output, `Z` is its noise, and `Y` is the Gaussian reference. -/
theorem estimate (hx : Measurable X) (hu : Measurable U) (hy : Measurable Y)
    (hz : HasLaw Z (gaussianReal 0 v) μ) (hv : (v : ℝ) ≤ 3)
    (hg : HasLaw Y (gaussianReal 0 w) ν) (hw : (w : ℝ) ≤ 3)
    (hs : ∀ᵐ ω ∂μ, |X ω - Z ω| ≤ C) (hc₀ : 0 ≤ C)
    (hr : 0 < R) (hc : (2 * C) ^ j ≤ R)
    (hd : 0 < D) (hd' : D ≤ 1) (ha : μ.real {ω | X ω ≠ U ω} ≤ D)
    (hk : klDiv (μ.map U) (ν.map Y) ≤ ENNReal.ofReal (D ^ 2)) :
    |ScalarMoments.moment μ X j - ScalarMoments.moment ν Y j| ≤
      4 * D * R + 2 * (tailBound j / R ^ 4) := by
  have hp := (cutoff hx hz hv hs hr hc).2
  have hq := (cutoff hy hg hw (ae_of_all _ (fun ω => by simpa using hc₀)) hr hc).2
  have ht := compare_test hx hu hy (test_measurable j R) (test_le j hr.le) hr hd hd' ha hk
  rw [abs_le] at hp hq ht ⊢
  constructor <;> linarith

end Comparison

section Rates

open Real

/-- Eventual size of the clipped shift compared with the test height.
The threshold depends on the degree alone. -/
theorem height (j : ℕ) : ∀ᶠ P : ℝ in atTop,
    (2 * (200 * √(log P))) ^ j ≤ P ^ (1 / 20 : ℝ) := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((1 / 2 : ℝ) * (j : ℝ))
    (show (0 : ℝ) < 1 / 20 by norm_num)).const_mul_left ((400 : ℝ) ^ j)
  filter_upwards [hh.def one_pos, eventually_ge_atTop (1 : ℝ)] with P h hp
  have hP : 0 < P := by linarith
  have hl := log_nonneg hp
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_mul_natCast hl, ← Real.sqrt_eq_rpow, ← mul_pow] at h
  rwa [show 2 * (200 * √(log P)) = 400 * √(log P) by ring]

/-- A centered Gaussian observation with the variance cap shared by the
two references and by the scaled noise. -/
def Gaussian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ) : Prop :=
  ∃ v : ℝ≥0, HasLaw Z (gaussianReal 0 v) μ ∧ (v : ℝ) ≤ 3

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The hypotheses at one scale, before taking moments. The two probability
spaces need no common realization. -/
structure Conditions (P : ℝ) (μ : Measure Ω) (X U Z : Ω → ℝ)
    (ν : Measure Ω') (Y : Ω' → ℝ) : Prop where
  clipped : Measurable X
  original : Measurable U
  reference : Measurable Y
  noise : Gaussian μ Z
  normal : Gaussian ν Y
  shift : ∀ᵐ ω ∂μ, |X ω - Z ω| ≤ 200 * √(log P)
  change : μ.real {ω | X ω ≠ U ω} ≤ P ^ (-1 / 4 : ℝ)
  divergence : klDiv (μ.map U) (ν.map Y) ≤ ENNReal.ofReal (P ^ (-1 / 2 : ℝ))

theorem rate {P : ℝ} (hp : 1 ≤ P) {j : ℕ}
    (hc : (2 * (200 * √(log P))) ^ j ≤ P ^ (1 / 20 : ℝ))
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X U Z : Ω → ℝ} {Y : Ω' → ℝ} (h : Conditions P μ X U Z ν Y) :
    |ScalarMoments.moment μ X j - ScalarMoments.moment ν Y j| ≤
      (4 + 2 * tailBound j) * P ^ (-1 / 5 : ℝ) := by
  obtain ⟨v,hz,hv⟩ := h.noise
  obtain ⟨w,hy,hw⟩ := h.normal
  have hP : 0 < P := by linarith
  have hd : P ^ (-1 / 4 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hp (by norm_num)
  have hk : (P ^ (-1 / 4 : ℝ)) ^ 2 = P ^ (-1 / 2 : ℝ) := by
    rw [← rpow_mul_natCast hP.le]
    norm_num
  have hh := estimate h.clipped h.original h.reference hz hv hy hw h.shift (by positivity)
    (by positivity) hc (by positivity) hd h.change (by rw [hk]; exact h.divergence)
  refine hh.trans_eq ?_
  rw [mul_assoc, ← rpow_add hP, ← rpow_mul_natCast hP.le, div_eq_mul_inv (tailBound j),
    ← rpow_neg hP.le]
  norm_num
  ring

/-- A common power threshold and constant work simultaneously for all
degrees through `k` and every pair of experiments at that scale. -/
theorem uniform (Ω Ω' : Type*) [MeasurableSpace Ω] [MeasurableSpace Ω'] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop,
      ∀ {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      {X U Z : Ω → ℝ} {Y : Ω' → ℝ}, Conditions P μ X U Z ν Y → ∀ j ≤ k,
      |ScalarMoments.moment μ X j - ScalarMoments.moment ν Y j| ≤ C * P ^ (-1 / 5 : ℝ) := by
  obtain ⟨C,hC⟩ := ((Set.finite_Iic k).image (fun j => 4 + 2 * tailBound j)).bddAbove
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  have hh : ∀ᶠ P : ℝ in atTop, ∀ j ∈ Set.Iic k,
      (2 * (200 * √(log P))) ^ j ≤ P ^ (1 / 20 : ℝ) :=
    (eventually_all_finite (Set.finite_Iic k)).2 fun j _ => height j
  filter_upwards [hh, eventually_ge_atTop (1 : ℝ)] with P hc hp
  intro μ ν _ _ X U Z Y h j hj
  have hP := zero_lt_one.trans_le hp
  exact (rate hp (hc j hj) h).trans (mul_le_mul_of_nonneg_right
    ((hC (Set.mem_image_of_mem _ hj)).trans (le_max_left _ _)) (by positivity))

variable {T : Type*} {l : Filter T} {P : T → ℝ}
    {μ : T → Measure Ω} {ν : T → Measure Ω'}
    {X U Z : T → Ω → ℝ} {Y : T → Ω' → ℝ}

/-- The index can include the power, direction and state. No constant
depends on the direction or state. This is the `Close` predicate used by
`ScalarMoments.Experiment.recover_inputs`. -/
theorem close (k : ℕ) (hp : Tendsto P l atTop)
    (hm : ∀ t, IsProbabilityMeasure (μ t)) (hn : ∀ t, IsProbabilityMeasure (ν t))
    (h : ∀ᶠ t in l, Conditions (P t) (μ t) (X t) (U t) (Z t) (ν t) (Y t)) :
    Close l (fun t => P t ^ (-1 / 5 : ℝ))
      (fun j t => ScalarMoments.moment (μ t) (X t) j)
      (fun j t => ScalarMoments.moment (ν t) (Y t) j) k := by
  obtain ⟨C,_,hc⟩ := uniform Ω Ω' k
  intro j hj
  apply IsBigO.of_bound C
  filter_upwards [h, hp.eventually hc, hp.eventually_ge_atTop 1] with t ht hC ht'
  let : IsProbabilityMeasure (μ t) := hm t
  let : IsProbabilityMeasure (ν t) := hn t
  have hp' : 0 < P t := by linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact hC ht j hj

end Rates

section Projection

open Real GaussianList

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : E} {P b : ℝ}

/-- Projection divided by the common input scale, applied to a raw vector. -/
def project (u : E) (P : ℝ) (x : E) := (√P)⁻¹ * ⟪u, x⟫

omit [FiniteDimensional ℝ E] in
theorem project_measurable (u : E) (P : ℝ) : Measurable (project u P) :=
  (innerSL ℝ u).continuous.measurable.const_mul _

/-- Push the vector reference forward under the same scaled projection. -/
theorem project_law (hu : ‖u‖ = 1) (hp : 0 < P) (hb : 0 < b) :
    HasLaw (project u P) (gaussianReal 0 (b / P).toNNReal) (gaussian E b) := by
  have hid : HasLaw id (stdGaussian E) (stdGaussian E) := by simp
  have hs := gaussianReal_const_mul (Projection.fixed hu hid) ((√P)⁻¹ * √b)
  have he : NNReal.mk (((√P)⁻¹ * √b) ^ 2) (sq_nonneg _) = (b / P).toNNReal := by
    apply NNReal.eq
    rw [coe_toNNReal _ (by positivity)]
    change ((√P)⁻¹ * √b) ^ 2 = b / P
    rw [mul_pow, inv_pow, sq_sqrt hp.le, sq_sqrt hb.le, div_eq_mul_inv, mul_comm]
  rw [mul_zero, mul_one, he] at hs
  refine ⟨(project_measurable u P).aemeasurable, ?_⟩
  rw [gaussian_eq_map E hb, Measure.map_map (project_measurable u P)
    (show Measurable (fun x : E => √b • x) from measurable_id.const_smul _)]
  simpa only [Function.comp_def, project, real_inner_smul_right, id_eq, mul_assoc] using hs.map_eq

/-- Data processing with no divergence hypothesis on a scalar marginal. -/
theorem project_kl [IsProbabilityMeasure μ] {V : Ω → E} (hm : Measurable V) (hu : ‖u‖ = 1) (hp : 0 < P)
    (hb : 0 < b) :
    klDiv (μ.map fun ω => project u P (V ω)) (gaussianReal 0 (b / P).toNNReal) ≤
      klDiv (μ.map V) (gaussian E b) := by
  let : IsProbabilityMeasure (gaussian E b) := gaussian_probability hb
  have h := klDiv_map_le (μ.map V) (gaussian E b) (project_measurable u P)
  rw [Measure.map_map (project_measurable u P) hm, (project_law hu hp hb).map_eq] at h
  exact h

theorem project_noise {W : Ω → E} (hw : HasLaw W (stdGaussian E) μ) (hu : ‖u‖ = 1)
    (hp : 1 ≤ P) : Gaussian μ (fun ω => project u P (W ω)) := by
  have hp' := zero_lt_one.trans_le hp
  have h := project_law hu hp' one_pos
  rw [gaussian_one] at h
  refine ⟨_, h.fun_comp hw, ?_⟩
  rw [coe_toNNReal _ (by positivity), div_le_iff₀ hp']
  linarith

end Projection

section Channel

open Real GaussianList

/-- Two clipping probabilities at the weaker input's rate fit in the
bounded-test error budget. -/
theorem changes : ∀ᶠ P : ℝ in atTop, P ^ (-0.48 : ℝ) + P ^ (-0.48 : ℝ) ≤
    P ^ (-1 / 4 : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.23)).eventually_ge_atTop 2] with P hp hh
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ P ^ (-0.48 : ℝ))).trans_eq ?_
  rw [← rpow_add hp]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ]
    {A B A' B' W : Ω → E} {u : E} {a P b : ℝ} {Y : Ω' → ℝ}

/-- Normalized projected output after clipping. Only the inputs have
already been divided by `√P`. -/
def received (u : E) (P a : ℝ) (A' B' W : Ω → E) (ω : Ω) :=
  ⟪u, A' ω⟫ + a * ⟪u, B' ω⟫ + project u P (W ω)

omit [MeasurableSpace Ω] in
theorem shift_bound (hu : ‖u‖ = 1) (ha : |a| ≤ 1) {ω : Ω}
    (hA : ‖A' ω‖ ≤ 100 * √(log P)) (hB : ‖B' ω‖ ≤ 100 * √(log P)) :
    |received u P a A' B' W ω - project u P (W ω)| ≤ 200 * √(log P) := by
  unfold received
  rw [add_sub_cancel_right]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hx := abs_real_inner_le_norm u (A' ω)
  have hy := abs_real_inner_le_norm u (B' ω)
  rw [hu, one_mul] at hx hy
  linarith [mul_le_of_le_one_left (abs_nonneg ⟪u, B' ω⟫) ha]

theorem change_bound (hc : P ^ (-0.48 : ℝ) + P ^ (-0.48 : ℝ) ≤ P ^ (-1 / 4 : ℝ))
    (hA : μ.real {ω | A' ω ≠ (√P)⁻¹ • A ω} ≤ P ^ (-0.48 : ℝ))
    (hB : μ.real {ω | B' ω ≠ (√P)⁻¹ • B ω} ≤ P ^ (-0.48 : ℝ))
    (u : E) (a : ℝ) (W : Ω → E) :
    μ.real {ω | received u P a A' B' W ω ≠ project u P (A ω + a • B ω + W ω)} ≤
      P ^ (-1 / 4 : ℝ) := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hA hB).trans hc))
  intro ω h
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hn
  apply h
  simp only [received, project, hn.1, hn.2, inner_add_right, real_inner_smul_right]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Assemble the scalar hypotheses from a raw output `A + a • B + W`
and a pair of normalized clipped inputs. Swap the inputs and select the
other cross gain for the second output. The reference `Y` can live on
the independent Gaussian comparison experiment. -/
theorem projected (hu : ‖u‖ = 1) (ha : |a| ≤ 1) (hp : 1 ≤ P)
    (hb : 0 < b) (hb' : b ≤ 3 * P)
    (hA : Measurable A) (hB : Measurable B) (hA' : Measurable A') (hB' : Measurable B')
    (hW : Measurable W) (hw : HasLaw W (stdGaussian E) μ)
    (hY : Measurable Y) (hy : HasLaw Y (gaussianReal 0 (b / P).toNNReal) ν)
    (hsA : ∀ᵐ ω ∂μ, ‖A' ω‖ ≤ 100 * √(log P)) (hsB : ∀ᵐ ω ∂μ, ‖B' ω‖ ≤ 100 * √(log P))
    (hc : P ^ (-0.48 : ℝ) + P ^ (-0.48 : ℝ) ≤ P ^ (-1 / 4 : ℝ))
    (hcA : μ.real {ω | A' ω ≠ (√P)⁻¹ • A ω} ≤ P ^ (-0.48 : ℝ))
    (hcB : μ.real {ω | B' ω ≠ (√P)⁻¹ • B ω} ≤ P ^ (-0.48 : ℝ))
    (hk : klDiv (μ.map fun ω => A ω + a • B ω + W ω) (gaussian E b) ≤
      ENNReal.ofReal (P ^ (-1 / 2 : ℝ))) :
    Conditions P μ (received u P a A' B' W)
      (fun ω => project u P (A ω + a • B ω + W ω)) (fun ω => project u P (W ω)) ν Y := by
  have hp' := zero_lt_one.trans_le hp
  have hm : Measurable (fun ω => A ω + a • B ω + W ω) := (hA.add (hB.const_smul a)).add hW
  have hi := (innerSL ℝ u).continuous.measurable
  refine ⟨((hi.comp hA').add ((hi.comp hB').const_mul a)).add ((project_measurable u P).comp hW),
    (project_measurable u P).comp hm, hY, project_noise hw hu hp, ⟨_, hy, ?_⟩,
    ?_, change_bound hc hcA hcB u a W, ?_⟩
  · rw [coe_toNNReal _ (by positivity), div_le_iff₀ hp']
    exact hb'
  · filter_upwards [hsA, hsB] with ω hx hy'
    exact shift_bound hu ha hx hy'
  · rw [hy.map_eq]
    exact (project_kl hm hu hp' hb).trans hk

end Channel

section Reference

variable {Ω Ω' T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {X Y Z : Ω → ℝ} {a p q P : ℝ}

/-- The Gaussian comparison experiment has exactly the reference law
appearing in `projected`. Here `p` and `q` are the unscaled budgets in
receiver order and `P` is the common normalization power. -/
theorem reference_law (hp : 0 ≤ p) (hq : 0 ≤ q) (hP : 0 < P)
    (hx : HasLaw X (gaussianReal 0 (p / P).toNNReal) μ)
    (hy : HasLaw Y (gaussianReal 0 (q / P).toNNReal) μ)
    (hz : HasLaw Z (gaussianReal 0 (1 / P).toNNReal) μ)
    (hi : IndepFun X Y μ) (hn : IndepFun (fun ω => X ω + a * Y ω) Z μ) :
    HasLaw (fun ω => X ω + a * Y ω + Z ω)
      (gaussianReal 0 ((1 + p + a ^ 2 * q) / P).toNNReal) μ := by
  have ha := gaussianReal_const_mul hy a
  rw [mul_zero] at ha
  have hi' : IndepFun X (fun ω => a * Y ω) μ :=
    hi.comp measurable_id (measurable_id.const_mul a)
  have he := gaussianReal_add_gaussianReal_of_indepFun hi' hx ha
  rw [zero_add] at he
  have hm : HasLaw (fun ω => X ω + a * Y ω)
      (gaussianReal 0 ((p / P).toNNReal + ⟨a ^ 2, sq_nonneg _⟩ * (q / P).toNNReal)) μ :=
    ⟨hx.aemeasurable.add ha.aemeasurable, he⟩
  refine ⟨hm.aemeasurable.add hz.aemeasurable,
    (gaussianReal_add_gaussianReal_of_indepFun hn hm hz).trans ?_⟩
  rw [zero_add]
  congr 1
  apply NNReal.eq
  change ((p / P).toNNReal : ℝ) + a ^ 2 * ((q / P).toNNReal : ℝ) + ((1 / P).toNNReal : ℝ) = _
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  ring

/-- All Gaussian inputs and noises under the variance cap have the
integrability required by a scalar experiment. -/
theorem through (h : Gaussian μ X) (k : ℕ) : Through μ X k := by
  obtain ⟨v,hx,hv⟩ := h
  intro j _
  apply (gaussian_moment hx hv j).1.mono' (hx.aemeasurable.pow_const j).aestronglyMeasurable
  exact ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_pow]

/-- Supply the uniform moment bounds for inversion directly from the
reference input or noise law. -/
theorem bounded {l : Filter T} {laws : T → Measure Ω} {A : T → Ω → ℝ}
    (k : ℕ) (h : ∀ᶠ t in l, Gaussian (laws t) (A t)) :
    Bounded l (fun j t => ScalarMoments.moment (laws t) (A t) j) k := by
  intro j _
  apply IsBigO.of_bound (gaussianBound j)
  filter_upwards [h] with t ht
  obtain ⟨v,hx,hv⟩ := ht
  obtain ⟨hi,hb⟩ := gaussian_moment hx hv j
  rw [norm_one, mul_one, ScalarMoments.moment]
  exact (norm_integral_le_of_norm_le hi
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_pow])).trans hb

/-- Noise moment profiles agree when the laws agree at every index. -/
theorem profiles_eq {laws : T → Measure Ω} {laws' : T → Measure Ω'}
    {A : T → Ω → ℝ} {B : T → Ω' → ℝ} {ρ : T → Measure ℝ}
    (hx : ∀ t, HasLaw (A t) (ρ t) (laws t)) (hy : ∀ t, HasLaw (B t) (ρ t) (laws' t)) :
    (fun j t => ScalarMoments.moment (laws t) (A t) j) =
      fun j t => ScalarMoments.moment (laws' t) (B t) j := by
  funext j t
  have hm : Measurable (fun x : ℝ => x ^ j) := measurable_id.pow_const j
  exact ((hx t).integral_comp hm.aestronglyMeasurable).trans
    ((hy t).integral_comp hm.aestronglyMeasurable).symm

end Reference
end Letters.OutputMoments
