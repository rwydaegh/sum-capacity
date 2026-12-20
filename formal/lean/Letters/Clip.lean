import Letters.Standard
import Letters.Comparison
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.L2Space

/-! # Clipping the inputs from one Gaussian output

A nonnegative entropy test gives both integrability and a quantitative tail
estimate. A supporting affine function below the tail cost transfers the
estimate to an independent summand whose complement has mean zero. -/

noncomputable section
namespace Letters.Clip
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

section Variational

private theorem young {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    x * t ≤ klFun x + (Real.exp t - 1) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, klFun_apply]
    linarith [Real.exp_pos t]
  have hi := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t - Real.log x)) h.le
  rw [Real.exp_sub, Real.exp_log h, div_mul_cancel₀ _ h.ne'] at hi
  rw [klFun_apply]
  linarith

/-- The entropy test in the form needed for rare events. An integrable
majorant of `exp f - 1` under the reference law suffices. -/
theorem variational {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hkl : klDiv μ ν ≠ ∞)
    {f g : α → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hg : Integrable g ν) (he : ∀ x, Real.exp (f x) - 1 ≤ g x) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ (klDiv μ ν).toReal + ∫ x, g x ∂ν := by
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp hkl
  have hk := (integrable_klFun_rnDeriv_iff hac).mpr hi
  have hb (x : α) : (μ.rnDeriv ν x).toReal * f x ≤ klFun (μ.rnDeriv ν x).toReal + g x :=
    (young ENNReal.toReal_nonneg _).trans (add_le_add_right (he x) _)
  have ht : Integrable (fun x => (μ.rnDeriv ν x).toReal * f x) ν := by
    refine (hk.add hg).mono' (((μ.measurable_rnDeriv ν).ennreal_toReal.mul hf).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (hn x))]
    exact hb x
  refine ⟨(integrable_toReal_rnDeriv_mul_iff hac).mp ht, ?_⟩
  rw [← integral_toReal_rnDeriv_mul hac, toReal_klDiv_eq_integral_klFun hac,
    ← integral_add hk hg]
  exact integral_mono ht (hk.add hg) hb

end Variational

variable {E : Type*} [NormedAddCommGroup E]

/-- Squared norm lost on setting a vector to zero outside the ball. -/
def tail (r : ℝ) (x : E) : ℝ := if r < ‖x‖ then ‖x‖ ^ 2 else 0

theorem tail_nonneg (r : ℝ) (x : E) : 0 ≤ tail r x := by
  unfold tail
  split <;> positivity

theorem measurable_tail [MeasurableSpace E] [BorelSpace E] (r : ℝ) :
    Measurable (tail r : E → ℝ) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    (measurable_norm.pow_const 2) measurable_const

private theorem exp_tail_le {r : ℝ} (hr : 0 ≤ r) (y : E) :
    Real.exp (tail r y / 4) - 1 ≤
      Real.exp (-(r ^ 2) / 8) * Real.exp (3 * ‖y‖ ^ 2 / 8) := by
  rw [← Real.exp_add, tail]
  split
  next h =>
    refine (sub_le_self _ one_pos.le).trans (Real.exp_le_exp.mpr ?_)
    nlinarith
  next =>
    rw [zero_div, Real.exp_zero, sub_self]
    exact (Real.exp_pos _).le

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open GaussianList in
theorem gaussian_exp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (∫ y : E, Real.exp (3 * ‖y‖ ^ 2 / 8) ∂stdGaussian E) = 2 ^ Module.finrank ℝ E := by
  have hm : mass E 4 = 2 ^ Module.finrank ℝ E * mass E 1 := by
    have hh : (2 : ℝ) ^ Module.finrank ℝ E =
        (4 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_two,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show 2 * ((Module.finrank ℝ E : ℝ) / 2) = Module.finrank ℝ E by ring, Real.rpow_natCast]
    unfold mass
    rw [hh, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    ring
  have he (y : E) : GaussianList.pdf 1 y * Real.exp (3 * ‖y‖ ^ 2 / 8) =
      2 ^ Module.finrank ℝ E * GaussianList.pdf 4 y := by
    unfold GaussianList.pdf
    rw [div_mul_eq_mul_div, ← Real.exp_add,
      show -‖y‖ ^ 2 / (2 * 1) + 3 * ‖y‖ ^ 2 / 8 = -‖y‖ ^ 2 / (2 * 4) by ring, hm]
    field_simp
  rw [← gaussian_one E, GaussianList.integral_gaussian one_pos]
  simp_rw [he]
  rw [integral_const_mul, integral_pdf (by norm_num), mul_one]

/-- The output tail estimate with the divergence in nats. -/
theorem output_tail {μ : Measure E} [IsFiniteMeasure μ]
    (hkl : klDiv μ (stdGaussian E) ≠ ∞) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (tail r) μ ∧
    (∫ y, tail r y ∂μ) ≤ 4 * (klDiv μ (stdGaussian E)).toReal +
      4 * 2 ^ Module.finrank ℝ E * Real.exp (-(r ^ 2) / 8) := by
  have hm := Integrable.of_integral_ne_zero ((gaussian_exp E).trans_ne (by positivity))
  obtain ⟨hi, h⟩ := variational hkl ((measurable_tail r).div_const 4)
    (fun y => div_nonneg (tail_nonneg _ _) (by norm_num))
    (hm.const_mul (Real.exp (-(r ^ 2) / 8))) (exp_tail_le hr)
  refine ⟨?_, ?_⟩
  · simpa using hi.mul_const 4
  · rw [integral_div, integral_const_mul, gaussian_exp] at h
    linarith

section Summand

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem support_le {r : ℝ} {x : E} (hx : 2 * r < ‖x‖) (z : E) :
    ‖x‖ ^ 2 + 2 * ⟪x, z⟫ ≤ tail r (x + z) := by
  unfold tail
  split
  next =>
    rw [norm_add_sq_real]
    exact le_add_of_nonneg_right (sq_nonneg _)
  next h =>
    have hi := real_inner_le_norm x (x + z)
    rw [inner_add_right, real_inner_self_eq_norm_sq] at hi
    have hu := mul_le_mul_of_nonneg_left (le_of_not_gt h) (norm_nonneg x)
    nlinarith [mul_le_mul_of_nonneg_left hx.le (norm_nonneg x)]

omit [BorelSpace E] in
/-- Fixing the first summand and integrating over its centered complement.
The supporting affine function gives constant one in place of four. -/
private theorem fixed_summand {ν : Measure E} [IsProbabilityMeasure ν]
    (hz : Integrable id ν) (hc : (∫ z, z ∂ν) = 0)
    {r : ℝ} (x : E) (hi : Integrable (fun z => tail r (x + z)) ν) :
    tail (2 * r) x ≤ ∫ z, tail r (x + z) ∂ν := by
  rw [tail]
  split
  next hx =>
    have hs := integral_mono ((integrable_const (‖x‖ ^ 2)).add
      ((hz.const_inner (𝕜 := ℝ) x).const_mul 2)) hi (support_le hx)
    simp only [Pi.add_apply] at hs
    rw [integral_add (integrable_const _) ((hz.const_inner (𝕜 := ℝ) x).const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_inner hz,
      show (∫ z, id z ∂ν) = 0 from hc, inner_zero_right, mul_zero, add_zero] at hs
    exact hs
  next => exact integral_nonneg fun _ => tail_nonneg _ _

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Z : Ω → E}

/-- Independence and zero mean of the remainder transfer the output tail
to the summand. There is no moment assumption on `X`. -/
theorem summand_tail (hX : Measurable X) (hZ : Measurable Z) (hind : IndepFun X Z μ)
    (hz : Integrable Z μ) (hc : (∫ ω, Z ω ∂μ) = 0) {r : ℝ}
    (hi : Integrable (fun ω => tail r (X ω + Z ω)) μ) :
    Integrable (fun ω => tail (2 * r) (X ω)) μ ∧
    (∫ ω, tail (2 * r) (X ω) ∂μ) ≤ ∫ ω, tail r (X ω + Z ω) ∂μ := by
  let F : E × E → ℝ := fun p => tail r (p.1 + p.2)
  have hF : Measurable F := (measurable_tail r).comp (measurable_fst.add measurable_snd)
  have hp := hind.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable
  have hm := (hX.prodMk hZ).aemeasurable (μ := μ)
  have hiF : Integrable F ((μ.map X).prod (μ.map Z)) := by
    rw [← hp, integrable_map_measure hF.aestronglyMeasurable hm]
    exact hi
  have hzi : Integrable id (μ.map Z) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hZ.aemeasurable).mpr hz
  have hzc : (∫ z, z ∂μ.map Z) = 0 := by
    exact (integral_map hZ.aemeasurable measurable_id.aestronglyMeasurable).trans hc
  have hle : ∀ᵐ x ∂μ.map X, tail (2 * r) x ≤ ∫ z, F (x, z) ∂μ.map Z := by
    filter_upwards [hiF.prod_right_ae] with x hx
    exact fixed_summand hzi hzc x hx
  have ht : Integrable (tail (2 * r)) (μ.map X) := by
    refine hiF.integral_prod_left.mono' (measurable_tail _).aestronglyMeasurable ?_
    filter_upwards [hle] with x hx
    rwa [Real.norm_of_nonneg (tail_nonneg _ _)]
  refine ⟨ht.comp_measurable hX, ?_⟩
  have h := integral_mono_ae ht hiF.integral_prod_left hle
  rw [← integral_prod F hiF, ← hp, integral_map hm hF.aestronglyMeasurable,
    integral_map hX.aemeasurable (measurable_tail _).aestronglyMeasurable] at h
  exact h


/-- Apply the transfer to an input normalized by a scalar gain. -/
theorem input_tail {A : Ω → E} (hA : Measurable A) (hZ : Measurable Z)
    (hind : IndepFun A Z μ) (hz : Integrable Z μ) (hc : (∫ ω, Z ω ∂μ) = 0)
    {c r R : ℝ} (hgain : 1 / 3 ≤ |c|) (hr : 0 ≤ r) (hR : 6 * r ≤ R)
    (hkl : klDiv (μ.map fun ω => c • A ω + Z ω) (stdGaussian E) ≠ ∞) :
    Integrable (fun ω => tail R (A ω)) μ ∧
    (∫ ω, tail R (A ω) ∂μ) ≤
      9 * (4 * (klDiv (μ.map fun ω => c • A ω + Z ω) (stdGaussian E)).toReal +
        4 * 2 ^ Module.finrank ℝ E * Real.exp (-(r ^ 2) / 8)) := by
  have hm : Measurable (fun ω => c • A ω) := measurable_const.smul hA
  have hd : IndepFun (fun ω => c • A ω) Z μ :=
    hind.comp (measurable_const.smul measurable_id) measurable_id
  obtain ⟨hi, ho⟩ := output_tail hkl hr
  obtain ⟨hx, hx'⟩ := summand_tail hm hZ hd hz hc (hi.comp_measurable (hm.add hZ))
  rw [integral_map (φ := fun ω => c • A ω + Z ω) (hm.add hZ).aemeasurable (measurable_tail r).aestronglyMeasurable] at ho
  have ht (ω : Ω) : tail R (A ω) ≤ 9 * tail (2 * r) (c • A ω) := by
    by_cases h : R < ‖A ω‖
    · have h₁ : ‖A ω‖ ≤ 3 * ‖c • A ω‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        linarith [mul_le_mul_of_nonneg_right hgain (norm_nonneg (A ω))]
      have h₂ : 2 * r < ‖c • A ω‖ := by linarith
      rw [tail, ite_eq_left h, tail, ite_eq_left h₂]
      nlinarith [sq_le_sq₀ (norm_nonneg (A ω)) (show 0 ≤ 3 * ‖c • A ω‖ by positivity) |>.mpr h₁]
    · rw [tail, ite_eq_right h]
      exact mul_nonneg (by norm_num) (tail_nonneg _ _)
  have hiA : Integrable (fun ω => tail R (A ω)) μ := by
    refine (hx.const_mul 9).mono' ((measurable_tail R).comp hA).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (tail_nonneg _ _)]
    exact ht ω
  refine ⟨hiA, (integral_mono hiA (hx.const_mul 9) ht).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hx'.trans ho) (by norm_num)

end Summand

section Truncate

variable {F : Type*} [NormedAddCommGroup F]

/-- Hard clipping, with the boundary retained. -/
def truncate (R : ℝ) (x : F) : F := if R < ‖x‖ then 0 else x

theorem measurable_truncate [MeasurableSpace F] [BorelSpace F] (R : ℝ) :
    Measurable (truncate R : F → F) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    measurable_const measurable_id

theorem sq_error (R : ℝ) (x : F) : ‖x - truncate R x‖ ^ 2 = tail R x := by
  unfold truncate tail
  split <;> simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Ω → E}

/-- The clipping event for a rescaled input, with both signs allowed. -/
def changed (A : Ω → E) (R b : ℝ) : Set Ω := {ω | b • truncate R (A ω) ≠ b • A ω}

theorem measurable_changed (hA : Measurable A) (R b : ℝ) :
    MeasurableSet (changed A R b) :=
  (measurableSet_eq_fun (measurable_const.smul ((measurable_truncate R).comp hA))
    (measurable_const.smul hA)).compl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
omit [MeasurableSpace Ω] in
theorem changed_energy (A : Ω → E) (R b : ℝ) :
    (changed A R b).indicator (fun ω => ‖b • A ω‖ ^ 2) = fun ω => b ^ 2 * tail R (A ω) := by
  funext ω
  by_cases h : R < ‖A ω‖
  · have he : ω ∈ changed A R b ↔ (0 : E) ≠ b • A ω := by
      simp [changed, truncate, h]
    rw [tail, ite_eq_left h, ← sq_abs b, ← Real.norm_eq_abs, ← mul_pow, ← norm_smul]
    by_cases hw : ω ∈ changed A R b
    · exact Set.indicator_of_mem hw _
    · rw [Set.indicator_of_notMem hw, ← not_ne_iff.mp (mt he.mpr hw), norm_zero, zero_pow (by decide)]
  · have hw : ω ∉ changed A R b := by simp [changed, truncate, h]
    rw [Set.indicator_of_notMem hw, tail, ite_eq_right h, mul_zero]

/-- The probability and energy of a change are controlled by the original
tail energy, provided that the clipping radius is at least one. -/
theorem cost (hA : Measurable A) {R : ℝ} (hR : 1 ≤ R) (b : ℝ)
    (hi : Integrable (fun ω => tail R (A ω)) μ) :
    Integrable ((changed A R b).indicator (fun ω => ‖b • A ω‖ ^ 2)) μ ∧
    μ.real (changed A R b) + (∫ ω in changed A R b, ‖b • A ω‖ ^ 2 ∂μ) ≤
      (1 + b ^ 2) * ∫ ω, tail R (A ω) ∂μ := by
  have hm := measurable_changed hA R b
  have hp : μ.real (changed A R b) ≤ ∫ ω, tail R (A ω) ∂μ := by
    rw [← integral_indicator_one hm]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hm) hi fun ω => ?_
    by_cases h : R < ‖A ω‖
    · rw [tail, ite_eq_left h]
      by_cases hw : ω ∈ changed A R b
      · rw [Set.indicator_of_mem hw, Pi.one_apply]
        nlinarith
      · rw [Set.indicator_of_notMem hw]
        exact sq_nonneg _
    · have hw : ω ∉ changed A R b := by simp [changed, truncate, h]
      rw [Set.indicator_of_notMem hw]
      exact tail_nonneg _ _
  rw [← integral_indicator hm, changed_energy, integral_const_mul, add_mul, one_mul]
  exact ⟨hi.const_mul _, add_le_add_left hp _⟩

end Truncate

section Scales

open Comparison

private theorem scale_bounds {K N : ℕ} (hk : 200 ≤ K) (hn : 12 ≤ N) :
    2 ≤ P K N ∧ (2 : ℝ) ^ K ≤ P K N := by
  have hn' : 2 ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have he : (2 : ℝ) ^ K ≤ P K N := pow_le_pow_left₀ (by norm_num) hn' K
  refine ⟨le_trans ?_ he, he⟩
  simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ K by omega)

private theorem gaussian_remainder {p : ℝ} {n : ℕ} (hp : 2 ≤ p) (hn : (2 : ℝ) ^ n ≤ p) :
    2 ^ n * Real.exp (-((10 * Real.sqrt (Real.log p)) ^ 2) / 8) ≤ p ^ (-(1/2) : ℝ) := by
  have hp' : 0 < p := by linarith
  have hl := Real.log_nonneg (show 1 ≤ p by linarith)
  refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_
  rw [Real.rpow_def_of_pos hp', mul_pow, Real.sq_sqrt hl]
  nth_rw 1 [← Real.exp_log hp']
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

private theorem absorb {K N : ℕ} (hk : 200 ≤ K) (hn : 12 ≤ N) :
    (1 + (N : ℝ)) * (72 * P K N ^ (-(1/2) : ℝ)) ≤ P K N ^ (-0.48 : ℝ) := by
  have hn' : 12 ≤ (N : ℝ) := by exact_mod_cast hn
  have hp : 0 < P K N := by linarith [(scale_bounds hk hn).1]
  have hN : 1 ≤ (N : ℝ) := by linarith
  have hpow : (1 + (N : ℝ)) * 72 ≤ P K N ^ (0.02 : ℝ) := by
    calc
      _ ≤ (N : ℝ) * 144 := by linarith
      _ ≤ (N : ℝ) * (N : ℝ) ^ 2 := by gcongr; nlinarith
      _ = (N : ℝ) ^ (3 : ℝ) := by rw [Real.rpow_ofNat]; ring
      _ ≤ (N : ℝ) ^ ((K : ℝ) * 0.02) := by
        have hk' : (200 : ℝ) ≤ K := by exact_mod_cast hk
        exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = P K N ^ (0.02 : ℝ) := by
        rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
        rfl
  rw [← mul_assoc, show (-0.48 : ℝ) = 0.02 + -(1/2) by norm_num, Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-- Radius in the input coordinates normalized by `√P`. -/
def radius (p : ℝ) : ℝ := 100 * Real.sqrt (Real.log p)

private theorem radius_large {p : ℝ} (hp : 2 ≤ p) : 1 ≤ radius p := by
  have hl : 1/2 ≤ Real.log p := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp)
    simpa [one_div] using (show (2 : ℝ)⁻¹ ≤ Real.log 2 by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)])
  have h : 1/2 ≤ Real.sqrt (Real.log p) := Real.le_sqrt_of_sq_le (by linarith)
  unfold radius
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A Z : Ω → E} {K N : ℕ}

/-- An explicit `72 P^(-1/2)` bound for each input before the final
rescaling. Only the normalized output divergence enters. -/
theorem input_bound (hk : 200 ≤ K) (hn : 12 ≤ N) (hd : Module.finrank ℝ E ≤ K)
    (hA : Measurable A) (hZ : Measurable Z) (hind : IndepFun A Z μ)
    (hz : Integrable Z μ) (hc : (∫ ω, Z ω ∂μ) = 0)
    {c : ℝ} (hgain : 1 / 3 ≤ |c|)
    (hkl : klDiv (μ.map fun ω => c • A ω + Z ω) (stdGaussian E) ≤
      ENNReal.ofReal (P K N ^ (-(1/2) : ℝ))) :
    Integrable (fun ω => tail (radius (P K N)) (A ω)) μ ∧
    (∫ ω, tail (radius (P K N)) (A ω) ∂μ) ≤ 72 * P K N ^ (-(1/2) : ℝ) := by
  obtain ⟨hp, he⟩ := scale_bounds hk hn
  have hp' : 0 < P K N := by linarith
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  have hs : 6 * (10 * Real.sqrt (Real.log (P K N))) ≤ radius (P K N) := by
    unfold radius
    linarith [Real.sqrt_nonneg (Real.log (P K N))]
  obtain ⟨hi, h⟩ := input_tail hA hZ hind hz hc hgain (by positivity) hs hne
  have hb := gaussian_remainder hp ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd).trans he)
  exact ⟨hi, by linarith⟩

/-- Equation (clip) for `B = b • A` and `B' = b • truncate R A`.
At the weak-input scale, `b = ±1/√δ` and `b² = N`. -/
theorem clip (hk : 200 ≤ K) (hn : 12 ≤ N) (hd : Module.finrank ℝ E ≤ K)
    (hA : Measurable A) (hZ : Measurable Z) (hind : IndepFun A Z μ)
    (hz : Integrable Z μ) (hc : (∫ ω, Z ω ∂μ) = 0)
    {c : ℝ} (hgain : 1 / 3 ≤ |c|)
    (hkl : klDiv (μ.map fun ω => c • A ω + Z ω) (stdGaussian E) ≤
      ENNReal.ofReal (P K N ^ (-(1/2) : ℝ))) {b : ℝ} (hb : b ^ 2 = N) :
    μ.real (changed A (radius (P K N)) b) +
      (∫ ω in changed A (radius (P K N)) b, ‖b • A ω‖ ^ 2 ∂μ) ≤ P K N ^ (-0.48 : ℝ) := by
  obtain ⟨hi, h⟩ := input_bound hk hn hd hA hZ hind hz hc hgain hkl
  have he := (cost hA (radius_large (scale_bounds hk hn).1) b hi).2
  rw [hb] at he
  exact he.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans (absorb hk hn))

end Scales

section Channel

open Comparison Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K N : ℕ} {g : ℝ}

/-- Divide a signal by the budget standard deviation. -/
def normalize (p : ℝ) (X : Ω → E) (ω : Ω) : E := (√p)⁻¹ • X ω

/-- Normalizing the measured output and the reference by the same map. -/
theorem normalize_kl {Y : Ω → E} (hY : Measurable Y) {v : ℝ} (hv : 0 < v) :
    klDiv (μ.map (normalize v Y)) (stdGaussian E) ≤
      klDiv (μ.map Y) (GaussianList.gaussian E v) := by
  let : IsProbabilityMeasure (GaussianList.gaussian E v) := GaussianList.gaussian_probability hv
  have hm : Measurable (fun x : E => (√v)⁻¹ • x) := measurable_id.const_smul _
  have he : (GaussianList.gaussian E v).map (fun x => (√v)⁻¹ • x) = stdGaussian E := by
    rw [GaussianList.gaussian_eq_map E hv, Measure.map_map hm (show Measurable (fun x : E => √v • x) from measurable_id.const_smul _)]
    have hh : (fun x : E => (√v)⁻¹ • x) ∘ (√v • ·) = id := by
      funext x
      simp only [Function.comp_apply, smul_smul, inv_mul_cancel₀ (sqrt_pos_of_pos hv).ne',
        one_smul, id_eq]
    rw [hh, Measure.map_id]
  have h := klDiv_map_le (μ.map Y) (GaussianList.gaussian E v) hm
  rw [Measure.map_map hm hY, he] at h
  exact h

/-- Variance of the first Gaussian reference under the power budgets. -/
def variance (g : ℝ) (K N : ℕ) := 1 + P K N + g * Q K N

private theorem powers (hk : 200 ≤ K) (hn : 12 ≤ N) :
    0 < Q K N ∧ P K N = N * Q K N ∧ 4 ≤ P K N := by
  have hn' : 12 ≤ (N : ℝ) := by exact_mod_cast hn
  have he : P K N = N * Q K N := by
    unfold P Q
    nth_rw 1 [show K = K - 1 + 1 by omega]
    rw [pow_succ, mul_comm]
  have hq : 1 ≤ Q K N := one_le_pow₀ (by linarith : 1 ≤ (N : ℝ))
  exact ⟨by linarith, he, by nlinarith⟩

theorem gain_bound (hk : 200 ≤ K) (hn : 12 ≤ N) (hg : 1/4 ≤ g) (hg' : g < 1)
    {a : ℝ} (ha : 1/4 ≤ a ^ 2) :
    0 < variance g K N ∧ 1/3 ≤ |a * √(P K N) / √(variance g K N)| := by
  obtain ⟨hq, he, hp⟩ := powers hk hn
  have hn' : 12 ≤ (N : ℝ) := by exact_mod_cast hn
  have hq' : Q K N ≤ P K N := by nlinarith
  have hv : 0 < variance g K N := by unfold variance; nlinarith
  refine ⟨hv, (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp ?_⟩
  rw [sq_abs, div_pow, div_pow, mul_pow, sq_sqrt (by linarith), sq_sqrt hv.le, le_div_iff₀ hv]
  unfold variance
  nlinarith [mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ P K N)]

/-- Equation (clip) from the raw first output. Here `X` is the weaker
input, `S` is the sum of the other input and the noise, `a = ±√g`,
and `s` is the independently chosen sign of the tested signal. -/
theorem raw_clip {X S : Ω → E} {a s : ℝ}
    (hk : 200 ≤ K) (hn : 12 ≤ N) (hd : Module.finrank ℝ E ≤ K)
    (hg : 1/4 ≤ g) (hg' : g < 1) (ha : a ^ 2 = g) (hsign : s ^ 2 = 1)
    (hX : Measurable X) (hS : Measurable S) (hi : IndepFun X S μ)
    (hs : Integrable S μ) (hc : (∫ ω, S ω ∂μ) = 0)
    (hkl : klDiv (μ.map fun ω => a • X ω + S ω) (GaussianList.gaussian E (variance g K N)) ≤
      ENNReal.ofReal (P K N ^ (-(1/2) : ℝ))) :
    let A := normalize (P K N) X
    let b := s / √(Q K N / P K N)
    let D := changed A (radius (P K N)) b
    μ.real D + (∫ ω in D, ‖b • A ω‖ ^ 2 ∂μ) ≤ P K N ^ (-0.48 : ℝ) := by
  obtain ⟨hv, hgain⟩ := gain_bound hk hn hg hg' (show 1/4 ≤ a ^ 2 by rwa [ha])
  obtain ⟨hq, hpq, hp₄⟩ := powers hk hn
  have hp : 0 < P K N := by linarith
  have hy : Measurable (fun ω => a • X ω + S ω) := (hX.const_smul _).add hS
  have hm : Measurable (normalize (P K N) X) := hX.const_smul _
  have hz : Measurable (normalize (variance g K N) S) := hS.const_smul _
  have hind : IndepFun (normalize (P K N) X) (normalize (variance g K N) S) μ :=
    hi.comp (measurable_id.const_smul _) (measurable_id.const_smul _)
  have hc' : (∫ ω, normalize (variance g K N) S ω ∂μ) = 0 := by
    unfold normalize
    rw [integral_smul, hc, smul_zero]
  have hb : (s / √(Q K N / P K N)) ^ 2 = N := by
    rw [div_pow, hsign, sq_sqrt (by positivity), one_div, inv_div, div_eq_iff hq.ne']
    exact hpq
  refine clip hk hn hd hm hz hind (hs.fun_smul _) hc' hgain ?_ hb
  have he : normalize (variance g K N) (fun ω => a • X ω + S ω) =
      fun ω => (a * √(P K N) / √(variance g K N)) • normalize (P K N) X ω +
        normalize (variance g K N) S ω := by
    funext ω
    unfold normalize
    rw [smul_add, smul_smul, smul_smul]
    have he' : (√(variance g K N))⁻¹ * a =
        a * √(P K N) / √(variance g K N) * (√(P K N))⁻¹ := by field_simp
    rw [he']
  rw [← he]
  exact (normalize_kl hy hv).trans hkl

end Channel
end Letters.Clip
