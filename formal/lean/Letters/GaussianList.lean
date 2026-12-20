import Letters.Empirical
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Integral

/-!
# Cost of revealing a Gaussian list

Given one entry `v`, the channel output is a standard Gaussian translated by
`l • v`. The output after averaging over entries has variance `1 + l ^ 2` per
coordinate. We integrate the likelihood ratio and its square over the entry
at each fixed observation before integrating over the observation.
-/

noncomputable section

namespace Letters.GaussianList

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Integral of the unnormalized isotropic Gaussian at variance `u > 0`. -/
def mass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : ℝ) : ℝ :=
  (2 * Real.pi * u) ^ ((Module.finrank ℝ E : ℝ) / 2)

def pdf (u : ℝ) (x : E) : ℝ :=
  Real.exp (-‖x‖ ^ 2 / (2 * u)) / mass E u

def ratio (l : ℝ) (v y : E) : ℝ :=
  pdf 1 (y - l • v) / pdf (1 + l ^ 2) y

private theorem mass_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℝ} (hu : 0 < u) : 0 < mass E u :=
  Real.rpow_pos_of_pos (by positivity) _

theorem pdf_pos {u : ℝ} (hu : 0 < u) (x : E) : 0 < pdf u x :=
  div_pos (Real.exp_pos _) (mass_pos E hu)

theorem ratio_pos (l : ℝ) (v y : E) : 0 < ratio l v y :=
  div_pos (pdf_pos one_pos _) (pdf_pos (by positivity) _)

theorem continuous_pdf (u : ℝ) : Continuous (pdf u : E → ℝ) := by
  unfold pdf
  fun_prop

theorem continuous_ratio (l : ℝ) : Continuous (Function.uncurry (ratio l : E → E → ℝ)) := by
  exact ((continuous_pdf 1).comp (continuous_snd.sub (continuous_const.smul continuous_fst))).div
    ((continuous_pdf (1 + l ^ 2)).comp continuous_snd) (fun _ => (pdf_pos (by positivity) _).ne')

section Completion

private theorem first_mass {a : ℝ} (ha : 0 < a) :
    mass E a * mass E a⁻¹ = mass E 1 * mass E 1 := by
  unfold mass
  rw [← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

private theorem second_mass {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    mass E a * mass E (a * b) * mass E b⁻¹ =
      a ^ Module.finrank ℝ E * mass E 1 ^ 3 := by
  have hh : a ^ Module.finrank ℝ E = (a ^ (2 : ℕ)) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul ha.le, show
      2 * ((Module.finrank ℝ E : ℝ) / 2) = Module.finrank ℝ E by ring, Real.rpow_natCast]
  rw [hh]
  unfold mass
  rw [pow_succ _ 2, sq ((2 * Real.pi * 1) ^ ((Module.finrank ℝ E : ℝ) / 2))]
  repeat rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

private theorem first_exponent (l : ℝ) (v y : E) :
    -‖v‖ ^ 2 / (2 * (1 : ℝ)) + -‖y - l • v‖ ^ 2 / (2 * (1 : ℝ)) =
      -‖y‖ ^ 2 / (2 * (1 + l ^ 2)) +
      -‖v - (l / (1 + l ^ 2)) • y‖ ^ 2 / (2 * (1 + l ^ 2)⁻¹) := by
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, real_inner_comm v y]
  have ha : 0 < 1 + l ^ 2 := by positivity
  field_simp
  ring

private theorem second_exponent (l : ℝ) (v y : E) :
    -‖v‖ ^ 2 / (2 * (1 : ℝ)) + 2 * (-‖y - l • v‖ ^ 2 / (2 * (1 : ℝ))) =
      -‖y‖ ^ 2 / (2 * (1 + l ^ 2)) +
      -‖y‖ ^ 2 / (2 * ((1 + l ^ 2) * (1 + 2 * l ^ 2))) +
      -‖v - (2 * l / (1 + 2 * l ^ 2)) • y‖ ^ 2 / (2 * (1 + 2 * l ^ 2)⁻¹) := by
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, real_inner_comm v y]
  have ha : 0 < 1 + l ^ 2 := by positivity
  have hb : 0 < 1 + 2 * l ^ 2 := by positivity
  field_simp
  ring


private theorem first_product (l : ℝ) (v y : E) :
    pdf 1 v * pdf 1 (y - l • v) =
      pdf (1 + l ^ 2) y * pdf (1 + l ^ 2)⁻¹ (v - (l / (1 + l ^ 2)) • y) := by
  unfold pdf
  rw [div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add, first_exponent,
    first_mass (show 0 < 1 + l ^ 2 by positivity)]

private theorem second_product (l : ℝ) (v y : E) :
    pdf 1 v * pdf 1 (y - l • v) ^ 2 =
      (1 + l ^ 2) ^ Module.finrank ℝ E *
        (pdf (1 + l ^ 2) y * pdf ((1 + l ^ 2) * (1 + 2 * l ^ 2)) y *
          pdf (1 + 2 * l ^ 2)⁻¹ (v - (2 * l / (1 + 2 * l ^ 2)) • y)) := by
  have ha : 0 < 1 + l ^ 2 := by positivity
  have hb : 0 < 1 + 2 * l ^ 2 := by positivity
  have he (r : ℝ) : Real.exp r ^ 2 = Real.exp (2 * r) := by rw [two_mul, Real.exp_add, sq]
  have hc (X : ℝ) : (1 + l ^ 2) ^ Module.finrank ℝ E *
      (X / ((1 + l ^ 2) ^ Module.finrank ℝ E * mass E 1 ^ 3)) =
        X / (mass E 1 * mass E 1 ^ 2) := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ ha.ne')]
    ring
  unfold pdf
  rw [div_pow, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    he, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    second_exponent, second_mass ha hb, hc]

end Completion

section Integration

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integral_pdf {u : ℝ} (hu : 0 < u) : (∫ y : E, pdf u y) = 1 := by
  have hi := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E)
    (show 0 < (2 * u)⁻¹ by positivity)
  have he (y : E) : -‖y‖ ^ 2 / (2 * u) = -(2 * u)⁻¹ * ‖y‖ ^ 2 := by ring
  simp only [pdf, he]
  rw [integral_div, hi, show Real.pi / (2 * u)⁻¹ = 2 * Real.pi * u by rw [div_inv_eq_mul]; ring]
  exact div_self (mass_pos E hu).ne'

/-- Centered Gaussian law with variance `u` in each coordinate. -/
def gaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (u : ℝ) : Measure E :=
  Empirical.output volume (pdf u)

theorem gaussian_probability {u : ℝ} (hu : 0 < u) :
    IsProbabilityMeasure (gaussian E u) :=
  Empirical.output_probability (fun y => (pdf_pos hu y).le) (integral_pdf hu)

theorem integral_gaussian {u : ℝ} (hu : 0 < u) (f : E → ℝ) :
    (∫ y, f y ∂gaussian E u) = ∫ y, pdf u y * f y := by
  rw [gaussian, Empirical.output, integral_withDensity_eq_integral_toReal_smul
    (continuous_pdf u).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pdf_pos hu _).le, smul_eq_mul]

theorem normalized (l : ℝ) (v : E) :
    (∫ y, ratio l v y ∂gaussian E (1 + l ^ 2)) = 1 := by
  rw [integral_gaussian (by positivity)]
  simp only [ratio, mul_div_cancel₀ _ (pdf_pos (by positivity : 0 < 1 + l ^ 2) _).ne']
  rw [integral_sub_right_eq_self (pdf 1) (l • v), integral_pdf one_pos]


/-- Averaging the translated density over the Gaussian list entry gives the
variance-`1 + l²` reference density, pointwise in the observation. -/
theorem unbiased (l : ℝ) (y : E) :
    (∫ v, ratio l v y ∂gaussian E 1) = 1 := by
  have ha : 0 < 1 + l ^ 2 := by positivity
  have he (v : E) : pdf 1 v * ratio l v y =
      pdf (1 + l ^ 2)⁻¹ (v - (l / (1 + l ^ 2)) • y) := by
    rw [ratio, ← mul_div_assoc, first_product, mul_div_cancel_left₀ _ (pdf_pos ha y).ne']
  rw [integral_gaussian one_pos]
  simp_rw [he]
  rw [integral_sub_right_eq_self (pdf (1 + l ^ 2)⁻¹) _, integral_pdf (inv_pos.mpr ha)]

def second (l : ℝ) (y : E) : ℝ :=
  (1 + l ^ 2) ^ Module.finrank ℝ E *
    pdf ((1 + l ^ 2) * (1 + 2 * l ^ 2)) y / pdf (1 + l ^ 2) y

/-- At fixed observation the second moment is another Gaussian density
divided by the reference density, times an explicit constant. -/
theorem integral_ratio_sq (l : ℝ) (y : E) :
    (∫ v, ratio l v y ^ 2 ∂gaussian E 1) = second l y := by
  have ha : 0 < 1 + l ^ 2 := by positivity
  have hb : 0 < 1 + 2 * l ^ 2 := by positivity
  have he (v : E) : pdf 1 v * ratio l v y ^ 2 =
      second l y * pdf (1 + 2 * l ^ 2)⁻¹ (v - (2 * l / (1 + 2 * l ^ 2)) • y) := by
    rw [ratio, div_pow, ← mul_div_assoc, second_product, second]
    have hp := pdf_pos ha y
    field_simp
  rw [integral_gaussian one_pos]
  simp_rw [he]
  rw [integral_const_mul, integral_sub_right_eq_self (pdf (1 + 2 * l ^ 2)⁻¹) _,
    integral_pdf (inv_pos.mpr hb), mul_one]

theorem integral_second (l : ℝ) :
    (∫ y, second l y ∂gaussian E (1 + l ^ 2)) = (1 + l ^ 2) ^ Module.finrank ℝ E := by
  have ha : 0 < 1 + l ^ 2 := by positivity
  rw [integral_gaussian ha]
  simp only [second, mul_div_cancel₀ _ (pdf_pos ha _).ne']
  rw [integral_const_mul, integral_pdf (by positivity), mul_one]

private theorem integrable_centered_sq (l : ℝ) (y : E) :
    Integrable (fun v => (ratio l v y - 1) ^ 2) (gaussian E 1) := by
  let : IsProbabilityMeasure (gaussian E 1) := gaussian_probability one_pos
  have hs : 0 < second l y := by
    unfold second
    exact div_pos (mul_pos (by positivity) (pdf_pos (by positivity) _)) (pdf_pos (by positivity) _)
  have h2 := Integrable.of_integral_ne_zero ((integral_ratio_sq l y).trans_ne hs.ne')
  have h1 := integrable_of_integral_eq_one (unbiased l y)
  have he (v : E) : (ratio l v y - 1) ^ 2 = ratio l v y ^ 2 - 2 * ratio l v y + 1 := by ring
  simp_rw [he]
  exact (h2.sub' (h1.const_mul 2)).add (integrable_const 1)

private theorem centered_sq (l : ℝ) (y : E) :
    (∫ v, (ratio l v y - 1) ^ 2 ∂gaussian E 1) = second l y - 1 := by
  let : IsProbabilityMeasure (gaussian E 1) := gaussian_probability one_pos
  have hs : 0 < second l y := by
    unfold second
    exact div_pos (mul_pos (by positivity) (pdf_pos (by positivity) _)) (pdf_pos (by positivity) _)
  have h2 := Integrable.of_integral_ne_zero ((integral_ratio_sq l y).trans_ne hs.ne')
  have h1 := integrable_of_integral_eq_one (unbiased l y)
  have he (v : E) : (ratio l v y - 1) ^ 2 = ratio l v y ^ 2 - 2 * ratio l v y + 1 := by ring
  simp_rw [he]
  rw [integral_add (h2.sub' (h1.const_mul 2)) (integrable_const 1),
    integral_sub h2 (h1.const_mul 2), integral_const_mul, unbiased, integral_ratio_sq,
    integral_const]
  simp
  ring


section List

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem measurable_ratio (l : ℝ) : Measurable (Function.uncurry (ratio l : E → E → ℝ)) :=
  (continuous_ratio l).measurable

private theorem measurable_pair {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {f : S → T → ℝ} (hf : Measurable (Function.uncurry f))
    {u : Ω → S} {v : Ω → T} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun ω => f (u ω) (v ω)) :=
  hf.comp (hu.prodMk hv)

private theorem measurable_at (l : ℝ) (y : E) : Measurable (fun v => ratio l v y) :=
  measurable_pair (measurable_ratio (E := E) l) (u := id) (v := fun _ => y)
    measurable_id measurable_const

/-- Any pairwise independent list with standard Gaussian entry laws gives
a normalized ensemble for the translated Gaussian channel. -/
def ensemble (l : ℝ) (k : ι) (V : ι → Ω → E)
    (hV : ∀ i, MeasurePreserving (V i) μ (gaussian E 1))
    (hind : Pairwise fun i j => IndepFun (V i) (V j) μ) :
    Empirical.Ensemble ι E μ (gaussian E (1 + l ^ 2)) where
  k := k
  V := V
  L := ratio l
  measurable_V i := (hV i).measurable
  measurable_L := measurable_ratio l
  nonneg v y := (ratio_pos l v y).le
  normalized := normalized l
  unbiased := ae_of_all _ fun y => by
    have hu := (hV k).hasLaw.integral_comp (measurable_at l y).aestronglyMeasurable
    exact hu.trans (unbiased l y)
  pair := hind
  same i := ⟨(hV k).measurable.aemeasurable, (hV i).measurable.aemeasurable,
    (hV k).map_eq.trans (hV i).map_eq.symm⟩

variable [IsProbabilityMeasure μ]

/-- Expected chi-square divergence of a single Gaussian entry. The formula is
finite for every real coefficient, without a small-coefficient restriction. -/
theorem expected_chiSq (l : ℝ) {V : Ω → E} (hV : MeasurePreserving V μ (gaussian E 1)) :
    (∫⁻ ω, Empirical.chiSq (gaussian E (1 + l ^ 2)) (ratio l (V ω)) ∂μ) =
      ENNReal.ofReal ((1 + l ^ 2) ^ Module.finrank ℝ E - 1) := by
  let : IsProbabilityMeasure (gaussian E (1 + l ^ 2)) := gaussian_probability (by positivity)
  have he (y : E) :
      (∫⁻ ω, ENNReal.ofReal ((ratio l (V ω) y - 1) ^ 2) ∂μ) =
        ENNReal.ofReal (second l y - 1) := by
    have hm : Measurable (fun v => ENNReal.ofReal ((ratio l v y - 1) ^ 2)) :=
      (((measurable_at l y).sub measurable_const).pow_const (2 : ℕ)).ennreal_ofReal
    rw [hV.hasLaw.lintegral_comp hm.aemeasurable, ← centered_sq l y]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_centered_sq l y)
      (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hm : Measurable (fun z : Ω × E => ratio l (V z.1) z.2) :=
    measurable_pair (measurable_ratio (E := E) l)
      (u := fun z : Ω × E => V z.1) (v := Prod.snd)
      (hV.measurable.comp measurable_fst) measurable_snd
  unfold Empirical.chiSq
  rw [lintegral_lintegral_swap (f := fun ω y => ENNReal.ofReal ((ratio l (V ω) y - 1) ^ 2))
    ((hm.sub measurable_const).pow_const (2 : ℕ)).ennreal_ofReal.aemeasurable]
  simp_rw [he]
  have hi := Integrable.of_integral_ne_zero ((integral_second (E := E) l).trans_ne
    (by positivity))
  have hn (y : E) : 0 ≤ second l y - 1 := by
    rw [← centered_sq l y]
    exact integral_nonneg fun _ => sq_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.sub' (integrable_const 1)) (ae_of_all _ hn),
    integral_sub hi (integrable_const 1), integral_second, integral_const]
  simp

variable [Fintype ι]

/-- Doubled mutual information per coordinate, with the physical scaling
`P = dimension × number of entries`. -/
theorem normalized_information_le (l : ℝ) (k : ι) (V : ι → Ω → E)
    (hV : ∀ i, MeasurePreserving (V i) μ (gaussian E 1))
    (hind : Pairwise fun i j => IndepFun (V i) (V j) μ) {P : ℕ}
    (hP : Module.finrank ℝ E * Fintype.card ι = P) :
    2 * (ensemble l k V hV hind).information / Module.finrank ℝ E ≤
      2 * ENNReal.ofReal ((1 + l ^ 2) ^ Module.finrank ℝ E - 1) / P := by
  let : IsProbabilityMeasure (gaussian E (1 + l ^ 2)) := gaussian_probability (by positivity)
  exact (ensemble l k V hV hind).normalized_information_le hP (expected_chiSq l (hV k)).le

end List


section ProductList

variable {ι : Type*} [Fintype ι]

/-- Concrete list experiment with the product of the standard Gaussian entry
laws. The choice of `k` merely designates one entry for the variance calculation. -/
def iid (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (l : ℝ) (k : ι) :
    Empirical.Ensemble ι E (Measure.pi (fun _ : ι => gaussian E 1))
      (gaussian E (1 + l ^ 2)) := by
  letI : IsProbabilityMeasure (gaussian E 1) := gaussian_probability one_pos
  refine ensemble l k (fun i (ω : ι → E) => ω i)
    (fun i => measurePreserving_eval (fun _ : ι => gaussian E 1) i) ?_
  have hi := iIndepFun_pi (μ := fun _ : ι => gaussian E 1)
    (X := fun _ => (id : E → E)) (fun _ => measurable_id.aemeasurable)
  exact fun _ _ hij => hi.indepFun hij

theorem iid_information_le (l : ℝ) (k : ι) {P : ℕ}
    (hP : Module.finrank ℝ E * Fintype.card ι = P) :
    2 * (iid E l k).information / Module.finrank ℝ E ≤
      2 * ENNReal.ofReal ((1 + l ^ 2) ^ Module.finrank ℝ E - 1) / P := by
  let : IsProbabilityMeasure (gaussian E 1) := gaussian_probability one_pos
  let : IsProbabilityMeasure (gaussian E (1 + l ^ 2)) := gaussian_probability (by positivity)
  exact (iid E l k).normalized_information_le hP
    (expected_chiSq l (measurePreserving_eval (fun _ : ι => gaussian E 1) k)).le

/-- A uniform bound on dimension times squared gain gives the explicit
constant multiplying `1 / P` in the normalized list cost. -/
theorem iid_uniform_bound (l : ℝ) (k : ι) {P : ℕ}
    (hP : Module.finrank ℝ E * Fintype.card ι = P) {C : ℝ}
    (hC : (Module.finrank ℝ E : ℝ) * l ^ 2 ≤ C) :
    2 * (iid E l k).information / Module.finrank ℝ E ≤
      2 * ENNReal.ofReal (Real.exp C - 1) / P := by
  have he : (1 + l ^ 2) ^ Module.finrank ℝ E ≤ Real.exp C := by
    refine le_trans ?_ (Real.exp_le_exp.mpr hC)
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact Real.add_one_le_exp _) _
  exact (iid_information_le l k hP).trans (ENNReal.div_le_div_right
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (sub_le_sub he le_rfl))) _)

end ProductList

end Integration

end Letters.GaussianList
