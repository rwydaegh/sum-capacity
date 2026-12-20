import Letters.RestoreShift
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Conditional shifts with isotropic Gaussian components. The scale parameter
is the standard deviation of each component, before changing units. -/
noncomputable section
namespace Letters.ShiftLaw
open Real MeasureTheory Entropy Filter Finset
open scoped Classical RealInnerProductSpace

variable {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def units (s : ℝ) (z : κ → E) (i : κ) := s⁻¹ • z i

def scaledPdf (s : ℝ) (q : Law κ) (z : κ → E) (y : E) :=
  pdf q (units s z) (s⁻¹ • y) / s ^ Module.finrank ℝ E

def scaledRow (s : ℝ) (q : Law κ) (z : κ → E) (t : ι → E) (i : ι) (y : E) :=
  scaledPdf s q z (y - t i)

theorem scaledPdf_pos {s : ℝ} (hs : 0 < s) (q : Law κ) (z : κ → E) (y : E) :
    0 < scaledPdf s q z y :=
  div_pos (pdf_pos _ _ _) (pow_pos hs _)

private theorem weight_nonneg' (q : Law κ) (i : κ) : 0 ≤ weight q E i := by
  simpa [atom, Score.component] using atom_nonneg q (fun _ => (0 : E)) i 0

private theorem sum_weight_pos' (q : Law κ) : 0 < ∑ i, weight q E i := by
  simpa [Entropy.pdf, Score.density, Score.component] using pdf_pos q (fun _ => (0 : E)) 0

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def scaledEntropy (s : ℝ) (q : Law κ) (z : κ → E) :=
  ∫ y, scaledPdf s q z y * -log (scaledPdf s q z y)

/-- Average log likelihood ratio in the original units. -/
def scaledInfo (s : ℝ) (p : Law ι) (q : Law κ) (z : κ → E) (t : ι → E) :=
  ∫ y, kl p (scaledRow s q z t) y

def scaledFisher (s : ℝ) (q : Law κ) (z : κ → E) :=
  ∫ y, scaledPdf s q z y * ‖gradient (fun x => -log (scaledPdf s q z x)) y‖ ^ 2

private theorem rescale_integral {s : ℝ} (hs : 0 < s) (f : E → ℝ) :
    (∫ y : E, f (s⁻¹ • y) / s ^ Module.finrank ℝ E) = ∫ y, f y := by
  rw [integral_div, Measure.integral_comp_inv_smul_of_nonneg volume f hs.le, smul_eq_mul,
    mul_div_cancel_left₀ _ (pow_pos hs _).ne']

theorem integral_scaledPdf {s : ℝ} (hs : 0 < s) (q : Law κ) (z : κ → E) :
    (∫ y, scaledPdf s q z y) = 1 :=
  (rescale_integral hs (pdf q (units s z))).trans (integral_pdf _ _)

theorem scaledEntropy_eq {s : ℝ} (hs : 0 < s) (q : Law κ) (z : κ → E) :
    scaledEntropy s q z =
      entropy q (units s z) + (Module.finrank ℝ E : ℝ) * log s := by
  let x := units s z
  let c := (Module.finrank ℝ E : ℝ) * log s
  have he (y : E) : scaledPdf s q z y * -log (scaledPdf s q z y) =
      (pdf q x (s⁻¹ • y) * loss q x (s⁻¹ • y) + pdf q x (s⁻¹ • y) * c) /
        s ^ Module.finrank ℝ E := by
    unfold scaledPdf loss x c
    rw [log_div (pdf_pos _ _ _).ne' (pow_pos hs _).ne', log_pow]
    ring
  unfold scaledEntropy
  simp_rw [he]
  rw [rescale_integral hs (fun y => pdf q x y * loss q x y + pdf q x y * c),
    integral_add (integrable_pdf_loss q x x) ((integrable_pdf q x).mul_const c),
    integral_mul_const, integral_pdf, one_mul]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem scaled_hasGradient {s : ℝ} (hs : 0 < s) (q : Law κ) (z : κ → E) (y : E) :
    HasGradientAt (fun x => -log (scaledPdf s q z x))
      (s⁻¹ • score q (units s z) (s⁻¹ • y)) y := by
  have he : (fun x => -log (scaledPdf s q z x)) =
      (fun x => loss q (units s z) (s⁻¹ • x) + log (s ^ Module.finrank ℝ E)) := by
    funext x
    rw [scaledPdf, log_div (pdf_pos _ _ _).ne' (pow_pos hs _).ne', loss]
    ring
  rw [he]
  have h := Score.negLog_hasFDerivAt (v := 1) (units s z) (s⁻¹ • y)
    (weight_nonneg' (E := E) q) (sum_weight_pos' (E := E) q)
  have hd := (h.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).fun_const_smul s⁻¹)).add_const
    (log (s ^ Module.finrank ℝ E))
  change HasFDerivAt _ (innerSL ℝ _) _
  convert! hd using 1
  ext u
  simp only [score, innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]

omit [MeasurableSpace E] [BorelSpace E] in
theorem scaled_gradient {s : ℝ} (hs : 0 < s) (q : Law κ) (z : κ → E) (y : E) :
    gradient (fun x => -log (scaledPdf s q z x)) y =
      s⁻¹ • score q (units s z) (s⁻¹ • y) :=
  (scaled_hasGradient hs q z y).gradient

theorem scaledFisher_eq {s : ℝ} (hs : 0 < s) (q : Law κ) (z : κ → E) :
    scaledFisher s q z = fisher q (units s z) / s ^ 2 := by
  let f := fun y => pdf q (units s z) y * ‖score q (units s z) y‖ ^ 2 / s ^ 2
  have he (y : E) : scaledPdf s q z y * ‖gradient (fun x => -log (scaledPdf s q z x)) y‖ ^ 2 =
      f (s⁻¹ • y) / s ^ Module.finrank ℝ E := by
    rw [scaled_gradient hs, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    unfold scaledPdf f
    ring
  unfold scaledFisher
  simp_rw [he]
  rw [rescale_integral hs f]
  exact integral_div _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem scaled_kl {s : ℝ} (hs : 0 < s) (p : Law ι) (q : Law κ) (z : κ → E)
    (t : ι → E) (y : E) :
    kl p (scaledRow s q z t) y =
      kl p (row q (units s z) (units s t) 1) (s⁻¹ • y) / s ^ Module.finrank ℝ E := by
  let r := row q (units s z) (units s t) 1
  have he (i : ι) : scaledRow s q z t i y = r i (s⁻¹ • y) / s ^ Module.finrank ℝ E := by
    simp only [scaledRow, scaledPdf, r, row, one_smul, smul_sub, units]
  have ha : avg p (scaledRow s q z t) y = avg p r (s⁻¹ • y) / s ^ Module.finrank ℝ E := by
    simp only [avg, he, mul_div_assoc, sum_div]
  have hp : 0 < avg p r (s⁻¹ • y) := by
    rw [show avg p r = _ from avg_eq_pdf p q (units s z) (units s t) 1]
    exact pdf_pos _ _ _
  unfold kl
  rw [ha, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have hi : 0 < r i (s⁻¹ • y) := pdf_pos _ _ _
  rw [he, log_div hi.ne' (pow_pos hs _).ne', log_div hp.ne' (pow_pos hs _).ne']
  unfold r
  ring

theorem scaledInfo_eq {s : ℝ} (hs : 0 < s) (p : Law ι) (q : Law κ) (z : κ → E)
    (t : ι → E) :
    scaledInfo s p q z t = info p q (units s z) (units s t) 1 := by
  unfold scaledInfo
  simp_rw [scaled_kl hs]
  rw [rescale_integral hs (kl p (row q (units s z) (units s t) 1))]
  exact (kl_integral _ _ _ _ _ (avg_eq_pdf _ _ _ _ _)).2

theorem scaledInfo_entropy {s : ℝ} (hs : 0 < s) (p : Law ι) (q : Law κ) (z : κ → E)
    (t : ι → E) :
    scaledInfo s p q z t =
      scaledEntropy s (mix p q) (clouds z t 1) - scaledEntropy s q z := by
  have he : units s (clouds z t 1) = clouds (units s z) (units s t) 1 := by
    funext i
    simp only [units, clouds, one_smul, smul_add]
  rw [scaledInfo_eq hs, scaledEntropy_eq hs, scaledEntropy_eq hs, he,
    add_sub_add_right_eq_sub]
  rfl

theorem fisher_nonneg (q : Law κ) (z : κ → E) : 0 ≤ fisher q z :=
  integral_nonneg fun y => mul_nonneg (pdf_pos q z y).le (sq_nonneg _)

/-- The upper bound is the Fisher trace when the component is disclosed. -/
theorem fisher_le_dim (q : Law κ) (z : κ → E) :
    fisher q z ≤ (Module.finrank ℝ E : ℝ) := by
  have hi (i : κ) := integrable_atom_second q z i
  calc
    _ ≤ ∫ y, ∑ i, atom q z i y * ‖y - z i‖ ^ 2 := by
      apply integral_mono (integrable_fisher q z) (integrable_finsetSum _ fun i _ => hi i)
      intro y
      simpa only [Entropy.pdf, atom, score, inv_one, one_smul] using
        Score.density_mul_score_sq_le (v := 1) z y (weight_nonneg' (E := E) q) (sum_weight_pos' (E := E) q)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      simp_rw [integral_atom_second, ← sum_mul, q.total, one_mul]

theorem scaledInfo_nonneg {s : ℝ} (hs : 0 < s) (p : Law ι) (q : Law κ) (z : κ → E)
    (t : ι → E) : 0 ≤ scaledInfo s p q z t := by
  apply integral_nonneg
  intro y
  let r := scaledRow s q z t
  let a := avg p r y
  have hr (i : ι) : 0 < r i y := scaledPdf_pos hs _ _ _
  have ha : 0 < a := by
    have hex : ∃ i, 0 < p.prob i := by
      by_contra! h
      have hu := sum_nonpos (s := univ) (fun i _ => h i)
      rw [p.total] at hu
      exact one_pos.not_ge hu
    obtain ⟨i, hi⟩ := hex
    exact sum_pos' (fun j _ => mul_nonneg (p.nonneg j) (hr j).le)
      ⟨i, mem_univ _, mul_pos hi (hr i)⟩
  have he : (∑ i, p.prob i * (r i y - a)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, p.total, one_mul]
    exact sub_self _
  change (0 : ℝ) ≤ kl p r y
  rw [← he]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ha (hr i))) (hr i).le
  rw [log_div ha.ne' (hr i).ne', mul_sub, mul_sub, mul_div_cancel₀ _ (hr i).ne'] at h
  change _ ≤ p.prob i * r i y * (log (r i y) - log a)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) (p.nonneg i)

section Average

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
    (q : W → Law κ) (z : W → κ → E)
    (hq : ∀ i, Measurable fun w => (q w).prob i) (hz : ∀ i, Measurable fun w => z w i)

include hq hz in
private theorem pdf_meas :
    Measurable (fun u : W × E => pdf (q u.1) (z u.1) u.2) := by
  unfold Entropy.pdf Score.density
  refine Finset.measurable_sum _ fun i _ => ?_
  have hw : Measurable (fun u : W × E => (q u.1).prob i) := (hq i).comp measurable_fst
  have hm : Measurable (fun u : W × E => z u.1 i) := (hz i).comp measurable_fst
  unfold Score.component weight
  exact (hw.div_const _).mul
    (((measurable_snd.sub hm).norm.pow_const 2).const_mul _).exp

include hq hz in
private theorem fisher_meas : Measurable (fun w => fisher (q w) (z w)) := by
  have hp := pdf_meas q z hq hz
  have hm : Measurable (fun u : W × E => score (q u.1) (z u.1) u.2) := by
    unfold score Score.negScore
    refine Finset.measurable_sum _ fun i _ => ?_
    have hw : Measurable (fun u : W × E => (q u.1).prob i) := (hq i).comp measurable_fst
    have hd : Measurable (fun u : W × E => u.2 - z u.1 i) :=
      measurable_snd.sub ((hz i).comp measurable_fst)
    unfold Score.posterior Score.component weight
    exact (((hw.div_const _).mul ((hd.norm.pow_const 2).const_mul _).exp).div hp).smul
      (hd.const_smul _)
  exact ((hp.mul (hm.norm.pow_const 2)).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

include hq hz in
theorem integrable_scaledFisher (μ : Measure W) [IsProbabilityMeasure μ] {s : ℝ} (hs : 0 < s) :
    Integrable (fun w => scaledFisher s (q w) (z w)) μ := by
  simp_rw [scaledFisher_eq hs]
  apply Integrable.div_const
  have hm := fisher_meas q (fun w => units s (z w)) hq (fun i => (hz i).const_smul _)
  refine (integrable_const (μ := μ) (Module.finrank ℝ E : ℝ)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (fisher_nonneg _ _)]
  exact fisher_le_dim _ _

include hq hz in
private theorem entropy_meas : Measurable (fun w => entropy (q w) (z w)) := by
  have hp := pdf_meas q z hq hz
  exact ((hp.mul hp.log.neg).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

include hq hz in
theorem scaledInfo_meas {s : ℝ} (hs : 0 < s) (p : Law ι) (t : ι → E) :
    Measurable (fun w => scaledInfo s p (q w) (z w) t) := by
  simp_rw [scaledInfo_eq hs, info]
  refine (entropy_meas _ _ ?_ ?_).sub (entropy_meas _ _ hq (fun i => (hz i).const_smul _))
  · exact fun i => (hq i.2).const_mul _
  · exact fun i => ((hz i.2).const_smul _).add_const _

end Average

/-- The probability law of the shift is fixed across all labels. Both the
weights and the centers of the noise mixture can depend on the label. -/
theorem conditional_estimate {W : Type*} [MeasurableSpace W] (μ : Measure W)
    [IsProbabilityMeasure μ] (q : W → Law κ) (z : W → κ → E)
    (hq : ∀ i, Measurable fun w => (q w).prob i) (hz : ∀ i, Measurable fun w => z w i)
    (p : Law ι) (x : ι → F) (R : F →L[ℝ] E) (hR : ‖R‖ ≤ 1) {s d P : ℝ} {K : ℕ}
    (hs : 0 < s) (hd : 0 ≤ d) (hscale : d / s ≤ P)
    (h : ∀ L : F →L[ℝ] E, ‖L‖ ≤ P → ∀ (r : Law κ) (u : κ → E),
      2 * info p r u (fun i => L (x i)) 1 ≤
        (1+1/(K:ℝ)^3)*(‖L‖^2 * fisher r u) + P ^ (-0.15 : ℝ)) :
    let t := fun i => d • R (x i)
    Integrable (fun w => scaledInfo s p (q w) (z w) t) μ ∧
    2 * (∫ w, scaledInfo s p (q w) (z w) t ∂μ) ≤
      (1+1/(K:ℝ)^3)*(d^2 * ∫ w, scaledFisher s (q w) (z w) ∂μ) + P ^ (-0.15 : ℝ) := by
  intro t
  let L := (d / s) • R
  let c := 1+1/(K:ℝ)^3
  have hc : 0 ≤ c := by unfold c; positivity
  have hL : ‖L‖ ≤ d / s := by
    unfold L
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hd hs.le)]
    exact mul_le_of_le_one_right (div_nonneg hd hs.le) hR
  have ht : units s t = fun i => L (x i) := by
    funext i
    simp only [units, t, L, smul_apply, smul_smul, div_eq_inv_mul]
  have hb (w : W) : 2 * scaledInfo s p (q w) (z w) t ≤
      c * (d ^ 2 * scaledFisher s (q w) (z w)) + P ^ (-0.15 : ℝ) := by
    rw [scaledInfo_eq hs, ht, scaledFisher_eq hs]
    refine (h L (hL.trans hscale) _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left ?_ hc) le_rfl)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg L) hL 2)
      (fisher_nonneg _ _)).trans_eq (by ring)
  have hj := integrable_scaledFisher q z hq hz μ hs
  have hu := ((hj.const_mul (d ^ 2)).const_mul c).add
    (integrable_const (μ := μ) (P ^ (-0.15 : ℝ)))
  have hi : Integrable (fun w => scaledInfo s p (q w) (z w) t) μ := by
    refine hu.mono' (scaledInfo_meas q z hq hz hs p t).aestronglyMeasurable ?_
    filter_upwards with w
    have hn := scaledInfo_nonneg hs p (q w) (z w) t
    rw [Real.norm_of_nonneg hn]
    exact (show scaledInfo s p (q w) (z w) t ≤ 2 * scaledInfo s p (q w) (z w) t by
      linarith only [hn]).trans (hb w)
  refine ⟨hi, ?_⟩
  have hu' := integral_mono (hi.const_mul 2) hu hb
  simp only [Pi.add_apply] at hu'
  rw [integral_const_mul, integral_add ((hj.const_mul _).const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hu'
  exact hu'

open Comparison ClippedChannel

variable [MeasurableSpace F] [BorelSpace F]

section SideObservation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Posterior component probabilities after observing the complement with
independent Gaussian noise. This includes components of prior mass zero. -/
def sideWeights (s : ℝ) (q : Law κ) (b : κ → H) (y : H) : Law κ where
  prob i := atom q (units s b) i (s⁻¹ • y) / Entropy.pdf q (units s b) (s⁻¹ • y)
  nonneg i := div_nonneg (atom_nonneg _ _ _ _) (pdf_pos _ _ _).le
  total := by
    rw [← sum_div]
    exact div_self (pdf_pos _ _ _).ne'

private def single : Law Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

/-- The two Gaussian observations are independent given the component. -/
def jointPdf (s : ℝ) (q : Law κ) (z : κ → E) (b : κ → H) (y : H) (x : E) :=
  ∑ i, q.prob i * scaledPdf s single (fun _ => b i) y * scaledPdf s single (fun _ => z i) x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem scaledPdf_sum (s : ℝ) (q : Law κ) (z : κ → E) (x : E) :
    scaledPdf s q z x = ∑ i, q.prob i * scaledPdf s single (fun _ => z i) x := by
  unfold scaledPdf Entropy.pdf Score.density
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_unique, Score.component, weight, units, single]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem jointPdf_factor (s : ℝ) (q : Law κ) (z : κ → E) (b : κ → H) (y : H) (x : E) :
    jointPdf s q z b y x =
      scaledPdf s q b y * scaledPdf s (sideWeights s q b y) z x := by
  rw [jointPdf, scaledPdf_sum s (sideWeights s q b y), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  congr 1
  change _ = (Entropy.pdf q (units s b) (s⁻¹ • y) / s ^ Module.finrank ℝ H) *
    (atom q (units s b) i (s⁻¹ • y) / Entropy.pdf q (units s b) (s⁻¹ • y))
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ (pdf_pos _ _ _).ne']
  simp only [scaledPdf, Entropy.pdf, Score.density, Fintype.sum_unique, atom, Score.component,
    units, weight, single]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem jointPdf_gradient {s : ℝ} (hs : 0 < s) (q : Law κ) (z : κ → E) (b : κ → H)
    (y : H) (x : E) :
    gradient (fun u => -log (jointPdf s q z b y u)) x =
      gradient (fun u => -log (scaledPdf s (sideWeights s q b y) z u)) x := by
  let r := sideWeights s q b y
  have he : (fun u => -log (jointPdf s q z b y u)) =
      (fun u => -log (scaledPdf s r z u) + -log (scaledPdf s q b y)) := by
    funext u
    rw [jointPdf_factor, log_mul (scaledPdf_pos hs _ _ _).ne' (scaledPdf_pos hs _ _ _).ne']
    change -(_ + log (scaledPdf s r z u)) = _
    ring
  rw [he, scaled_gradient hs]
  apply HasGradientAt.gradient
  exact (scaled_hasGradient hs r z x).hasFDerivAt.add_const _

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

omit [FiniteDimensional ℝ H] in
theorem measurable_sideWeights (s : ℝ) (q : Law κ) (b : κ → H) (i : κ) :
    Measurable (fun y => (sideWeights s q b y).prob i) := by
  have ha (j : κ) : Continuous (fun y => atom q (units s b) j (s⁻¹ • y)) := by
    unfold atom Score.component
    fun_prop
  exact (ha i).measurable.div (continuous_finsetSum _ (fun j _ => ha j)).measurable

def sideLaw (s : ℝ) (q : Law κ) (b : κ → H) : Measure H :=
  Empirical.output volume (scaledPdf s q b)

theorem sideLaw_probability {s : ℝ} (hs : 0 < s) (q : Law κ) (b : κ → H) :
    IsProbabilityMeasure (sideLaw s q b) :=
  Empirical.output_probability (fun _ => (scaledPdf_pos hs _ _ _).le) (integral_scaledPdf hs q b)

/-- Joint Fisher trace in the first block of coordinates. -/
def blockFisher (s : ℝ) (q : Law κ) (z : κ → E) (b : κ → H) :=
  ∫ y, ∫ x, jointPdf s q z b y x * ‖gradient (fun u => -log (jointPdf s q z b y u)) x‖ ^ 2

theorem sideFisher_eq {s : ℝ} (hs : 0 < s) (q : Law κ) (z : κ → E) (b : κ → H) :
    (∫ y, scaledFisher s (sideWeights s q b y) z ∂sideLaw s q b) = blockFisher s q z b := by
  have hm : Continuous (scaledPdf s q b) := by
    unfold scaledPdf Entropy.pdf Score.density Score.component
    fun_prop
  rw [sideLaw, Empirical.output, integral_withDensity_eq_integral_toReal_smul
    hm.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold blockFisher
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (scaledPdf_pos hs _ _ _).le, smul_eq_mul, scaledFisher,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [jointPdf_gradient hs, jointPdf_factor, mul_assoc]

end SideObservation


section Split

open WithLp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (U : F ≃ₗᵢ[ℝ] WithLp 2 (H × E))

def active : F →L[ℝ] E :=
  (sndL 2 ℝ H E).comp U.toContinuousLinearEquiv.toContinuousLinearMap

def inactive : F →L[ℝ] H :=
  (fstL 2 ℝ H E).comp U.toContinuousLinearEquiv.toContinuousLinearMap

omit [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem active_norm_le : ‖active U‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← U.norm_map x, prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_left (sq_nonneg _)

private def joinPoint (y : H) (x : E) := U.symm (toLp 2 (y,x))

omit [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem join_norm (s : ℝ) (v : F) (y : H) (x : E) :
    ‖s⁻¹ • joinPoint U y x - s⁻¹ • v‖ ^ 2 =
      ‖s⁻¹ • y - s⁻¹ • inactive U v‖ ^ 2 + ‖s⁻¹ • x - s⁻¹ • active U v‖ ^ 2 := by
  rw [← U.norm_map, map_sub, map_smul, map_smul, joinPoint, U.apply_symm_apply,
    prod_norm_sq_eq_of_L2]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem single_formula (s : ℝ) (v x : E) :
    scaledPdf s single (fun _ => v) x =
      (1 / (Real.pi / 2⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        exp (-(2 * 1)⁻¹ * ‖s⁻¹ • x - s⁻¹ • v‖ ^ 2)) / s ^ Module.finrank ℝ E := by
  rw [scaledPdf, Entropy.pdf, Score.density, Fintype.sum_unique]
  rfl

variable [FiniteDimensional ℝ H]

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] in
private theorem single_factor (s : ℝ) (v : F) (y : H) (x : E) :
    scaledPdf s single (fun _ => v) (joinPoint U y x) =
      scaledPdf s single (fun _ => inactive U v) y * scaledPdf s single (fun _ => active U v) x := by
  have hd : Module.finrank ℝ F = Module.finrank ℝ H + Module.finrank ℝ E := by
    rw [(U.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (H × E))).finrank_eq, Module.finrank_prod]
  rw [single_formula, single_formula, single_formula, join_norm, hd, Nat.cast_add, add_div,
    rpow_add (by positivity : 0 < Real.pi / (2:ℝ)⁻¹), pow_add, mul_add, exp_add]
  ring

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] in
theorem jointPdf_split (s : ℝ) (q : Law κ) (v : κ → F) (y : H) (x : E) :
    jointPdf s q (active U ∘ v) (inactive U ∘ v) y x =
      scaledPdf s q v (joinPoint U y x) := by
  rw [scaledPdf_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [single_factor, mul_assoc]
  rfl


private def activeEmbedding : E →L[ℝ] F :=
  U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ H E))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace E] [BorelSpace E] in
private theorem join_deriv (y : H) (x : E) :
    HasFDerivAt (joinPoint U y) (activeEmbedding U) x := by
  have he : joinPoint U y = fun u => activeEmbedding U u + joinPoint U y 0 := by
    funext u
    change U.symm (toLp 2 (y,u)) = U.symm (toLp 2 (0,u)) + U.symm (toLp 2 (y,0))
    rw [← map_add, ← toLp_add]
    simp
  rw [he]
  exact (activeEmbedding U).hasFDerivAt.add_const _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace E] [BorelSpace E] in
private theorem active_inner (v : F) (x : E) :
    ⟪v, activeEmbedding U x⟫ = ⟪active U v, x⟫ := by
  change ⟪v, U.symm (toLp 2 (0,x))⟫ = _
  rw [← U.inner_map_map, U.apply_symm_apply, prod_inner_apply, ofLp_toLp,
    inner_zero_right, zero_add]
  rfl

variable [FiniteDimensional ℝ F]

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] in
private theorem split_gradient {s : ℝ} (hs : 0 < s) (q : Law κ) (v : κ → F) (y : H) (x : E) :
    gradient (fun u => -log (jointPdf s q (active U ∘ v) (inactive U ∘ v) y u)) x =
      active U (gradient (fun w => -log (scaledPdf s q v w)) (joinPoint U y x)) := by
  simp_rw [jointPdf_split]
  rw [scaled_gradient hs]
  apply HasGradientAt.gradient
  change HasFDerivAt _ (innerSL ℝ _) _
  have h := (scaled_hasGradient hs q v (joinPoint U y x)).hasFDerivAt.comp x (join_deriv U y x)
  convert! h using 1
  ext u
  exact (active_inner U _ u).symm

/-- Trace of the Fisher matrix on the active subspace in original coordinates. -/
def projectedFisher (s : ℝ) (q : Law κ) (v : κ → F) :=
  ∫ w, scaledPdf s q v w * ‖active U (gradient (fun u => -log (scaledPdf s q v u)) w)‖ ^ 2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] in
private theorem integrable_projected {s : ℝ} (hs : 0 < s) (q : Law κ) (v : κ → F) :
    Integrable (fun w =>
      scaledPdf s q v w * ‖active U (gradient (fun u => -log (scaledPdf s q v u)) w)‖ ^ 2) := by
  let f := fun w => scaledPdf s q v w *
    ‖gradient (fun u => -log (scaledPdf s q v u)) w‖ ^ 2
  have h : Integrable f := by
    have hg := ((integrable_fisher q (units s v)).comp_smul (inv_ne_zero hs.ne')).div_const
      (s ^ Module.finrank ℝ F * s ^ 2)
    refine hg.congr (ae_of_all _ fun w => ?_)
    dsimp only [f]
    rw [scaled_gradient hs, scaledPdf, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  refine h.mono' ?_ (ae_of_all _ fun w => ?_)
  · simp_rw [scaled_gradient hs]
    have hp : Continuous (scaledPdf s q v) := by
      unfold scaledPdf Entropy.pdf Score.density Score.component
      fun_prop
    have hm : Measurable (fun w => score q (units s v) (s⁻¹ • w)) :=
      (measurable_score _ _).comp (measurable_id.const_smul _)
    exact (hp.measurable.mul
      (((active U).measurable.comp (hm.const_smul s⁻¹)).norm.pow_const 2)).aestronglyMeasurable
  · dsimp only [f]
    rw [Real.norm_of_nonneg (mul_nonneg (scaledPdf_pos hs _ _ _).le (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      (scaledPdf_pos hs _ _ _).le
    exact ((active U).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (active_norm_le U))

variable [MeasurableSpace H] [BorelSpace H]

/-- The extra observation exposes the active block of the original score.
Both sides are unnormalized traces. The coordinate split can have a
zero-dimensional factor. -/
theorem blockFisher_eq {s : ℝ} (hs : 0 < s) (q : Law κ) (v : κ → F) :
    blockFisher s q (active U ∘ v) (inactive U ∘ v) = projectedFisher U s q v := by
  let e := (MeasurableEquiv.toLp 2 (H × E)).trans U.symm.toMeasurableEquiv
  have he : MeasurePreserving e := U.symm.measurePreserving.comp (volume_preserving_toLp H E)
  let f := fun w => scaledPdf s q v w *
    ‖active U (gradient (fun u => -log (scaledPdf s q v u)) w)‖ ^ 2
  have hi : Integrable (f ∘ e) (volume.prod volume) :=
    he.integrable_comp_of_integrable (integrable_projected U hs q v)
  unfold blockFisher
  simp_rw [split_gradient U hs, jointPdf_split]
  exact (integral_prod (f ∘ e) hi).symm.trans (he.integral_comp' f)

/-- Information in the active coordinates after the receiver also sees a
noisy copy of the complementary coordinates. -/
def observedInfo (s : ℝ) (p : Law ι) (x : ι → F) (q : Law κ) (v : κ → F) :=
  ∫ y, scaledInfo s p (sideWeights s q (inactive U ∘ v) y) (active U ∘ v) (active U ∘ x)
    ∂sideLaw s q (inactive U ∘ v)

end Split

section Applications

variable [FiniteDimensional ℝ F]

variable {T Ω : Type*} [MeasurableSpace Ω]
    {l : Filter T} {a b : ℝ} {K : ℕ}
    (D : T → State F Ω K a b)
    (hK : 4194304 ≤ K) (hd : 128*Module.finrank ℝ F ≤ K)
    (hg : 1/4 ≤ a^2) (ha : a^2 < 1) (hb : b^2 < 1)
    (hn : Tendsto (fun t => ((D t).n:ℝ)) l atTop)
    {σ : T → ℝ} (hs : ∀ t, |σ t| = 1)
    {α : T → Type*} [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, MeasurableSingletonClass (α t)]
    (I : ∀ t, Ω → α t) (B : ∀ t, α t → F)
    (mI : ∀ t, Measurable (I t))
    (hB : ∀ t, ∀ᵐ ω ∂(D t).law, (D t).B ω = B t (I t ω))

include hK hd hg ha hb hn hs mI hB

/-- At the first receiver the physical displacement is σg times the projected
input. The component standard deviation can be any s ≥ 1, in particular
the square root of the increased variance used in the converse. -/
theorem common_from_outputs :
    ∀ᶠ t in l, ∀ (R : F →L[ℝ] E), ‖R‖ ≤ 1 →
      ∀ (s : ℝ), 1 ≤ s → ∀ (W β : Type*) [MeasurableSpace W] [Fintype β]
        (μ : Measure W) [IsProbabilityMeasure μ] (q : W → Law β) (z : W → β → E),
        (∀ i, Measurable fun w => (q w).prob i) → (∀ i, Measurable fun w => z w i) →
        let p : Law (α t) := ⟨fun i => ((D t).law.map (I t)).real {i},
          fun _ => measureReal_nonneg,by simp⟩
        let u := fun i => (σ t * a^2) • R (B t i)
        2 * (∫ w, (scaledEntropy s (mix p (q w)) (clouds (z w) u 1) -
            scaledEntropy s (q w) (z w)) ∂μ) ≤
          (1+1/(K:ℝ)^3)*((a^2)^2 * Q K (D t).n *
            ∫ w, scaledFisher s (q w) (z w) ∂μ) + P K (D t).n ^ (-0.15 : ℝ) := by
  have hh := from_outputs (E := E) D hK hd hg ha hb hn hs I B mI hB
  filter_upwards [hh] with t ht
  intro R hR s hS W β _ _ μ _ q z hq hz p u
  have hN : (1:ℝ) ≤ (D t).n := by
    exact_mod_cast (show 1 ≤ (D t).n by have := (D t).hn; omega)
  have hQ : 1 ≤ Q K (D t).n := one_le_pow₀ hN
  have hQP : Q K (D t).n ≤ P K (D t).n := pow_le_pow_right₀ hN (Nat.sub_le _ _)
  let d := a^2 * √(Q K (D t).n)
  have hq' : 0 < Q K (D t).n := zero_lt_one.trans_le hQ
  have hpos : 0 < s := zero_lt_one.trans_le hS
  have hd' : 0 ≤ d := by unfold d; positivity
  have he : d / s ≤ P K (D t).n := by
    refine (div_le_self hd' hS).trans ((mul_le_of_le_one_left (sqrt_nonneg _) ha.le).trans ?_)
    exact (sqrt_le_self_iff.mpr (.inr hQ)).trans hQP
  let x := fun i => (σ t / √(Q K (D t).n)) • B t i
  have hux : (fun i => d • R (x i)) = u := by
    funext i
    simp only [d, x, u, map_smul, smul_smul]
    congr 1
    field_simp
  have hh' := (conditional_estimate μ q z hq hz p x R hR hpos hd' he (K := K)
    (fun L hL => ht L hL β)).2
  rw [hux, show d^2 = (a^2)^2 * Q K (D t).n by unfold d; rw [mul_pow, sq_sqrt hq'.le]] at hh'
  simp_rw [scaledInfo_entropy hpos] at hh'
  exact hh'


/-- Conditional shift estimate for the normalized weaker input. The
condition on s gives a component variance of at least P⁻². -/
theorem conditional_from_outputs :
    ∀ᶠ t in l, ∀ (R : F →L[ℝ] E), ‖R‖ ≤ 1 →
      ∀ (s : ℝ), 0 < s → 1 ≤ P K (D t).n * s →
      ∀ (W β : Type*) [MeasurableSpace W] [Fintype β]
        (μ : Measure W) [IsProbabilityMeasure μ] (q : W → Law β) (z : W → β → E),
        (∀ i, Measurable fun w => (q w).prob i) → (∀ i, Measurable fun w => z w i) →
        let p : Law (α t) := ⟨fun i => ((D t).law.map (I t)).real {i},
          fun _ => measureReal_nonneg,by simp⟩
        let u := fun i => R ((σ t / √(Q K (D t).n)) • B t i)
        Integrable (fun w => scaledInfo s p (q w) (z w) u) μ ∧
        2 * (∫ w, scaledInfo s p (q w) (z w) u ∂μ) ≤
          (1+1/(K:ℝ)^3)*(∫ w, scaledFisher s (q w) (z w) ∂μ) +
            P K (D t).n ^ (-0.15 : ℝ) := by
  have hh := from_outputs (E := E) D hK hd hg ha hb hn hs I B mI hB
  filter_upwards [hh] with t ht
  intro R hR s hS he W β _ _ μ _ q z hq hz p u
  let x := fun i => (σ t / √(Q K (D t).n)) • B t i
  have hu := conditional_estimate μ q z hq hz p x R hR hS zero_le_one
    ((div_le_iff₀ hS).mpr he) (K := K) (fun L hL => ht L hL β)
  simpa only [one_smul, one_pow, one_mul] using hu

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- First receiver, with the finite common label and a Gaussian observation
of the complementary coordinates. The active block of the joint score is
averaged with the original label probabilities. -/
theorem common_side_from_outputs :
    ∀ᶠ t in l, ∀ (R : F →L[ℝ] E), ‖R‖ ≤ 1 →
      ∀ (s : ℝ), 1 ≤ s → ∀ (W β : Type*) [Fintype W] [Fintype β]
        (r : Law W) (q : W → Law β) (z : W → β → E) (v : W → β → H),
        let p : Law (α t) := ⟨fun i => ((D t).law.map (I t)).real {i},
          fun _ => measureReal_nonneg,by simp⟩
        let u := fun i => (σ t * a^2) • R (B t i)
        2 * (∑ w, r.prob w * ∫ y,
            scaledInfo s p (sideWeights s (q w) (v w) y) (z w) u ∂sideLaw s (q w) (v w)) ≤
          (1+1/(K:ℝ)^3)*((a^2)^2 * Q K (D t).n *
            ∑ w, r.prob w * blockFisher s (q w) (z w) (v w)) + P K (D t).n ^ (-0.15 : ℝ) := by
  have hh := common_from_outputs (E := E) D hK hd hg ha hb hn hs I B mI hB
  filter_upwards [hh] with t ht
  intro R hR s hS W β _ _ r q z v p u
  have hpos : 0 < s := zero_lt_one.trans_le hS
  have hw (w : W) : 2 * (∫ y, scaledInfo s p (sideWeights s (q w) (v w) y) (z w) u
        ∂sideLaw s (q w) (v w)) ≤
      (1+1/(K:ℝ)^3)*((a^2)^2 * Q K (D t).n * blockFisher s (q w) (z w) (v w)) +
        P K (D t).n ^ (-0.15 : ℝ) := by
    let := sideLaw_probability hpos (q w) (v w)
    have h := ht R hR s hS H β (sideLaw s (q w) (v w)) (sideWeights s (q w) (v w))
      (fun _ => z w) (measurable_sideWeights _ _ _) (fun _ => measurable_const)
    rw [sideFisher_eq hpos] at h
    simp_rw [scaledInfo_entropy hpos]
    exact h
  have hu := sum_le_sum (s := univ) (fun w _ => mul_le_mul_of_nonneg_left (hw w) (r.nonneg w))
  simp only [mul_add, sum_add_distrib, ← sum_mul, r.total, one_mul] at hu
  simp only [mul_sum]
  convert hu using 1
  · exact sum_congr rfl fun w _ => by ring
  · congr 1
    exact sum_congr rfl fun w _ => by ring


/-- The active-coordinate term from the first receiver after dividing
the doubled information by the full letter length. -/
theorem projected_from_outputs :
    ∀ᶠ t in l, ∀ (U : F ≃ₗᵢ[ℝ] WithLp 2 (H × E)),
      ∀ (s : ℝ), 1 ≤ s → ∀ (W β : Type*) [Fintype W] [Fintype β]
        (r : Law W) (q : W → Law β) (v : W → β → F),
        let p : Law (α t) := ⟨fun i => ((D t).law.map (I t)).real {i},
          fun _ => measureReal_nonneg,by simp⟩
        let x := fun i => (σ t * a^2) • B t i
        let n : ℝ := Module.finrank ℝ F
        let J := ∑ w, r.prob w * projectedFisher U s (q w) (v w)
        let ell := a^2 * Q K (D t).n * J / n
        2 / n * (∑ w, r.prob w * observedInfo U s p x (q w) (v w)) ≤
          a^2 * (1+1/(K:ℝ)^3) * ell + P K (D t).n ^ (-0.15 : ℝ) / n := by
  have hh := common_side_from_outputs (E := E) (H := H) D hK hd hg ha hb hn hs I B mI hB
  filter_upwards [hh] with t ht
  intro U s hS W β _ _ r q v p x n J ell
  have hpos : 0 < s := zero_lt_one.trans_le hS
  have h := ht (active U) (active_norm_le U) s hS W β r q
    (fun w => active U ∘ v w) (fun w => inactive U ∘ v w)
  have he : (fun i => (σ t * a^2) • active U (B t i)) = active U ∘ x := by
    funext i
    simp only [Function.comp_apply, x, map_smul]
  dsimp only at h
  simp_rw [blockFisher_eq U hpos, he] at h
  rw [div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq ?_
  unfold ell J n
  ring

/-- A common power threshold for every rank and every orthogonal split
into Euclidean coordinates, including the empty and full active spaces. -/
theorem all_ranks_from_outputs :
    ∀ᶠ t in l, ∀ k : Fin (Module.finrank ℝ F + 1),
      ∀ (U : F ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (Module.finrank ℝ F - k.val)) ×
          EuclideanSpace ℝ (Fin k.val))),
      ∀ (s : ℝ), 1 ≤ s → ∀ (W β : Type*) [Fintype W] [Fintype β]
        (r : Law W) (q : W → Law β) (v : W → β → F),
        let p : Law (α t) := ⟨fun i => ((D t).law.map (I t)).real {i},
          fun _ => measureReal_nonneg,by simp⟩
        let x := fun i => (σ t * a^2) • B t i
        let n : ℝ := Module.finrank ℝ F
        let J := ∑ w, r.prob w * projectedFisher U s (q w) (v w)
        let ell := a^2 * Q K (D t).n * J / n
        2 / n * (∑ w, r.prob w * observedInfo U s p x (q w) (v w)) ≤
          a^2 * (1+1/(K:ℝ)^3) * ell + P K (D t).n ^ (-0.15 : ℝ) / n := by
  exact eventually_all.mpr fun k =>
    projected_from_outputs (H := EuclideanSpace ℝ (Fin (Module.finrank ℝ F - k.val)))
      (E := EuclideanSpace ℝ (Fin k.val)) D hK hd hg ha hb hn hs I B mI hB

end Applications

end Letters.ShiftLaw
