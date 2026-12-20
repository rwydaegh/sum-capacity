import Letters.FisherTangent
import Letters.GaussianList

/-!
# Information in the active coordinates of the second receiver

Compare the output with a Gaussian of variance `C` and use the Fisher
lower bound on the entropy before shifting. Keeping the energy error
linear permits averaging over both the extra observation and the label.
Neither comparison divides by the dimension of the active space.
-/

noncomputable section
namespace Letters.ShiftLaw

open Real MeasureTheory Entropy Finset
open scoped RealInnerProductSpace

variable {ι κ E F H : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Upper

local notation "m" => (Module.finrank ℝ E : ℝ)

/-- Reflection through the component center cancels the cross term. -/
private theorem atom_moment (q : Law κ) (z : κ → E) (i : κ) :
    Integrable (fun y => atom q z i y * ‖y‖ ^ 2) ∧
    (∫ y, atom q z i y * ‖y‖ ^ 2) = q.prob i * m + q.prob i * ‖z i‖ ^ 2 := by
  let f := fun y => atom q z i y * ‖y‖ ^ 2
  let a := z i + z i
  have he (y : E) : f y + f (a - y) =
      2 * (atom q z i y * ‖y - z i‖ ^ 2 + atom q z i y * ‖z i‖ ^ 2) := by
    have ha : atom q z i (a - y) = atom q z i y := by
      unfold atom Score.component
      rw [show a - y - z i = -(y - z i) by unfold a; abel, norm_neg]
    have hn := parallelogram_law_with_norm ℝ (y - z i) (z i)
    rw [sub_add_cancel, show y - z i - z i = -(a - y) by unfold a; abel, norm_neg] at hn
    rw [show f (a - y) = atom q z i y * ‖a - y‖ ^ 2 by simp only [f, ha]]
    unfold f
    rw [← mul_add, hn]
    ring
  have ha := integrable_atom q z i
  have hb := integrable_atom_second q z i
  have hi : Integrable f := by
    refine ((hb.add (ha.mul_const (‖z i‖ ^ 2))).const_mul 2).mono'
      (ha.aestronglyMeasurable.mul (by fun_prop)) ?_
    filter_upwards with y
    simp only [Pi.add_apply, ← he]
    rw [Real.norm_of_nonneg (show 0 ≤ f y from
      mul_nonneg (atom_nonneg _ _ _ _) (sq_nonneg _))]
    exact le_add_of_nonneg_right (mul_nonneg (atom_nonneg _ _ _ _) (sq_nonneg _))
  refine ⟨hi, ?_⟩
  have hu := integral_congr_ae (μ := volume) (ae_of_all _ he)
  rw [integral_add hi (hi.comp_sub_left a), integral_sub_left_eq_self f volume a,
    integral_const_mul, integral_add hb (ha.mul_const _), integral_mul_const, integral_atom,
    integral_atom_second] at hu
  change (∫ y, f y) = _
  linarith only [hu]

/-- In standard noise units the output energy is the center energy plus
one per coordinate. -/
theorem mixture_moment (q : Law κ) (z : κ → E) :
    Integrable (fun y => pdf q z y * ‖y‖ ^ 2) ∧
    (∫ y, pdf q z y * ‖y‖ ^ 2) = m + ∑ i, q.prob i * ‖z i‖ ^ 2 := by
  have ha (i : κ) := (atom_moment q z i).1
  have he (y : E) : pdf q z y * ‖y‖ ^ 2 = ∑ i, atom q z i y * ‖y‖ ^ 2 := by
    rw [← sum_mul]
    rfl
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => ha i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => ha i)]
  simp_rw [fun i => (atom_moment q z i).2, sum_add_distrib, ← sum_mul, q.total, one_mul]

private theorem entropy_reference (q : Law κ) (z : κ → E) {u : ℝ} (hu : 0 < u) :
    2 * entropy q z ≤ m * log (2 * π * u) +
      (m + ∑ i, q.prob i * ‖z i‖ ^ 2) / u := by
  let c := m / 2 * log (2 * π * u)
  let r := GaussianList.pdf (E := E) u
  have hr : Integrable r := Integrable.of_integral_ne_zero
    ((GaussianList.integral_pdf hu).trans_ne one_ne_zero)
  have he (y : E) : -log (r y) = c + ‖y‖ ^ 2 / (2 * u) := by
    unfold r GaussianList.pdf GaussianList.mass c
    rw [log_div (exp_pos _).ne' (by positivity), log_exp, log_rpow (by positivity)]
    ring
  have hp (y : E) : pdf q z y * loss q z y ≤
      pdf q z y * c + pdf q z y * ‖y‖ ^ 2 / (2 * u) + (r y - pdf q z y) := by
    have hx := pdf_pos q z y
    have hy : 0 < r y := GaussianList.pdf_pos hu y
    have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    rw [log_div hy.ne' hx.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne'] at hh
    unfold loss
    rw [mul_div_assoc, ← mul_add, ← he]
    linarith only [hh]
  have hi := integrable_pdf q z
  obtain ⟨hj, hj'⟩ := mixture_moment q z
  have h := integral_mono (integrable_pdf_loss q z z)
    (((hi.mul_const c).add (hj.div_const (2 * u))).add (hr.sub hi)) hp
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_add ((hi.mul_const c).fun_add (hj.div_const _))
      (show Integrable (fun y => r y - pdf q z y) from hr.sub hi),
    integral_add (hi.mul_const _) (hj.div_const _), integral_sub hr hi,
    integral_mul_const, integral_div, hj', integral_pdf,
    show (∫ y, r y) = 1 from GaussianList.integral_pdf hu] at h
  unfold entropy
  unfold c at h
  exact (mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 by norm_num)).trans_eq (by ring)

/-- A Gaussian comparison with a common reference variance. The signed
energy difference can be averaged before applying a power constraint. -/
theorem scaledEntropy_cap (q : Law κ) (z : κ → E) {s C : ℝ} (hs : 0 < s) (hC : 0 < C) :
    2 * scaledEntropy s q z ≤ m * log (2 * π * exp 1 * C) +
      ((∑ i, q.prob i * ‖z i‖ ^ 2) - m * (C - s ^ 2)) / C := by
  have h := entropy_reference q (units s z) (u := C / s ^ 2) (by positivity)
  have he : (∑ i, q.prob i * ‖units s z i‖ ^ 2) =
      (∑ i, q.prob i * ‖z i‖ ^ 2) / s ^ 2 := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [units, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [scaledEntropy_eq hs, mul_add 2]
  refine (add_le_add_left h _).trans_eq ?_
  rw [he, log_mul (by positivity) (by positivity), log_div hC.ne' (by positivity),
    log_pow, log_mul (by positivity : 2 * π * exp 1 ≠ 0) hC.ne',
    log_mul (by positivity : 2 * π ≠ 0) (exp_pos 1).ne', log_exp]
  push_cast
  field_simp
  ring

end Upper

section Posterior

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]

/-- Integrating a posterior mass over the observation recovers its prior
mass, including the case of zero mass. -/
theorem sideWeights_mean (q : Law κ) (b : κ → H) {s : ℝ} (hs : 0 < s) (i : κ) :
    Integrable (fun y => (sideWeights s q b y).prob i) (sideLaw s q b) ∧
    (∫ y, (sideWeights s q b y).prob i ∂sideLaw s q b) = q.prob i := by
  let := sideLaw_probability hs q b
  constructor
  · refine (integrable_const (μ := sideLaw s q b) (1 : ℝ)).mono'
      (measurable_sideWeights _ _ _ _).aestronglyMeasurable ?_
    filter_upwards with y
    let r := sideWeights s q b y
    rw [Real.norm_of_nonneg (r.nonneg i)]
    exact (single_le_sum (f := r.prob) (fun j _ => r.nonneg j) (mem_univ i)).trans_eq r.total
  · have hm : Continuous (scaledPdf s q b) := by
      unfold scaledPdf Entropy.pdf Score.density Score.component
      fun_prop
    rw [sideLaw, Empirical.output, integral_withDensity_eq_integral_toReal_smul
      hm.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have he (y : H) :
        scaledPdf s q b y * (sideWeights s q b y).prob i =
          atom q (units s b) i (s⁻¹ • y) / s ^ Module.finrank ℝ H := by
      simp only [scaledPdf, sideWeights, div_mul_eq_mul_div, mul_div_cancel₀ _ (pdf_pos _ _ _).ne']
    simp only [ENNReal.toReal_ofReal (scaledPdf_pos hs _ _ _).le, smul_eq_mul, he]
    rw [integral_div, Measure.integral_comp_inv_smul_of_nonneg volume
      (atom q (units s b) i) hs.le, smul_eq_mul, mul_div_cancel_left₀ _ (pow_pos hs _).ne',
      integral_atom]

private theorem mean_mixed_cost (p : Law ι) (q : Law κ) (b : κ → H) {s : ℝ}
    (hs : 0 < s) (d : ι × κ → ℝ) :
    Integrable (fun y => ∑ i, (mix p (sideWeights s q b y)).prob i * d i) (sideLaw s q b) ∧
    (∫ y, ∑ i, (mix p (sideWeights s q b y)).prob i * d i ∂sideLaw s q b) =
      ∑ i, (mix p q).prob i * d i := by
  have hi (i : ι × κ) :
      Integrable (fun y => (mix p (sideWeights s q b y)).prob i * d i) (sideLaw s q b) :=
    (((sideWeights_mean q b hs i.2).1).const_mul (p.prob i.1)).mul_const (d i)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine sum_congr rfl fun i _ => ?_
  simp only [mix, integral_mul_const, integral_const_mul, (sideWeights_mean q b hs i.2).2]

local notation "m" => (Module.finrank ℝ E : ℝ)

/-- The energy term is averaged with the original component probabilities,
whereas the Fisher term is evaluated on the conditional density. -/
theorem conditional_active_cap (p : Law ι) (x : ι → E) (q : Law κ) (z : κ → E) (b : κ → H)
    {s B C : ℝ} (hs : 0 < s) (hB : 0 < B) (hC : 0 < C) :
    2 * (∫ y, scaledInfo s p (sideWeights s q b y) z x ∂sideLaw s q b) ≤
      m * (log (C / B) - 1) + B * blockFisher s q z b +
      ((∑ i, (mix p q).prob i * ‖clouds z x 1 i‖ ^ 2) - m * (C - s ^ 2)) / C := by
  let μ := sideLaw s q b
  let := sideLaw_probability hs q b
  let r := sideWeights s q b
  let d := fun i => ‖clouds z x 1 i‖ ^ 2
  let D := fun y => ∑ i, (mix p (r y)).prob i * d i
  let J := fun y => scaledFisher s (r y) z
  let I := fun y => scaledInfo s p (r y) z x
  let A := m * (log (C / B) - 1)
  let M := m * (C - s ^ 2)
  have h (y : H) : 2 * I y ≤ A + B * J y + (D y - M) / C := by
    have hu := scaledEntropy_cap (mix p (r y)) (clouds z x 1) hs hC
    have hl := fisher_tangent (r y) z hs hB
    rw [log_mul (by positivity : 2 * π * exp 1 ≠ 0) hC.ne'] at hu
    rw [log_mul (by positivity : 2 * π * exp 1 ≠ 0) hB.ne'] at hl
    unfold I J A D M d
    rw [scaledInfo_entropy hs, log_div hC.ne' hB.ne']
    linarith only [hu, hl]
  obtain ⟨hd, hd'⟩ := mean_mixed_cost p q b hs d
  have hj : Integrable J μ := integrable_scaledFisher r (fun _ => z)
    (measurable_sideWeights _ _ _) (fun _ => measurable_const) μ hs
  have hm : Integrable (fun y => D y - M) μ := hd.sub (integrable_const M)
  have hu := ((integrable_const (μ := μ) A).fun_add (hj.const_mul B)).fun_add (hm.div_const C)
  have hi : Integrable I μ := by
    refine hu.mono' (scaledInfo_meas r (fun _ => z) (measurable_sideWeights _ _ _)
      (fun _ => measurable_const) hs p x).aestronglyMeasurable ?_
    filter_upwards with y
    have hn : 0 ≤ I y := scaledInfo_nonneg hs _ _ _ _
    rw [Real.norm_of_nonneg hn]
    exact (show I y ≤ 2 * I y by linarith only [hn]).trans (h y)
  have hh := integral_mono (hi.const_mul 2) hu h
  have hJ : (∫ y, J y ∂μ) = blockFisher s q z b := sideFisher_eq hs q z b
  have hD : (∫ y, D y ∂μ) = ∑ i, (mix p q).prob i * d i := hd'
  have hD' : Integrable D μ := hd
  rw [integral_const_mul,
    integral_add ((integrable_const A).fun_add (hj.const_mul B)) (hm.div_const C),
    integral_add (integrable_const A) (hj.const_mul B), integral_const_mul B J, hJ,
    integral_div, integral_sub hD' (integrable_const M), hD, integral_const, integral_const,
    probReal_univ, one_smul, one_smul] at hh
  exact hh

end Posterior

section Split

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (U : F ≃ₗᵢ[ℝ] WithLp 2 (H × E))

local notation "m" => (Module.finrank ℝ E : ℝ)

/-- The observed information bound for one value of the common label.
The last term retains the signed energy discrepancy for averaging. -/
theorem observedInfo_cap (p : Law ι) (x : ι → F) (q : Law κ) (v : κ → F)
    {s B C : ℝ} (hs : 0 < s) (hB : 0 < B) (hC : 0 < C) :
    2 * observedInfo U s p x q v ≤ m * (log (C / B) - 1) + B * projectedFisher U s q v +
      ((∑ i, p.prob i * ∑ j, q.prob j * ‖active U (x i + v j)‖ ^ 2) - m * (C - s ^ 2)) / C := by
  have h := conditional_active_cap p (active U ∘ x) q (active U ∘ v) (inactive U ∘ v)
    hs hB hC
  rw [blockFisher_eq U hs, Fintype.sum_prod_type] at h
  refine h.trans_eq ?_
  congr 3
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by
      simp only [mix, clouds, one_smul, Function.comp_apply, map_add, mul_assoc,
        add_comm (active U (v j))]

/-- The active-coordinate bound averaged over labels with a signed
energy difference relative to the reference Gaussian. -/
theorem observedInfo_average_cap_error {W : Type*} [Fintype W] (p : Law ι) (x : ι → F)
    (r : Law W) (q : W → Law κ) (v : W → κ → F)
    {s B C : ℝ} (hs : 0 < s) (hB : 0 < B) (hC : 0 < C) :
    2 * (∑ w, r.prob w * observedInfo U s p x (q w) (v w)) ≤
      m * (log (C / B) - 1) + B * (∑ w, r.prob w * projectedFisher U s (q w) (v w)) +
      ((∑ w, r.prob w * ∑ i, p.prob i * ∑ j, (q w).prob j * ‖active U (x i + v w j)‖ ^ 2) -
        m * (C - s ^ 2)) / C := by
  let I := fun w => observedInfo U s p x (q w) (v w)
  let J := fun w => projectedFisher U s (q w) (v w)
  let D := fun w => ∑ i, p.prob i * ∑ j, (q w).prob j * ‖active U (x i + v w j)‖ ^ 2
  let M := m * (C - s ^ 2)
  let A := m * (log (C / B) - 1)
  have he (w : W) : r.prob w * (A + B * J w + (D w - M) / C) =
      r.prob w * A + B * (r.prob w * J w) + (r.prob w * D w - r.prob w * M) / C := by ring
  calc
    _ = ∑ w, r.prob w * (2 * I w) := by
      rw [mul_sum]
      exact sum_congr rfl fun w _ => mul_left_comm _ _ _
    _ ≤ ∑ w, r.prob w * (A + B * J w + (D w - M) / C) :=
      sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (observedInfo_cap U p x (q w) (v w) hs hB hC) (r.nonneg w)
    _ = A + B * (∑ w, r.prob w * J w) + ((∑ w, r.prob w * D w) - M) / C := by
      simp only [he, sum_add_distrib, ← sum_div, sum_sub_distrib, ← sum_mul,
        ← mul_sum, r.total, one_mul]

/-- A common power budget over all labels removes the last term of the
one-label estimate. No label needs an individual power bound. -/
theorem observedInfo_average_cap {W : Type*} [Fintype W] (p : Law ι) (x : ι → F)
    (r : Law W) (q : W → Law κ) (v : W → κ → F)
    {s B C : ℝ} (hs : 0 < s) (hB : 0 < B) (hC : 0 < C)
    (henergy : (∑ w, r.prob w * ∑ i, p.prob i * ∑ j,
      (q w).prob j * ‖active U (x i + v w j)‖ ^ 2) ≤ m * (C - s ^ 2)) :
    2 * (∑ w, r.prob w * observedInfo U s p x (q w) (v w)) ≤
      m * (log (C / B) - 1) + B * ∑ w, r.prob w * projectedFisher U s (q w) (v w) := by
  exact (observedInfo_average_cap_error U p x r q v hs hB hC).trans
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr henergy) hC.le))

end Split
end Letters.ShiftLaw
