import Six.LabelTilt

/-! A Gaussian exponential test turns relative entropy contraction into
a bound for the class log moment generating function. -/

noncomputable section

namespace Six.Label

open Letters Entropy Real Finset MeasureTheory
open scoped RealInnerProductSpace

variable {ι : Type} {E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Linear

variable (q : Law ι) (x : ι → E) (v : E)

private theorem atom_noise_int (i : ι) :
    Integrable (fun y => atom q x i y * ⟪v, y - x i⟫) := by
  refine (((integrable_atom q x i).add (integrable_atom_second q x i)).const_mul ‖v‖).mono'
    ((integrable_atom q x i).aestronglyMeasurable.mul
      (show Continuous (fun y => ⟪v, y - x i⟫) by fun_prop).aestronglyMeasurable) ?_
  filter_upwards with y
  have ha := atom_nonneg q x i y
  rw [norm_mul, Real.norm_of_nonneg ha]
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm v (y - x i)) ha).trans ?_
  simp only [Pi.add_apply, ← mul_one_add]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by nlinarith [sq_nonneg (‖y - x i‖ - 1)]) ha) (norm_nonneg _)

private theorem atom_noise_zero (i : ι) :
    (∫ y, atom q x i y * ⟪v, y - x i⟫) = 0 := by
  rw [← integral_add_right_eq_self (fun y => atom q x i y * ⟪v, y - x i⟫) (x i)]
  simp_rw [GaussianBlock.atom_eq, add_sub_cancel_right]
  let f := fun y => q.prob i * GaussianList.pdf 1 y * ⟪v, y⟫
  have h : (∫ y, f y) = -(∫ y, f y) := by
    rw [← integral_neg, ← integral_neg_eq_self f]
    simp [f, GaussianList.pdf]
  change (∫ y, f y) = 0
  linarith

private theorem atom_inner (i : ι) :
    Integrable (fun y => atom q x i y * ⟪v, y⟫) ∧
      (∫ y, atom q x i y * ⟪v, y⟫) = q.prob i * ⟪v, x i⟫ := by
  have he (y : E) : atom q x i y * ⟪v, y⟫ =
      atom q x i y * ⟪v, y - x i⟫ + atom q x i y * ⟪v, x i⟫ := by rw [inner_sub_right]; ring
  simp_rw [he]
  have hi := atom_noise_int q x v i
  have hj := (integrable_atom q x i).mul_const ⟪v, x i⟫
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add hi hj, atom_noise_zero, integral_mul_const, integral_atom, zero_add]

theorem pdf_inner :
    Integrable (fun y => pdf q x y * ⟪v, y⟫) ∧
      (∫ y, pdf q x y * ⟪v, y⟫) = ∑ i, q.prob i * ⟪v, x i⟫ := by
  have he (y : E) : pdf q x y * ⟪v, y⟫ = ∑ i, atom q x i y * ⟪v, y⟫ := (sum_mul ..)
  simp_rw [he]
  have hi := fun (i : ι) (_ : i ∈ univ) => (atom_inner q x v i).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun i _ => (atom_inner q x v i).2

end Linear

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tilt_pdf (p : Law ι) (x : ι → E) (v y : E) :
    pdf (tilt p (fun i => ⟪v, x i⟫)) (fun i => x i + v) y =
      pdf p x y * exp (⟪v, y⟫ - logLaplace p (fun i => ⟪v, x i⟫) - ‖v‖^2 / 2) := by
  change (∑ i, atom (tilt p (fun i => ⟪v, x i⟫)) (fun i => x i + v) i y) =
    (∑ i, atom p x i y) * _
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [GaussianBlock.atom_eq, GaussianBlock.atom_eq]
  simp only [tilt, GaussianList.pdf, ← sub_sub, norm_sub_sq_real (y - x i) v,
    real_inner_comm v (y - x i), inner_sub_right]
  rw [← mul_div_assoc, mul_assoc (p.prob i), ← Real.exp_add, ← mul_div_assoc,
      div_mul_eq_mul_div, mul_assoc (p.prob i), ← Real.exp_add]
  ring_nf

/-- Compare the alternative output density with the exponential tilt
of the original output. Completing the square translates every atom
and adjusts its probability, so this tilted density integrates to one. -/
theorem linear_test (p q : Law ι) (x : ι → E) (v : E) :
    (∑ i, q.prob i * ⟪v, x i⟫) - (logLaplace p (fun i => ⟪v, x i⟫) + ‖v‖^2 / 2) ≤
      ∫ y, pdf q x y * (Real.log (pdf q x y) - Real.log (pdf p x y)) := by
  let r := tilt p (fun i => ⟪v, x i⟫)
  let z := fun i => x i + v
  let B := logLaplace p (fun i => ⟪v, x i⟫) + ‖v‖^2 / 2
  have hh (y : E) :
      pdf q x y * ⟪v, y⟫ - pdf q x y * B ≤
        pdf q x y * (Real.log (pdf q x y) - Real.log (pdf p x y)) +
          (pdf r z y - pdf q x y) := by
    have hq := pdf_pos q x y
    have hr := pdf_pos r z y
    have hb := mul_le_mul_of_nonneg_right
      (Real.log_le_sub_one_of_pos (div_pos hr hq)) hq.le
    rw [Real.log_div hr.ne' hq.ne', sub_mul (_ / _), div_mul_cancel₀ _ hq.ne'] at hb
    have he : Real.log (pdf r z y) = Real.log (pdf p x y) + (⟪v, y⟫ - B) := by
      unfold r z B
      rw [tilt_pdf, Real.log_mul (pdf_pos p x y).ne' (exp_pos _).ne', Real.log_exp]
      ring
    rw [he] at hb
    linarith
  obtain ⟨hi, he⟩ := pdf_inner q x v
  have hj := (integrable_pdf q x).mul_const B
  have hk := integrable_outputKL p q x
  have hl := (integrable_pdf r z).sub' (integrable_pdf q x)
  have hn := integral_mono (hi.sub hj) (hk.add hl) hh
  simp only [Pi.sub_def, Pi.add_def] at hn
  rw [integral_sub hi hj, he, integral_mul_const, integral_pdf, one_mul, integral_add hk hl,
      integral_sub (integrable_pdf r z) (integrable_pdf q x), integral_pdf, integral_pdf,
      sub_self, add_zero] at hn
  exact hn

variable {x : ι → E} {p : Law ι} {ρ c : ℝ}

theorem SDPI.recursion (h : SDPI x ρ p) (v : E) :
    ρ * logLaplace p (fun i => ⟪v, x i⟫) ≤
      logLaplace p (fun i => ⟪ρ • v, x i⟫) + ‖ρ • v‖^2 / 2 := by
  let f := fun i => ⟪v, x i⟫
  have ht := (linear_test p (tilt p f) x (ρ • v)).trans (h _ (tilt_support p f))
  rw [tilt_kl] at ht
  have he : (∑ i, (tilt p f).prob i * ⟪ρ • v, x i⟫) =
      ρ * (∑ i, (tilt p f).prob i * f i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_left, mul_left_comm]
  rw [he] at ht
  change ρ * logLaplace p f ≤ _
  linarith

theorem SDPI.centered_recursion (h : SDPI x ρ p) (v : E) :
    ρ * logLaplace p (fun i => ⟪v, centered p x i⟫) ≤
      logLaplace p (fun i => ⟪ρ • v, centered p x i⟫) + ‖ρ • v‖^2 / 2 := by
  simp only [centered, inner_sub_right, logLaplace_sub_const]
  rw [real_inner_smul_left]
  linarith [h.recursion v]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem centered_inner_zero (p : Law ι) (x : ι → E) (v : E) :
    (∑ i, p.prob i * ⟪v, centered p x i⟫) = 0 := by
  simp only [centered, inner_sub_right, mul_sub, sum_sub_distrib]
  rw [← sum_mul, p.total, one_mul, inner_sum]
  simp only [real_inner_smul_right, sub_self]

theorem SDPI.mgf (h : SDPI x ((c-1)/c) p) (hc : 1 < c) (v : E) :
    (∑ i, p.prob i * exp ⟪v, centered p x i⟫) ≤ exp ((c-1) * ‖v‖^2 / 2) := by
  have hc' : 0 < c := by linarith
  let r := (c-1)/c
  have hr : 0 < r := div_pos (sub_pos.mpr hc) hc'
  have hr' : r < 1 := (div_lt_one hc').mpr (by linarith)
  let f := fun i => ⟪v, centered p x i⟫
  let M := fun t => logLaplace p (fun i => t * f i)
  have he (t : ℝ) : M t = logLaplace p (fun i => ⟪t • v, centered p x i⟫) := by
    simp only [M, f, real_inner_smul_left]
  have h0 : M 0 = 0 := by simp [M, logLaplace, p.total]
  have hd : HasDerivAt M 0 0 := by
    have hh := logLaplace_deriv_zero p (fun i => ⟪v, centered p x i⟫)
    rw [centered_inner_zero] at hh
    exact hh
  have hh : M 1 ≤ (c-1) * ‖v‖^2 / 2 := by
    apply geometric_bound hr hr' h0 hd
    intro t
    have ht := h.centered_recursion (t • v)
    rw [← he, smul_smul, ← he, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at ht
    have ha : (r*t)^2 * ‖v‖^2 / 2 = r * ((c-1) * ‖v‖^2 / 2) * t^2 -
        ((c-1) * ‖v‖^2 / 2) * (r*t)^2 := by
      unfold r
      field_simp
      ring
    change r * M t ≤ M (r*t) + (r*t)^2 * ‖v‖^2 / 2 at ht
    rw [ha] at ht
    linarith
  rw [he, one_smul] at hh
  exact (Real.log_le_iff_le_exp (laplace_pos p _)).mp hh

theorem NoGain.mgf (h : NoGain x c p) (hc : 1 < c) (v : E) :
    (∑ i, p.prob i * exp ⟪v, centered p x i⟫) ≤ exp ((c-1) * ‖v‖^2 / 2) :=
  (h.sdpi hc).mgf hc v

theorem NoGain.covariance (h : NoGain x c p) (hc : 1 < c) (v : E) :
    (∑ i, p.prob i * ⟪v, centered p x i⟫^2) ≤ (c-1) * ‖v‖^2 := by
  apply second_moment
  intro t
  have hh := h.mgf hc (t • v)
  simp only [real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hh
  convert hh using 2
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem centered_smul (p : Law ι) (x : ι → E) (t : ℝ) (i : ι) :
    centered p (fun j => t • x j) i = t • centered p x i := by
  unfold centered
  rw [smul_sub, smul_sum]
  congr 1
  exact sum_congr rfl fun j _ => smul_comm _ _ _

/-- The optimization is in standard noise coordinates, while the
test vector and the residual in the conclusion are in physical units. -/
theorem NoGain.mgf_scaled {r : ℝ} (h : NoGain (fun i => (Real.sqrt r)⁻¹ • x i) c p)
    (hc : 1 < c) (hr : 0 < r) (v : E) :
    (∑ i, p.prob i * exp ⟪v, centered p x i⟫) ≤ exp ((c-1) * r * ‖v‖^2 / 2) := by
  have hh := h.mgf hc (Real.sqrt r • v)
  have he (i : ι) :
      ⟪Real.sqrt r • v, centered p (fun j => (Real.sqrt r)⁻¹ • x j) i⟫ =
        ⟪v, centered p x i⟫ := by
    rw [centered_smul, real_inner_smul_left, real_inner_smul_right,
      mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hr).ne']
  simp_rw [he] at hh
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr.le, ← mul_assoc] at hh
  exact hh

theorem NoGain.covariance_scaled {r : ℝ} (h : NoGain (fun i => (Real.sqrt r)⁻¹ • x i) c p)
    (hc : 1 < c) (hr : 0 < r) (v : E) :
    (∑ i, p.prob i * ⟪v, centered p x i⟫^2) ≤ (c-1) * r * ‖v‖^2 := by
  apply second_moment
  intro t
  have hh := h.mgf_scaled hc hr (t • v)
  simp only [real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hh
  convert hh using 2
  ring

end Six.Label
