import Letters.Mehler

/-! Quadratic approximation of the Gaussian likelihood ratio in L².
We expand the logarithm first. Fernique's theorem controls the exponential
remainder uniformly for sufficiently small correlations. -/

noncomputable section
namespace Letters.Mehler
open MeasureTheory ProbabilityTheory Filter Real
open scoped RealInnerProductSpace Topology

private theorem exp_error (u : ℝ) :
    |exp u - 1 - u| ≤ 2 * u ^ 2 * exp |u| := by
  by_cases hu : |u| ≤ 1
  · refine (abs_exp_sub_one_sub_id_le hu).trans ?_
    have he : 1 ≤ exp |u| := one_le_exp (abs_nonneg _)
    nlinarith only [sq_nonneg u, mul_le_mul_of_nonneg_left he (sq_nonneg u)]
  · have hs : 1 ≤ u ^ 2 := by
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one (le_of_not_ge hu) 2
    rw [abs_of_nonneg (by linarith only [add_one_le_exp u] : 0 ≤ exp u - 1 - u)]
    have he := exp_le_exp.mpr (le_abs_self u)
    linarith only [he, neg_le_abs u, add_one_le_exp |u|,
      mul_le_mul_of_nonneg_right hs (exp_pos |u|).le]

private theorem normalizer_error {t n : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hn : 0 ≤ n) :
    |-(n * log (√(1 - t ^ 2)))| ≤ n * t ^ 2 := by
  have hd : 0 < 1 - t ^ 2 := by nlinarith
  have h1 : (1 - t ^ 2)⁻¹ ≤ 1 + 2 * t ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hd]
    have hs : 0 ≤ 1 - 2 * t ^ 2 := by nlinarith
    nlinarith only [mul_nonneg (sq_nonneg t) hs]
  rw [abs_neg, abs_mul, abs_of_nonneg hn, log_sqrt hd.le]
  apply mul_le_mul_of_nonneg_left _ hn
  rw [abs_le]
  constructor
  · linarith only [h1, one_sub_inv_le_log_of_pos hd]
  · linarith only [log_le_sub_one_of_pos hd, sq_nonneg t]

private theorem exponent_error {t q s : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hs : |s| ≤ q) :
    |(2 * t * s - t ^ 2 * q) / (2 * (1 - t ^ 2)) - t * s| ≤ t ^ 2 * (2 * q) := by
  have hq : 0 ≤ q := (abs_nonneg s).trans hs
  have hd : 1 ≤ 2 * (1 - t ^ 2) := by nlinarith
  have hd' : 0 < 1 - t ^ 2 := by linarith
  have hs' : |2 * t * s - q| ≤ 2 * q := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * t), abs_of_nonneg hq]
    linarith only [hs, mul_le_mul_of_nonneg_right ht' (abs_nonneg s)]
  rw [show (2 * t * s - t ^ 2 * q) / (2 * (1 - t ^ 2)) - t * s =
      t ^ 2 * (2 * t * s - q) / (2 * (1 - t ^ 2)) by field_simp; ring,
    abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_nonneg (by linarith :
      0 ≤ 2 * (1 - t ^ 2))]
  exact (div_le_self (by positivity) hd).trans (mul_le_mul_of_nonneg_left hs' (sq_nonneg _))

private theorem scalar_error {t u s R : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hR : 1 ≤ R) (hs : |s| ≤ R) (hu : |u - t * s| ≤ 2 * t ^ 2 * R) :
    |exp u - 1 - t * s| ≤ 10 * t ^ 2 * R ^ 2 * exp (2 * t * R) := by
  have hr : 0 ≤ R := by linarith
  have hb : |u| ≤ 2 * t * R := by
    have hh := abs_add_le (u - t * s) (t * s)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg ht] at hh
    linarith only [hh, hu, mul_le_mul_of_nonneg_left hs ht,
      mul_le_mul_of_nonneg_right ht' (mul_nonneg ht hr)]
  have he : 1 ≤ exp (2 * t * R) := one_le_exp (by positivity)
  have hc : R ≤ R ^ 2 * exp (2 * t * R) := by
    exact (by nlinarith : R ≤ R ^ 2).trans (le_mul_of_one_le_right (sq_nonneg _) he)
  calc
    _ = |(exp u - 1 - u) + (u - t * s)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * u ^ 2 * exp |u| + 2 * t ^ 2 * R := add_le_add (exp_error _) hu
    _ ≤ 2 * (2 * t * R) ^ 2 * exp (2 * t * R) + 2 * t ^ 2 * (R ^ 2 * exp (2 * t * R)) := by
      have hh := pow_le_pow_left₀ (abs_nonneg u) hb 2
      rw [sq_abs] at hh
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num)) (exp_le_exp.mpr hb)
          (exp_pos _).le (by positivity))
        (mul_le_mul_of_nonneg_left hc (by positivity))
    _ = _ := by ring

private theorem absorb_error {t c R a : ℝ} (hc : 0 < c) (ht : t ≤ c / 8) (hr : 0 ≤ R)
    (ha : |a| ≤ 10 * t ^ 2 * R ^ 2 * exp (2 * t * R)) :
    a ^ 2 ≤ 100 * (8 / c) ^ 4 * exp (c * R) * t ^ 4 := by
  have he : R ≤ 8 / c * exp (c / 8 * R) := by
    calc
      _ = 8 / c * (c / 8 * R) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (c / 8 * R)])
        (by positivity)
  calc
    _ = |a| ^ 2 := (sq_abs _).symm
    _ ≤ (10 * t ^ 2 * R ^ 2 * exp (2 * t * R)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg a) ha _
    _ ≤ (10 * t ^ 2 * (8 / c * exp (c / 8 * R)) ^ 2 * exp (2 * t * R)) ^ 2 := by gcongr
    _ = 100 * (8 / c) ^ 4 * exp (4 * (c / 8 * R) + 2 * (2 * t * R)) * t ^ 4 := by
      rw [exp_add, show (4 : ℝ) = ↑(4 : ℕ) by norm_num, exp_nat_mul,
        show (2 : ℝ) = ↑(2 : ℕ) by norm_num, exp_nat_mul]
      norm_num
      ring
    _ ≤ _ := by
      have : 4 * (c / 8 * R) + 2 * (2 * t * R) ≤ c * R := by
        linarith only [mul_le_mul_of_nonneg_right ht hr]
      gcongr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem K_error_bound {t c : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (htc : t ≤ c / 8) (x y : E) :
    (K t x y - 1 - t * ⟪x, y⟫) ^ 2 ≤
      100 * (8 / c) ^ 4 * exp (c * (1 + Module.finrank ℝ E + (‖x‖ ^ 2 + ‖y‖ ^ 2))) * t ^ 4 := by
  let q := ‖x‖ ^ 2 + ‖y‖ ^ 2
  let n : ℝ := Module.finrank ℝ E
  let s := ⟪x, y⟫
  let u := -(n * log (√(1 - t ^ 2))) + (2 * t * s - t ^ 2 * q) / (2 * (1 - t ^ 2))
  have hn : 0 ≤ n := by unfold n; positivity
  have hs : |s| ≤ q := by
    refine (abs_real_inner_le_norm x y).trans ?_
    unfold q
    nlinarith only [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  have hq : 0 ≤ q := (abs_nonneg s).trans hs
  have hK : K t x y = exp u := by
    have hd : 0 < 1 - t ^ 2 := by nlinarith
    unfold K u n s q
    rw [exp_add, exp_neg, exp_nat_mul, exp_log (sqrt_pos_of_pos hd)]
  have hu : |u - t * s| ≤ 2 * t ^ 2 * (1 + n + q) := by
    unfold u
    rw [add_sub_assoc]
    refine (abs_add_le _ _).trans ((add_le_add (normalizer_error ht ht' hn)
      (exponent_error ht ht' hs)).trans ?_)
    nlinarith only [sq_nonneg t, mul_nonneg (sq_nonneg t) hn]
  rw [hK]
  exact absorb_error hc htc (by positivity)
    (scalar_error ht ht' (by linarith) (by linarith) hu)

/-- For sufficiently small positive correlation the squared remainder
after the constant and linear terms is integrable and has mean at most
a dimension-dependent constant times the fourth power of the correlation. -/
theorem mehler_error (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      Integrable (fun p : E × E => (K t p.1 p.2 - 1 - t * ⟪p.1, p.2⟫) ^ 2)
        ((stdGaussian E).prod (stdGaussian E)) ∧
      (∫ p : E × E, (K t p.1 p.2 - 1 - t * ⟪p.1, p.2⟫) ^ 2
        ∂(stdGaussian E).prod (stdGaussian E)) ≤ C * t ^ 4 := by
  obtain ⟨c, hc, hi⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  let μ := (stdGaussian E).prod (stdGaussian E)
  let F (p : E × E) := 100 * (8 / c) ^ 4 *
    exp (c * (1 + Module.finrank ℝ E + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))
  have hF : Integrable F μ := by
    refine (((hi.mul_prod hi).const_mul (exp (c * (1 + Module.finrank ℝ E)))).const_mul
      (100 * (8 / c) ^ 4)).congr (ae_of_all _ fun p => ?_)
    dsimp only [F]
    rw [← exp_add, ← exp_add, mul_add c (1 + _), mul_add c (‖p.1‖ ^ 2)]
  refine ⟨∫ p, F p ∂μ, integral_nonneg (fun p => by unfold F; positivity), ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < c / 8 by positivity))] with t ht ht' htc
  have hb (p : E × E) : (K t p.1 p.2 - 1 - t * ⟪p.1, p.2⟫) ^ 2 ≤ F p * t ^ 4 :=
    K_error_bound hc (le_of_lt ht) (le_of_lt ht') (le_of_lt htc) _ _
  have hct : Continuous (fun p : E × E => (K t p.1 p.2 - 1 - t * ⟪p.1, p.2⟫) ^ 2) := by
    unfold K
    fun_prop
  have hint := (hF.mul_const (t ^ 4)).mono' hct.aestronglyMeasurable
    (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb p)
  refine ⟨hint, (integral_mono hint (hF.mul_const (t ^ 4)) hb).trans_eq ?_⟩
  rw [integral_mul_const]

end Letters.Mehler
