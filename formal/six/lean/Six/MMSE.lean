import Six.MMSEPosterior
import Six.HeatBlocks

/-! The derivative of the mean square estimation error under diagonal
Gaussian noise. We keep the noise fixed at each input atom. When we
average over the posterior, the part of the derivative due to moving
the centers at a fixed observation cancels. -/

noncomputable section

namespace Six.MMSE

open Letters Letters.Entropy Letters.InformationDerivative MeasureTheory ProbabilityTheory
open Filter Finset Real FineRotation FineDiagonal
open scoped RealInnerProductSpace Topology

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (p : Law ι) (x : ι → E)
    (S : κ → ℝ) (i j : κ) (f g : ι → ℝ)

theorem estimate_bound (y : E) : ‖estimate p x f y‖ ≤ ‖f‖ := by
  unfold estimate
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a, post p x y a * ‖f‖ := by
      refine sum_le_sum fun a _ => ?_
      rw [norm_mul, Real.norm_of_nonneg (post_nonneg _ _ _ _)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm f a) (post_nonneg _ _ _ _)
    _ = _ := by rw [← sum_mul, post_sum, one_mul]

theorem error_bound (a : ι) (y : E) :
    ‖f a - estimate p x f y‖ ≤ 2 * ‖f‖ := by
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_le_pi_norm f a, estimate_bound p x f y]

theorem estimate_centered (y : E) :
    (∑ a, post p x y a * (f a - estimate p x f y)) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, post_sum, one_mul, estimate, sub_self]

theorem cov_centered (y : E) :
    cov p x f g y =
      ∑ a, post p x y a * (f a - estimate p x f y) * (g a - estimate p x g y) := by
  conv_rhs => enter [2, a]; rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, estimate_centered, zero_mul, sub_zero]
  rfl

theorem cov_bound (y : E) : ‖cov p x f g y‖ ≤ 2 * ‖f‖ * ‖g‖ := by
  unfold cov
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a, post p x y a * (2 * ‖f‖ * ‖g‖) := by
      refine sum_le_sum fun a _ => ?_
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (post_nonneg _ _ _ _), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (error_bound p x f a y) (norm_le_pi_norm g a) (norm_nonneg _) (by positivity))
        (post_nonneg _ _ _ _)
    _ = _ := by rw [← sum_mul, post_sum, one_mul]

private theorem continuous_weight (a : ι) : Continuous (fun y => post p x y a) := by
  have ha (b : ι) : Continuous (atom p x b) := by unfold atom Score.component; fun_prop
  have hp : Continuous (pdf p x) := continuous_finsetSum _ fun b _ => ha b
  exact (ha a).div hp fun y => (pdf_pos _ _ _).ne'

theorem continuous_estimate : Continuous (estimate p x f) :=
  continuous_finsetSum _ fun a _ => (continuous_weight p x a).mul continuous_const

theorem continuous_cov : Continuous (cov p x f g) :=
  continuous_finsetSum _ fun a _ =>
    ((continuous_weight p x a).mul (continuous_const.sub (continuous_estimate p x f))).mul
      continuous_const

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

/-- Mean posterior variance of coordinate i. -/
def M := ∫ y, pdf p (centers e x S) y *
  cov p (centers e x S) (fun a => ⟪e i, x a⟫) (fun a => ⟪e i, x a⟫) y

/-- Second moment of the posterior covariance of coordinates i and j. -/
def K2 := ∫ y, pdf p (centers e x S) y *
  cov p (centers e x S) (fun a => ⟪e i, x a⟫) (fun a => ⟪e j, x a⟫) y ^ 2

theorem cov_lp (a : ι) : MemLp (fun z => cov p x f g (x a + z)) 2 γ :=
  MemLp.of_bound ((continuous_cov p x f g).comp
    (continuous_const.add continuous_id')).aestronglyMeasurable _
    (ae_of_all _ fun _ => cov_bound p x f g _)

private theorem atom_test (a : ι) {F : E → ℝ} {C : ℝ} (hc : Continuous F)
    (hb : ∀ y, ‖F y‖ ≤ C) : Integrable (fun y => atom p x a y * F y) := by
  have ha : Continuous (atom p x a) := by unfold atom Score.component; fun_prop
  refine ((integrable_atom p x a).mul_const C).mono' (ha.mul hc).aestronglyMeasurable ?_
  refine ae_of_all _ fun y => ?_
  rw [norm_mul, Real.norm_of_nonneg (atom_nonneg p x a y)]
  exact mul_le_mul_of_nonneg_left (hb y) (atom_nonneg p x a y)

theorem integral_shifted {F : E → ℝ} {C : ℝ} (hc : Continuous F)
    (hb : ∀ y, ‖F y‖ ≤ C) :
    (∫ y, pdf p x y * F y) = ∑ a, p.prob a * ∫ z, F (x a + z) ∂γ := by
  change (∫ y, (∑ a, atom p x a y) * F y) = _
  simp_rw [sum_mul]
  rw [integral_finsetSum _ fun a _ => atom_test p x a hc hb]
  refine sum_congr rfl fun a _ => ?_
  rw [← GaussianList.gaussian_one, GaussianList.integral_gaussian one_pos,
    ← integral_add_left_eq_self (fun y => atom p x a y * F y) (x a), ← integral_const_mul]
  simp only [GaussianBlock.atom_eq, add_sub_cancel_left, mul_assoc]

theorem M_shift :
    M e p x S i = ∑ a, p.prob a * ∫ z,
      cov p (centers e x S) (fun b => ⟪e i, x b⟫) (fun b => ⟪e i, x b⟫)
        (centers e x S a + z) ∂γ :=
  integral_shifted p _ (continuous_cov _ _ _ _) (cov_bound _ _ _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem cov_sq_bound (y : E) :
    ‖cov p x f g y ^ 2‖ ≤ (2 * ‖f‖ * ‖g‖)^2 := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (cov_bound p x f g y) _

theorem K2_shift :
    K2 e p x S i j = ∑ a, p.prob a * ∫ z,
      cov p (centers e x S) (fun b => ⟪e i, x b⟫) (fun b => ⟪e j, x b⟫)
        (centers e x S a + z) ^ 2 ∂γ :=
  integral_shifted p _ ((continuous_cov _ _ _ _).pow 2) (cov_sq_bound _ _ _ _)

/-- Mean posterior variance of a fixed statistic under unit noise. -/
def risk := ∫ y, pdf p x y * cov p x f f y

theorem cov_sq_integrable : Integrable (fun y => pdf p x y * cov p x f g y ^ 2) := by
  have hp : Continuous (pdf p x) := continuous_finsetSum _ fun a _ => by
    unfold Score.component
    fun_prop
  refine ((integrable_pdf p x).mul_const ((2 * ‖f‖ * ‖g‖)^2)).mono'
    (hp.mul ((continuous_cov p x f g).pow 2)).aestronglyMeasurable ?_
  refine ae_of_all _ fun y => ?_
  rw [norm_mul, Real.norm_of_nonneg (pdf_pos p x y).le]
  exact mul_le_mul_of_nonneg_left (cov_sq_bound p x f g y) (pdf_pos p x y).le

section Variation

variable (z : ι → E)

private def move (a : ι) (y : E) := y - z a + x a

private def shifted (a : ι) (y : E) :=
  atom p z a y * (f a - estimate p x f (move x z a y)) ^ 2

private theorem shifted_int (a : ι) : Integrable (shifted p x f z a) := by
  have hm : Continuous (move x z a) := by unfold move; fun_prop
  refine atom_test p z a ((continuous_const.sub ((continuous_estimate p x f).comp hm)).pow 2)
    (C := (2 * ‖f‖)^2) fun y => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (error_bound _ _ _ _ _) _

private theorem shifted_integral :
    (∫ y, ∑ a, shifted p x f z a y) = risk p x f := by
  have he (y : E) : pdf p x y * cov p x f f y = ∑ a, shifted p x f x a y := by
    rw [cov_centered, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [shifted, move, sub_add_cancel, sq, ← mul_assoc, pdf_post]
  unfold risk
  simp_rw [he]
  rw [integral_finsetSum _ fun a _ => shifted_int p x f z a,
    integral_finsetSum _ fun a _ => shifted_int p x f x a]
  refine sum_congr rfl fun a _ => ?_
  rw [← integral_add_right_eq_self (shifted p x f x a) (x a - z a)]
  have heq (y : E) : y + (x a - z a) - x a = y - z a := by abel
  simp only [shifted, move, GaussianBlock.atom_eq, heq]

private def liftPoint (a : ι) : (ι → E) →L[ℝ] (ι → E) × E :=
  (ContinuousLinearMap.id ℝ (ι → E)).prod (ContinuousLinearMap.proj a)

private def step (a : ι) (y : E) : (ι → E) →L[ℝ] ℝ :=
  (-2 * (f a - estimate p x f y)) • (estDeriv p x f y).comp (liftPoint a)

private def variation (y : E) : (ι → E) →L[ℝ] ℝ :=
  ∑ a, atom p z a y • step p x f a (move x z a y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem step_apply (a : ι) (y : E) (h : ι → E) :
    step p x f a y h =
      -2 * (f a - estimate p x f y) * estDeriv p x f y (h, h a) := by
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem shifted_deriv (y : E) :
    HasFDerivAt (fun w => ∑ a, shifted p w f z a y) (variation p x f z y) x := by
  refine HasFDerivAt.fun_sum fun a _ => ?_
  have hd : HasFDerivAt (fun w => (w, move w z a y)) (liftPoint a) x :=
    (hasFDerivAt_id x).prodMk ((hasFDerivAt_apply (𝕜 := ℝ) a x).const_add (y - z a))
  have da := (estimate_deriv p x f (move x z a y)).comp x hd
  convert! (((da.const_sub (f a)).pow 2).const_mul (atom p z a y)) using 1
  apply ContinuousLinearMap.ext
  intro h
  simp only [smul_apply, smul_eq_mul, step_apply, neg_apply, ContinuousLinearMap.comp_apply,
    two_smul, pow_one, Nat.reduceSub, Function.comp_apply]
  change _ = _ * ((_ + _) * -estDeriv p x f _ (h, h a))
  ring

private def majorant (y : E) :=
  ∑ a, atom p z a y * (16 * ‖f‖ ^ 2 * (‖y - z a‖^2 + (2 * ‖z‖ + 3)))

private theorem majorant_int : Integrable (majorant p f z) := by
  refine integrable_finsetSum _ fun a _ => ?_
  have he (y : E) : atom p z a y * (16 * ‖f‖ ^ 2 * (‖y - z a‖^2 + (2 * ‖z‖ + 3))) =
      16 * ‖f‖ ^ 2 * (atom p z a y * ‖y - z a‖ ^ 2 + atom p z a y * (2 * ‖z‖ + 3)) := by ring
  simp_rw [he]
  exact ((integrable_atom_second p z a).add
    ((integrable_atom p z a).mul_const (2 * ‖z‖ + 3))).const_mul _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem step_bound (a : ι) (y : E) (hx : ‖x‖ ≤ ‖z‖ + 1) :
    ‖step p x f a (move x z a y)‖ ≤ 16 * ‖f‖ ^ 2 * (‖y - z a‖^2 + (2 * ‖z‖ + 3)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  let C := ‖y - z a‖^2 + (2 * ‖z‖ + 3)
  have hc : 0 ≤ C := by unfold C; positivity
  have hu (b : ι) : ‖move x z a y - x b‖ ≤ C := by
    refine (norm_sub_le _ _).trans ?_
    unfold move C
    linarith [norm_add_le (y - z a) (x a), norm_le_pi_norm x a, norm_le_pi_norm x b,
      sq_nonneg (‖y - z a‖ - 1 / 2)]
  have hh (b : ι) : ‖h b - h a‖ ≤ 2 * ‖h‖ := by
    linarith [norm_sub_le (h b) (h a), norm_le_pi_norm h a, norm_le_pi_norm h b]
  have hd : ‖estDeriv p x f (move x z a y) (h, h a)‖ ≤ (2 * ‖f‖) * (C * (2 * ‖h‖)) := by
    rw [estDeriv_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ b, post p x (move x z a y) b * ((2 * ‖f‖) * (C * (2 * ‖h‖))) := by
        refine sum_le_sum fun b _ => ?_
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (post_nonneg _ _ _ _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (post_nonneg _ _ _ _)
        exact mul_le_mul (error_bound _ _ _ _ _)
          ((norm_inner_le_norm _ _).trans (mul_le_mul (hu b) (hh b) (norm_nonneg _) hc))
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [← sum_mul, post_sum, one_mul]
  rw [step_apply, norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (error_bound _ _ _ _ _) (by norm_num))
    hd (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold C
  ring

private theorem map_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a : ℝ) (L : H →L[ℝ] ℝ) : ‖a • L‖ = ‖a‖ * ‖L‖ :=
  norm_smul _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem variation_bound (y : E) (hx : ‖x‖ ≤ ‖z‖ + 1) :
    ‖variation p x f z y‖ ≤ majorant p f z y := by
  unfold variation majorant
  refine (norm_sum_le univ (fun a => atom p z a y • step p x f a (move x z a y))).trans ?_
  refine sum_le_sum fun a _ => ?_
  rw [map_norm, Real.norm_of_nonneg (atom_nonneg _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (step_bound p x f z a y hx) (atom_nonneg _ _ _ _)


private theorem variation_meas : AEStronglyMeasurable (variation p x f x) volume := by
  apply Continuous.aestronglyMeasurable
  rw [continuous_clm_apply]
  intro h
  simp only [variation, move, sub_add_cancel, sum_apply, smul_apply, smul_eq_mul, step_apply,
    estDeriv_apply]
  have ha (a : ι) : Continuous (atom p x a) := by unfold atom Score.component; fun_prop
  have he := continuous_estimate p x f
  have hw := continuous_weight p x
  fun_prop

private theorem apply_integrals {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : E → H →L[ℝ] ℝ) (hm : AEStronglyMeasurable F volume)
    (hb : ∀ y, ‖F y‖ ≤ majorant p f x y) (h : H) :
    (∫ y, F y) h = ∫ y, F y h := by
  have hi : Integrable F := (majorant_int p f x).mono' hm (ae_of_all _ hb)
  exact ContinuousLinearMap.integral_apply hi h

private theorem risk_fderiv :
    HasFDerivAt (fun w => risk p w f) (∫ y, variation p x f x y) x := by
  have hi (w : ι → E) : Integrable (fun y => ∑ a, shifted p w f x a y) :=
    integrable_finsetSum _ fun a _ => shifted_int p w f x a
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w y => ∑ a, shifted p w f x a y) (F' := fun w => variation p w f x)
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun w => (hi w).aestronglyMeasurable) (hi x) (variation_meas p x f)
    (ae_of_all _ fun y w hw => variation_bound p w f x y (by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith [norm_le_norm_sub_add w x])) (majorant_int p f x)
    (ae_of_all _ fun y w _ => shifted_deriv p w f x y)
  simp_rw [shifted_integral] at hd
  exact hd

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem variation_apply (h : ι → E) (y : E) :
    variation p x f x y h = -2 * (pdf p x y *
      ∑ a, post p x y a * (f a - estimate p x f y) *
        cov p x f (fun b => ⟪x b, h a⟫) y) := by
  have hd (a : ι) : estDeriv p x f y (h,h a) =
      estDeriv p x f y (h,0) + cov p x f (fun b => ⟪x b, h a⟫) y := by
    rw [show (h, h a) = (h, (0 : E)) + ((0 : ι → E), h a) by simp, map_add, estDeriv_zero]
  have hz : (∑ a, post p x y a * (f a - estimate p x f y) * estDeriv p x f y (h,0)) = 0 := by
    rw [← sum_mul, estimate_centered, zero_mul]
  conv_rhs => rw [← zero_add (∑ a, _), ← hz, ← sum_add_distrib, mul_sum, mul_sum]
  simp only [variation, move, sub_add_cancel, sum_apply, smul_apply, smul_eq_mul, step_apply, hd]
  refine sum_congr rfl fun a _ => ?_
  rw [← pdf_post p x y a]
  ring

end Variation

/-- Differentiate the posterior risk of any fixed scalar target along
a path of centers. The two covariance factors arise from orthogonality
and the observation derivative of the estimator. -/
theorem risk_derivative {X : ℝ → ι → E} {h : ι → E} {u : ℝ} (hd : HasDerivAt X h u) :
    HasDerivAt (fun v => risk p (X v) f)
      (∫ y, -2 * (pdf p (X u) y * ∑ a, post p (X u) y a * (f a - estimate p (X u) f y) *
        cov p (X u) f (fun b => ⟪X u b, h a⟫) y)) u := by
  have hv := (risk_fderiv p (X u) f).comp_hasDerivAt u hd
  rw [apply_integrals p (X u) f _ (variation_meas p (X u) f)
    (fun y => variation_bound p (X u) f (X u) y (by linarith)) h] at hv
  simp_rw [variation_apply] at hv
  exact hv

private theorem factor (w : ι → ℝ) (U : ι → κ → ℝ) (c : κ → ℝ) :
    (∑ a, w a * ∑ b, w b * ∑ j, c j * U a j * U b j) =
      ∑ j, c j * (∑ a, w a * U a j)^2 := by
  have he (a : ι) : (∑ b, w b * ∑ j, c j * U a j * U b j) =
      ∑ j, c j * U a j * ∑ b, w b * U b j := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by ring
  simp_rw [he]
  conv_lhs => enter [2, a]; rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sq, ← mul_assoc, mul_sum]
  exact sum_congr rfl fun a _ => by ring

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem inner_velocity (d : κ → ℝ) (hs : ∀ j, 0 < S j) (a b : ι) :
    ⟪centers e x S b, diag e (fun j => -d j / (2 * S j)) (centers e x S a)⟫ =
      ∑ j, (-(d j / S j ^ 2) / 2) * ⟪e j, x a⟫ * ⟪e j, x b⟫ := by
  rw [← e.sum_inner_mul_inner]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (e j) (centers e x S b), diag_inner, centers, centers, diag_inner, diag_inner]
  have hp := hs j
  have hr := sqrt_pos.mpr hp
  field_simp
  rw [sq_sqrt hp.le]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem diagonal_variation (d : κ → ℝ) (hs : ∀ j, 0 < S j) (y : E) :
    -2 * (pdf p (centers e x S) y *
      ∑ a, post p (centers e x S) y a * (f a - estimate p (centers e x S) f y) *
        cov p (centers e x S) f
          (fun b => ⟪centers e x S b, diag e (fun j => -d j / (2 * S j)) (centers e x S a)⟫) y) =
      ∑ j, d j / (S j)^2 * (pdf p (centers e x S) y *
        cov p (centers e x S) f (fun a => ⟪e j, x a⟫) y ^ 2) := by
  simp only [cov, inner_velocity e x S d hs]
  rw [factor (fun a => post p (centers e x S) y a * (f a - estimate p (centers e x S) f y))
    (fun a j => ⟪e j, x a⟫) (fun j => -(d j / S j ^ 2) / 2), mul_sum, mul_sum]
  exact sum_congr rfl fun j _ => by ring

variable {T : ℝ → κ → ℝ} {d : κ → ℝ} {u : ℝ}

/-- Simultaneous variations of the coordinate noise variances, for any
fixed scalar statistic. -/
theorem diagonal_risk_derivative (hd : ∀ j, HasDerivAt (fun v => T v j) (d j) u)
    (hs : ∀ j, 0 < T u j) :
    HasDerivAt (fun v => risk p (centers e x (T v)) f)
      (∑ j, d j / (T u j)^2 * ∫ y, pdf p (centers e x (T u)) y *
        cov p (centers e x (T u)) f (fun a => ⟪e j, x a⟫) y ^ 2) u := by
  have hc := HeatBlocks.centers_derivative e (hasDerivAt_const u x) hd hs
  have hz : centers e (0 : ι → E) (T u) = 0 := by
    funext a
    simp only [centers, Pi.zero_apply, map_zero]
  simp only [hz, Pi.zero_apply, add_zero] at hc
  have hv := risk_derivative p f hc
  simp_rw [diagonal_variation e p x (T u) f d hs] at hv
  rw [integral_finsetSum _ (fun j _ =>
    (cov_sq_integrable p (centers e x (T u)) f (fun a => ⟪e j, x a⟫)).const_mul
      (d j / (T u j)^2))] at hv
  simp_rw [integral_const_mul] at hv
  exact hv

/-- The diagonal Gaussian MMSE derivative along an arbitrary path. -/
theorem M_derivative (hd : ∀ j, HasDerivAt (fun v => T v j) (d j) u)
    (hs : ∀ j, 0 < T u j) :
    HasDerivAt (fun v => M e p x (T v) i)
      (∑ j, d j / (T u j)^2 * K2 e p x (T u) i j) u :=
  diagonal_risk_derivative e p x (fun a => ⟪e i, x a⟫) hd hs


/-- Partial derivative in one variance, including the case i = j. -/
theorem M_coordinate_derivative [DecidableEq κ] (hs : ∀ k, 0 < S k) :
    HasDerivAt (fun v => M e p x (Function.update S j v) i)
      (K2 e p x S i j / (S j)^2) (S j) := by
  have hd (k : κ) : HasDerivAt (fun v => Function.update S j v k)
      (if k = j then 1 else 0) (S j) := by
    by_cases h : k = j
    · subst k
      simp only [Function.update_self, ↓reduceIte]
      exact hasDerivAt_id' _
    · simp only [Function.update_of_ne h, ite_eq_right h]
      exact hasDerivAt_const _ _
  have hv := M_derivative e p x i (T := fun v => Function.update S j v)
    (d := fun k => if k = j then 1 else 0) hd (by simpa using hs)
  rw [Function.update_eq_self, sum_eq_single j] at hv
  · exact hv.congr_deriv (by rw [ite_eq_left rfl]; ring)
  · intro k _ h
    rw [ite_eq_right h, zero_div, zero_mul]
  · simp

end Six.MMSE
