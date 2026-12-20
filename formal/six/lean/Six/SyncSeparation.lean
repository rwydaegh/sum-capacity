import Six.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Two rates of change of the estimation error. In log time a fixed
gap between the decay rates forces the two errors to be small in the
middle of the observation interval. -/

noncomputable section

namespace Six.SyncSeparation

open MeasureTheory Real Set

/-- In variance coordinates these are the intervals [0.3,3.8] and [1,1.5]. -/
def J := Icc (log (3/10)) (log (19/5))
def central := Icc (0 : ℝ) (log (3/2))

def gap (r b : ℝ → ℝ) (w : ℝ) := (√(r w) - √(b w))^2

variable {b r : ℝ → ℝ} {N : ℝ}

theorem central_subset : central ⊆ J := by
  refine Icc_subset_Icc (log_nonpos (by norm_num) (by norm_num)) ?_
  exact log_le_log (by norm_num) (by norm_num)

private theorem sample {x y : ℝ} (hN : 0 ≤ N)
    (hi : IntegrableOn (gap r b) J) (h : (∫ w in J, gap r b w) ≤ N)
    (hs : Icc x y ⊆ J) (hl : 1/5 ≤ y-x) :
    ∃ w ∈ Icc x y, |√(r w) - √(b w)| ≤ 3*√N := by
  have hp : 0 < y-x := by linarith
  have hv : volume.real (Icc x y) = y-x := volume_real_Icc_of_le (sub_pos.mp hp).le
  have hm : volume (Icc x y) ≠ 0 := by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr hp).ne'
  have hf : volume (Icc x y) ≠ ⊤ := by simp
  obtain ⟨w, hw, hle⟩ := exists_le_setAverage hm hf (hi.mono_set hs)
  have he : (∫ w in Icc x y, gap r b w) ≤ N := by
    refine le_trans (setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall hs)) h
    exact ae_of_all _ fun _ => sq_nonneg _
  rw [setAverage_eq, smul_eq_mul, hv, ← div_eq_inv_mul] at hle
  have hsq : gap r b w ≤ 5*N := by
    refine hle.trans ((div_le_iff₀ hp).mpr ?_)
    linarith only [he, mul_le_mul_of_nonneg_right hl hN]
  refine ⟨w, hw, ?_⟩
  rw [← sqrt_sq_eq_abs, sqrt_le_iff, mul_pow, sq_sqrt hN]
  exact ⟨by positivity, hsq.trans (by linarith)⟩

private theorem left_width : (1:ℝ)/5 ≤ log (7/10) - log (1/2) := by
  rw [← log_div (by norm_num) (by norm_num)]
  exact le_trans (by norm_num) (one_sub_inv_le_log_of_pos (by norm_num))

private theorem right_width : (1:ℝ)/5 ≤ log (5/2) - log 2 := by
  rw [← log_div (by norm_num) (by norm_num)]
  exact le_trans (by norm_num) (one_sub_inv_le_log_of_pos (by norm_num))

private theorem distance {x y : ℝ} (hx : x ∈ Icc (log (1/2)) (log (7/10)))
    (hy : y ∈ Icc (log 2) (log (5/2))) :
    1/2 ≤ y-x ∧ y-x ≤ log 5 := by
  have he : (1:ℝ)/2 ≤ log 2 - log (7/10) := by
    rw [← log_div (by norm_num) (by norm_num)]
    exact le_trans (by norm_num) (one_sub_inv_le_log_of_pos (by norm_num))
  have hl : log (5/2) - log (1/2) = log 5 := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  exact ⟨he.trans (sub_le_sub hy.1 hx.2), (sub_le_sub hy.2 hx.1).trans_eq hl⟩

/-- Uniform separation of the two exponential factors for the chosen
sampling intervals. -/
theorem exp_separation {d : ℝ} (h₁ : 1/2 ≤ d) (h₂ : d ≤ log 5) :
    1/100 ≤ exp (-(7/20)*d) - exp (-(9/20)*d) := by
  have he : 1/5 ≤ exp (-(9/20)*d) := by
    have hh := exp_le_exp.mpr (by linarith : -log 5 ≤ -(9/20)*d)
    rwa [exp_neg, exp_log (by norm_num), ← one_div] at hh
  have hl : 1/20 ≤ exp (d/10)-1 := by linarith only [h₁, add_one_le_exp (d/10)]
  have heq : exp (-(7/20)*d) = exp (-(9/20)*d) * exp (d/10) := by
    rw [← exp_add]
    congr 1
    ring
  rw [heq]
  linarith only [mul_le_mul he hl (by norm_num) (exp_pos _).le]

private theorem sqrt_add_error {x y : ℝ} (hN : 0 ≤ N) (hy : 0 ≤ y) (h : x ≤ y+N) :
    √x ≤ √y + √N := by
  rw [sqrt_le_iff, add_sq, sq_sqrt hN, sq_sqrt hy]
  exact ⟨by positivity, by linarith [show 0 ≤ √y*√N by positivity]⟩

private theorem sqrt_rate (a d x : ℝ) :
    √(exp (-(a/10)*d)*x) = exp (-(a/20)*d) * √x := by
  have he : exp (-(a/10)*d) = exp (-(a/20)*d)^2 := by
    rw [sq, ← exp_add]
    congr 1
    ring
  rw [sqrt_mul (exp_pos _).le, he, sqrt_sq (exp_pos _).le]

/-- Comparison of the two samples. Each decay inequality is allowed
an additive error, including the lower bound on `r`. -/
theorem two_samples {x y : ℝ} (hN : 0 ≤ N)
    (hx : x ∈ Icc (log (1/2)) (log (7/10))) (hy : y ∈ Icc (log 2) (log (5/2)))
    (hbx : 0 ≤ b x) (hry : 0 ≤ r y)
    (hx' : |√(r x) - √(b x)| ≤ 3*√N) (hy' : |√(r y) - √(b y)| ≤ 3*√N)
    (hb : b y ≤ exp (-(9/10)*(y-x)) * b x + N)
    (hr : exp (-(7/10)*(y-x)) * r x ≤ r y + N) :
    b x ≤ 640000*N := by
  obtain ⟨hd, hd'⟩ := distance hx hy
  have hslow := sqrt_add_error hN hry hr
  have hfast := sqrt_add_error hN (mul_nonneg (exp_pos _).le hbx) hb
  rw [sqrt_rate] at hslow hfast
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hx').1
    (exp_pos (-(7/20)*(y-x))).le
  have hu := mul_le_mul_of_nonneg_right
    (exp_le_one_iff.mpr (by linarith : -(7/20)*(y-x) ≤ 0)) (sqrt_nonneg N)
  have he := mul_le_mul_of_nonneg_right (exp_separation hd hd') (sqrt_nonneg (b x))
  have h : √(b x) ≤ 800*√N := by
    linarith only [hl, hu, he, hslow, hfast, (abs_le.mp hy').2]
  have hs := pow_le_pow_left₀ (sqrt_nonneg _) h 2
  rw [sq_sqrt hbx, mul_pow, sq_sqrt hN] at hs
  norm_num at hs
  exact hs

private theorem left_subset : Icc (log (1/2)) (log (7/10)) ⊆ J :=
  Icc_subset_Icc (log_le_log (by norm_num) (by norm_num)) (log_le_log (by norm_num) (by norm_num))

private theorem right_subset : Icc (log 2) (log (5/2)) ⊆ J :=
  Icc_subset_Icc (log_le_log (by norm_num) (by norm_num)) (log_le_log (by norm_num) (by norm_num))

/-- The fast decay bound propagates the earlier sample through the
whole interval of variances from one to the upper endpoint of J. -/
theorem fast_bound (hN : 0 ≤ N) (hb : ∀ w ∈ J, 0 ≤ b w) (hr : ∀ w ∈ J, 0 ≤ r w)
    (hi : IntegrableOn (gap r b) J) (h : (∫ w in J, gap r b w) ≤ N)
    (hf : ∀ x ∈ J, ∀ y ∈ J, x < y → b y ≤ exp (-(9/10)*(y-x)) * b x + N)
    (hs : ∀ x ∈ J, ∀ y ∈ J, x < y → exp (-(7/10)*(y-x)) * r x ≤ r y + N) :
    ∀ w ∈ J, 0 ≤ w → b w ≤ 640001*N := by
  obtain ⟨x, hx, hx'⟩ := sample hN hi h left_subset left_width
  obtain ⟨y, hy, hy'⟩ := sample hN hi h right_subset right_width
  have hxJ := left_subset hx
  have hyJ := right_subset hy
  have hxy : x < y := by linarith only [(distance hx hy).1]
  have hbx := hb x hxJ
  have h₀ := two_samples hN hx hy hbx (hr y hyJ) hx' hy'
    (hf x hxJ y hyJ hxy) (hs x hxJ y hyJ hxy)
  intro w hw hw'
  have hxw := lt_of_le_of_lt hx.2
    ((log_neg (by norm_num : (0:ℝ) < 7/10) (by norm_num)).trans_le hw')
  have he := exp_le_one_iff.mpr (by linarith only [hxw] : -(9/10)*(w-x) ≤ 0)
  linarith only [hf x hxJ w hw hxw, h₀, mul_le_mul_of_nonneg_right he hbx]

private theorem central_mass_le : volume.real central ≤ 1/2 := by
  rw [central, volume_real_Icc_of_le (log_nonneg (by norm_num)), sub_zero]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)]

/-- A pointwise bound on the fast component and the integrated mismatch
control the slow component on the central interval. -/
theorem slow_integral (hN : 0 ≤ N) (hb : ∀ w ∈ central, 0 ≤ b w)
    (hr : ∀ w ∈ central, 0 ≤ r w) (hi : IntegrableOn (gap r b) J)
    (h : (∫ w in J, gap r b w) ≤ N) (hi' : IntegrableOn r central)
    (hf : ∀ w ∈ central, b w ≤ 640001*N) :
    (∫ w in central, r w) ≤ 640003*N := by
  have he : (∫ w in central, gap r b w) ≤ N := by
    refine le_trans (setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall central_subset)) h
    exact ae_of_all _ fun _ => sq_nonneg _
  have hh := (hi.mono_set central_subset).const_mul (2:ℝ)
  have hc : IntegrableOn (fun _ => 1280002*N) central := integrableOn_const (by simp [central])
  have hu : (∫ w in central, r w) ≤
      ∫ w in central, 2 * gap r b w + 1280002*N := by
    refine setIntegral_mono_on hi' (hh.add hc) measurableSet_Icc ?_
    intro w hw
    unfold gap
    linarith only [sq_sqrt (hr w hw), sq_sqrt (hb w hw), hf w hw,
      sq_nonneg (√(r w) - 2*√(b w))]
  rw [integral_add hh hc, integral_const_mul, setIntegral_const, smul_eq_mul] at hu
  linarith only [hu, he, mul_le_mul_of_nonneg_right central_mass_le hN]

/-- Quantitative separation from the two decay inequalities. The
common error budget `N` may bound both additive errors as well as the
integrated discrepancy. No continuity of either profile is needed. -/
theorem separation (hN : 0 ≤ N) (hb : ∀ w ∈ J, 0 ≤ b w) (hr : ∀ w ∈ J, 0 ≤ r w)
    (hi : IntegrableOn (gap r b) J) (h : (∫ w in J, gap r b w) ≤ N)
    (hf : ∀ x ∈ J, ∀ y ∈ J, x < y → b y ≤ exp (-(9/10)*(y-x)) * b x + N)
    (hs : ∀ x ∈ J, ∀ y ∈ J, x < y → exp (-(7/10)*(y-x)) * r x ≤ r y + N)
    (hi' : IntegrableOn r central) :
    (∀ w ∈ central, b w ≤ 10^6*N) ∧ (∫ w in central, r w) ≤ 10^6*N := by
  have hf' : ∀ w ∈ central, b w ≤ 640001*N :=
    fun w hw => fast_bound hN hb hr hi h hf hs w (central_subset hw) hw.1
  have hs' := slow_integral hN (fun w hw => hb w (central_subset hw))
    (fun w hw => hr w (central_subset hw)) hi h hi' hf'
  exact ⟨fun w hw => (hf' w hw).trans (by linarith), hs'.trans (by linarith)⟩

/-- In the estimation-error application the lower decay bound is exact. -/
theorem separation_exact (hN : 0 ≤ N) (hb : ∀ w ∈ J, 0 ≤ b w) (hr : ∀ w ∈ J, 0 ≤ r w)
    (hi : IntegrableOn (gap r b) J) (h : (∫ w in J, gap r b w) ≤ N)
    (hf : ∀ x ∈ J, ∀ y ∈ J, x < y → b y ≤ exp (-(9/10)*(y-x)) * b x + N)
    (hs : ∀ x ∈ J, ∀ y ∈ J, x < y → exp (-(7/10)*(y-x)) * r x ≤ r y)
    (hi' : IntegrableOn r central) :
    (∀ w ∈ central, b w ≤ 10^6*N) ∧ (∫ w in central, r w) ≤ 10^6*N :=
  separation hN hb hr hi h hf
    (fun x hx y hy hxy => (hs x hx y hy hxy).trans (le_add_of_nonneg_right hN)) hi'

/-- Exact slow decay implies local integrability even without a
separate measurability hypothesis on the slow profile. -/
theorem slow_integrable
    (hs : ∀ x ∈ J, ∀ y ∈ J, x < y → exp (-(7/10)*(y-x)) * r x ≤ r y) :
    IntegrableOn r J := by
  let R := fun w => exp (7/10*w)*r w
  have hm : MonotoneOn R J := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    have h := mul_le_mul_of_nonneg_left (hs x hx y hy hxy) (exp_pos (7/10*y)).le
    rw [← mul_assoc, ← exp_add, show 7/10*y + -(7/10)*(y-x) = 7/10*x by ring] at h
    exact h
  have hi : IntegrableOn R J := hm.integrableOn_isCompact isCompact_Icc
  have he : (fun w : ℝ => exp (-(7/10*w))*R w) = r := by
    funext w
    rw [show R w = exp (7/10*w)*r w from rfl, ← mul_assoc, ← exp_add, neg_add_cancel,
      exp_zero, one_mul]
  exact he ▸ hi.continuousOn_mul (g := fun w : ℝ => exp (-(7/10*w))) (by fun_prop) isCompact_Icc

/-- Monotonicity of the unscaled estimation error and the speed limit
on its observation variance imply the required lower bound. -/
theorem slow_of_clock {k d : ℝ → ℝ} (hr : ∀ w ∈ J, 0 ≤ r w)
    (hk : ∀ w ∈ J, 0 < k w)
    (hd : ∀ w ∈ J, HasDerivAt (fun v => log (k v)) (d w) w)
    (hs : ∀ w ∈ J, d w ≤ 7/10) (hm : MonotoneOn (fun w => k w * r w) J) :
    ∀ x ∈ J, ∀ y ∈ J, x < y → exp (-(7/10)*(y-x)) * r x ≤ r y := by
  intro x hx y hy hxy
  have h : log (k y) - log (k x) ≤ 7/10*(y-x) := by
    refine (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le
      (fun w hw => (hd w hw).continuousAt.continuousWithinAt)
      (fun w hw => (hd w (interior_subset hw)).differentiableAt.differentiableWithinAt)
      ?_ x hx y hy hxy.le
    intro w hw
    rw [(hd w (interior_subset hw)).deriv]
    exact hs w (interior_subset hw)
  have he : k y * exp (-(7/10)*(y-x)) ≤ k x := by
    rw [← exp_log (hk y hy), ← exp_add, ← exp_log (hk x hx), exp_le_exp]
    linarith
  apply le_of_mul_le_mul_left _ (hk y hy)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right he (hr x hx)).trans (hm hx hy hxy.le)

/-- Variation of constants for the fast component. The forcing term
is integrated only over the original observation interval. -/
theorem fast_of_derivative {d e : ℝ → ℝ}
    (hd : ∀ w ∈ J, HasDerivAt b (d w) w) (hi : IntegrableOn d J)
    (hs : ∀ w ∈ J, d w ≤ -(9/10)*b w + e w)
    (he : ∀ w ∈ J, 0 ≤ e w) (hei : IntegrableOn e J) (hN : (∫ w in J, e w) ≤ N) :
    ∀ x ∈ J, ∀ y ∈ J, x < y → b y ≤ exp (-(9/10)*(y-x)) * b x + N := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ J := Icc_subset_Icc hx.1 hy.2
  let k := fun w => exp (9/10*(w-y))
  let F := fun w => k w*b w
  let D := fun w => k w*(9/10*b w + d w)
  have hc : ContinuousOn b (Icc x y) :=
    fun w hw => (hd w (hsub hw)).continuousAt.continuousWithinAt
  have hg (w : ℝ) (hw : w ∈ Icc x y) : HasDerivAt F (D w) w := by
    have hk : HasDerivAt k (k w*(9/10)) w := by
      simpa only [k, mul_one] using (((hasDerivAt_id' w).sub_const y).const_mul (9/10)).exp
    convert hk.mul (hd w (hsub hw)) using 1
    unfold D
    ring
  have hD : IntegrableOn D (Icc x y) := by
    have hi' : IntegrableOn (fun w => 9/10*b w + d w) (Icc x y) :=
      ((hc.integrableOn_compact isCompact_Icc).const_mul _).add (hi.mono_set hsub)
    exact hi'.continuousOn_mul (by unfold k; fun_prop) isCompact_Icc
  have hupper : (∫ w in Icc x y, D w) ≤ N := by
    refine le_trans (setIntegral_mono_on hD (hei.mono_set hsub) measurableSet_Icc ?_)
      ((setIntegral_mono_set hei (ae_restrict_of_forall_mem measurableSet_Icc he)
        (Filter.Eventually.of_forall hsub)).trans hN)
    intro w hw
    have hk : k w ≤ 1 := exp_le_one_iff.mpr (by linarith only [hw.2])
    exact (mul_le_mul_of_nonneg_left (show 9/10*b w + d w ≤ e w by
      linarith only [hs w (hsub hw)]) (exp_pos _).le).trans (mul_le_of_le_one_left (he w (hsub hw)) hk)
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy.le
    (fun w hw => (hg w hw).continuousAt.continuousWithinAt)
    (fun w hw => hg w (Ioo_subset_Icc_self hw))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hxy.le).mpr hD)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxy.le, hft] at hupper
  simp only [F, k, sub_self, mul_zero, exp_zero, one_mul,
    show 9/10*(x-y) = -(9/10)*(y-x) by ring] at hupper
  exact sub_le_iff_le_add'.mp hupper

theorem gap_integrable (hb : ∀ w ∈ J, 0 ≤ b w) (hr : ∀ w ∈ J, 0 ≤ r w)
    (hi : IntegrableOn b J) (hi' : IntegrableOn r J) :
    IntegrableOn (gap r b) J := by
  refine (hi'.add hi).mono' ?_ (ae_restrict_of_forall_mem measurableSet_Icc ?_)
  · exact ((hi'.aemeasurable.sqrt.sub hi.aemeasurable.sqrt).pow_const (2:ℕ)).aestronglyMeasurable
  intro w hw
  change ‖(√(r w) - √(b w))^2‖ ≤ r w + b w
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sub_sq, sq_sqrt (hr w hw), sq_sqrt (hb w hw)]
  linarith only [mul_nonneg (sqrt_nonneg (r w)) (sqrt_nonneg (b w))]

/-- Differential form of the separation estimate. Here `k` is the
observation variance, `d` is its logarithmic derivative, and `e` is the
nonnegative contribution left over in the fast differential inequality. -/
theorem of_derivatives {b' k d e : ℝ → ℝ}
    (hb : ∀ w ∈ J, 0 ≤ b w) (hr : ∀ w ∈ J, 0 ≤ r w)
    (h : (∫ w in J, gap r b w) ≤ N)
    (hb' : ∀ w ∈ J, HasDerivAt b (b' w) w) (hi : IntegrableOn b' J)
    (hf : ∀ w ∈ J, b' w ≤ -(9/10)*b w + e w)
    (he : ∀ w ∈ J, 0 ≤ e w) (hei : IntegrableOn e J) (hN : (∫ w in J, e w) ≤ N)
    (hk : ∀ w ∈ J, 0 < k w)
    (hd : ∀ w ∈ J, HasDerivAt (fun v => log (k v)) (d w) w)
    (hs : ∀ w ∈ J, d w ≤ 7/10) (hm : MonotoneOn (fun w => k w * r w) J) :
    (∀ w ∈ central, b w ≤ 10^6*N) ∧ (∫ w in central, r w) ≤ 10^6*N := by
  have hn := (integral_nonneg (μ := volume.restrict J) (f := gap r b) fun _ => sq_nonneg _).trans h
  have hs' := slow_of_clock hr hk hd hs hm
  have hi' := slow_integrable hs'
  have hc : ContinuousOn b J := fun w hw => (hb' w hw).continuousAt.continuousWithinAt
  have hg := gap_integrable hb hr (hc.integrableOn_compact isCompact_Icc) hi'
  exact separation_exact hn hb hr hg h (fast_of_derivative hb' hi hf he hei hN) hs'
    (hi'.mono_set central_subset)

end Six.SyncSeparation
