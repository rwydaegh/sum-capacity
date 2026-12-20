import Six.SyncSeparation
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The covariance row estimate. On the unit subinterval of log time
we use a polynomial weight with integral one and zero endpoint values.
This avoids any regularity assumption on derivatives of the row errors. -/
noncomputable section
namespace Six.SyncWeighted
open MeasureTheory Real Set Six.SyncSeparation

def weight (w : ℝ) : ℝ := 6*w*(1-w)
def velocity (w : ℝ) : ℝ := 6-12*w

theorem unit_subset : Icc (0:ℝ) 1 ⊆ J := by
  refine Icc_subset_Icc (log_nonpos (by norm_num) (by norm_num)) ?_
  rw [← exp_le_exp, exp_log (by norm_num)]
  linarith only [Real.exp_one_lt_d9]

theorem weight_bounds {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    0 ≤ weight w ∧ weight w ≤ 2 ∧ |velocity w| ≤ 6 := by
  unfold weight velocity
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) hw.1) (sub_nonneg.mpr hw.2),
    by linarith [sq_nonneg (2*w-1)], abs_le.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩⟩

theorem weight_deriv (w : ℝ) : HasDerivAt weight (velocity w) w := by
  have h := hasDerivAt_id' w
  refine ((h.const_mul 6).mul (h.const_sub 1)).congr_deriv ?_
  unfold velocity
  ring

private theorem unit_integral {F D : ℝ → ℝ} (hi : IntegrableOn D (Icc 0 1))
    (h : ∀ w ∈ Icc (0:ℝ) 1, HasDerivAt F (D w) w) :
    (∫ w in Icc (0:ℝ) 1, D w) = F 1 - F 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun w hw => (h w hw).continuousAt.continuousWithinAt)
    (fun w hw => h w (Ioo_subset_Icc_self hw))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hi)

theorem weight_integrable : IntegrableOn weight (Icc (0:ℝ) 1) :=
  (show Continuous weight by unfold weight; fun_prop).continuousOn.integrableOn_compact
    isCompact_Icc

theorem weight_integral : (∫ w in Icc (0:ℝ) 1, weight w) = 1 := by
  let F := fun w : ℝ => w^2*(3-2*w)
  have h (w : ℝ) (_ : w ∈ Icc (0:ℝ) 1) : HasDerivAt F (weight w) w := by
    have d := hasDerivAt_id' w
    refine ((d.pow 2).mul ((d.const_mul 2).const_sub 3)).congr_deriv ?_
    unfold weight
    norm_num
    ring
  rw [unit_integral weight_integrable h]
  norm_num [F]

variable {c : ℝ} {η : ℝ → ℝ}

theorem root_integrable (hc : 0 ≤ c) (hη : ∀ w ∈ J, 0 ≤ η w)
    (hi : IntegrableOn η J) :
    IntegrableOn (fun w => √(c * η w)) (Icc (0:ℝ) 1) := by
  have he := (hi.mono_set unit_subset).const_mul c
  have h1 : IntegrableOn (fun _ => (1:ℝ)) (Icc (0:ℝ) 1) := integrableOn_const (by simp)
  refine (he.add h1).mono' he.aemeasurable.sqrt.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc ?_)
  intro w hw
  change ‖√(c*η w)‖ ≤ c*η w + 1
  rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
  linarith only [sq_nonneg (√(c*η w) - 1/2), sq_sqrt (mul_nonneg hc (hη w (unit_subset hw)))]

theorem root_integral (hc : 0 ≤ c) (hη : ∀ w ∈ J, 0 ≤ η w)
    (hi : IntegrableOn η J) :
    (∫ w in Icc (0:ℝ) 1, √(c*η w)) ≤ √(c*(∫ w in J, η w)) := by
  let t := ∫ w in Icc (0:ℝ) 1, √(c*η w)
  have hi' := hi.mono_set unit_subset
  have hu := setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Icc hη)
    (Filter.Eventually.of_forall unit_subset)
  have hi₀ := hi'.const_mul c
  have hi₁ := (root_integrable hc hη hi).const_mul (2*t)
  have hi₂ : IntegrableOn (fun _ => t^2) (Icc (0:ℝ) 1) := integrableOn_const (by simp)
  have hn : 0 ≤ ∫ w in Icc (0:ℝ) 1, c*η w - 2*t*√(c*η w) + t^2 := by
    apply setIntegral_nonneg measurableSet_Icc
    intro w hw
    linarith only [sq_nonneg (√(c*η w) - t), sq_sqrt (mul_nonneg hc (hη w (unit_subset hw)))]
  rw [integral_add (hi₀.sub' hi₁) hi₂, integral_sub hi₀ hi₁, integral_const_mul,
    integral_const_mul, setIntegral_const, volume_real_Icc_of_le zero_le_one, smul_eq_mul] at hn
  change t ≤ _
  apply le_sqrt_of_sq_le
  unfold t at *
  linarith only [hn, mul_le_mul_of_nonneg_left hu hc]

/-- Integrating the derivative of the weighted centered energy costs only
the two pointwise errors. The off-diagonal constant has coefficient one. -/
theorem weighted_integral {e : ℝ → ℝ} {a B K : ℝ}
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hη : ∀ w ∈ J, 0 ≤ η w)
    (hi : IntegrableOn η J) (hd : ∀ w ∈ J, DifferentiableAt ℝ e w)
    (hi' : IntegrableOn (deriv e) J)
    (bound : ∀ w ∈ Icc (0:ℝ) 1,
      velocity w * (e w - (1-c)) + weight w * deriv e w ≤
        weight w * (B-a) + K*(√(c*η w)+η w)) :
    a ≤ B + K*(√(c*(∫ w in J, η w)) + ∫ w in J, η w) := by
  let f := fun w => velocity w * (e w - (1-c)) + weight w * deriv e w
  have he : ContinuousOn e (Icc 0 1) :=
    fun w hw => (hd w (unit_subset hw)).continuousAt.continuousWithinAt
  have hi₀ : IntegrableOn f (Icc 0 1) := by
    refine Integrable.add ?_ ((hi'.mono_set unit_subset).continuousOn_mul
      (g := weight) (by unfold weight; fun_prop) isCompact_Icc)
    exact ((show Continuous velocity by unfold velocity; fun_prop).continuousOn.mul
      (he.sub continuousOn_const)).integrableOn_compact isCompact_Icc
  have hf : (∫ w in Icc (0:ℝ) 1, f w) = 0 := by
    have hh := unit_integral (F := fun w => weight w * (e w - (1-c))) hi₀
      (fun w hw => (weight_deriv w).mul ((hd w (unit_subset hw)).hasDerivAt.sub_const (1-c)))
    simpa [weight] using hh
  have hr := root_integrable hc hη hi
  have ht := hi.mono_set unit_subset
  have hb := weight_integrable.mul_const (B-a)
  have hk : IntegrableOn (fun w => K*(√(c*η w)+η w)) (Icc 0 1) :=
    Integrable.const_mul (Integrable.add hr ht) K
  have hh : (∫ w in Icc (0:ℝ) 1, f w) ≤
      ∫ w in Icc (0:ℝ) 1, weight w * (B-a) + K*(√(c*η w)+η w) :=
    setIntegral_mono_on hi₀ (hb.add hk) measurableSet_Icc bound
  rw [hf, integral_add hb hk, integral_mul_const, weight_integral, integral_const_mul,
    integral_add hr ht] at hh
  have hu := setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Icc hη)
    (Filter.Eventually.of_forall unit_subset)
  linarith only [hh, mul_le_mul_of_nonneg_left (add_le_add (root_integral hc hη hi) hu) hK]

section Pointwise
variable {σ S M ε : ℝ}

def penalty (σ M ε : ℝ) : ℝ := (1+ε)*(1+1/ε)*(M/σ)
def cost (σ S M ε : ℝ) : ℝ := 10*(1+S)/σ + 4/σ + 2*penalty σ M ε + 8

theorem cost_nonneg (hσ : 0 < σ) (hS : 0 ≤ S) (hM : 0 ≤ M) (he : 0 < ε) :
    0 ≤ cost σ S M ε := by unfold cost penalty; positivity

theorem diag_error {s a L : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hs : σ ≤ s)
    (hc1 : c ≤ 1) (ha : 0 ≤ a)
    (hl : s * L^2 ≤ c*a) : |L| ≤ √(c*a)/σ ∧ L^2 ≤ a/σ := by
  have hw := (mul_le_mul_of_nonneg_right hs (sq_nonneg L)).trans hl
  constructor
  · rw [le_div_iff₀ hσ]
    apply le_sqrt_of_sq_le
    rw [mul_pow, sq_abs, mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one hσ.le hσ1 (by decide : (2:ℕ) ≠ 0))
      (sq_nonneg L)).trans hw
  · rw [le_div_iff₀ hσ, mul_comm]
    exact hw.trans (mul_le_of_le_one_left ha hc1)

/-- Product rule for the centered energy, after isolating the diagonal
linear coefficient. Only the diagonal is replaced before integration. -/
theorem weighted_point {w s a l m d b e e' : ℝ}
    (hw : w ∈ Icc (0:ℝ) 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hs : σ ≤ s) (hS : s ≤ S)
    (hM : 0 ≤ M) (he : 0 < ε) (he1 : ε < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (ha : 0 ≤ a)
    (hm : m ≤ 2) (hd : d ∈ Icc (1-ε) (1+ε))
    (hl : s * (l-1+c)^2 ≤ c*a)
    (henergy : e = 1-c+(1+s)*(l-1+c))
    (hderiv : e' ≤ -d*e + d*l^2 + b + penalty σ M ε*a + 2*m*a) :
    velocity w * (e - (1-c)) + weight w * e' ≤
      weight w * (b-(1-ε)*c*(1-c)) + cost σ S M ε*(√(c*a)+a) := by
  have hS0 := (hσ.trans_le hs).trans_le hS
  have hs0 := hσ.trans_le hs
  have hd0 := (sub_pos.mpr he1).le.trans hd.1
  have hd2 : d ≤ 2 := by linarith only [hd.2, he1]
  obtain ⟨hl1,hl2⟩ := diag_error hσ hσ1 hs hc1 ha hl
  obtain ⟨hw0, hw2, hw6⟩ := weight_bounds hw
  have hver : velocity w * (e-(1-c)) ≤ 6*((1+S)*(√(c*a)/σ)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, henergy, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 1+s)]
    exact mul_le_mul hw6 (mul_le_mul (by linarith only [hS]) hl1 (abs_nonneg _) (by positivity))
      (by positivity) (by norm_num)
  have hc' : |1-2*c-s| ≤ 1+S := by
    exact abs_le.mpr ⟨by linarith only [hc1,hS], by linarith only [hc,hs0,hS0]⟩
  have herr : l^2 - e + c*(1-c) ≤ (1+S)*(√(c*a)/σ) + a/σ := by
    rw [henergy, show l^2-(1-c+(1+s)*(l-1+c))+c*(1-c) =
      (1-2*c-s)*(l-1+c)+(l-1+c)^2 by ring]
    refine add_le_add ((le_abs_self _).trans ?_) hl2
    rw [abs_mul]
    exact mul_le_mul hc' hl1 (abs_nonneg _) (by positivity)
  have hr : e' ≤ b - (1-ε)*c*(1-c) + (2*((1+S)*(√(c*a)/σ)+a/σ) +
      penalty σ M ε*a + 4*a) := by
    have hc'' := mul_le_mul_of_nonneg_right hd.1 (mul_nonneg hc (sub_nonneg.mpr hc1))
    have ht := (mul_le_mul_of_nonneg_left herr hd0).trans
      (mul_le_mul_of_nonneg_right hd2 (by positivity))
    linarith only [hderiv, hc'', ht, mul_le_mul_of_nonneg_right hm ha]
  have hp : 0 ≤ penalty σ M ε := by unfold penalty; positivity
  have hw' := mul_le_mul_of_nonneg_left hr hw0
  rw [mul_add (weight w)] at hw'
  have hu := mul_le_mul_of_nonneg_right hw2
    (show 0 ≤ 2*((1+S)*(√(c*a)/σ)+a/σ) + penalty σ M ε*a + 4*a by positivity)
  unfold cost
  have hh : 0 ≤ 10*(1+S)/σ*a := by positivity
  have hh' : 0 ≤ (4/σ+2*penalty σ M ε+8)*√(c*a) := by positivity
  simp only [div_eq_mul_inv] at hver hw' hu hh hh' ⊢
  linarith only [hver, hw', hu, hh, hh']

end Pointwise
end Six.SyncWeighted
