import Six.Basic
import Six.SyncPath
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Scalar parameters of a synchronized comparison on a finite interval

The logarithmic time is w. The opposite normalized heat is s, and the
direct heat is k. Only the infinite-reference block changes the rate
of the direct heat by an additional term acc.
-/

noncomputable section

namespace Six.Sync

open Set Real

structure Clock (A B : ℝ) where
  k : ℝ → ℝ
  s : ℝ → ℝ
  h : ℝ → ℝ
  rate : ℝ → ℝ
  acc : ℝ → ℝ
  charge : ℝ → ℝ
  k_pos : ∀ w ∈ Icc A B, 0 < k w
  s_pos : ∀ w ∈ Icc A B, 0 < s w
  k_cont : ContinuousOn k (Icc A B)
  s_cont : ContinuousOn s (Icc A B)
  rate_cont : ContinuousOn rate (Icc A B)
  acc_cont : ContinuousOn acc (Icc A B)
  h_cont : ContinuousOn h (Icc A B)
  charge_cont : ContinuousOn charge (Icc A B)
  rate_nonneg : ∀ w ∈ Icc A B, 0 ≤ rate w
  log_k_deriv : ∀ w ∈ Ioo A B, HasDerivAt (fun z => log (k z))
    (rate w * (1+h w)^2 + acc w) w
  log_s_deriv : ∀ w ∈ Ioo A B, HasDerivAt (fun z => log (s z))
    (rate w * (1+s w)^2) w
  f_deriv : ∀ w ∈ Ioo A B, HasDerivAt (fun z => f (1/s z)) (-(rate w)) w
  charge_deriv : ∀ w ∈ Ioo A B, HasDerivAt charge (-rate w * h w ^ 2 / k w) w
  matching : ∀ w ∈ Icc A B, rate w * (s w - h w)^2 = (exp w)^2/(1+exp w)^2

section FiniteReference

variable {P T a b w : ℝ}

/-- The derivative of the direct power correction is negative. -/
theorem charge_deriv (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hw : b < exp w) :
    HasDerivAt (fun z => 1/(P + P * h P T (s P T a b (exp z))))
      (-rate P T a b (exp w) * h P T (s P T a b (exp w))^2 /
        (P * h P T (s P T a b (exp w)))) w := by
  have hs := s_pos hP hT ha hb hw.le
  have hh := h_pos hP hT hs
  have hd := (h_deriv hP hT hs).comp (h := fun z => s P T a b (exp z)) w
    (s_log_deriv hP hT ha hb hw)
  have he := (hd.const_mul P).const_add P
  refine ((hasDerivAt_const w (1 : ℝ)).fun_div he
    (by simp only [Function.comp_apply]; positivity)).congr_deriv ?_
  simp only [Function.comp_apply, rate]
  rw [← mul_one_add]
  field_simp
  ring

/-- Finite-reference clock on any subinterval of the path. -/
def lowClock (A B : ℝ) (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hA : b ≤ exp A) : Clock A B := by
  have he : MapsTo exp (Icc A B) (Ici b) :=
    fun _ hw => hA.trans (exp_le_exp.mpr hw.1)
  have hi (w : ℝ) (hw : w ∈ Ioo A B) : b < exp w := hA.trans_lt (exp_lt_exp.mpr hw.1)
  have hs := (s_cont hP hT ha hb).comp continuous_exp.continuousOn he
  have hp (w : ℝ) (hw : w ∈ Icc A B) : 0 < s P T a b (exp w) := s_pos hP hT ha hb (he hw)
  have hh := (h_cont hP hT).comp hs (fun w hw => hp w hw)
  have hk : ContinuousOn (fun z => P * h P T (s P T a b (exp z))) (Icc A B) :=
    continuousOn_const.mul hh
  refine {
    k := fun z => P * h P T (s P T a b (exp z))
    s := fun z => s P T a b (exp z)
    h := fun z => h P T (s P T a b (exp z))
    rate := fun z => rate P T a b (exp z)
    acc := fun _ => 0
    charge := fun z => 1/(P + P * h P T (s P T a b (exp z)))
    k_pos := fun w hw => mul_pos hP (h_pos hP hT (hp w hw))
    s_pos := hp
    k_cont := hk
    s_cont := hs
    rate_cont := (rate_cont hP hT ha hb).comp continuous_exp.continuousOn he
    acc_cont := continuousOn_const
    h_cont := hh
    charge_cont := continuousOn_const.div (continuousOn_const.add hk)
      (fun w hw => (add_pos hP (mul_pos hP (h_pos hP hT (hp w hw)))).ne')
    rate_nonneg := fun _ hw => (rate_pos hP hT ha hb (he hw)).le
    log_k_deriv := ?_
    log_s_deriv := ?_
    f_deriv := fun w hw => f_s_deriv hP hT ha hb (hi w hw)
    charge_deriv := fun w hw => charge_deriv hP hT ha hb (hi w hw)
    matching := fun _ hw => speed_matching hP hT ha hb (he hw) }
  · intro w hw
    rw [add_zero]
    exact k_log_deriv hP hT ha hb (hi w hw)
  · intro w hw
    have hx := hp w (Ioo_subset_Icc_self hw)
    rw [rate, div_mul_cancel₀ _ (by positivity)]
    exact log_s_deriv hP hT ha hb (hi w hw)

end FiniteReference

section InfiniteReference

open Filter
open scoped Topology

variable {d b q : ℝ} {γ : ℝ → ℝ}

/-- The additional speed γ changes the direct terminal heat by the
exponential of its integral. The initial opposite heat is b. -/
def highNoise (d b : ℝ) (γ : ℝ → ℝ) (w : ℝ) : ℝ :=
  exp (log d + (f (1/b) - f (1/exp w)) + ∫ z in log b..w, γ z)

theorem highNoise_start (hd : 0 < d) (hb : 0 < b) (γ : ℝ → ℝ) :
    highNoise d b γ (log b) = d := by
  simp [highNoise, exp_log hb, exp_log hd]

theorem highNoise_log_deriv (d b : ℝ) (hc : Continuous γ) (w : ℝ) :
    HasDerivAt (fun z => log (highNoise d b γ z))
      (1 / (1 + exp w)^2 + γ w) w := by
  have hγ : HasDerivAt (fun u => ∫ z in log b..u, γ z) (γ w) w :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simp only [highNoise, log_exp]
  refine ((((f_exp_recip_deriv w).const_sub (f (1/b))).const_add (log d)).add hγ).congr_deriv ?_
  ring

theorem highNoise_cont (d b : ℝ) (hc : Continuous γ) : Continuous (highNoise d b γ) := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  have h := (highNoise_log_deriv d b hc w).continuousAt.rexp
  unfold highNoise
  simpa only [highNoise, log_exp] using h

/-- The synchronized infinite-reference block. The matching equation
uses the unmodified rate even while the direct noise is accelerated. -/
def highClock (A B d b : ℝ) (γ : ℝ → ℝ) (hc : Continuous γ) : Clock A B where
  k := highNoise d b γ
  s := exp
  h := fun _ => 0
  rate := fun z => 1/(1+exp z)^2
  acc := γ
  charge := fun _ => 0
  k_pos := fun _ _ => exp_pos _
  s_pos := fun w _ => exp_pos w
  k_cont := (highNoise_cont d b hc).continuousOn
  s_cont := continuous_exp.continuousOn
  rate_cont := by fun_prop (disch := intros; positivity)
  acc_cont := hc.continuousOn
  h_cont := continuousOn_const
  charge_cont := continuousOn_const
  rate_nonneg := fun _ _ => by positivity
  log_k_deriv := fun w _ => by
    simpa only [add_zero, one_pow, mul_one] using highNoise_log_deriv d b hc w
  log_s_deriv := fun w _ => by
    simp only [log_exp, div_mul_cancel₀ _ (show (1+exp w)^2 ≠ 0 by positivity)]
    exact hasDerivAt_id' w
  f_deriv := fun w _ => f_exp_recip_deriv w
  charge_deriv := fun w _ => by
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div]
    exact hasDerivAt_const _ _
  matching := fun w _ => by rw [sub_zero, div_mul_eq_mul_div, one_mul]

theorem highNoise_terminal (hd : 0 < d) (hq : 0 < q) {lam : ℝ}
    (hγ : Tendsto (fun u => ∫ z in log (d/q)..u, γ z) atTop (𝓝 lam)) :
    Tendsto (highNoise d (d/q) γ) atTop (𝓝 ((q+d) * exp (-q/(q+d)+lam))) := by
  have hz : Tendsto (fun w : ℝ => 1 / exp w) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_exp_atTop
  have hf : Tendsto (fun w : ℝ => f (1 / exp w)) atTop (𝓝 0) := by
    rw [← f_zero]
    exact (f_cont (le_refl 0)).tendsto.comp hz
  have he : exp (log d + (f (1/(d/q)) - 0) + lam) = (q+d) * exp (-q/(q+d)+lam) := by
    rw [sub_zero, one_div_div, add_assoc, exp_add (log d), exp_log hd, terminal_eq hq hd lam]
  rw [← he]
  exact (((hf.const_sub (f (1/(d/q)))).const_add (log d)).add hγ).rexp

end InfiniteReference

section Acceleration

open Filter MeasureTheory
open scoped Topology ContDiff

private def profile : ContDiffBump (log (3/2) / 2) where
  rIn := log (3/2) / 8
  rOut := log (3/2) / 4
  rIn_pos := div_pos (log_pos (by norm_num)) (by norm_num)
  rIn_lt_rOut := by linarith only [log_pos (show (1:ℝ) < 3/2 by norm_num)]

/-- A fixed normalized smooth change of speed supported where 1 < v < 3/2. -/
def bump : ℝ → ℝ := profile.normed volume

theorem bump_smooth : ContDiff ℝ ∞ bump := profile.contDiff_normed

theorem bump_cont : Continuous bump := profile.continuous_normed

theorem bump_nonneg (w : ℝ) : 0 ≤ bump w := profile.nonneg_normed w

theorem bump_integral : (∫ w, bump w) = 1 := profile.integral_normed

theorem bump_support : tsupport bump ⊆ Ioo 0 (log (3/2)) := by
  rw [bump, ContDiffBump.tsupport_normed_eq]
  intro w hw
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hw
  change -(log (3/2)/4) ≤ w-log (3/2)/2 ∧ w-log (3/2)/2 ≤ log (3/2)/4 at hw
  have hp := log_pos (show (1:ℝ) < 3/2 by norm_num)
  constructor <;> linarith only [hw.1, hw.2, hp]

theorem bump_exhaustion {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (lam : ℝ) :
    Tendsto (fun u => ∫ z in log b..u, lam * bump z) atTop (𝓝 lam) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (log (3/2))] with u hu
  have hs : Function.support bump ⊆ Ioc (log b) u := by
    intro w hw
    have hh := bump_support (subset_tsupport bump hw)
    exact ⟨(log_nonpos hb.le hb').trans_lt hh.1, hh.2.le.trans hu⟩
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_integral_of_support_subset hs, bump_integral, mul_one]

/-- Terminal noise for the normalized compactly supported acceleration. -/
theorem accelerated_terminal {d q : ℝ} (hd : 0 < d) (hdq : d ≤ q) (lam : ℝ) :
    Tendsto (highNoise d (d/q) (fun z => lam * bump z)) atTop
      (𝓝 ((q+d) * exp (-q/(q+d)+lam))) := by
  have hq := hd.trans_le hdq
  exact highNoise_terminal hd hq (bump_exhaustion (div_pos hd hq) ((div_le_one hq).mpr hdq) lam)

end Acceleration

end Six.Sync
