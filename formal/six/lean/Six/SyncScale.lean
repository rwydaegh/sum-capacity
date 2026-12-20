import Six.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The two low blocks use the same increasing function f to relate
the noise of the first vector to the noise of the second vector.
All inverses and derivative formulas below use positive arguments. -/

noncomputable section
namespace Six.Sync
open Real Set Filter
open scoped Topology

def f (y : ℝ) : ℝ := log (1+y) - y/(1+y)

variable {x P T y t : ℝ}

theorem f_zero : f 0 = 0 := by simp [f]

private theorem f_deriv_nonneg (hx : 0 ≤ x) : HasDerivAt f (x/(1+x)^2) x := by
  have hp : 0 < 1+x := by positivity
  have hid := hasDerivAt_id' x
  have hd := hid.const_add 1
  refine ((hd.log hp.ne').sub (hid.fun_div hd hp.ne')).congr_deriv ?_
  field_simp
  ring

theorem f_cont (hx : 0 ≤ x) : ContinuousAt f x :=
  (f_deriv_nonneg hx).continuousAt

theorem f_deriv (hx : 0 < x) : HasDerivAt f (x/(1+x)^2) x :=
  f_deriv_nonneg hx.le

theorem f_strict : StrictMonoOn f (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun _ hx => (f_cont hx).continuousWithinAt) ?_
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  rw [(f_deriv hx).deriv]
  positivity

theorem f_strictMono : StrictMonoOn f (Ioi 0) := f_strict.mono Ioi_subset_Ici_self

theorem f_pos (hx : 0 < x) : 0 < f x := by
  simpa only [f_zero] using f_strict (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) hx.le hx

theorem f_atTop : Tendsto f atTop atTop := by
  refine tendsto_atTop.2 fun z => ?_
  filter_upwards [eventually_ge_atTop (exp (z+1))] with x hx
  have hx' := (exp_pos _).trans_le hx
  have h1 : z+1 ≤ log (1+x) := (le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have h2 : x/(1+x) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  unfold f
  linarith

private theorem f_onto (hy : 0 < y) : ∃ x, 0 < x ∧ f x = y := by
  obtain ⟨b, hb, hfb⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (f_atTop.eventually (eventually_ge_atTop y))).exists
  have hc : ContinuousOn f (Icc 0 b) := fun _ hx => (f_cont hx.1).continuousWithinAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hb hc (show y ∈ Icc (f 0) (f b) from
    ⟨by rw [f_zero]; exact hy.le, hfb⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, he⟩
  rintro rfl
  rw [f_zero] at he
  exact hy.ne he

def invF (x : ℝ) : ℝ := if hx : 0 < x then (f_onto hx).choose else 0

theorem invF_pos (hx : 0 < x) : 0 < invF x := by
  rw [invF, dite_eq_left hx]
  exact (f_onto hx).choose_spec.1

theorem f_invF (hx : 0 < x) : f (invF x) = x := by
  rw [invF, dite_eq_left hx]
  exact (f_onto hx).choose_spec.2

theorem invF_f (hx : 0 < x) : invF (f x) = x :=
  f_strictMono.injOn (invF_pos (f_pos hx)) hx (f_invF (f_pos hx))

theorem invF_strict : StrictMonoOn invF (Ioi 0) := by
  intro x hx y hy hxy
  exact (f_strictMono.lt_iff_lt (invF_pos hx) (invF_pos hy)).mp
    (by change f (invF x) < f (invF y); rw [f_invF hx, f_invF hy]; exact hxy)

theorem invF_cont (hx : 0 < x) : ContinuousAt invF x := by
  refine invF_strict.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hx) ?_
  exact mem_of_superset (Ioi_mem_nhds (invF_pos hx)) fun y hy =>
    ⟨f y, f_pos hy, invF_f hy⟩

theorem invF_deriv (hx : 0 < x) :
    HasDerivAt invF (invF x / (1 + invF x)^2)⁻¹ x := by
  have hi := invF_pos hx
  refine (f_deriv hi).of_local_left_inverse (invF_cont hx) (by positivity) ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy using f_invF hy

def h (P T y : ℝ) : ℝ := (invF (f (P/T) + f (1/y)))⁻¹

private theorem h_arg (hP : 0 < P) (hT : 0 < T) (hy : 0 < y) :
    0 < f (P/T) + f (1/y) :=
  add_pos (f_pos (div_pos hP hT)) (f_pos (one_div_pos.mpr hy))

theorem h_pos (hP : 0 < P) (hT : 0 < T) (hy : 0 < y) : 0 < h P T y :=
  inv_pos.mpr (invF_pos (h_arg hP hT hy))

theorem h_eq (hP : 0 < P) (hT : 0 < T) (hy : 0 < y) :
    f (1/h P T y) = f (P/T) + f (1/y) := by
  rw [h, one_div, inv_inv, f_invF (h_arg hP hT hy)]

theorem h_lt (hP : 0 < P) (hT : 0 < T) (hy : 0 < y) : h P T y < y := by
  have hh := h_pos hP hT hy
  apply (one_div_lt_one_div hy hh).mp
  apply (f_strictMono.lt_iff_lt (one_div_pos.mpr hy) (one_div_pos.mpr hh)).mp
  change f (1/y) < f (1/h P T y)
  rw [h_eq hP hT hy]
  exact lt_add_of_pos_left _ (f_pos (div_pos hP hT))

theorem h_bound (hP : 0 < P) (hT : 0 < T) (hy : 0 < y) : h P T y ≤ T/P := by
  have hh := h_pos hP hT hy
  apply le_of_lt
  apply (one_div_lt_one_div (div_pos hT hP) hh).mp
  rw [one_div_div]
  apply (f_strictMono.lt_iff_lt (div_pos hP hT) (one_div_pos.mpr hh)).mp
  change f (P/T) < f (1/h P T y)
  rw [h_eq hP hT hy]
  exact lt_add_of_pos_right _ (f_pos (one_div_pos.mpr hy))

theorem f_recip_deriv (hy : 0 < y) :
    HasDerivAt (fun z => f (1/z)) (-1 / (y*(1+y)^2)) y := by
  refine ((f_deriv (one_div_pos.mpr hy)).comp y
    ((hasDerivAt_const y (1 : ℝ)).fun_div (hasDerivAt_id' y) hy.ne')).congr_deriv ?_
  field_simp
  ring

private theorem invF_recip_deriv (hx : 0 < x) :
    HasDerivAt (fun z => (invF z)⁻¹) (-(invF x)⁻¹*(1+(invF x)⁻¹)^2) x := by
  have hi := invF_pos hx
  refine ((invF_deriv hx).inv hi.ne').congr_deriv ?_
  generalize invF x = u at *
  field_simp
  ring

theorem h_deriv (hP : 0 < P) (hT : 0 < T) (hy : 0 < y) :
    HasDerivAt (h P T) (h P T y * (1+h P T y)^2 / (y*(1+y)^2)) y := by
  refine ((invF_recip_deriv (h_arg hP hT hy)).comp (h := fun z => f (P/T) + f (1/z)) y
    ((f_recip_deriv hy).const_add (f (P/T)))).congr_deriv ?_
  unfold h
  ring

theorem h_cont (hP : 0 < P) (hT : 0 < T) : ContinuousOn (h P T) (Ioi 0) :=
  fun _ hy => (h_deriv hP hT hy).continuousAt.continuousWithinAt


theorem h_tendsto_atTop (hP : 0 < P) (hT : 0 < T) :
    Tendsto (h P T) atTop (𝓝 (T/P)) := by
  have ht : Tendsto (fun y : ℝ => 1/y) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0))
  have hf : Tendsto (fun y => f (P/T) + f (1/y)) atTop (𝓝 (f (P/T))) := by
    simpa only [f_zero, add_zero, Function.comp_def] using
      ((f_cont (le_refl 0)).tendsto.comp ht).const_add (f (P/T))
  have hi := (invF_cont (f_pos (div_pos hP hT))).tendsto.comp hf
  rw [invF_f (div_pos hP hT)] at hi
  unfold h
  simpa only [inv_div, Function.comp_def] using hi.inv₀ (div_pos hP hT).ne'

theorem h_log_deriv {s : ℝ → ℝ} {ν w : ℝ} (hP : 0 < P) (hT : 0 < T)
    (hs : 0 < s w) (hd : HasDerivAt s (ν*s w) w) :
    HasDerivAt (fun x => log (P*h P T (s x))) (ν/(1+s w)^2 * (1+h P T (s w))^2) w := by
  have hh := h_pos hP hT hs
  have hk := ((h_deriv hP hT hs).comp (h := s) w hd).const_mul P
  refine (hk.log (mul_pos hP hh).ne').congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp

/-- Normalizing power for the second input when the initial noise is t. -/
def p (P T t : ℝ) : ℝ := t * invF (f (P/t) - f (P/T))

private theorem p_arg (hP : 0 < P) (ht : 0 < t) (htT : t < T) : 0 < f (P/t) - f (P/T) :=
  sub_pos.mpr (f_strictMono (div_pos hP (ht.trans htT)) (div_pos hP ht)
    (div_lt_div_of_pos_left hP ht htT))

theorem p_pos (hP : 0 < P) (ht : 0 < t) (htT : t < T) : 0 < p P T t :=
  mul_pos ht (invF_pos (p_arg hP ht htT))

theorem p_eq (hP : 0 < P) (ht : 0 < t) (htT : t < T) :
    f (p P T t / t) = f (P/t) - f (P/T) := by
  rw [p, mul_div_cancel_left₀ _ ht.ne', f_invF (p_arg hP ht htT)]

theorem h_initial (hP : 0 < P) (ht : 0 < t) (htT : t < T) :
    h P T (t / p P T t) = t/P := by
  rw [h, one_div_div, p_eq hP ht htT, add_sub_cancel, invF_f (div_pos hP ht), inv_div]

theorem k_initial (hP : 0 < P) (ht : 0 < t) (htT : t < T) :
    P * h P T (t / p P T t) = t := by
  rw [h_initial hP ht htT, mul_div_cancel₀ _ hP.ne']

open MeasureTheory

/-- Integrating the common rate requires only right continuity at the initial
point. This permits a path defined by inversion on a closed half-line. -/
theorem integral_rate_of_deriv {a : ℝ} {s ℓ : ℝ → ℝ} (ha : 0 < s a)
    (hc : ContinuousWithinAt s (Ici a) a) (ht : Tendsto s atTop atTop)
    (hd : ∀ w ∈ Ioi a, HasDerivAt (fun z => f (1/s z)) (-(ℓ w)) w)
    (hn : ∀ w ∈ Ioi a, 0 ≤ ℓ w) :
    IntegrableOn ℓ (Ioi a) ∧ (∫ w in Ioi a, ℓ w) = f (1/s a) := by
  let G := fun z => -f (1/s z)
  have hc' : ContinuousWithinAt G (Ici a) a :=
    ((f_recip_deriv ha).continuousAt.comp_continuousWithinAt hc).neg
  have hd' : ∀ w ∈ Ioi a, HasDerivAt G (ℓ w) w := fun w hw =>
    (hd w hw).neg.congr_deriv (neg_neg _)
  have ht' : Tendsto G atTop (𝓝 0) := by
    have hu : Tendsto (fun w => 1/s w) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht
    simpa only [G, Function.comp_def, f_zero, neg_zero] using
      ((f_cont (le_refl 0)).tendsto.comp hu).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc' hd' hn ht', ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc' hd' hn ht']
  simp [G]

theorem f_exp_recip_deriv (w : ℝ) :
    HasDerivAt (fun z => f (1/exp z)) (-(1/(1+exp w)^2)) w := by
  refine ((f_recip_deriv (exp_pos w)).comp (h := exp) w (hasDerivAt_exp w)).congr_deriv ?_
  have hw := exp_pos w
  field_simp

theorem integral_last_rate (a : ℝ) :
    IntegrableOn (fun w => 1/(1+exp w)^2) (Ioi a) ∧
    (∫ w in Ioi a, 1/(1+exp w)^2) = f (1/exp a) :=
  integral_rate_of_deriv (s := exp) (exp_pos a) continuous_exp.continuousWithinAt
    tendsto_exp_atTop (fun w _ => f_exp_recip_deriv w) (fun _ _ => by positivity)

theorem log_add_f_div {q d : ℝ} (hq : 0 < q) (hd : 0 < d) :
    log d + f (q/d) = log (q+d) - q/(q+d) := by
  have he : 1+q/d = (q+d)/d := by field_simp; ring
  rw [f, he, log_div (by positivity) hd.ne', div_div_div_cancel_right₀ hd.ne']
  ring

theorem log_ratio_add_f_p (hP : 0 < P) (ht : 0 < t) (htT : t < T) :
    log (t/T) + f (p P T t / t) =
      log ((P+t)/(P+T)) - P * (1/(P+t) - 1/(P+T)) := by
  have hT := ht.trans htT
  rw [p_eq hP ht htT, log_div ht.ne' hT.ne', log_div (by positivity) (by positivity)]
  have he := log_add_f_div hP ht
  have he' := log_add_f_div hP hT
  rw [mul_sub, mul_one_div, mul_one_div]
  linarith only [he, he']

theorem terminal_eq {q d : ℝ} (hq : 0 < q) (hd : 0 < d) (lam : ℝ) :
    d * exp (f (q/d)+lam) = (q+d) * exp (-q/(q+d)+lam) := by
  have he : log d + (f (q/d)+lam) = log (q+d) + (-q/(q+d)+lam) := by
    rw [neg_div]
    linarith only [log_add_f_div hq hd]
  have hi := congrArg exp he
  rwa [exp_add (log d), exp_log hd, exp_add (log (q+d)), exp_log (by positivity)] at hi

/-- The factor multiplying T in the limiting projected-noise integral. -/
def gainDensity (w : ℝ) : ℝ := exp (-f (1/exp w)) / (1+exp w)^2

theorem gain_deriv (w : ℝ) :
    HasDerivAt (fun z => exp (-f (1/exp z))) (gainDensity w) w := by
  refine (f_exp_recip_deriv w).neg.exp.congr_deriv ?_
  unfold gainDensity
  simp only [Pi.neg_apply]
  ring

theorem gain_continuous : Continuous gainDensity := by
  have hc : Continuous (fun z => exp (-f (1/exp z))) :=
    continuous_iff_continuousAt.mpr fun w => (gain_deriv w).continuousAt
  exact hc.div (by fun_prop) fun w => by positivity

private theorem gain_top :
    Tendsto (fun w => exp (-f (1/exp w))) atTop (𝓝 1) := by
  have ht : Tendsto (fun w => 1/exp w) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_exp_atTop
  simpa only [Function.comp_def, f_zero, neg_zero, exp_zero] using
    ((f_cont (le_refl 0)).tendsto.comp ht).neg.rexp

private theorem gain_bot :
    Tendsto (fun w => exp (-f (1/exp w))) atBot (𝓝 0) := by
  have ht : Tendsto (fun w => 1/exp w) atBot atTop := by
    simpa only [one_div, exp_neg, Function.comp_def] using
      tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (f_atTop.comp ht))

theorem gain_interval (a b : ℝ) :
    (∫ w in a..b, gainDensity w) = exp (-f (1/exp b)) - exp (-f (1/exp a)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => gain_deriv w)
    (gain_continuous.intervalIntegrable a b)

theorem gain_exhaustion :
    Tendsto (fun r : ℝ => ∫ w in -r..r, gainDensity w) atTop (𝓝 1) := by
  simp_rw [gain_interval]
  simpa only [Function.comp_def, sub_zero] using gain_top.sub (gain_bot.comp tendsto_neg_atTop_atBot)

theorem gain_integrable : Integrable gainDensity := by
  refine integrable_of_intervalIntegral_norm_tendsto (a := fun r : ℝ => -r)
    (b := fun r => r) 1 (fun _ => gain_continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    tendsto_neg_atTop_atBot tendsto_id ?_
  have hp (w : ℝ) : ‖gainDensity w‖ = gainDensity w :=
    Real.norm_of_nonneg (by unfold gainDensity; positivity)
  simp_rw [hp]
  exact gain_exhaustion

theorem gain_integral : (∫ w, gainDensity w) = 1 := by
  rw [integral_of_hasDerivAt_of_tendsto gain_deriv gain_integrable gain_bot gain_top, sub_zero]

end Six.Sync
