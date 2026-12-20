import Six.Basic
import Six.SyncScale
import Six.SyncPath
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Limits of the synchronized noise levels

The terminal direct noise T may also vary, provided its limit is positive.
All parameters can tend to their respective limits at unrelated rates.
-/

noncomputable section

namespace Six.Sync

open Set Filter Real
open scoped Topology

/-- The nonsingular part of f(x/y) after subtracting log x - log y. -/
private def remainder (z : ℝ) : ℝ := log (1+z) - 1/(1+z)

private theorem f_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f (x/y) = log x - log y + remainder (y/x) := by
  have he : 1 + x/y = (x/y) * (1+y/x) := by field_simp; ring
  have he' : x/y / (1 + x/y) = 1/(1+y/x) := by field_simp; ring
  unfold f remainder
  rw [he', he, log_mul (by positivity) (by positivity), log_div hx.ne' hy.ne']
  ring

variable {ι : Type*} {l : Filter ι} {P T t y : ι → ℝ} {T₀ y₀ : ℝ}

private theorem remainder_zero (hy : Tendsto y l (𝓝 0)) :
    Tendsto (fun i => remainder (y i)) l (𝓝 (-1)) := by
  have hc : ContinuousAt remainder 0 := by
    unfold remainder
    fun_prop (disch := norm_num)
  simpa only [Function.comp_def, show remainder 0 = -1 from by simp [remainder]] using
    hc.tendsto.comp hy

/-- The low reference power tends to exp(1) times the terminal heat. -/
theorem p_tendsto (hP : Tendsto P l atTop) (hT : Tendsto T l (𝓝 T₀)) (hT₀ : 0 < T₀)
    (ht : Tendsto t l (𝓝[>] 0)) :
    Tendsto (fun i => p (P i) (T i) (t i)) l (𝓝 (exp 1 * T₀)) := by
  let r := fun i => p (P i) (T i) (t i)
  have ht' := ht.mono_right nhdsWithin_le_nhds
  have hp := hP.eventually (eventually_gt_atTop 0)
  have htpos : ∀ᶠ i in l, 0 < t i := ht.eventually self_mem_nhdsWithin
  have hlt : ∀ᶠ i in l, t i < T i := ht'.eventually_lt hT hT₀
  have hsmall := remainder_zero (ht'.div_atTop hP)
  have hbig := remainder_zero (hT.div_atTop hP)
  have hlog : Tendsto (fun i => log (T i) + remainder (t i/P i) - remainder (T i/P i))
      l (𝓝 (log T₀)) := by
    simpa only [add_sub_cancel_right] using ((hT.log hT₀.ne').add hsmall).sub hbig
  have hdiv : Tendsto (fun i => r i / t i) l atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have h₁ := hlog.eventually (lt_mem_nhds (show log T₀ - 1 < log T₀ by linarith))
    have h₂ := (tendsto_log_nhdsGT_zero.comp ht).eventually
      (eventually_lt_atBot (log T₀ - 1 - f (max b 0)))
    filter_upwards [hp, htpos, hlt, h₁, h₂] with i hi hi' hTi hl hu
    have hr : 0 < r i := p_pos hi hi' hTi
    refine (le_max_left b 0).trans (f_strict.le_iff_le (le_max_right b 0)
      (div_pos hr hi').le |>.mp ?_)
    change log (t i) < _ at hu
    unfold r
    rw [p_eq hi hi' hTi, f_ratio hi hi', f_ratio hi (hi'.trans hTi)]
    linarith only [hl, hu]
  have hlast : Tendsto (fun i => remainder (t i/r i)) l (𝓝 (-1)) := by
    apply remainder_zero
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hdiv
  have hlogr : Tendsto (fun i => log (r i)) l (𝓝 (log T₀ - -1)) := by
    refine (hlog.sub hlast).congr' ?_
    filter_upwards [hp, htpos, hlt] with i hi hi' hTi
    have he := p_eq hi hi' hTi
    rw [f_ratio (p_pos hi hi' hTi) hi', f_ratio hi hi', f_ratio hi (hi'.trans hTi)] at he
    unfold r
    linarith only [he]
  have hfinal := hlogr.rexp
  rw [sub_neg_eq_add, exp_add, exp_log hT₀, mul_comm] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [hp, htpos, hlt] with i hi hi' hTi using exp_log (p_pos hi hi' hTi)

/-- The normalized direct noise is small even away from compact intervals. -/
theorem h_tendsto_zero (hP : Tendsto P l atTop) (hT : Tendsto T l (𝓝 T₀)) (hT₀ : 0 < T₀)
    (hy : ∀ᶠ i in l, 0 < y i) :
    Tendsto (fun i => h (P i) (T i) (y i)) l (𝓝 0) := by
  have hp := hP.eventually (eventually_gt_atTop 0)
  have htp := hT.eventually (lt_mem_nhds hT₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hT.div_atTop hP) ?_ ?_
  · filter_upwards [hp, htp, hy] with i hi hj hk using (h_pos hi hj hk).le
  · filter_upwards [hp, htp, hy] with i hi hj hk using h_bound hi hj hk

/-- The physical direct noise has a nonzero limiting profile. -/
theorem k_tendsto (hP : Tendsto P l atTop) (hT : Tendsto T l (𝓝 T₀)) (hT₀ : 0 < T₀)
    (hy : Tendsto y l (𝓝 y₀)) (hy₀ : 0 < y₀) :
    Tendsto (fun i => P i * h (P i) (T i) (y i)) l (𝓝 (T₀ * exp (-f (1/y₀)))) := by
  have hp := hP.eventually (eventually_gt_atTop 0)
  have htp := hT.eventually (lt_mem_nhds hT₀)
  have hyp := hy.eventually (lt_mem_nhds hy₀)
  have hr := remainder_zero (h_tendsto_zero hP hT hT₀ hyp)
  have hf := (f_cont (one_div_pos.mpr hy₀).le).tendsto.comp
    (tendsto_const_nhds.div hy hy₀.ne' (a := 1))
  have hk := hT.mul (((hr.sub (remainder_zero (hT.div_atTop hP))).sub hf).rexp)
  rw [sub_self, zero_sub] at hk
  refine hk.congr' ?_
  filter_upwards [hp, htp, hyp] with i hi hj hx
  have hh := h_pos hi hj hx
  have he := h_eq hi hj hx
  rw [f_ratio one_pos hh, log_one, div_one, f_ratio hi hj] at he
  simp only [Function.comp_apply, Pi.div_apply]
  rw [show remainder (h (P i) (T i) (y i)) - remainder (T i / P i) - f (1 / y i) =
      log (P i * h (P i) (T i) (y i)) - log (T i) from by
    rw [log_mul hi.ne' hh.ne']; linarith only [he]]
  rw [exp_sub, exp_log (mul_pos hi hh), exp_log hj, mul_div_cancel₀ _ hj.ne']

section Error

variable {P T a x b v : ℝ}

private theorem density_error (hP : 0 < P) (hT : 0 < T) (hx : 0 < x) :
    0 ≤ x/(1+x)^2 - density P T x ∧
    x/(1+x)^2 - density P T x ≤ 2*(T/P)/(1+x)^2 := by
  have hh := h_pos hP hT hx
  have h₁ := h_lt hP hT hx
  have h₂ := h_bound hP hT hx
  have he : x/(1+x)^2 - density P T x =
      (h P T x * (2*x - h P T x)) / (x*(1+x)^2) := by
    unfold density
    field_simp
    ring
  rw [he]
  refine ⟨div_nonneg (mul_nonneg hh.le (by linarith)) (by positivity), ?_⟩
  rw [← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hx).mpr (by
    nlinarith only [sq_nonneg (h P T x), mul_le_mul_of_nonneg_right h₂ hx.le])) (by positivity)

private theorem monotone_difference {F dF : ℝ → ℝ}
    (hd : ∀ x, 0 < x → HasDerivAt F (dF x) x)
    (hp : ∀ x, 0 < x → 0 ≤ dF x) :
    MonotoneOn F (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(hd x (interior_subset hx)).deriv]
  exact hp x (interior_subset hx)

/-- Uniform error in the integral defining the synchronized parameter.
The difference of the two integrands is bounded by 2(T/P)/(1+y)²,
whose integral on the entire positive half-line is 2T/P. -/
theorem integral_error (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hx : a ≤ x) :
    0 ≤ f x - f a - integral P T a x ∧
      f x - f a - integral P T a x ≤ 2*(T/P) := by
  let c := 2 * (T/P)
  let F := fun y => f y - integral P T a y
  let g := fun y => y/(1+y)^2 - density P T y
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt F (g y) y :=
    (f_deriv hy).sub (integral_deriv hP hT ha hy)
  have hc : MonotoneOn F (Ioi 0) :=
    monotone_difference hd (fun _ hy => (density_error hP hT hy).1)
  have hd' (y : ℝ) (hy : 0 < y) :
      HasDerivAt (fun z => -(c/(1+z)) - F z) (c/(1+y)^2 - g y) y := by
    refine HasDerivAt.sub ?_ (hd y hy)
    refine (((hasDerivAt_const y c).fun_div ((hasDerivAt_id' y).const_add 1)
      (by positivity)).neg).congr_deriv ?_
    ring
  have hc' := monotone_difference hd' (fun y hy => sub_nonneg.mpr (density_error hP hT hy).2)
  have hx' := ha.trans_le hx
  have hlow := hc ha hx' hx
  have hhigh := hc' ha hx' hx
  simp only [F, integral_start] at hlow hhigh
  have hpos : 0 < c := by unfold c; positivity
  have hcap : c/(1+a) ≤ c := div_le_self hpos.le (by linarith only [ha])
  change 0 ≤ _ ∧ _ ≤ c
  constructor
  · linarith only [hlow]
  · linarith only [hhigh, hcap, show 0 < c/(1+x) by positivity]

theorem clock_error (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hv : b ≤ v) :
    f v - f b + f a ≤ f (s P T a b v) ∧
      f (s P T a b v) ≤ f v - f b + f a + 2*(T/P) := by
  have he := integral_error hP hT ha (s_ge hP hT ha hb hv)
  rw [s_eq hP hT ha hb hv] at he
  constructor <;> linarith only [he.1, he.2]

end Error

variable {a b v : ι → ℝ} {v₀ : ℝ}

/-- The synchronized endpoint converges along any converging sequence of
positive arguments, even if the two initial noise levels vanish at
different rates. -/
theorem s_tendsto (hP : Tendsto P l atTop) (hT : Tendsto T l (𝓝 T₀)) (hT₀ : 0 < T₀)
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝[>] 0))
    (hv : Tendsto v l (𝓝 v₀)) (hv₀ : 0 < v₀) :
    Tendsto (fun i => s (P i) (T i) (a i) (b i) (v i)) l (𝓝 v₀) := by
  let S := fun i => s (P i) (T i) (a i) (b i) (v i)
  have ha' := ha.mono_right nhdsWithin_le_nhds
  have hb' := hb.mono_right nhdsWithin_le_nhds
  have hp := hP.eventually (eventually_gt_atTop 0)
  have htp := hT.eventually (lt_mem_nhds hT₀)
  have hap : ∀ᶠ i in l, 0 < a i := ha.eventually self_mem_nhdsWithin
  have hbp : ∀ᶠ i in l, 0 < b i := hb.eventually self_mem_nhdsWithin
  have hvb : ∀ᶠ i in l, b i < v i := hb'.eventually_lt hv hv₀
  have he : ∀ᶠ i in l,
      f (v i) - f (b i) + f (a i) ≤ f (S i) ∧
        f (S i) ≤ f (v i) - f (b i) + f (a i) + 2*(T i/P i) := by
    filter_upwards [hp, htp, hap, hbp, hvb] with i hi hj hk hm hn
    exact clock_error hi hj hk hm hn.le
  have hf := (f_cont (le_refl 0)).tendsto
  have hlow := (((f_cont hv₀.le).tendsto.comp hv).sub (hf.comp hb')).add (hf.comp ha')
  rw [sub_add_cancel] at hlow
  have hhigh := hlow.add ((hT.div_atTop hP).const_mul 2)
  rw [mul_zero, add_zero] at hhigh
  have hs : Tendsto (fun i => f (S i)) l (𝓝 (f v₀)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh (he.mono fun _ h => h.1)
      (he.mono fun _ h => h.2)
  have hg := (invF_cont (f_pos hv₀)).tendsto.comp hs
  rw [invF_f hv₀] at hg
  refine hg.congr' ?_
  filter_upwards [hp, htp, hap, hbp, hvb] with i hi hj hk hm hn
  exact invF_f (s_pos hi hj hk hm hn.le)

/-- The two logarithmic rates of increase agree in the limit. -/
theorem speed_tendsto (hP : Tendsto P l atTop) (hT : Tendsto T l (𝓝 T₀)) (hT₀ : 0 < T₀)
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝[>] 0))
    (hv : Tendsto v l (𝓝 v₀)) (hv₀ : 0 < v₀) :
    Tendsto (fun i => speed (P i) (T i) (a i) (b i) (v i)) l (𝓝 1) := by
  have hs := s_tendsto hP hT hT₀ ha hb hv hv₀
  have hh := h_tendsto_zero hP hT hT₀ (hs.eventually (lt_mem_nhds hv₀))
  have hnum := (hv.pow 2).mul ((hs.const_add 1).pow 2)
  have hden := ((hv.const_add 1).pow 2).mul ((hs.sub hh).pow 2)
  have hr := hnum.div hden (by rw [sub_zero]; positivity)
  rw [sub_zero, mul_comm (v₀^2), div_self (by positivity)] at hr
  exact hr

/-- The parameter a = t/p approaches zero from above. -/
theorem start_tendsto (hP : Tendsto P l atTop) (hT : Tendsto T l (𝓝 T₀)) (hT₀ : 0 < T₀)
    (ht : Tendsto t l (𝓝[>] 0)) :
    Tendsto (fun i => t i / p (P i) (T i) (t i)) l (𝓝[>] 0) := by
  have hr := p_tendsto hP hT hT₀ ht
  have hpos : 0 < exp 1 * T₀ := mul_pos (exp_pos _) hT₀
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hl := (ht.mono_right nhdsWithin_le_nhds).div hr hpos.ne'
    rw [zero_div] at hl
    exact hl
  · filter_upwards [ht.eventually self_mem_nhdsWithin, hr.eventually (lt_mem_nhds hpos)]
      with i hi hj using div_pos hi hj

/-- All three limits hold uniformly on every compact set of strictly
positive noise levels. -/
theorem limits_uniform {K : Set ℝ} (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (hP : Tendsto P l atTop) (hT : Tendsto T l (𝓝 T₀)) (hT₀ : 0 < T₀)
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝[>] 0)) :
    TendstoUniformlyOn (fun i z => s (P i) (T i) (a i) (b i) z) id l K ∧
    TendstoUniformlyOn (fun i z => speed (P i) (T i) (a i) (b i) z) (fun _ => 1) l K ∧
    TendstoUniformlyOn
      (fun i z => P i * h (P i) (T i) (s (P i) (T i) (a i) (b i) z))
      (fun z => T₀ * exp (-f (1/z))) l K := by
  simp only [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
    tendstoLocallyUniformlyOn_iff_forall_tendsto, ← forall_and]
  intro z hz
  have hz' : 0 < z := hpos hz
  have hi : Tendsto (@Prod.fst ι ℝ) (l ×ˢ 𝓝[K] z) l := tendsto_fst
  have hv : Tendsto (@Prod.snd ι ℝ) (l ×ˢ 𝓝[K] z) (𝓝 z) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hs := s_tendsto (hP.comp hi) (hT.comp hi) hT₀ (ha.comp hi) (hb.comp hi) hv hz'
  have hu := speed_tendsto (hP.comp hi) (hT.comp hi) hT₀ (ha.comp hi) (hb.comp hi) hv hz'
  have hk := k_tendsto (hP.comp hi) (hT.comp hi) hT₀ hs hz'
  have hf := (f_cont (one_div_pos.mpr hz').le).tendsto.comp
    (tendsto_const_nhds.div hv hz'.ne' (a := 1))
  have hg := hf.neg.rexp.const_mul T₀
  refine ⟨?_, ?_, ?_⟩
  · exact (tendsto_right_nhds_uniformity.comp hv).uniformity_trans
      (tendsto_left_nhds_uniformity.comp hs)
  · exact tendsto_left_nhds_uniformity.comp hu
  · exact (tendsto_right_nhds_uniformity.comp hg).uniformity_trans
      (tendsto_left_nhds_uniformity.comp hk)

/-- In particular the actual initial levels are a = t/p and b = d/q.
No common rate of approach to zero is required. -/
theorem path_limits {K : Set ℝ} (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    {d q : ι → ℝ} {q₀ : ℝ} (hP : Tendsto P l atTop) (hT : Tendsto T l (𝓝 T₀))
    (hT₀ : 0 < T₀) (ht : Tendsto t l (𝓝[>] 0)) (hd : Tendsto d l (𝓝[>] 0))
    (hq : Tendsto q l (𝓝 q₀)) (hq₀ : 0 < q₀) :
    let a := fun i => t i / p (P i) (T i) (t i)
    let b := fun i => d i / q i
    TendstoUniformlyOn (fun i z => s (P i) (T i) (a i) (b i) z) id l K ∧
    TendstoUniformlyOn (fun i z => speed (P i) (T i) (a i) (b i) z) (fun _ => 1) l K ∧
    TendstoUniformlyOn
      (fun i z => P i * h (P i) (T i) (s (P i) (T i) (a i) (b i) z))
      (fun z => T₀ * exp (-f (1/z))) l K := by
  intro a b
  refine limits_uniform hK hpos hP hT hT₀ (start_tendsto hP hT hT₀ ht) ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hl := (hd.mono_right nhdsWithin_le_nhds).div hq hq₀.ne'
    rw [zero_div] at hl
    exact hl
  · filter_upwards [hd.eventually self_mem_nhdsWithin, hq.eventually (lt_mem_nhds hq₀)]
      with i hi hj using div_pos hi hj

section IntegratedGain

variable {P T a b w u v : ℝ}

/-- The coefficient of the logarithmic Sobolev gain on the low block. -/
def pathGain (P T a b w : ℝ) : ℝ :=
  rate P T a b (exp w) * (P * h P T (s P T a b (exp w)))

/-- An exact primitive even at finite reference power. -/
def gainPrimitive (P T a b w : ℝ) : ℝ :=
  P * h P T (s P T a b (exp w)) / (1 + h P T (s P T a b (exp w)))

theorem pathGain_deriv (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hw : b < exp w) :
    HasDerivAt (gainPrimitive P T a b) (pathGain P T a b w) w := by
  have hs := s_pos hP hT ha hb hw.le
  have hh := h_pos hP hT hs
  have hd := (h_deriv hP hT hs).comp (h := fun z => s P T a b (exp z)) w
    (s_log_deriv hP hT ha hb hw)
  refine ((hd.const_mul P).fun_div (hd.const_add 1)
    (by simp only [Function.comp_apply]; positivity)).congr_deriv ?_
  simp only [Function.comp_apply, pathGain, rate]
  field_simp
  ring

theorem pathGain_interval (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hu : b < exp u) (hv : b < exp v) :
    (∫ w in u..v, pathGain P T a b w) = gainPrimitive P T a b v - gainPrimitive P T a b u := by
  have hw (w : ℝ) (hw : w ∈ uIcc u v) : b < exp w := by
    have hc : log b < min u v := lt_min ((log_lt_iff_lt_exp hb).mpr hu)
      ((log_lt_iff_lt_exp hb).mpr hv)
    exact (log_lt_iff_lt_exp hb).mp (hc.trans_le hw.1)
  have he : MapsTo exp (uIcc u v) (Ici b) := fun w hx => (hw w hx).le
  have hc : ContinuousOn (pathGain P T a b) (uIcc u v) := by
    have hh := (h_cont hP hT).comp (s_cont hP hT ha hb)
      (fun _ hx => s_pos hP hT ha hb hx)
    exact ((rate_cont hP hT ha hb).comp continuous_exp.continuousOn he).mul
      (continuousOn_const.mul (hh.comp continuous_exp.continuousOn he))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w hx => pathGain_deriv hP hT ha hb (hw w hx)) hc.intervalIntegrable

end IntegratedGain

theorem gainPrimitive_tendsto (hP : Tendsto P l atTop) (hT : Tendsto T l (𝓝 T₀))
    (hT₀ : 0 < T₀) (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝[>] 0)) (w : ℝ) :
    Tendsto (fun i => gainPrimitive (P i) (T i) (a i) (b i) w) l
      (𝓝 (T₀ * exp (-f (1/exp w)))) := by
  have hs := s_tendsto hP hT hT₀ ha hb tendsto_const_nhds (exp_pos w)
  have hh := h_tendsto_zero hP hT hT₀ (hs.eventually (lt_mem_nhds (exp_pos w)))
  have he := (k_tendsto hP hT hT₀ hs (exp_pos w)).div (hh.const_add 1) (by norm_num)
  rw [add_zero, div_one] at he
  exact he

/-- On each fixed interval of logarithmic noise the gain converges to
the integral of the limiting density times the terminal heat. -/
theorem pathGain_tendsto (hP : Tendsto P l atTop) (hT : Tendsto T l (𝓝 T₀))
    (hT₀ : 0 < T₀) (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝[>] 0)) (u v : ℝ) :
    Tendsto (fun i => ∫ w in u..v, pathGain (P i) (T i) (a i) (b i) w) l
      (𝓝 (T₀ * ∫ w in u..v, gainDensity w)) := by
  rw [gain_interval, mul_sub]
  refine ((gainPrimitive_tendsto hP hT hT₀ ha hb v).sub
    (gainPrimitive_tendsto hP hT hT₀ ha hb u)).congr' ?_
  have hsmall := hb.mono_right nhdsWithin_le_nhds
  filter_upwards [hP.eventually (eventually_gt_atTop 0), hT.eventually (lt_mem_nhds hT₀),
    ha.eventually self_mem_nhdsWithin, hb.eventually self_mem_nhdsWithin,
    hsmall.eventually (gt_mem_nhds (exp_pos u)), hsmall.eventually (gt_mem_nhds (exp_pos v))]
    with i hi hj hk hm hn ho using (pathGain_interval hi hj hk hm hn ho).symm

/-- A radius chosen before the path parameters suffices to keep any
fixed fraction below one of the projected gain. The two noise levels
may approach zero with no relation between them. -/
theorem gain_window {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (r₀ : ℝ) :
    ∃ r : ℝ, r₀ < r ∧ 0 < r ∧
      ∀ {P T a b : ι → ℝ} {T₀ : ℝ}, Tendsto P l atTop → Tendsto T l (𝓝 T₀) →
        1 - ε/2 < T₀ → Tendsto a l (𝓝[>] 0) → Tendsto b l (𝓝[>] 0) →
        ∀ᶠ i in l, 1-ε < ∫ w in -r..r, pathGain (P i) (T i) (a i) (b i) w := by
  have hmass := gain_exhaustion.eventually (lt_mem_nhds (show 1-ε/2 < 1 by linarith))
  obtain ⟨r, hr, hr', hrm⟩ := ((eventually_gt_atTop r₀).and
    ((eventually_gt_atTop 0).and hmass)).exists
  refine ⟨r, hr, hr', ?_⟩
  intro P T a b T₀ hP hT hlo ha hb
  have ht : 0 < 1-ε/2 := by linarith
  have hprod := mul_lt_mul_of_pos_left hrm (ht.trans hlo)
  have hbound : 1-ε < T₀ * (∫ w in -r..r, gainDensity w) := by
    refine lt_trans ?_ hprod
    nlinarith only [mul_lt_mul_of_pos_right hlo ht, sq_nonneg ε]
  exact (pathGain_tendsto hP hT (ht.trans hlo) ha hb (-r) r).eventually (lt_mem_nhds hbound)

end Six.Sync
