import Six.SyncScale
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Synchronizing a finite-reference block with the last block.
The two starting levels are a = t/p and b = d/q. The upper endpoint
s is chosen by equating the integrals of the posterior cross term. -/

noncomputable section
namespace Six.Sync

open Set Filter
open scoped Topology Interval

variable {P T a b v x : ℝ}

def density (P T y : ℝ) : ℝ := (y - h P T y)^2 / (y * (1+y)^2)

def integral (P T a x : ℝ) : ℝ := ∫ y in a..x, density P T y

def s (P T a b v : ℝ) : ℝ :=
  Classical.epsilon (fun x => a ≤ x ∧ integral P T a x = f v - f b)

def speed (P T a b v : ℝ) : ℝ :=
  let x := s P T a b v
  v^2 * (1+x)^2 / ((1+v)^2 * (x-h P T x)^2)

theorem density_pos (hP : 0 < P) (hT : 0 < T) (hx : 0 < x) :
    0 < density P T x := by
  have hh := sub_pos.mpr (h_lt hP hT hx)
  unfold density
  positivity

theorem density_cont (hP : 0 < P) (hT : 0 < T) :
    ContinuousOn (density P T) (Ioi 0) := by
  unfold density
  refine ((continuousOn_id.sub (h_cont hP hT)).pow 2).div (by fun_prop) ?_
  intro x hx
  change x * (1+x)^2 ≠ 0
  have : 0 < x := hx
  positivity

theorem integral_deriv (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (integral P T a) (density P T x) x := by
  have hc := density_cont hP hT
  have hu : [[a,x]] ⊆ Ioi 0 := fun _ hy => (lt_min ha hx).trans_le hy.1
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono hu).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hc.continuousAt (Ioi_mem_nhds hx))

theorem integral_cont (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) :
    ContinuousOn (integral P T a) (Ioi 0) :=
  fun _ hx => (integral_deriv hP hT ha hx).continuousAt.continuousWithinAt

theorem integral_strictMono (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) :
    StrictMonoOn (integral P T a) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (integral_cont hP hT ha)
  intro x hx
  have hx' : 0 < x := interior_subset hx
  rw [(integral_deriv hP hT ha hx').deriv]
  exact density_pos hP hT hx'

theorem integral_start (P T a : ℝ) : integral P T a a = 0 := by
  simp [integral]

/-- Beyond twice the maximum normalized direct noise, the density
is at least one quarter of the derivative of f. -/
theorem density_lower (hP : 0 < P) (hT : 0 < T) (hx : 2 * (T/P) ≤ x) :
    x / (1+x)^2 / 4 ≤ density P T x := by
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hh : x/2 ≤ x - h P T x := by linarith only [hx, h_bound hP hT hx']
  have hp := pow_le_pow_left₀ (by positivity) hh 2
  unfold density
  field_simp
  nlinarith only [hp]

theorem integral_atTop (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) :
    Tendsto (integral P T a) atTop atTop := by
  let c := 2 * (T/P)
  have hc : 0 < c := by unfold c; positivity
  let F := fun y => integral P T a y - f y / 4
  have hd (y : ℝ) (hy : c ≤ y) :
      HasDerivAt F (density P T y - y / (1+y)^2 / 4) y :=
    (integral_deriv hP hT ha (hc.trans_le hy)).sub
      ((f_deriv (hc.trans_le hy)).div_const 4)
  have hm : MonotoneOn F (Ici c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy' : c ≤ y := interior_subset hy
    rw [(hd y hy').deriv]
    exact sub_nonneg.mpr (density_lower hP hT hy')
  refine tendsto_atTop.2 fun z => ?_
  filter_upwards [eventually_ge_atTop c,
    f_atTop.eventually (eventually_ge_atTop (4 * (z - F c)))] with y hy hf
  have hh := hm (mem_Ici.mpr (le_refl c)) hy hy
  unfold F at hh hf
  linarith only [hf, hh]

private theorem s_spec (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hv : b ≤ v) :
    a ≤ s P T a b v ∧ integral P T a (s P T a b v) = f v - f b := by
  refine Classical.epsilon_spec (p := fun x => a ≤ x ∧ integral P T a x = f v - f b) ?_
  have hc := (integral_cont hP hT ha).mono (Ici_subset_Ioi.mpr ha)
  have hy : integral P T a a ≤ f v - f b := by
    rw [integral_start]
    exact sub_nonneg.mpr (f_strictMono.monotoneOn hb (hb.trans_le hv) hv)
  exact intermediate_value_Ici hc (integral_atTop hP hT ha) hy

theorem s_ge (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hv : b ≤ v) :
    a ≤ s P T a b v :=
  (s_spec hP hT ha hb hv).1

theorem s_eq (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hv : b ≤ v) :
    integral P T a (s P T a b v) = f v - f b :=
  (s_spec hP hT ha hb hv).2

theorem s_pos (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hv : b ≤ v) :
    0 < s P T a b v :=
  ha.trans_le (s_ge hP hT ha hb hv)

theorem s_unique (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hv : b ≤ v) (hx : 0 < x) (he : integral P T a x = f v - f b) :
    s P T a b v = x :=
  (integral_strictMono hP hT ha).injOn (s_pos hP hT ha hb hv) hx
    ((s_eq hP hT ha hb hv).trans he.symm)

theorem s_start (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) :
    s P T a b b = a :=
  s_unique hP hT ha hb le_rfl ha (by rw [integral_start, sub_self])

theorem s_strictMono (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (s P T a b) (Ici b) := by
  intro u hu v hv huv
  apply ((integral_strictMono hP hT ha).lt_iff_lt (s_pos hP hT ha hb hu)
    (s_pos hP hT ha hb hv)).mp
  change integral P T a (s P T a b u) < integral P T a (s P T a b v)
  rw [s_eq hP hT ha hb hu, s_eq hP hT ha hb hv]
  exact sub_lt_sub_right (f_strictMono (hb.trans_le hu) (hb.trans_le hv) huv) _

theorem s_image (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) :
    s P T a b '' Ici b = Ici a := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact s_ge hP hT ha hb hv
  intro x hx
  have hx' : 0 < x := ha.trans_le hx
  have hi := (integral_strictMono hP hT ha).monotoneOn ha hx' hx
  rw [integral_start] at hi
  have hpos := add_pos_of_nonneg_of_pos hi (f_pos hb)
  let y := integral P T a x + f b
  have hv : b ≤ invF y :=
    (f_strictMono.le_iff_le hb (invF_pos hpos)).mp (by
      change f b ≤ f (invF (integral P T a x + f b))
      rw [f_invF hpos]; exact le_add_of_nonneg_left hi)
  refine ⟨invF y, hv, s_unique hP hT ha hb hv hx' ?_⟩
  unfold y
  rw [f_invF hpos, add_sub_cancel_right]

theorem s_atTop (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (s P T a b) atTop atTop := by
  refine tendsto_atTop.2 fun z => ?_
  have hi : max a z ∈ s P T a b '' Ici b := by
    rw [s_image hP hT ha hb]
    exact mem_Ici.mpr (le_max_left a z)
  obtain ⟨u, hu, he⟩ := hi
  filter_upwards [eventually_ge_atTop u] with v hv
  have h := (s_strictMono hP hT ha hb).monotoneOn hu (le_trans hu hv) hv
  rw [he] at h
  exact (le_max_right a z).trans h

theorem s_continuousAt (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hv : b < v) : ContinuousAt (s P T a b) v := by
  have hm := s_strictMono hP hT ha hb
  have hlt : a < s P T a b v := by
    exact (s_start hP hT ha hb).symm.trans_lt (hm (mem_Ici.mpr le_rfl) hv.le hv)
  apply hm.continuousAt_of_image_mem_nhds (Ici_mem_nhds hv)
  rw [s_image hP hT ha hb]
  exact Ici_mem_nhds hlt

theorem s_cont (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (s P T a b) (Ici b) := by
  intro v hv
  rcases (mem_Ici.mp hv).eq_or_lt with rfl | hv'
  · refine (s_strictMono hP hT ha hb).continuousWithinAt_right_of_image_mem_nhdsWithin
      self_mem_nhdsWithin ?_
    rw [s_image hP hT ha hb, s_start hP hT ha hb]
    exact self_mem_nhdsWithin
  · exact (s_continuousAt hP hT ha hb hv').continuousWithinAt

/-- Differentiate the equality of the two cross-term coefficients. -/
theorem s_deriv (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hv : b < v) :
    HasDerivAt (s P T a b) ((v / (1+v)^2) / density P T (s P T a b v)) v := by
  have hx := s_pos hP hT ha hb hv.le
  refine HasDerivAt.of_comp_left (s_continuousAt hP hT ha hb hv)
    (integral_deriv hP hT ha hx) ((f_deriv (hb.trans hv)).sub_const (f b))
    (density_pos hP hT hx).ne' ?_
  filter_upwards [Ioi_mem_nhds hv] with y hy using s_eq hP hT ha hb (mem_Ioi.mp hy).le

def rate (P T a b v : ℝ) : ℝ := speed P T a b v / (1 + s P T a b v)^2

theorem speed_pos (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hv : b ≤ v) : 0 < speed P T a b v := by
  have ht := hb.trans_le hv
  have hx := s_pos hP hT ha hb hv
  have hdiff := sub_pos.mpr (h_lt hP hT hx)
  unfold speed
  dsimp only
  positivity

theorem rate_pos (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hv : b ≤ v) : 0 < rate P T a b v := by
  have hx := s_pos hP hT ha hb hv
  exact div_pos (speed_pos hP hT ha hb hv) (by positivity)

/-- Each finite-reference block has the same posterior coefficient
as the infinite-reference block, for all v including the initial value. -/
theorem speed_matching (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hv : b ≤ v) :
    rate P T a b v * (s P T a b v - h P T (s P T a b v))^2 = v^2 / (1+v)^2 := by
  have ht := hb.trans_le hv
  have hx := s_pos hP hT ha hb hv
  have hdiff := sub_pos.mpr (h_lt hP hT hx)
  simp only [rate, speed]
  field_simp

open Real

variable {w t : ℝ}

theorem s_log_deriv (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hw : b < exp w) :
    HasDerivAt (fun z => s P T a b (exp z))
      (speed P T a b (exp w) * s P T a b (exp w)) w := by
  refine ((s_deriv hP hT ha hb hw).comp (h := exp) w (hasDerivAt_exp w)).congr_deriv ?_
  have hx := s_pos hP hT ha hb hw.le
  have hdiff := sub_pos.mpr (h_lt hP hT hx)
  simp only [density, speed]
  field_simp

theorem k_log_deriv (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hw : b < exp w) :
    HasDerivAt (fun z => log (P*h P T (s P T a b (exp z))))
      (rate P T a b (exp w) * (1+h P T (s P T a b (exp w)))^2) w :=
  h_log_deriv (s := fun z => s P T a b (exp z)) (ν := speed P T a b (exp w)) hP hT
    (s_pos hP hT ha hb hw.le) (s_log_deriv hP hT ha hb hw)

theorem f_s_deriv (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hw : b < exp w) :
    HasDerivAt (fun z => f (1/s P T a b (exp z))) (-(rate P T a b (exp w))) w := by
  have hx := s_pos hP hT ha hb hw.le
  refine ((f_recip_deriv hx).comp (h := fun z => s P T a b (exp z)) w
    (s_log_deriv hP hT ha hb hw)).congr_deriv ?_
  unfold rate
  field_simp

theorem k_initial_path (hP : 0 < P) (ht : 0 < t) (htT : t < T) (hb : 0 < b) :
    P * h P T (s P T (t / p P T t) b b) = t := by
  rw [s_start hP (ht.trans htT) (div_pos ht (p_pos hP ht htT)) hb, k_initial hP ht htT]

theorem k_endpoint (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun v => P * h P T (s P T a b v)) atTop (𝓝 T) := by
  have hh := ((h_tendsto_atTop hP hT).comp (s_atTop hP hT ha hb)).const_mul P
  rw [mul_div_cancel₀ _ hP.ne'] at hh
  exact hh

theorem log_s_deriv (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hw : b < exp w) :
    HasDerivAt (fun z => log (s P T a b (exp z))) (speed P T a b (exp w)) w := by
  have hx := s_pos hP hT ha hb hw.le
  exact ((s_log_deriv hP hT ha hb hw).log hx.ne').congr_deriv
    (mul_div_cancel_right₀ _ hx.ne')

theorem speed_cont (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (speed P T a b) (Ici b) := by
  have hs := s_cont hP hT ha hb
  have hh := (h_cont hP hT).comp hs (fun _ hv => s_pos hP hT ha hb hv)
  unfold speed
  refine (continuousOn_id.pow 2 |>.mul ((continuousOn_const.add hs).pow 2)).div
    (((continuousOn_const.add continuousOn_id).pow 2).mul ((hs.sub hh).pow 2)) ?_
  intro v hv
  have hv' := hb.trans_le hv
  have hd := sub_pos.mpr (h_lt hP hT (s_pos hP hT ha hb hv))
  change (1+v)^2 * (s P T a b v - h P T (s P T a b v))^2 ≠ 0
  positivity

theorem rate_cont (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (rate P T a b) (Ici b) := by
  refine (speed_cont hP hT ha hb).div ((continuousOn_const.add
    (s_cont hP hT ha hb)).pow 2) ?_
  intro v hv
  change (1 + s P T a b v)^2 ≠ 0
  have hx := s_pos hP hT ha hb hv
  positivity

theorem integral_rate (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) :
    MeasureTheory.IntegrableOn (fun w => rate P T a b (exp w)) (Ioi (log b)) ∧
    (∫ w in Ioi (log b), rate P T a b (exp w)) = f (1/a) := by
  have hc : ContinuousOn (fun w => s P T a b (exp w)) (Ici (log b)) :=
    (s_cont hP hT ha hb).comp continuous_exp.continuousOn
      (fun _ hw => (log_le_iff_le_exp hb).mp hw)
  have he : s P T a b (exp (log b)) = a := by rw [exp_log hb, s_start hP hT ha hb]
  have hi := integral_rate_of_deriv (a := log b) (s := fun w => s P T a b (exp w))
    (ℓ := fun w => rate P T a b (exp w))
    (he.symm ▸ ha) (hc (log b) (mem_Ici.mpr le_rfl))
    ((s_atTop hP hT ha hb).comp tendsto_exp_atTop)
    (fun _ hw => f_s_deriv hP hT ha hb ((log_lt_iff_lt_exp hb).mp hw))
    (fun _ hw => (rate_pos hP hT ha hb ((log_lt_iff_lt_exp hb).mp hw).le).le)
  rw [he] at hi
  exact hi

theorem integral_rate_start (hP : 0 < P) (ht : 0 < t) (htT : t < T) (hb : 0 < b) :
    (∫ w in Ioi (log b), rate P T (t / p P T t) b (exp w)) = f (p P T t / t) := by
  rw [(integral_rate hP (ht.trans htT) (div_pos ht (p_pos hP ht htT)) hb).2,
    one_div_div]

end Six.Sync
