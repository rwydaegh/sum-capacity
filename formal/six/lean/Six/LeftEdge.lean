import Six.Near
import Six.Curve
import Six.Shared

/-! Continuation of the stationary shared phase to the left of the
mixture. The single-sender phase fixes both prices at zero common power.
At zero gain the derivative of the price difference is -1/e, which
controls the full shrinking time-division interval. -/
noncomputable section

namespace Six.LeftEdge

open Real Filter Set
open scoped Topology

variable {g v : ℝ} {z r : Params → ℝ}

theorem WS_eq_solo (hg : 0 ≤ g) (hv : 0 < v) (α h : ℝ) :
    WS g α h v 0 = solo g α v := by
  simp [WS, Zs, JS_zero hg hv, solo]

def param (u : Plane) : Params := (u.1, 1/(u.2+u.1^2), (u.2+u.1)/K u.1 u.2)

def gap (z r : Params → ℝ) (u : Plane) :=
  solo u.1 (param u).2.1 u.2 -
    WA u.1 (param u).2.1 (param u).2.2 (z (param u)) (r (param u))

private theorem one_mem : (1:ℝ) ∈ spanH := ⟨le_rfl, by linarith [exp_one_gt_two]⟩

private theorem param_zero (hv : v ≠ 0) : param (0,v) = (0,v⁻¹,1) := by
  simp [param, K, div_self hv]

theorem param_base : param (0,exp 1) = priceBase 1 := param_zero (exp_ne_zero _)

theorem param_smooth : ContDiffAt ℝ 1 param (0,exp 1) := by
  unfold param K
  fun_prop (disch := simp [exp_ne_zero])

theorem param_limit : Tendsto param (𝓝 (0,exp 1)) (𝓝 (priceBase 1)) :=
  param_base ▸ param_smooth.continuousAt.tendsto

theorem initial (A : Shared z r) :
    z (param (0,exp 1)) = exp 1 ∧ r (param (0,exp 1)) = 1/(exp 1-1) := by
  obtain ⟨hz, hr⟩ := (A.initial 1 one_mem).self_of_nhds
  rw [param_base, priceBase, hz, hr, one_div, inv_inv]
  refine ⟨rfl, ?_⟩
  have he : 0 < exp 1 - 1 := by linarith [exp_one_gt_two]
  have hi := sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_exp_iff.mpr zero_lt_one))
  field_simp
  ring

private theorem gap_zero (A : Shared z r) :
    (fun v => gap z r (0,v)) =ᶠ[𝓝 (exp 1)] (fun v => 1-log v) := by
  have hi : ContinuousAt (fun v : ℝ => (v⁻¹,(1:ℝ))) (exp 1) :=
    (continuousAt_id.inv₀ (exp_ne_zero _)).prodMk continuousAt_const
  filter_upwards [hi.eventually (A.initial 1 one_mem), eventually_ne_nhds (exp_ne_zero 1)]
    with v hv hne
  have hz : z (param (0,v)) = v := by
    rw [param_zero hne, hv.1]
    simp
  rw [gap, hz]
  simp only [solo, WA, Z, param_zero hne, zero_pow (by decide : 2 ≠ 0),
    add_zero, zero_mul, div_one, inv_mul_cancel₀ hne]
  rw [mul_assoc, inv_mul_cancel₀ hne]
  ring

private theorem gap_smooth (A : Shared z r) : ContDiffAt ℝ 1 (gap z r) (0,exp 1) := by
  obtain ⟨cz,cr,_,_⟩ := (param_limit.eventually (A.regular 1 one_mem)).self_of_nhds
  have hz := cz.comp (0,exp 1) param_smooth
  have hr := cr.comp (0,exp 1) param_smooth
  have hp := param_smooth
  have hi := (initial A).1
  have hj := (initial A).2
  have he := exp_pos 1
  have hu : 0 < exp 1-1 := by linarith [exp_one_gt_two]
  unfold gap solo WA JA K Z
  fun_prop (disch := simp [hi, hj, he.ne'] <;> positivity)


private theorem slice {f : Plane → ℝ} {a : Plane} (hf : ContDiffAt ℝ 1 f a) :
    HasDerivAt (fun v => f (a.1,v)) (fderiv ℝ f a (0,1)) a.2 :=
  hf.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq a.2
    ((hasDerivAt_const _ a.1).prodMk (hasDerivAt_id' a.2)) rfl

theorem derivative (A : Shared z r) :
    Tendsto (fun u : Plane => deriv (fun v => gap z r (u.1,v)) u.2)
      (𝓝 (0,exp 1)) (𝓝 (-(exp 1)⁻¹)) := by
  have hf := gap_smooth A
  have hd : HasDerivAt (fun v => gap z r (0,v)) (-(exp 1)⁻¹) (exp 1) :=
    ((Real.hasDerivAt_log (exp_ne_zero _)).const_sub 1).congr_of_eventuallyEq (gap_zero A)
  have hc : ContinuousAt (fun u => fderiv ℝ (gap z r) u (0,1)) (0,exp 1) :=
    (hf.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  rw [← (slice hf).unique hd]
  exact hc.tendsto.congr' ((hf.eventually (by simp)).mono fun u hu => (slice hu).deriv.symm)

theorem stationary (A : Shared z r) :
    ∀ᶠ u in 𝓝 ((0,exp 1) : Plane), 0 ≤ u.1 →
      Stationary u.1 (param u).2.1 (param u).2.2 (z (param u)) (r (param u)) u.2 0 := by
  have hp : ∀ᶠ u in 𝓝 ((0,exp 1) : Plane), 0 < u.2 :=
    continuousAt_const.eventually_lt continuousAt_snd (exp_pos _)
  have hm : ∀ᶠ u in 𝓝 ((0,exp 1) : Plane), u.1 < 1 :=
    continuousAt_fst.eventually_lt continuousAt_const zero_lt_one
  filter_upwards [param_limit.eventually (A.regular 1 one_mem), hp, hm] with u hu hv hg
  intro h
  obtain ⟨hs,ht⟩ := (left_stationarity_iff (α := (param u).2.1) (h := (param u).2.2)
    h hg hv).mpr ⟨rfl,rfl⟩
  exact ⟨hu.2.2.1,hu.2.2.2,hs,ht⟩


theorem limits (A : Shared z r) :
    Tendsto (fun u => z (param u)) (𝓝 (0,exp 1)) (𝓝 (exp 1)) ∧
    Tendsto (fun u => r (param u)) (𝓝 (0,exp 1)) (𝓝 (1/(exp 1-1))) := by
  obtain ⟨cz,cr,_,_⟩ := (param_limit.eventually (A.regular 1 one_mem)).self_of_nhds
  obtain ⟨hz,hr⟩ := initial A
  have H := (cz.comp (0,exp 1) param_smooth).continuousAt.tendsto
  rw [show (z ∘ param) (0,exp 1) = exp 1 from hz] at H
  exact ⟨H, hr ▸ (cr.comp (0,exp 1) param_smooth).continuousAt.tendsto⟩

theorem near (A : Shared z r) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u in 𝓝 ((0,exp 1) : Plane), 0 ≤ u.1 →
      Near δ u.1 (param u).2.1 (param u).2.2 (z (param u)) (r (param u)) u.2 0 := by
  obtain ⟨hz,hr⟩ := limits A
  have ha : Tendsto (fun u => (param u).2.1) (𝓝 (0,exp 1)) (𝓝 (exp 1)⁻¹) :=
    param_limit.snd_nhds.fst_nhds
  have hh : Tendsto (fun u => (param u).2.2) (𝓝 (0,exp 1)) (𝓝 1) := param_limit.snd_nhds.snd_nhds
  have hs : Tendsto (fun u : Plane => u.2) (𝓝 (0,exp 1)) (𝓝 (exp 1)) :=
    continuousAt_snd.tendsto
  have he : 0 < exp 1-1 := by linarith [exp_one_gt_two]
  have hr1 : 1/4 < 1/(exp 1-1) := one_div_lt_one_div_of_lt he (by linarith [exp_one_lt_three])
  have hr2 : 1/(exp 1-1) < 3 := (div_lt_iff₀ he).mpr (by linarith [exp_one_gt_two])
  filter_upwards [stationary A, Metric.tendsto_nhds.mp ha δ hδ, Metric.tendsto_nhds.mp hz δ hδ,
    Metric.tendsto_nhds.mp hs δ hδ, hh.eventually (eventually_gt_nhds
      (show 1-δ < 1 by linarith)), hh.eventually (eventually_lt_nhds
      (show 1 < exp 1-1+δ by linarith [exp_one_gt_two])), hr.eventually (eventually_gt_nhds hr1),
    hr.eventually (eventually_lt_nhds hr2)] with u hstat hα hZ hS hh1 hh2 hr₁ hr₂
  rw [Real.dist_eq] at hα hZ hS
  exact fun hg => ⟨hstat hg, hα, hZ, hS, hh1, hh2, hr₁.le, hr₂.le, le_rfl, by norm_num⟩

theorem gap_slope (A : Shared z r) :
    ∀ᶠ u in 𝓝 ((0,exp 1) : Plane), DifferentiableAt ℝ (fun v => gap z r (u.1,v)) u.2 ∧
      deriv (fun v => gap z r (u.1,v)) u.2 ≤ -(1/(2*exp 1)) := by
  have hs : -(exp 1)⁻¹ < -(1/(2*exp 1)) := by
    rw [neg_lt_neg_iff, ← one_div]
    exact one_div_lt_one_div_of_lt (exp_pos _) (by linarith [exp_pos 1])
  filter_upwards [(gap_smooth A).eventually (by simp),
    (derivative A).eventually (eventually_lt_nhds hs)] with u hu hd
  exact ⟨(slice hu).differentiableAt,hd.le⟩

private theorem from_endpoint {g v b : ℝ} (hv : v ≤ b) (he : gap z r (g,b) = 0)
    (hd : ∀ x ∈ Icc v b, DifferentiableAt ℝ (fun v => gap z r (g,v)) x ∧
      deriv (fun v => gap z r (g,v)) x ≤ -(1/(2*exp 1))) :
    (b-v)/(2*exp 1) ≤ gap z r (g,v) := by
  have h : gap z r (g,b) - gap z r (g,v) ≤ -(1/(2*exp 1)) * (b-v) :=
    (convex_Icc v b).image_sub_le_mul_sub_of_deriv_le (f := fun x => gap z r (g,x))
      (fun x hx => (hd x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).1.differentiableWithinAt)
      (fun x hx => (hd x (interior_subset hx)).2)
      v (left_mem_Icc.mpr hv) b (right_mem_Icc.mpr hv) hv
  rw [he, zero_sub, neg_mul, neg_le_neg_iff, mul_comm, ← mul_div_assoc, mul_one] at h
  exact h


variable {α h s t : Plane → ℝ}

theorem endpoint (D : Admissible α h (fun u => z (u.1, α u, h u))
    (fun u => r (u.1, α u, h u)) s t g) :
    gap z r (g, 2 * budget (fun u => z (u.1, α u, h u)) s t g 1) = 0 := by
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hs := D.s_pos 1 h1
  have ht := D.t_nonneg 1 h1
  have hg := D.pos
  have H := D.tie 1 h1
  obtain ⟨ht0, hm, ha, hh⟩ := H.left_edge hg.le D.lt_one hs (by positivity)
    (by unfold Zs; positivity)
  have he : 2 * budget (fun u => z (u.1, α u, h u)) s t g 1 = s (g,1) := by
    rw [budget, hm]
    ring
  have hp : param (g,s (g,1)) = (g,α (g,1),h (g,1)) := Prod.ext rfl (Prod.ext ha.symm hh.symm)
  have hw := H.price
  rw [ht0, WS_eq_solo hg.le hs] at hw
  rw [he, gap, hp, sub_eq_zero]
  exact hw.symm

/-- On a fixed left neighborhood of the moving contact, the stationary
powers of phase A have a uniformly lower price. -/
theorem window (A : Shared z r) (C : Curve α h (fun u => z (u.1, α u, h u))
    (fun u => r (u.1, α u, h u)) s t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ℓ < exp 1, ∀ᶠ g : ℝ in 𝓝[>] 0,
      ∀ v ∈ Icc ℓ (2 * budget (fun u => z (u.1, α u, h u)) s t g 1),
        Near δ g (1/(v+g^2)) ((v+g)/K g v) (z (param (g,v))) (r (param (g,v))) v 0 ∧
        (2 * budget (fun u => z (u.1, α u, h u)) s t g 1 - v)/(2*exp 1) ≤ gap z r (g,v) := by
  let b := fun g => 2 * budget (fun u => z (u.1, α u, h u)) s t g 1
  have hb : Tendsto b (𝓝[>] 0) (𝓝 (exp 1)) := by
    simpa only [b, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
      (C.left_limit.const_mul 2).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp ((near A hδ).and (gap_slope A))
  obtain ⟨l,u,⟨hl,hu⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨ℓ,hlℓ,hℓ⟩ := exists_between hl
  refine ⟨ℓ,hℓ,?_⟩
  filter_upwards [C.admissible, nhdsWithin_le_nhds hU, hb.eventually (eventually_lt_nhds hu)]
    with g hA hg hbg
  intro v hv
  have hvb : v ≤ b g := hv.2
  have hV' (x : ℝ) (hx : x ∈ Icc v (b g)) : x ∈ V :=
    hsub ⟨(hlℓ.trans_le hv.1).trans_le hx.1, hx.2.trans_lt hbg⟩
  exact ⟨(hUV (a := (g,v)) ⟨hg,hV' v (left_mem_Icc.mpr hvb)⟩).1 hA.pos.le,
    from_endpoint hvb (endpoint hA) (fun x hx => (hUV (a := (g,x)) ⟨hg,hV' x hx⟩).2)⟩


/-- The gap estimate on the whole time-division interval, in the
coordinates used by the comparison of the three phase prices. -/
theorem control (A : Shared z r) (C : Curve α h (fun u => z (u.1, α u, h u))
    (fun u => r (u.1, α u, h u)) s t) {a p b : ℝ → ℝ} (L : LowContact.Family a p b)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0,
      ∀ v ∈ Icc (b g) (2 * budget (fun u => z (u.1, α u, h u)) s t g 1),
        ∃ Z R : ℝ, Near δ g (1/(v+g^2)) ((v+g)/K g v) Z R v 0 ∧
          (2 * budget (fun u => z (u.1, α u, h u)) s t g 1 - v)/(2*exp 1) ≤
            solo g (1/(v+g^2)) v - WA g (1/(v+g^2)) ((v+g)/K g v) Z R := by
  obtain ⟨ℓ,hℓ,hw⟩ := window A C hδ
  filter_upwards [hw, L.single_limit.eventually (eventually_gt_nhds hℓ)] with g hg hb
  intro v hv
  exact ⟨z (param (g,v)), r (param (g,v)), hg v ⟨hb.le.trans hv.1,hv.2⟩⟩

end Six.LeftEdge
