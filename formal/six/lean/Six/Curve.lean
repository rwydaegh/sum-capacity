import Six.Contacts
import Six.LowContact
import Six.ScalarEdges
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The middle contact as a function of the phase fraction. The first
derivatives at zero gain suffice to control the whole closed interval,
including the endpoint where the single-phase common power vanishes. -/

noncomputable section

namespace Six

open Real Filter Set
open scoped Topology

def budget (z s t : Plane → ℝ) (g θ : ℝ) :=
  middle θ (z (g,θ)) (s (g,θ)) g (t (g,θ))

structure Admissible (α h z r s t : Plane → ℝ) (g : ℝ) : Prop where
  pos : 0 < g
  lt_one : g < 1
  regular : ∀ θ ∈ Icc (0:ℝ) 1,
    ContDiffAt ℝ 1 α (g,θ) ∧ ContDiffAt ℝ 1 h (g,θ) ∧ ContDiffAt ℝ 1 z (g,θ) ∧
    ContDiffAt ℝ 1 r (g,θ) ∧ ContDiffAt ℝ 1 s (g,θ) ∧ ContDiffAt ℝ 1 t (g,θ)
  tie_near : ∀ θ ∈ Icc (0:ℝ) 1, ∀ᶠ v in 𝓝 θ,
    Tie g v (α (g,v)) (h (g,v)) (z (g,v)) (r (g,v)) (s (g,v)) (t (g,v))
  dm : ∀ θ ∈ Icc (0:ℝ) 1, deriv (budget z s t g) θ < 0
  dh : ∀ θ ∈ Icc (0:ℝ) 1, deriv (fun v => h (g,v)) θ < 0
  dt : ∀ θ ∈ Icc (0:ℝ) 1, deriv (fun v => t (g,v)) θ < 0
  gap : ∀ θ ∈ Icc (0:ℝ) 1, s (g,θ) + g*t (g,θ) < 2*z (g,θ)
  r_pos : ∀ θ ∈ Icc (0:ℝ) 1, 0 < r (g,θ)
  r_lt : ∀ θ ∈ Icc (0:ℝ) 1, g^2*r (g,θ) < z (g,θ)
  s_pos : ∀ θ ∈ Icc (0:ℝ) 1, 0 < s (g,θ)
  t_nonneg : ∀ θ ∈ Icc (0:ℝ) 1, 0 ≤ t (g,θ)
  t_zero : ∀ θ ∈ Icc (0:ℝ) 1, t (g,θ) = 0 ↔ θ = 1
  ja_lt_js : ∀ θ ∈ Icc (0:ℝ) 1, JA g (z (g,θ)) (r (g,θ)) < JS g (s (g,θ)) (t (g,θ))

variable {α h z r s t : Plane → ℝ} {g : ℝ}

namespace Admissible

theorem tie (A : Admissible α h z r s t g) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    Tie g θ (α (g,θ)) (h (g,θ)) (z (g,θ)) (r (g,θ)) (s (g,θ)) (t (g,θ)) :=
  (A.tie_near θ hθ).self_of_nhds

theorem physical (A : Admissible α h z r s t g) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    0 < r (g,θ) ∧ r (g,θ) < z (g,θ)/g^2 ∧ 0 < s (g,θ)/g^2 ∧ 0 ≤ t (g,θ)/g := by
  have hg := A.pos
  exact ⟨A.r_pos θ hθ, (lt_div_iff₀' (by positivity)).mpr (A.r_lt θ hθ),
    div_pos (A.s_pos θ hθ) (by positivity), div_nonneg (A.t_nonneg θ hθ) hg.le⟩

theorem continuous (A : Admissible α h z r s t g) :
    ContinuousOn (budget z s t g) (Icc 0 1) :=
  fun θ hθ => (differentiableAt_of_deriv_ne_zero (A.dm θ hθ).ne).continuousAt.continuousWithinAt

theorem strictAnti (A : Admissible α h z r s t g) :
    StrictAntiOn (budget z s t g) (Icc 0 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 1) A.continuous
    (fun θ hθ => A.dm θ (interior_subset hθ))

theorem parameter (A : Admissible α h z r s t g) {m : ℝ}
    (hm : m ∈ Icc (budget z s t g 1) (budget z s t g 0)) :
    ∃! θ, θ ∈ Icc (0:ℝ) 1 ∧ budget z s t g θ = m := by
  obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc' zero_le_one A.continuous hm
  exact ⟨θ, ⟨hθ, he⟩, fun _ hv => A.strictAnti.injOn hv.1 hθ (hv.2.trans he.symm)⟩

end Admissible

namespace Curve

private theorem frac_deriv {f : Plane → ℝ} {a : Plane} (hf : ContDiffAt ℝ 1 f a) :
    HasDerivAt (fun v => f (a.1,v)) (fderiv ℝ f a (0,1)) a.2 :=
  hf.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq a.2
    ((hasDerivAt_const _ a.1).prodMk (hasDerivAt_id' a.2)) rfl

private theorem frac_continuous {f : Plane → ℝ} {a : Plane} (hf : ContDiffAt ℝ 1 f a) :
    ContinuousAt (fun u : Plane => deriv (fun v => f (u.1,v)) u.2) a := by
  have hc : ContinuousAt (fun u => fderiv ℝ f u (0,1)) a :=
    (hf.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  exact hc.congr_of_eventuallyEq ((hf.eventually (by simp)).mono fun _ hu => (frac_deriv hu).deriv)

/-- A sign on the derivative of the zero-gain slice persists jointly
in both variables. -/
private theorem derivative_near {f : Plane → ℝ} {θ d : ℝ}
    (hf : ContDiffAt ℝ 1 f (0,θ)) (hd : HasDerivAt (fun v => f (0,v)) d θ)
    (hneg : d < 0) :
    ∀ᶠ u : Plane in 𝓝 (mixBase θ), deriv (fun v => f (u.1,v)) u.2 < 0 := by
  exact (frac_continuous hf).eventually_lt continuousAt_const (hd.deriv.trans_lt hneg)

private theorem h0_neg (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    ∃ d : ℝ, HasDerivAt h0 d θ ∧ d < 0 := by
  have hp : 0 < 2-θ := by linarith [hθ.2]
  have hl := log_pos (show 1 < exp 1 - 1 by linarith [exp_one_gt_two])
  have hi := hasDerivAt_id' θ
  have hd := (((((hi.const_sub 1).const_mul 2).fun_div (hi.const_sub 2) hp.ne').mul_const
    (log (exp 1 - 1))).exp)
  refine ⟨_, hd, mul_neg_of_pos_of_neg (exp_pos _) (mul_neg_of_neg_of_pos ?_ hl)⟩
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hp)
  linarith

private theorem budget_smooth {u : Plane} (hz : ContDiffAt ℝ 1 z u)
    (hs : ContDiffAt ℝ 1 s u) (ht : ContDiffAt ℝ 1 t u) :
    ContDiffAt ℝ 1 (fun p : Plane => budget z s t p.1 p.2) u :=
  ((contDiffAt_const.sub contDiffAt_snd).mul hz).add
    ((contDiffAt_snd.div_const 2).mul (hs.add (contDiffAt_fst.mul ht)))

private theorem budget_initial (C : Curve α h z r s t) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    budget z s t 0 =ᶠ[𝓝 θ] fun v => exp 1 * (1-v/2) := by
  filter_upwards [C.initial θ hθ] with v hv
  rw [budget, middle, hv.2.2.1, hv.2.2.2.2.1]
  ring

private theorem along_gain {f : Plane → ℝ} {θ : ℝ} (hf : ContinuousAt f (mixBase θ)) :
    Tendsto (fun u : ℝ => f (u,θ)) (𝓝 0) (𝓝 (f (mixBase θ))) := by
  have hp : Tendsto (fun u : ℝ => (u,θ)) (𝓝 0) (𝓝 (mixBase θ)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact hf.tendsto.comp hp

theorem limit (C : Curve α h z r s t) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    Tendsto (fun u => budget z s t u θ) (𝓝 0) (𝓝 (exp 1 * (1-θ/2))) := by
  obtain ⟨_, _, hz, _, hs, ht, _⟩ := (C.regular θ hθ).self_of_nhds
  have he : budget z s t 0 θ = exp 1 * (1-θ/2) := (C.budget_initial θ hθ).eq_of_nhds
  rw [← he]
  exact along_gain (budget_smooth hz hs ht).continuousAt

theorem left_limit (C : Curve α h z r s t) :
    Tendsto (fun u => budget z s t u 1) (𝓝 0) (𝓝 (exp 1 / 2)) := by
  convert C.limit 1 (right_mem_Icc.mpr zero_le_one) using 2
  ring

theorem right_limit (C : Curve α h z r s t) :
    Tendsto (fun u => budget z s t u 0) (𝓝 0) (𝓝 (exp 1)) := by
  simpa only [zero_div, sub_zero, mul_one] using C.limit 0 (left_mem_Icc.mpr zero_le_one)

private theorem signs (C : Curve α h z r s t) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    ∀ᶠ u : Plane in 𝓝 (mixBase θ),
      deriv (budget z s t u.1) u.2 < 0 ∧
      deriv (fun v => h (u.1,v)) u.2 < 0 ∧
      deriv (fun v => t (u.1,v)) u.2 < 0 := by
  obtain ⟨_, hh, hz, _, hs, ht, _⟩ := (C.regular θ hθ).self_of_nhds
  obtain ⟨d, hd, hn⟩ := h0_neg θ hθ
  have H : HasDerivAt (fun v => h (0,v)) d θ :=
    hd.congr_of_eventuallyEq ((C.initial θ hθ).mono fun _ hv => hv.2.1)
  have T : HasDerivAt (fun v => t (0,v)) (exp 1*d) θ :=
    ((hd.sub_const 1).const_mul (exp 1)).congr_of_eventuallyEq
      ((C.initial θ hθ).mono fun _ hv => hv.2.2.2.2.2)
  have M := ((((hasDerivAt_id' θ).div_const 2).const_sub 1).const_mul (exp 1)).congr_of_eventuallyEq
    (C.budget_initial θ hθ)
  exact (derivative_near (budget_smooth hz hs ht) M (by have := exp_pos 1; linarith)).and
    ((derivative_near hh H hn).and (derivative_near ht T (mul_neg_of_pos_of_neg (exp_pos _) hn)))


private theorem powers (C : Curve α h z r s t) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    ∀ᶠ u in 𝓝 (mixBase θ), s u + u.1*t u < 2*z u ∧ 0 < r u ∧
      u.1^2*r u < z u ∧ 0 < s u ∧ 0 < s u + u.1 + t u ∧ 0 < Zs u.1 (s u) (t u) := by
  obtain ⟨_, _, hz, hr, hs, ht, _⟩ := (C.regular θ hθ).self_of_nhds
  obtain ⟨_, _, hz₀, hr₀, hs₀, ht₀⟩ := (C.initial θ hθ).self_of_nhds
  have hd : 0 < 1 - (exp 1)⁻¹ := by
    rw [sub_pos, ← one_div, div_lt_one (exp_pos _)]
    linarith [exp_one_gt_two]
  have hh : 1 ≤ h0 θ := by
    have hl := log_pos (show 1 < exp 1 - 1 by linarith [exp_one_gt_two])
    have hv : 0 < 2-θ := by linarith [hθ.2]
    have hu : 0 ≤ 1-θ := sub_nonneg.mpr hθ.2
    exact one_le_exp (by positivity)
  have hc : ContinuousAt (fun u : Plane => Zs u.1 (s u) (t u)) (mixBase θ) :=
    hs.continuousAt.add ((continuousAt_fst.pow 2).mul (continuousAt_const.add ht.continuousAt))
  refine ((hs.continuousAt.add (continuousAt_fst.mul ht.continuousAt)).eventually_lt
      (continuousAt_const.mul hz.continuousAt) ?_).and ?_
  · change s (0,θ) + 0*t (0,θ) < 2*z (0,θ)
    rw [hs₀, hz₀, zero_mul, add_zero]
    linarith [exp_pos 1]
  refine (continuousAt_const.eventually_lt hr.continuousAt ?_).and ?_
  · rw [mixBase, hr₀, sub_pos, one_lt_div hd]
    linarith [inv_pos.mpr (exp_pos 1)]
  refine (((continuousAt_fst.pow 2).mul hr.continuousAt).eventually_lt hz.continuousAt ?_).and ?_
  · change 0^2*r (0,θ) < z (0,θ)
    simpa only [hz₀, zero_pow (by decide : 2 ≠ 0), zero_mul] using exp_pos 1
  refine (continuousAt_const.eventually_lt hs.continuousAt ?_).and ?_
  · rw [mixBase, hs₀]
    exact exp_pos _
  refine (continuousAt_const.eventually_lt
    ((hs.continuousAt.add continuousAt_fst).add ht.continuousAt) ?_).and
    (continuousAt_const.eventually_lt hc ?_)
  · change 0 < s (0,θ)+0+t (0,θ)
    rw [hs₀, ht₀, add_zero]
    exact add_pos_of_pos_of_nonneg (exp_pos _) (mul_nonneg (exp_pos _).le (sub_nonneg.mpr hh))
  · simpa only [mixBase, Zs, hs₀, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] using exp_pos 1

private theorem endpoint_gap (C : Curve α h z r s t) :
    ∀ᶠ g : ℝ in 𝓝 0, r (g,1) < z (g,1)-1+g := by
  have hθ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨_, _, hz, hr, _, _, _⟩ := (C.regular 1 hθ).self_of_nhds
  obtain ⟨_, _, hz₀, hr₀, _, _⟩ := (C.initial 1 hθ).self_of_nhds
  have hpath : ContinuousAt (fun u : ℝ => (u,(1:ℝ))) 0 := continuousAt_id.prodMk continuousAt_const
  refine (hr.continuousAt.comp_of_eq hpath rfl).eventually_lt
    (((hz.continuousAt.comp_of_eq hpath rfl).sub continuousAt_const).add continuousAt_id) ?_
  have hd : 0 < 1 - (exp 1)⁻¹ := by
    rw [sub_pos, ← one_div, div_lt_one (exp_pos _)]
    linarith [exp_one_gt_two]
  change r (0,1) < z (0,1)-1+0
  simp only [hr₀, hz₀, h0, sub_self, mul_zero, zero_div, zero_mul, exp_zero, add_zero]
  rw [sub_lt_sub_iff_right, div_lt_iff₀ hd, mul_sub, mul_inv_cancel₀ (exp_pos _).ne', mul_one]
  linarith [exp_one_gt_two]


private theorem uniform {P : Plane → Prop}
    (hp : ∀ θ ∈ Icc (0:ℝ) 1, ∀ᶠ u in 𝓝 (mixBase θ), P u) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ θ ∈ Icc (0:ℝ) 1, P (g,θ) :=
  (isCompact_Icc.eventually_forall_of_forall_eventually
    (x₀ := (0:ℝ)) (P := fun g θ => P (g,θ)) hp).filter_mono nhdsWithin_le_nhds

private theorem phase_gap {a b z r s t θ : ℝ} (hg : 0 < g) (hg1 : g < 1)
    (hθ : θ ∈ Icc (0:ℝ) 1) (htie : Tie g θ a b z r s t)
    (hr : 0 < r) (hz : g^2*r < z) (hs : 0 < s) (ht : 0 ≤ t) (ht0 : t = 0 ↔ θ = 1)
    (hedge : θ = 1 → r < z - 1 + g) :
    JA g z r < JS g s t := by
  by_cases he : θ = 1
  · have hgap := hedge he
    rw [ht0.mpr he, JS_zero hg.le hs]
    have hz' : 0 < z := lt_trans (by positivity) hz
    have hd : 0 < Z g z r ^ 2 := by unfold Z; positivity
    have hn : 0 < K g z * (1+(1+g)*r) := by unfold K; positivity
    apply mul_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 2)
    apply log_neg (div_pos hn hd)
    rw [div_lt_one hd, ← sub_pos, JA_factor]
    exact mul_pos (sub_pos.mpr hz) (sub_pos.mpr hgap)
  have hj := JS_pos hg.le hg1 hs (lt_of_le_of_ne ht (Ne.symm (mt ht0.mp he)))
  have hnon := mul_nonneg hθ.1 hj.le
  have hfac := sub_pos.mpr (lt_of_le_of_ne hθ.2 he)
  refine lt_of_le_of_lt ?_ hj
  apply nonpos_of_mul_nonpos_right _ hfac
  linarith only [hnon, htie.common]

/-- One positive-gain interval works for every phase fraction. -/
theorem admissible (C : Curve α h z r s t) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, Admissible α h z r s t g := by
  have hp : ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g := self_mem_nhdsWithin
  have hu : ∀ᶠ g : ℝ in 𝓝[>] 0, g < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp, hu, uniform C.signs, uniform C.powers,
    uniform (fun θ hθ => (C.regular θ hθ).eventually_nhds),
    C.endpoint_gap.filter_mono nhdsWithin_le_nhds] with g hg hg1 hd hw hc he
  have tie (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
      Tie g θ (α (g,θ)) (h (g,θ)) (z (g,θ)) (r (g,θ)) (s (g,θ)) (t (g,θ)) :=
    (hc θ hθ).self_of_nhds.2.2.2.2.2.2
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨_, _, _, hs, ha, hb⟩ := hw 1 h1
  have ht1 : t (g,1) = 0 := ((tie 1 h1).left_edge hg.le hg1 hs ha hb).1
  have hdt (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) : deriv (fun v => t (g,v)) θ < 0 :=
    (hd θ hθ).2.2
  have hanti : StrictAntiOn (fun v => t (g,v)) (Icc (0:ℝ) 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun θ hθ => (differentiableAt_of_deriv_ne_zero (hdt θ hθ).ne).continuousAt.continuousWithinAt)
      (fun θ hθ => hdt θ (interior_subset hθ))
  have htn (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) : 0 ≤ t (g,θ) :=
    ht1.symm.trans_le (hanti.antitoneOn hθ h1 hθ.2)
  have htz (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) : t (g,θ) = 0 ↔ θ = 1 :=
    ⟨fun h => hanti.injOn hθ h1 (h.trans ht1.symm), fun h => h.symm ▸ ht1⟩
  refine ⟨hg, hg1, ?_, ?_, fun θ hθ => (hd θ hθ).1, fun θ hθ => (hd θ hθ).2.1, hdt,
    fun θ hθ => (hw θ hθ).1, fun θ hθ => (hw θ hθ).2.1, fun θ hθ => (hw θ hθ).2.2.1,
    fun θ hθ => (hw θ hθ).2.2.2.1, htn, htz, ?_⟩
  · intro θ hθ
    obtain ⟨hα, hh, hz, hr, hs, ht, _⟩ := (hc θ hθ).self_of_nhds
    exact ⟨hα, hh, hz, hr, hs, ht⟩
  · intro θ hθ
    have hpath : ContinuousAt (fun v => (g,v)) θ := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hpath.eventually (hc θ hθ)] with v hv using hv.2.2.2.2.2.2
  · intro θ hθ
    obtain ⟨_, hr, hz, hs, _, _⟩ := hw θ hθ
    exact phase_gap hg hg1 hθ (tie θ hθ) hr hz hs (htn θ hθ) (htz θ hθ)
      (fun hv => hv.symm ▸ he)

private theorem separation_near {a : Plane} {f : Plane → ℝ}
    (ha : ContDiffAt ℝ 1 α a) (hm : ContDiffAt ℝ 1 f a)
    (hd : 0 < (2 * f a + a.1^2)^2) (hα : deriv (fun v => α (a.1,v)) a.2 = 0)
    (hn : deriv (fun v => f (a.1,v)) a.2 < 0) :
    ∀ᶠ u in 𝓝 a, deriv (fun v => α (u.1,v)) u.2 + 2 / (2 * f u + u.1^2)^2 *
      deriv (fun v => f (u.1,v)) u.2 < 0 := by
  have hc : ContinuousAt (fun u : Plane => 2 / (2 * f u + u.1^2)^2) a :=
    continuousAt_const.div
      (((continuousAt_const.mul hm.continuousAt).add (continuousAt_fst.pow 2)).pow 2) hd.ne'
  have hv := (frac_continuous ha).add (hc.mul (frac_continuous hm))
  refine hv.eventually_lt continuousAt_const ?_
  change deriv (fun v => α (a.1,v)) a.2 + 2 / (2 * f a + a.1^2)^2 *
    deriv (fun v => f (a.1,v)) a.2 < 0
  rw [hα, zero_add]
  exact mul_neg_of_pos_of_neg (div_pos (by norm_num) hd) hn

/-- The derivative of the contact slope minus the time-division slope
is negative along the entire curve, including both endpoints. -/
theorem separation (C : Curve α h z r s t) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ θ ∈ Icc (0:ℝ) 1,
      deriv (fun v => α (g,v)) θ + 2 / (2 * budget z s t g θ + g^2)^2 *
        deriv (budget z s t g) θ < 0 := by
  apply uniform (P := fun u => deriv (fun v => α (u.1,v)) u.2 +
    2 / (2 * budget z s t u.1 u.2 + u.1^2)^2 * deriv (budget z s t u.1) u.2 < 0)
  intro θ hθ
  obtain ⟨ha, _, hz, _, hs, ht, _⟩ := (C.regular θ hθ).self_of_nhds
  have hm := budget_smooth hz hs ht
  have hd : 0 < (2 * budget z s t 0 θ + 0^2)^2 := by
    have he : budget z s t 0 θ = exp 1 * (1-θ/2) := (C.budget_initial θ hθ).eq_of_nhds
    have hp : 0 < 1-θ/2 := by linarith [hθ.2]
    rw [he]
    positivity
  have hα : HasDerivAt (fun v => α (0,v)) 0 θ :=
    (hasDerivAt_const _ _).congr_of_eventuallyEq ((C.initial θ hθ).mono fun _ hv => hv.1)
  exact separation_near ha hm hd hα.deriv (C.signs θ hθ).self_of_nhds.1

open Asymptotics

private theorem gain_diff (C : Curve α h z r s t) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    DifferentiableAt ℝ (fun g => budget z s t g θ) 0 := by
  obtain ⟨_, _, hz, _, hs, ht, _⟩ := (C.regular θ hθ).self_of_nhds
  have hp : DifferentiableAt ℝ (fun g : ℝ => (g,θ)) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have hc := (budget_smooth hz hs ht).differentiableAt_one
  exact hc.comp 0 (f := fun g : ℝ => (g,θ)) hp

private theorem left_zero (C : Curve α h z r s t) : budget z s t 0 1 = exp 1/2 :=
  (C.budget_initial 1 (right_mem_Icc.mpr zero_le_one)).eq_of_nhds.trans (by ring)

theorem left_error (C : Curve α h z r s t) :
    (fun g => budget z s t g 1 - exp 1/2) =O[𝓝[>] 0] fun g => g := by
  simpa only [C.left_zero, sub_zero] using
    (C.gain_diff 1 (right_mem_Icc.mpr zero_le_one)).isBigO_sub.mono
      (nhdsWithin_le_nhds (s := Ioi 0))

theorem right_error (C : Curve α h z r s t) :
    (fun g => budget z s t g 0 - exp 1) =O[𝓝[>] 0] fun g => g := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have he : budget z s t 0 0 = exp 1 :=
    (C.budget_initial 0 h0).eq_of_nhds.trans (by ring)
  simpa only [he, sub_zero] using
    (C.gain_diff 0 h0).isBigO_sub.mono (nhdsWithin_le_nhds (s := Ioi 0))

/-- The gap between the two transitions bordering time division is
asymptotic to twice the square root of the product of e and the gain. -/
theorem width (C : Curve α h z r s t) {a p b : ℝ → ℝ} (L : LowContact.Family a p b) :
    Tendsto (fun g => (budget z s t g 1 - b g/2) / √g) (𝓝[>] 0) (𝓝 (2*√(exp 1))) := by
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  let d := deriv (fun g => budget z s t g 1) 0
  have hd : Tendsto (fun g => (budget z s t g 1 - exp 1/2) / g) (𝓝[>] 0) (𝓝 d) := by
    simpa only [smul_eq_mul, zero_add, C.left_zero, div_eq_inv_mul] using
      (C.gain_diff 1 h1).hasDerivAt.tendsto_slope_zero_right
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) :=
    LowContact.sqrt_tendsto.mono_right nhdsWithin_le_nhds
  have h := (hd.mul hs).add (L.single_shift.div_const 2)
  rw [mul_zero, zero_add, show 4*√(exp 1)/2 = 2*√(exp 1) by ring] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hg' : 0 < g := hg
  have hu := sqrt_pos.mpr hg'
  field_simp
  rw [sq_sqrt hg'.le]
  ring

theorem below_star (C : Curve α h z r s t) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, budget z s t g 0 < g^2 * star g := by
  have hid : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hm := C.right_limit.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hl := (hid.mul (hid.const_add 1)).mul hm
  have hr := (hid.pow 3).const_sub 1
  have hh := hl.eventually_lt hr (by norm_num)
  filter_upwards [self_mem_nhdsWithin, hh] with g hg h
  have hg' : 0 < g := hg
  unfold star
  field_simp
  linarith only [h]

theorem transitions (C : Curve α h z r s t) {a p b : ℝ → ℝ} (L : LowContact.Family a p b) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g*p g ∧ g*p g < b g/2 ∧ b g/2 < budget z s t g 1 ∧
      budget z s t g 1 < budget z s t g 0 ∧ budget z s t g 0 < g^2 * star g := by
  have hw := (C.width L).eventually (eventually_gt_nhds (by positivity))
  filter_upwards [L.contact, C.admissible, hw, C.below_star] with g hL hA hgap hstar
  refine ⟨mul_pos hA.pos hL.private_pos, hL.ordered, ?_, ?_, hstar⟩
  · exact sub_pos.mp ((div_pos_iff_of_pos_right (sqrt_pos.mpr hA.pos)).mp hgap)
  · exact hA.strictAnti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one

/-- A common Lipschitz bound in the gain for a compact interval of
fractions. Only the derivatives at zero and in a neighborhood are used. -/
theorem uniform_error {f : Plane → ℝ}
    (hf : ∀ θ ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f (mixBase θ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ g : ℝ in 𝓝[>] 0,
      ∀ θ ∈ Icc (0:ℝ) 1, |f (g,θ) - f (0,θ)| ≤ B*g := by
  let D (u : Plane) := fderiv ℝ f u (1,0)
  have hc (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) : ContinuousAt D (mixBase θ) :=
    ((hf θ hθ).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hc' : ContinuousOn (fun θ => ‖D (mixBase θ)‖) (Icc (0:ℝ) 1) := by
    intro θ hθ
    have hu : ContinuousAt mixBase θ := continuousAt_const.prodMk continuousAt_id
    exact ((hc θ hθ).norm.comp hu).continuousWithinAt
  obtain ⟨b,hb⟩ := isCompact_Icc.bddAbove_image hc'
  let B := |b| + 1
  have hu : ∀ᶠ g : ℝ in 𝓝 0, ∀ θ ∈ Icc (0:ℝ) 1,
      ContDiffAt ℝ 1 f (g,θ) ∧ ‖D (g,θ)‖ < B := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro θ hθ
    have hl : ‖D (mixBase θ)‖ < B :=
      (hb (mem_image_of_mem _ hθ)).trans_lt
        (lt_add_of_le_of_pos (le_abs_self b) zero_lt_one)
    exact ((hf θ hθ).eventually (by simp)).and
      ((hc θ hθ).norm.eventually_lt continuousAt_const hl)
  obtain ⟨l,u,h0,hI,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hu
  refine ⟨B, by unfold B; positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hI] with g hg hgu
  intro θ hθ
  have hseg (x : ℝ) (hx : x ∈ Icc 0 g) :
      ContDiffAt ℝ 1 f (x,θ) ∧ ‖D (x,θ)‖ < B :=
    hsub (show x ∈ Icc l u from ⟨h0.1.trans hx.1, hx.2.trans hgu.2⟩) θ hθ
  have hd (x : ℝ) (hx : x ∈ Icc 0 g) :
      HasDerivWithinAt (fun y => f (y,θ)) (D (x,θ)) (Icc 0 g) x :=
    ((hseg x hx).1.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ θ)) rfl).hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun x hx => (hseg x (Ico_subset_Icc_self hx)).2.le) g (right_mem_Icc.mpr (le_of_lt hg))
  simpa only [Real.norm_eq_abs, sub_zero] using h

private theorem price_smooth (C : Curve α h z r s t) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 1 (fun u : Plane => WS u.1 (α u) (h u) (s u) (t u)) (mixBase θ) := by
  obtain ⟨ha, hh, _, _, hs, ht, _⟩ := (C.regular θ hθ).self_of_nhds
  obtain ⟨_, _, _, hs₀, hp, hv⟩ := (C.powers θ hθ).self_of_nhds
  have hg : 0 ≤ (mixBase θ).1 := le_rfl
  unfold Zs at hv
  have hn := mul_pos hp (add_pos_of_pos_of_nonneg hs₀ (sq_nonneg (mixBase θ).1))
  have hd := mul_pos (add_pos_of_pos_of_nonneg hs₀ hg) hv
  have hq := div_pos hn hd
  unfold WS JS Zs
  fun_prop (disch := first | exact hq.ne' | exact hd.ne' | exact hv.ne')

private theorem price_zero (C : Curve α h z r s t) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    WS 0 (α (0,θ)) (h (0,θ)) (s (0,θ)) (t (0,θ)) = 0 := by
  obtain ⟨ha, _, _, _, hs, _⟩ := (C.initial θ hθ).self_of_nhds
  simp [WS, Zs, ha, hs, (exp_pos 1).ne']

/-- The same constant bounds the prices of both phases uniformly. -/
theorem price_bound (C : Curve α h z r s t) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ θ ∈ Icc (0:ℝ) 1,
      |WA g (α (g,θ)) (h (g,θ)) (z (g,θ)) (r (g,θ))| ≤ B*g ∧
      |WS g (α (g,θ)) (h (g,θ)) (s (g,θ)) (t (g,θ))| ≤ B*g := by
  obtain ⟨B,hB,hb⟩ := uniform_error C.price_smooth
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,C.admissible] with g hg hA
  intro θ hθ
  rw [(hA.tie θ hθ).price, and_self]
  simpa only [C.price_zero θ hθ, sub_zero] using hg θ hθ

end Curve

end Six
