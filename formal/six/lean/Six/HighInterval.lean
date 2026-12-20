import Six.HighTiming

/-! # Uniform estimates on the full interval used for the score test -/

noncomputable section
namespace Six.SyncJoin.Setup

open Filter Set Real Sync SyncComplement
open scoped Topology

def patch (r : ℝ) := Icc (-r) r
def lowerHeat (r : ℝ) := exp (-r)/2
def upperHeat (r : ℝ) := 2*exp r
def ceiling (a : ℝ) := 10+10*exp a

theorem wide_patch {r : ℝ} (hr : 4 < r) : wide ⊆ patch r := by
  apply Icc_subset_Icc
  · have hh := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3/10)
    linarith only [hr,hh]
  · linarith only [hr,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

theorem top_bound {d q a : ℝ} (hd : 0 < d) (hdq : d ≤ q) (ha : 0 ≤ a)
    (ht : q+d = exp 1) (w : ℝ) :
    highNoise d (d/q) (fun u => a*bump u) w ≤ ceiling a := by
  let G := highNoise d (d/q) (fun u => a*bump u)
  have hg := monotone_of_hasDerivAt_nonneg
    (highNoise_log_deriv d (d/q) (show Continuous (fun z => a*bump z) from continuous_const.mul bump_cont))
    (fun z => add_nonneg (by positivity) (mul_nonneg ha (bump_nonneg z)))
  have hb : G w ≤ (q+d)*exp (-q/(q+d)+a) := by
    refine ge_of_tendsto (accelerated_terminal hd hdq a) ?_
    filter_upwards [eventually_ge_atTop w] with z hz
    exact (log_le_log_iff (show 0 < G w from exp_pos _)
      (show 0 < G z from exp_pos _)).mp (hg hz)
  have hq := hd.trans_le hdq
  have he : -q/(q+d)+a ≤ a := add_le_of_nonpos_left
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (add_pos hq hd).le)
  refine hb.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (add_pos hq hd).le).trans ?_)
  rw [ht]
  unfold ceiling
  linarith only [mul_lt_mul_of_pos_right exp_one_lt_three (exp_pos a),exp_pos a]

structure Extended (r P T t d q : ℝ) : Prop where
  inside : d/q < exp (-r)
  heat : ∀ w ∈ patch r, Sync.s P T (t/Sync.p P T t) (d/q) (exp w) ∈
    Icc (lowerHeat r) (upperHeat r)
  speed : ∀ w ∈ patch r, Sync.speed P T (t/Sync.p P T t) (d/q) (exp w) ∈ Icc (0:ℝ) 2

theorem extended {r T : ℝ} (hr : 0 < r) (ht : 0 < T) :
    ∀ᶠ z in regime, Extended r z.1 T z.2.1 z.2.2 (exp 1-z.2.2) := by
  have hK : Icc (exp (-r)) (exp r) ⊆ Ioi 0 := fun _ h => (exp_pos _).trans_le h.1
  obtain ⟨hl,hu,_⟩ := path_limits isCompact_Icc hK power_limit tendsto_const_nhds ht
    first_limit last_limit last_power_limit (exp_pos 1)
  have hb := (ratio_limit.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (exp_pos (-r)))
  have hz : exp (-r) ≤ exp r := exp_le_exp.mpr (neg_le_self hr.le)
  filter_upwards [hb,Metric.tendstoUniformlyOn_iff.mp hl (exp (-r)/2) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos] with z hb h₁ h₂
  have he (w : ℝ) (hw : w ∈ patch r) : exp w ∈ Icc (exp (-r)) (exp r) :=
    ⟨exp_le_exp.mpr hw.1,exp_le_exp.mpr hw.2⟩
  refine ⟨hb,?_,?_⟩
  · intro w hw
    have hh := h₁ _ (he w hw)
    rw [dist_comm,Real.dist_eq] at hh
    change |Sync.s z.1 T (z.2.1/Sync.p z.1 T z.2.1) (z.2.2/(exp 1-z.2.2))
      (exp w) - exp w| < exp (-r)/2 at hh
    obtain ⟨lo,hi⟩ := abs_lt.mp hh
    exact ⟨by unfold lowerHeat; linarith only [lo,(he w hw).1],
      by unfold upperHeat; linarith only [hi,(he w hw).2,hz,exp_pos r]⟩
  · intro w hw
    have hh := h₂ _ (he w hw)
    rw [dist_comm,Real.dist_eq] at hh
    change |Sync.speed z.1 T (z.2.1/Sync.p z.1 T z.2.1) (z.2.2/(exp 1-z.2.2))
      (exp w) - 1| < 1 at hh
    exact ⟨by linarith only [(abs_lt.mp hh).1], by linarith only [(abs_lt.mp hh).2]⟩

end Six.SyncJoin.Setup
