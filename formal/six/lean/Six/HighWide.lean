import Six.SyncJoinRate
import Six.SyncLimits

/-! # The rates on the enlarged integration interval -/

noncomputable section
namespace Six.SyncJoin.Setup

open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncSeparation Finset Set Filter
open scoped Topology

def wideLevels := Icc (3/10 : ℝ) 4

theorem wide_exp {w : ℝ} (hw : w ∈ wide) : exp w ∈ wideLevels := by
  constructor
  · have h := exp_le_exp.mpr hw.1
    rwa [exp_log (by norm_num : (0:ℝ) < 3/10)] at h
  · have h := exp_le_exp.mpr hw.2
    rwa [exp_log (by norm_num : (0:ℝ) < 4)] at h

structure WideClose (P T t d q : ℝ) : Prop where
  power : 2 ≤ Sync.p P T t ∧ Sync.p P T t ≤ 4
  ref : T ≤ P
  heat : ∀ v ∈ wideLevels, |Sync.s P T (t/Sync.p P T t) (d/q) v - v| ≤ 1/100
  rate : ∀ v ∈ wideLevels, |Sync.speed P T (t/Sync.p P T t) (d/q) v - 1| ≤ 1/100

theorem wide_compact : IsCompact wideLevels := isCompact_Icc

theorem wide_pos : wideLevels ⊆ Ioi 0 :=
  fun _ h => lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/10) h.1

variable {ι : Type*} {l : Filter ι} {P t d q : ι → ℝ} {T q₀ : ℝ}

theorem wide_eventually (hP : Tendsto P l atTop)
    (hT : 0 < T) (hlo : 2 < exp 1*T) (hhi : exp 1*T < 4)
    (ht : Tendsto t l (𝓝[>] 0)) (hd : Tendsto d l (𝓝[>] 0))
    (hq : Tendsto q l (𝓝 q₀)) (hq₀ : 0 < q₀) :
    ∀ᶠ i in l, WideClose (P i) T (t i) (d i) (q i) := by
  have hh := p_tendsto hP tendsto_const_nhds hT ht
  obtain ⟨hs,hv,_⟩ := path_limits wide_compact wide_pos hP tendsto_const_nhds hT ht hd hq hq₀
  have ha := Metric.tendstoUniformlyOn_iff.mp hs (1/100) (by norm_num)
  have hb := Metric.tendstoUniformlyOn_iff.mp hv (1/100) (by norm_num)
  filter_upwards [hh.eventually (Ioo_mem_nhds hlo hhi),ha,hb,hP.eventually (eventually_ge_atTop T)]
    with i hi hu hw hk
  refine ⟨⟨hi.1.le,hi.2.le⟩,hk,?_,?_⟩
  · intro v h
    rw [← Real.dist_eq,dist_comm]
    exact (hu v h).le
  · intro v h
    rw [← Real.dist_eq,dist_comm]
    exact (hw v h).le

end Six.SyncJoin.Setup
