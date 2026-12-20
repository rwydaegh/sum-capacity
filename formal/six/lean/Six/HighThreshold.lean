import Six.HighWide
import Six.SyncComplement

/-! # Uniform scalar thresholds

The two reference powers need not grow at the same rate. Neither
initial heat has to be chosen as a function of the other heat.
-/

noncomputable section
namespace Six.SyncJoin.Setup

open Real Sync SyncComplement Set Filter MeasureTheory
open scoped Topology Interval

abbrev Params := ℝ × ℝ × ℝ

def regime : Filter Params := atTop ×ˢ ((𝓝[>] (0:ℝ)) ×ˢ 𝓝[>] (0:ℝ))

theorem regime_box {f : ℝ → ℝ → ℝ → Prop}
    (h : ∀ᶠ u in regime, f u.1 u.2.1 u.2.2) :
    ∃ (M r : ℝ), 0 < M ∧ 0 < r ∧
      ∀ P t d : ℝ, M ≤ P → 0 < t → t < r → 0 < d → d < r → f P t d := by
  obtain ⟨A,hA,B,hB,hAB⟩ := eventually_prod_iff.mp h
  obtain ⟨C,hC,D,hD,hCD⟩ := eventually_prod_iff.mp hB
  obtain ⟨M,hM⟩ := eventually_atTop.1 hA
  obtain ⟨r,hr,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hC
  obtain ⟨s,hs,hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hD
  refine ⟨max 1 M,min r s,lt_of_lt_of_le zero_lt_one (le_max_left _ _),lt_min hr hs,?_⟩
  intro P t d hP ht ht' hd hd'
  exact hAB (hM P ((le_max_right _ _).trans hP))
    (hCD (hu ⟨ht,lt_of_lt_of_le ht' (min_le_left _ _)⟩)
      (hv ⟨hd,lt_of_lt_of_le hd' (min_le_right _ _)⟩))

def testPower (u : Params) := u.1
def firstHeat (u : Params) := u.2.1
def lastHeat (u : Params) := u.2.2
def lastPower (u : Params) := exp 1 - u.2.2

theorem power_limit : Tendsto testPower regime atTop := tendsto_fst

theorem first_limit : Tendsto firstHeat regime (𝓝[>] 0) :=
  tendsto_fst.comp (tendsto_snd (f := (atTop : Filter ℝ)))

theorem last_limit : Tendsto lastHeat regime (𝓝[>] 0) :=
  tendsto_snd.comp (tendsto_snd (f := (atTop : Filter ℝ)))

theorem last_power_limit : Tendsto lastPower regime (𝓝 (exp 1)) := by
  have h := (last_limit.mono_right nhdsWithin_le_nhds).const_sub (exp 1)
  rwa [sub_zero] at h

theorem ratio_limit : Tendsto (fun u => lastHeat u / lastPower u) regime (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h := (last_limit.mono_right nhdsWithin_le_nhds).div last_power_limit (exp_ne_zero 1)
    rwa [zero_div] at h
  · filter_upwards [last_limit.eventually self_mem_nhdsWithin,
      last_power_limit.eventually (lt_mem_nhds (exp_pos 1))] with i hi hj using div_pos hi hj

end Six.SyncJoin.Setup
