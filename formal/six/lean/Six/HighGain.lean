import Six.HighTiming

/-! # The integral of the score coefficient on a compact interval -/

noncomputable section
namespace Six.SyncJoin.Setup

open Filter Set Real MeasureTheory Sync SyncComplement
open scoped Topology Interval

theorem finite_heat {P T y : ℝ} (hP : 0 < P) (hT : 0 < T) (hT' : T ≤ 1) (hy : 0 < y) :
    0 < P * Sync.h P T y ∧ P * Sync.h P T y ≤ 1 := by
  refine ⟨mul_pos hP (Sync.h_pos hP hT hy),?_⟩
  rw [mul_comm]
  exact ((le_div_iff₀ hP).mp (Sync.h_bound hP hT hy)).trans hT'

theorem integral_window {P T a b r : ℝ} (hP : 0 < P) (hT : 0 < T) (hT' : T ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (he : b < exp (-r)) :
    IntegrableOn (pathGain P T a b) (Icc (-r) r) ∧
    (∫ w in Icc (-r) r, pathGain P T a b w) ≤ 1 := by
  have hw (w : ℝ) (hw : w ∈ Icc (-r) r) : b ≤ exp w :=
    he.le.trans (exp_le_exp.mpr hw.1)
  have hc : ContinuousOn (pathGain P T a b) (Icc (-r) r) := by
    have hh := (Sync.h_cont hP hT).comp (Sync.s_cont hP hT ha hb)
      (fun _ hx => Sync.s_pos hP hT ha hb hx)
    have hmap : MapsTo exp (Icc (-r) r) (Ici b) := hw
    exact ((Sync.rate_cont hP hT ha hb).comp continuous_exp.continuousOn hmap).mul
      (continuousOn_const.mul (hh.comp continuous_exp.continuousOn hmap))
  have hi (w : ℝ) (hw : b ≤ exp w) : gainPrimitive P T a b w ∈ Icc (0:ℝ) 1 := by
    have hs := Sync.s_pos hP hT ha hb hw
    have hz := Sync.h_pos hP hT hs
    have hk := finite_heat hP hT hT' hs
    exact ⟨div_nonneg hk.1.le (add_pos one_pos hz).le,
      (div_le_one (add_pos one_pos hz)).mpr (hk.2.trans (le_add_of_nonneg_right hz.le))⟩
  have hr' := neg_le_self hr
  have hv := he.trans_le (exp_le_exp.mpr hr')
  refine ⟨hc.integrableOn_Icc,?_⟩
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hr',
    pathGain_interval hP hT ha hb he hv]
  exact (sub_le_self _ (hi _ he.le).1).trans (hi _ hv.le).2

end Six.SyncJoin.Setup
