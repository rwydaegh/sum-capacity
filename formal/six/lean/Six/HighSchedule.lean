import Six.HighTiming
import Six.HighSpeed
import Six.HighRange

/-! # The common clock estimates in arbitrary dimension

The two bounds on the last clock also hold if there are no low
axes. To obtain them use a single scalar test at the chosen cutoff.
-/

noncomputable section
namespace Six.SyncJoin.Setup.Schedule

open Real Sync SyncComplement Set Filter MeasureTheory SyncSeparation
open scoped Topology Interval

variable {B R : ℝ} {C : Calibration B R} (u : Schedule C)
  {n m : ℕ} (s : Setup n m)

structure Fits : Prop where
  power : ∀ i, u.M ≤ s.P i
  start : ∀ i, s.t i < u.δ
  last : s.d < u.δ
  total : s.q+s.d = exp 1
  time : s.T = u.T

variable {u s}

namespace Fits

variable (h : u.Fits s)
local notation "a" => C.margin.lam

include h in
theorem test : Scalar C u.r u.σ u.M u.T (u.δ/2) s.d s.q := by
  have he := u.fits u.M (u.δ/2) s.d le_rfl (half_pos u.hδ)
    (half_lt_self u.hδ) s.hd h.last
  rwa [← h.total,add_sub_cancel_right] at he

include h in
theorem axis (i : Fin n) : Scalar C u.r u.σ (s.P i) s.T (s.t i) s.d s.q := by
  have he := u.fits _ _ _ (h.power i) (s.ht i) (h.start i) s.hd h.last
  rwa [← h.total,add_sub_cancel_right,← h.time] at he

include h in
theorem early : s.early :=
  Real.log_lt_log (div_pos s.hd (s.hd.trans_le s.hdq)) h.test.early

include h in
theorem bounded (i : Fin (n+m)) : AxisBound C.margin (s.L i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [L,cat_left]
    exact (h.axis j).axis.le
  · rw [L,cat_right]
    trivial

include h in
theorem floor (i : Fin n) : 2 ≤ s.a i := (h.axis i).levels.power.1

include h in
theorem range : s.Range a fixedBand := by
  refine s.in_range a h.early (fun i => (h.axis i).levels.close) ?_
  intro w hw
  exact C.accel w ⟨hw.1,hw.2.trans (log_le_log (by norm_num) (by norm_num))⟩

include h in
theorem wide_rates (w : ℝ) (hw : w ∈ wide) (i : Fin (n+m)) :
    1/100 ≤ (s.run a i).rate w ∧
    (s.run a i).h w ∈ Icc (0:ℝ) 1 ∧ s.oppositeHeat a w i ∈ Icc (1/4:ℝ) 5 ∧
    1/100 ≤ SyncJoin.speed (s.run a i) w ∧ 1/100 ≤ s.rates a w i :=
  s.wide_speed a C.margin.hlam.le (fun j => (h.axis j).levels) w hw i

include h in
theorem mismatch (i : Fin n) (w : ℝ) (hw : w ∈ wide) :
    |SyncComplement.drift (s.P i) s.T (s.t i/s.a i) (s.d/s.q) (exp w) - a*bump w| ≤ u.σ := by
  have hh := (h.axis i).drift _ (wide_exp hw)
  rw [log_exp] at hh
  exact hh

end Fits
end Six.SyncJoin.Setup.Schedule
