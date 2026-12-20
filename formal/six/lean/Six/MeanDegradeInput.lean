import Six.MeanDegradeCenter
import Six.MeanDegradeMaps
import Six.MeanDegradeTable

/-! The synchronized input for the selected table, with explicit
projections for the hot cost. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel GaussianInputs
  Real Comparison SyncJoin HotAxes FrameClean FrameLabel TerminalRows PilotCharge
open scoped ENNReal Classical

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j)
    (a : Fin d.dimV → ℝ)

local notation "μ" => source x k d s h
local notation "P" => SyncJoin.pilot x k d
local notation "V" => SyncJoin.signal x k d s a

def input := join P V

include h in
theorem input_meas : Measurable (input x k d s a) :=
  join_meas (pilot_meas x k d) (signal_meas x k d s h a)

theorem input_lp : MemLp (input x k d s a) 2 μ :=
  join_lp (pilot_meas x k d) (signal_meas x k d s h a)
    (pilot_lp x k d s h) (signal_lp x k d s h a)

theorem input_center (hθ : 0 < k.θ) : (∫ z, input x k d s a z ∂μ) = 0 := by
  let L := (unstack d.dimK d.dimV).symm.toContinuousLinearMap
  have hp := (pilot_lp x k d s h).integrable (by norm_num)
  have hv := (signal_lp x k d s h a).integrable (by norm_num)
  change (∫ z, L (P z,V z) ∂μ) = 0
  rw [L.integral_comp_comm (hp.prodMk hv), integral_pair hp hv,
    pilot_center x k d s h hθ, signal_center x k d s h a hθ]
  exact map_zero L

end Six.MeanDegrade
