import Six.MeanDegradeInfo
import Six.MeanDegradeHot
import Six.HotTable

/-! The two noise comparisons for the selected table. The shared
coordinates use the E scale even if their residual variance vanishes.
The remaining high coordinates use the B scale. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel GaussianInputs
  Real PilotCharge Comparison HotAxes FrameLabel Frames FrameClean TerminalRows CostLow
open scoped ENNReal Classical

variable {n : ℕ} (x : Word n) {P R : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P R)
    (w : ℝ) (j : Bool) (v : Reference) (k : Constants) (b : Heats)

local notation "F" => design d w j x v
local notation "A" => lowSet x d w j v
local notation "p" => pilotSplit x F A (selected x d w j v)

def frameScale (i : Fin (F).dimV) :=
  if tag d w ((Fintype.equivFin (parts d w j)).symm i).val = (true,true)
  then scaleE v b else scaleB k v b

theorem frameScale_cases (i : Fin (F).dimV) :
    frameScale x d w j v k b i = scaleB k v b ∨ frameScale x d w j v k b i = scaleE v b := by
  unfold frameScale
  split <;> simp

theorem end_pos : 0 < 1+b.ξend :=
  pos_of_mul_pos_left (lt_of_lt_of_le (by have := b.ξ_pos; positivity) b.noise) b.ell_pos.le

variable {δ : ℝ} {t : Scales k v}
    (T : Table t x d w j) {i z : Row} (h : PilotCharge.Record x k (design d w j x v) T.s v i z)

local notation "r" => frameScale x d w j v k b

def hotLoss :=
  2 * (divergence (HotAugment.add
    ((HotDraw.means x k F T.s h p).map (scaled (F).basis r)) b.H b.H b.H)
    (v.p+k.θ+b.H)).toReal

theorem hot_degrade (hv : Valid v δ) (hc : b.H ≤ b.D-k.θ) (ha : b.H ≤ b.D)
    (hB : b.H ≤ b.D/scaleB k v b) (hE : b.H ≤ b.D/scaleE v b) :
    TD x d w j v b T ≤ hotLoss x d w j v k b T h := by
  have hd (l : Fin (F).dimV) : b.H ≤ b.D / (r) l := by
    rcases frameScale_cases x d w j v k b l with he|he <;> rw [he] <;> assumption
  have hr (l : Fin (F).dimV) : 0 < (r) l := by
    by_contra! hle
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos (b.H_pos.le.trans ha) hle))
      (b.H_pos.trans_le (hd l))
  rw [TD_eq x d w j v b T h]
  exact hot (F).basis r (HotDraw.means x k F T.s h p) hr b.H_pos
    (add_pos (add_pos hv.hp t.θ_pos) b.H_pos) ha hc hd
    (HotDraw.low_moment x k F T.s h p
      (pilot_normal x F A (selected x d w j v) k.θ)
      (pilot_add x F A (selected x d w j v)) t.θ_pos)

theorem table_info (u : ℝ)
    (hB : 1+3*b.ξ ≤ (1+b.ξend)*scaleB k v b) (hE : 1+3*b.ξ ≤ (1+b.ξend)*scaleE v b) :
    terminalInfo x k F T.s h u b r ≤ trialMean x k F T.s h u b := by
  have he (l : Fin (F).dimV) : 1+3*b.ξ ≤ (1+b.ξend)*(r) l := by
    rcases frameScale_cases x d w j v k b l with ha|ha <;> rw [ha] <;> assumption
  exact terminal_degrade x k F T.s h u b r (fun l =>
    pos_of_mul_pos_right (lt_of_lt_of_le (by have := b.ξ_pos; positivity) (he l))
      (end_pos b).le) he

end Six.MeanDegrade
