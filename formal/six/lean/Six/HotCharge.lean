import Six.HotFinite
import Six.HotMarginal

/-! # The measured terminal cost

The row uses twice the conditional divergence in ordinary nats.
It is finite even though the disclosed means need not take finitely
many values. The amount charged in the low coupling is exactly this
quantity before the side observation is degraded.
-/

noncomputable section
namespace Six.TerminalRows

open Letters.Channel PilotCharge FrameLabel FramePilotRef Comparison Real Finset Frames
  MeasureTheory ProbabilityTheory InformationTheory CostLow FrameClean HotAxes
open scoped ENNReal ProbabilityTheory Classical

variable {n : ℕ} (x : Word n) {P R : Space n →ₗ[ℝ] Space n} (a : Planes.Decomposition P R)
    (w : ℝ) (j : Bool) (v : Reference) {δ : ℝ}
    {k : Constants} (b : Heats) {i z : Row} {t : Scales k v}
    (T : Table t x a w j) (h : PilotCharge.Record x k (design a w j x v) T.s v i z)

local notation "F" => design a w j x v
local notation "A" => lowSet x a w j v
local notation "p" => pilotSplit x F A (selected x a w j v)
local notation "σ" => HotDraw.terminal x k F T.s h p b.D

def hotCost := 2 * (divergence σ (v.p+b.D)).toReal

theorem hotCost_nonnegative : 0 ≤ hotCost x a w j v b T h :=
  mul_nonneg zero_le_two ENNReal.toReal_nonneg

theorem hotCost_exact (hv : Valid v δ) :
    divergence σ (v.p+b.D) = ENNReal.ofReal (hotCost x a w j v b T h / 2) := by
  have hD : 1 < b.D := by linarith only [b.H_pos,b.D_ge]
  have hc : 0 < b.D-k.θ := sub_pos.mpr (k.θ_le.trans_lt hD)
  have he : (observedLow x a w j v (b.D+4) b.D).snd = (σ).snd :=
    (HotDraw.measured x k F T.s h A (selected x a w j v) b.D t.θ_pos hD.le).1.trans
      (HotDraw.same x k F T.s h p b.D)
  have hd := observedLow_divergence x a w j v hv (show 0 < b.D+4 by linarith)
    (show 0 < b.D by linarith)
  rw [CostLow.split, he] at hd
  have hm := (ENNReal.add_ne_top.mp (hd.trans_ne ENNReal.ofReal_ne_top)).1
  have hi := HotDraw.low_moment x k F T.s h p
    (pilot_normal x F A (selected x a w j v) k.θ)
    (pilot_add x F A (selected x a w j v)) t.θ_pos
  have hf : divergence σ (v.p+b.D) ≠ ∞ := by
    rw [CostLow.split]
    exact ENNReal.add_ne_top.mpr ⟨hm,HotDraw.finite_info _ hc hi⟩
  rw [hotCost,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),ENNReal.ofReal_toReal hf]

variable (f : Frame) (u : ℝ)

theorem measured_budget (hv : Valid v δ) (hτ : 0 < k.θ+u) (hτ' : k.θ+u < 1)
    (hR : i.R = charge (x := x) (d := a) (w := w) (j := j) (v := v) (k := k) u)
    (hd : i.D₁ = T.dev 1) (hd' : i.D₁ ≤ k.res*residual v i z)
    (hT : i.TD = hotCost x a w j v b T h) :
    Budget v k b f i z u (observedLow x a w j v (b.D+4) 1) := by
  refine budget x a w j v k b f i z u T h hv hτ hτ' hR hd hd' ?_
  rw [hT,← hotCost_exact x a w j v b T h hv]
  exact HotDraw.terminal_bound x k F T.s h p b.D (by linarith only [b.H_pos,b.D_ge]) _

end Six.TerminalRows
