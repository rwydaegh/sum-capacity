import Six.HotCharge

/-! # Fixing the terminal cost directly from the selected label table

The table fixes this cost before the two rows are constructed.
Any later record of the residual inequalities gives the same law.
-/

noncomputable section
namespace Six.TerminalRows

open Letters.Channel PilotCharge FrameLabel FramePilotRef Comparison Real Finset Frames
  MeasureTheory ProbabilityTheory InformationTheory CostLow FrameClean HotAxes
open scoped ENNReal ProbabilityTheory Classical

variable {n : ℕ} (x : Word n) {P R : Space n →ₗ[ℝ] Space n} (a : Planes.Decomposition P R)
    (w : ℝ) (j : Bool) (v : Reference) {δ : ℝ}
    {k : Constants} (b : Heats) {t : Scales k v}
    (T : Table t x a w j)

local notation "F" => design a w j x v
local notation "A" => lowSet x a w j v
local notation "p" => pilotSplit x F A (selected x a w j v)

def terminalReading :=
  HotAugment.add (((law x k F) ⊗ₘ PilotSeed.weightKernel T.s T.hw).map
    (HotDraw.base x k F T.s p)) b.D b.D (b.D-k.θ)

def TD := 2 * (divergence (terminalReading x a w j v b T) (v.p+b.D)).toReal

theorem TD_nonneg : 0 ≤ TD x a w j v b T :=
  mul_nonneg zero_le_two ENNReal.toReal_nonneg

variable {i z : Row} (h : PilotCharge.Record x k (design a w j x v) T.s v i z)

theorem TD_eq : TD x a w j v b T = hotCost x a w j v b T h := by
  have he : PilotSeed.weightKernel T.s T.hw = weights x k F T.s h := by
    ext y : 1
    rfl
  unfold TD terminalReading
  rw [he]
  rfl

theorem table_budget (f : Frame) (u : ℝ)
    (hv : Valid v δ) (hτ : 0 < k.θ+u) (hτ' : k.θ+u < 1)
    (hR : i.R = charge (x := x) (d := a) (w := w) (j := j) (v := v) (k := k) u)
    (hd : i.D₁ = T.dev 1) (hd' : i.D₁ ≤ k.res*residual v i z)
    (hT : i.TD = TD x a w j v b T) (hr : Nonempty (PilotCharge.Record x k F T.s v i z)) :
    Budget v k b f i z u (observedLow x a w j v (b.D+4) 1) := by
  obtain ⟨r⟩ := hr
  exact measured_budget x a w j v b T r f u hv hτ hτ' hR hd hd'
    (hT.trans (TD_eq x a w j v b T r))

end Six.TerminalRows
