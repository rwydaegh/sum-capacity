import Six.HighResidual
import Six.MeanDegradeConditions

/-! # The finite tests apply to every physical coupling of the measured pilot -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Real Comparison Letters.Channel SyncJoin SyncComplement
  PhasePrice TerminalRows FrameParameters FrameLabel FrameClean

variable {B R : ℝ} {C : Setup.Calibration B R} (u : Setup.Schedule C) (q : u.Price)
  (a : Choice (u.data q)) {v : Reference} {δ : ℝ}
  {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} {d : Planes.Decomposition P Q}
  {w : ℝ} {j : Bool} {x y : Word n} (hv : Valid v δ)
  (h : Limits a.k v a.b u.M (min u.δ u.T) C.margin)
  {t : Scales a.k v} {T : Table t x d w j} (D : T.PilotDraw)
  (U : Table t y d w (!j)) (f : Frame) (i z : Row) (c₀ : ℝ)

local notation "s" => clocks u d w (!j) y hv h
local notation "F" => design d w (!j) y v
local notation "r" => frameScale y d w (!j) v a.k a.b

theorem sync_ready (hl : u.Long) (hN : q.N ≤ u.M) (cap : Setup.Caps C.base Setup.fixedBand)
    (hs : ∀ l, AxisBound C.margin ((s).L l)) :
    SyncReady D U a.b f i z c₀ s C hs := by
  intro J hY hw
  exact actual_residual (μ := source y a.k F U.s hY) (ν := J.law)
    u q a d w (!j) y hv h (input y a.k F U.s r) (signed c₀ (physical D a.b s)) hl hN cap hw hs

end Six.MeanDegrade
