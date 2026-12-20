import Six.HighPhysicalTarget
import Six.HighCaps
import Six.HighRates
import Six.SyncHotReorder
import Six.SyncJoinPhysical

/-! # The joint entropy estimate for the actual target coordinates -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Real Comparison Letters.Channel SyncJoin SyncComplement
  PhasePrice TerminalRows FrameParameters FrameLabel

variable {B R : ℝ} {C : Setup.Calibration B R} (u : Setup.Schedule C) (q : u.Price)
  (a : Choice (u.data q)) {v : Reference} {δ : ℝ}
  {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
  (w : ℝ) (j : Bool) (x : Word n) (hv : Valid v δ)
  (h : Limits a.k v a.b u.M (min u.δ u.T) C.margin)

local notation "s" => clocks u d w j x hv h
local notation "F" => design d w j x v
local notation "L" => lowSet x d w j v
local notation "U" => selected x d w j v
local notation "A" => lowMap x F L U
local notation "B₁" => sideMap x F L U

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ}
  (X : Ω → Space (pilotSize d w j + highSize d w j)) (Ynoise : Ξ → Space (pilotSize d w j + highSize d w j))

set_option maxHeartbeats 650000 in
theorem actual_residual (hl : u.Long) (hN : q.N ≤ u.M)
    (cap : Setup.Caps C.base Setup.fixedBand)
    (hw : Setup.Window (pilotSize d w j) (highSize d w j) ν Ynoise C.base Setup.fixedBand)
    (hs : ∀ i, AxisBound C.margin ((s).L i)) :
    (s).ResidualEstimates (μ := μ) (ν := ν) C.accuracy A B₁ X Ynoise hs (v.p+a.k.θ) a.b.H := by
  have he : a.b.η₀ < u.δ/exp 1 := a.width
  have hf := clocks_fit u d w j x hv h he
  have hb := actual_bounds u d w j x hv h hl he q hN
  have hd : a.b.H = 3*q.β := a.fixed.2.2.2.2
  rw [hd]
  apply (s).physical (μ := μ) C.accuracy hs X A B₁ hw hf.range cap u.σ u.absorb hf.speeds hb
  intro Y
  exact (SyncHot.reorder x F L U Y.p.dist (measurable_of_finite Y.X) (v.p+a.k.θ) (3*q.β)).symm

end Six.MeanDegrade
