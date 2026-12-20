import Six.MeanDegradeFlow
import Six.MeanDegradeStopLive

/-! Transform the signed endpoint of the trial flow back to the
joint law used in the initial comparison. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameBridge Frames FrameLabel FrameClean CrossWeak
  TerminalRows HeatBlocks EntranceReal EntranceReal.Stop
open scoped ENNReal Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) (b : Heats)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Ω → Space (pilotSize d w (!j) + highSize d w (!j)))
    (c₀ : ℝ) (hf : Measurable F) (hi : MemLp F 2 μ) (y : Word n)
    {i z : Row} {f : Frame}

local notation "σ" => EntranceReal.Stop.axes d w (!j) y v
local notation "ha" => stop_add d w (!j) y v
local notation "hc" => stop_smul d w (!j) y v
local notation "row" => assigned d w (!j)
local notation "E" => FrameLabel.direct d w (!j)
local notation "H" => factors row k v b
local notation "V" => RealFlow.extend row (fun _ => 1) (amp k v b b.ell)
local notation "e" => T.disclosure.experiment
local notation "m" => highSize d w (!j)
local notation "dimP" => pilotSize d w (!j)
local notation "A" => beforePair (slots d w (!j)) (r := m) F (signed c₀ (basePilot D))
local notation "W" => alongside (p := dimP) F (signed c₀ (baseHigh D b))

local notation "I" => replacement D b F c₀ y hf hi
local notation "S" => RealFlow.extend row (kept d w k v) (fun _ => 2*b.d)
local notation "M" => RealFlow.Input.centers I row E k v b (fun _ => 1) b.ell

set_option maxHeartbeats 850000 in
theorem replacement_stop {δ : ℝ} (hv : Valid v δ) (hsgn : c₀^2 = 1)
    (J : CostLow.Joined (T.originalBase b)
      (T.originalX D.ξ (dA k v b) (dE v b)) (T.originalU D.ξ)
      (v.t + WeakNoise.variance k v b) (1+v.p) (TerminalRows.allowance v k f z i)) :
    ((readingLaw E S (μ.prod (e).law) (rootMap E H ∘ M)).map σ).map MeasurableEquiv.prodAssoc =
      initialLaw d w (!j) k v b (μ.prod J.law) (Prod.fst ∘ A) (Prod.snd ∘ A) W := by
  have hm := (I).measurable row E k v b (fun _ => 1) b.ell
  have hp : ∀ l, 0 < (V) l := RealFlow.extend_pos row (fun _ _ => one_pos)
    (fun l => (amplitudes k v b hv l).2.1)
  have hh (z : Ω × (e).Ω) :
      σ (rootMap E H ((I).X z + FineRotation.diag E V ((I).Q z))) = signedTrial D b F c₀ z := by
    have hu := rescaled σ ha hc E H V (factors_pos row k v b hv) hp
      (staticMap (slots d w (!j)) m (F z.1)) (c₀ • opposite D b z.2)
    rw [map_smul (moving σ ha hc E H V)] at hu
    exact hu
  exact trial_stop (μ := μ) D b F c₀ J y σ S hsgn hf ((rootMap E H).continuous.measurable.comp hm)
    rfl (private_end d w (!j) k v b) (common_end d w (!j) k v b)
    (active_end d w (!j) k v b) (congrArg (Measure.map · (μ.prod (e).law))
      (funext hh))

end Six.MeanDegrade
