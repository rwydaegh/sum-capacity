import Six.MeanDegradeFlowStop
import Six.MeanDegradeInput

/-! The physical initial reading at the same pilot and label used by
the trial. All moments and measurability assumptions at the entropy
endpoint follow from the joined word and the direct input. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameBridge FrameLabel FrameClean CrossWeak
  TerminalRows HeatBlocks SyncJoin EntranceReal EntranceReal.Stop
open scoped ENNReal Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} {U : Table t y d w (!j)}
    (D : T.PilotDraw) (b : Heats)
    {f : Frame} {i z : Row} (c₀ : ℝ)
    (J : CostLow.Joined (T.originalBase b)
      (T.originalX D.ξ (dA k v b) (dE v b)) (T.originalU D.ξ)
      (v.t + WeakNoise.variance k v b) (1+v.p) (TerminalRows.allowance v k f z i))
    (h : PilotCharge.Record y k (design d w (!j) y v) U.s v i z)

local notation "G" => design d w (!j) y v
local notation "rsQ" => frameScale y d w (!j) v k b
local notation "X" => input y k G U.s rsQ
local notation "μX" => source y k G U.s h
local notation "hx" => input_meas y k G U.s h rsQ
local notation "ix" => input_lp y k G U.s h rsQ
local notation "W" => replacement D b X c₀ y hx ix
local notation "dP" => pilotSize d w (!j)
local notation "dH" => highSize d w (!j)
local notation "A₀" => beforePair (slots d w (!j)) (r := dH) X (signed c₀ (basePilot D))
local notation "Y₀" => alongside (p := dP) X (signed c₀ (baseHigh D b))

set_option maxHeartbeats 650000 in
theorem stop_moments :
    Measurable A₀ ∧ Measurable Y₀ ∧ MemLp Y₀ 2 ((μX).prod J.law) := by
  have hb : Measurable (basePilot D) := (bare_meas D).comp measurable_fst.fst.fst
  have hw : Measurable (baseHigh D b) :=
    (T.originalX_meas D.ξ (dA k v b) (dE v b) D.measurable).snd.comp measurable_fst.fst
  have hj : MemLp (baseHigh D b) 2 J.law :=
    (T.originalX_lp D.ξ (dA k v b) (dE v b) b D.joint).snd.comp_measurePreserving J.original
  refine ⟨before_meas (slots d w (!j)) (r := dH) hx (hb.const_smul c₀),
    alongside_meas (p := dP) hx (hw.const_smul c₀),?_⟩
  exact (((ix).continuousLinearMap_comp (sndMap dP dH)).comp_fst J.law).add
    ((hj.const_smul c₀).comp_snd μX)


local notation "row" => assigned d w (!j)
local notation "e" => FrameLabel.direct d w (!j)
local notation "σ" => EntranceReal.Stop.axes d w (!j) y v
local notation "S" => RealFlow.extend row (kept d w k v) (fun _ => 2*b.d)
local notation "R" => rootMap e (factors row k v b)
local notation "M" => RealFlow.Input.centers W row e k v b (fun _ => 1) b.ell

set_option maxHeartbeats 900000 in
theorem table_stop {δ : ℝ} (hv : Valid v δ) (hsgn : c₀^2 = 1) :
    ((readingLaw e S ((μX).prod T.disclosure.experiment.law) (R ∘ M)).map σ).map
        MeasurableEquiv.prodAssoc =
      initialLaw d w (!j) k v b ((μX).prod J.law) (Prod.fst ∘ A₀) (Prod.snd ∘ A₀) Y₀ :=
  replacement_stop D b X c₀ hx ix y hv hsgn J

end Six.MeanDegrade
