import Six.HighJoint
import Six.HighDistance
import Six.HighPrice

/-! # The two observations on one probability space -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim HighShared CrossWeak
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment
local notation "q" => Design.dimV F
local notation "m" => Fintype.card (parts d w (!j))
local notation "l" => Fintype.card (weak d w j)
local notation "p" => Fintype.card (TerminalRows.lowSet x d w j v)

abbrev Paired := T.TestPoint × Space q
abbrev TrialPoint := T.Paired × (Space l × Space m) × Space p

variable (ξ : T.disclosure.experiment.Ω → Space n) (b : Heats)
local notation "a" => dA k v b
local notation "c" => dE v b

def trialWeak (z : T.TrialPoint) := T.weakReading z.1.1 + z.2.1.1

def trialInput (z : T.TrialPoint) := T.baseHigh ξ a c z.1.1 +
  warmNoise d w j c (T.shifted z.1.1.1.1) + z.2.1.2

def trialNew (z : T.TrialPoint) := T.baseHigh ξ a c z.1.1 +
  warmNoise d w j c z.1.2 + z.2.1.2

def trialLow (z : T.TrialPoint) := lowSignal d w j x v (T.fullPilot ξ z.1.1) + z.2.2

theorem trial_meas (L : (e).Ω → Tag x F) (hl : (e).labels = MeasurableSpace.comap L inferInstance)
    (hp : T.knownPilot ξ) (hm : Measurable L) (hz : Measurable ξ) :
    Measurable T.trialWeak ∧ Measurable (T.trialInput ξ b) ∧ Measurable (T.trialNew ξ b) ∧
      Measurable (T.trialLow ξ) ∧ Measurable (T.basePair ξ a c) := by
  have he := (T.obs_meas L ξ hm hz).comap_le
  have hbase := (T.base_known ξ a c L hl hp).mono he le_rfl
  have hv := (T.low_known L ξ hl hp).mono he le_rfl
  have hn : Measurable (warmNoise d w j c) :=
    ((insertion d w (!j)).continuous_of_finiteDimensional.measurable.comp
      (restriction d w j).continuous_of_finiteDimensional.measurable).const_smul c
  have hx : Measurable (fun z : T.TrialPoint => T.baseHigh ξ a c z.1.1) :=
    hbase.snd.comp measurable_fst.fst
  exact ⟨(hbase.fst.comp measurable_fst.fst).add measurable_snd.fst.fst,
    (hx.add ((hn.comp T.shifted_meas).comp measurable_fst.fst.fst.fst)).add measurable_snd.fst.snd,
    (hx.add (hn.comp measurable_fst.snd)).add measurable_snd.fst.snd,
    (hv.comp measurable_fst.fst).add measurable_snd.snd,hbase⟩

end Six.FrameClean.Table
