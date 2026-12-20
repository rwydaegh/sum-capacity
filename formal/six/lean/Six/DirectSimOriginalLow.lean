import Six.DirectSimOriginal

/-! The original pilot experiment with both independent side noises
and the additional low heat. -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim HighShared HeatBlocks
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "e" => T.disclosure.experiment
local notation "m" => Fintype.card (parts d w (!j))
local notation "l" => Fintype.card (weak d w j)
local notation "p" => Fintype.card (TerminalRows.lowSet x d w j v)

variable (ξ : T.disclosure.experiment.Ω → Space n) (a c : ℝ) (b : Heats)

abbrev OriginalPoint := (e).Ω × (Space l × Space m) × Space p

def originalBase : Measure T.OriginalPoint :=
  (e).law.prod (((gaussian (DirectSim.basis l) (weakHeat d w j v k b)).prod
    (normal m b.d)).prod (normal p (1-k.θ)))

instance originalBase_probability : IsProbabilityMeasure (T.originalBase b) := by
  unfold originalBase
  infer_instance

def originalX (ω : T.OriginalPoint) := T.originalPair ξ a c ω.1 + ω.2.1

def originalU (ω : T.OriginalPoint) :=
  lowSignal d w j x v (T.pilotWord ξ ω.1) + ω.2.2

def originalLawLow :=
  (T.originalBase b).map (fun ω => (T.originalX ξ a c ω,T.originalU ξ ω))

theorem originalX_meas (hz : Measurable ξ) : Measurable (T.originalX ξ a c) :=
  ((T.original_meas ξ a c hz).comp measurable_fst).add measurable_snd.fst

theorem originalU_meas (hz : Measurable ξ) : Measurable (T.originalU ξ) := by
  have hw := (measurable_of_finite x.X).comp (e).msg_meas
  have hh := (lowSignal d w j x v).continuous_of_finiteDimensional.measurable
  exact ((hh.comp (hw.add (hz.const_smul (Real.sqrt k.θ)))).comp measurable_fst).add
    measurable_snd.snd

end Six.FrameClean.Table
