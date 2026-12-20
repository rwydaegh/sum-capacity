import Six.DirectSimReplace
import Six.HighMeasured

/-! On the actual experiment, replace the opposite high part of the
pilot with the independent noise from the first disclosure. Retain the
other two independent Gaussian increments in their receiver order. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Concatenation
  Comparison FrameLabel Frames TerminalRows PilotCharge AngleBridge AngleGeometry FrameBridge Real
open scoped Classical RealInnerProductSpace

section Group

variable {Ω A U V W I J : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace I]
    [MeasurableSpace J] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : Measure A}
    [IsProbabilityMeasure α] {ν : Measure U} [IsProbabilityMeasure ν]
    {β : Measure V} [IsProbabilityMeasure β] {γ : Measure W} [IsProbabilityMeasure γ]
    {ρ : Measure I} {η : Measure U} (κ : Measure J)
    [IsProbabilityMeasure κ] {M : Ω → A} {Z : Ω → U} {F : U × V → U} {G : W → I}

theorem readings_joint
    (hm : MeasurePreserving (fun ω => (M ω,Z ω)) μ (α.prod ν))
    (hf : MeasurePreserving F (ν.prod β) η)
    (hg : MeasurePreserving G γ ρ) :
    MeasurePreserving (fun z : ((Ω × J) × V) × W =>
      ((M z.1.1.1,F (Z z.1.1.1,z.1.2)),G z.2,z.1.1.2))
      (((μ.prod κ).prod β).prod γ) ((α.prod η).prod (ρ.prod κ)) := by
  have hp := ((MeasurePreserving.id α).prod hf).comp
    ((measurePreserving_prodAssoc α ν β).comp (hm.prod (MeasurePreserving.id β)))
  have ht := (hg.prod (MeasurePreserving.id κ)).comp Measure.measurePreserving_swap
  exact ((hp.prod ht).comp (regroup_law μ κ β γ)).comp (measurePreserving_prodAssoc (μ.prod κ) β γ)

end Group

end Six.DirectSim

namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs
  Comparison FrameLabel Frames TerminalRows PilotCharge AngleBridge AngleGeometry FrameBridge
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment
local notation "l" => Fintype.card (DirectSim.weak d w j)

def pilotNoise (Z : (e).Ω → Space n) (ω : T.TestPoint) :=
  DirectSim.replace d w j k.θ (Z ω.1.1.1) ω.1.2

def unitNoise (ω : T.TestPoint) := DirectSim.unpack d w j ω.2

variable {i z : Row} (h : PilotCharge.Record x k (design d w j x v) T.s v i z)
    {Z : T.disclosure.experiment.Ω → Space n} {R : T.disclosure.experiment.Ω → unitInterval}

theorem readings_noise
    (hz : MeasurePreserving (fun ω => ((e).msg ω,Z ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume))) :
    MeasurePreserving (fun ω : T.TestPoint =>
      (((e).msg ω.1.1.1,T.pilotNoise Z ω),T.unitNoise ω,ω.1.1.2))
      (T.withReadings h)
      ((x.p.dist.prod (normal n k.θ)).prod ((normal l 1).prod (normal (F).dimV h.r))) := by
  have hf : MeasurePreserving Prod.fst
      ((stdGaussian (Space n)).prod (volume : Measure unitInterval)) (stdGaussian (Space n)) :=
    ⟨measurable_fst, Measure.fst_prod⟩
  have hp : MeasurePreserving (fun ω => ((e).msg ω,Z ω)) (e).law
      (x.p.dist.prod (stdGaussian (Space n))) :=
    ((MeasurePreserving.id x.p.dist).prod hf).comp hz
  have hj := DirectSim.readings_joint (M := (e).msg) (Z := Z) (normal (F).dimV h.r) hp
    (DirectSim.replace_law d w j k.θ) (DirectSim.unpack_noise d w j 1)
  exact hj

end Six.FrameClean.Table
