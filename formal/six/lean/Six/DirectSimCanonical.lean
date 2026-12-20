import Six.DirectSimOriginal
import Six.DirectSimAggregate
import Six.DirectSimEndpoint

/-! The canonical pair for the weak transport minimum, expressed on the
original experiment with fresh independent weak and high Gaussians. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs

variable {l m : ℕ} (μ : Measure (Space l × Space m)) [IsProbabilityMeasure μ]
    (L : Measure (Space l)) [IsProbabilityMeasure L]
    (H : Measure (Space m)) [IsProbabilityMeasure H]

theorem added_snd :
    ((μ.prod (L.prod H)).map (fun z => z.1 + z.2)).snd =
      (μ.snd.prod H).map (fun z => z.1 + z.2) := by
  have hp : MeasurePreserving (Prod.map Prod.snd Prod.snd) (μ.prod (L.prod H))
      (μ.snd.prod H) :=
    (measurable_snd.measurePreserving μ).prod (measurePreserving_snd (μ := L) (ν := H))
  erw [Measure.snd,Measure.map_map measurable_snd (measurable_fst.add measurable_snd),
    ← hp.map_eq,Measure.map_map (measurable_fst.add measurable_snd) hp.measurable]
  rfl

end Six.DirectSim

namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim HighShared HeatBlocks
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment
local notation "m" => Fintype.card (parts d w (!j))
local notation "l" => Fintype.card (weak d w j)

variable (ξ : T.disclosure.experiment.Ω → Space n) (a c : ℝ) (b : Heats)
    {i z : Row} (h : PilotCharge.Record x k (design d w j x v) T.s v i z)
    {R : T.disclosure.experiment.Ω → unitInterval} {δ : ℝ}

local notation "V" => weakHeat d w j v k b
local notation "ν" => gaussian (DirectSim.basis l) V
local notation "A" => T.originalPair ξ a c

def originalLaw :=
  (((e).law.map A).prod ((ν).prod (normal m b.d))).map (fun z => z.1 + z.2)

theorem original_snd (hz : Measurable ξ) :
    (T.originalLaw ξ a c b).snd =
      (((e).law.map (fun ω => highSignal d w j a 0 (T.pilotWord ξ ω) +
        warmNoise d w j c (T.directMean ω))).prod (normal m b.d)).map (fun z => z.1 + z.2) := by
  have hm := T.original_meas ξ a c hz
  let : IsProbabilityMeasure ((e).law.map A) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [originalLaw,added_snd,Measure.snd,Measure.map_map measurable_snd hm]
  rfl

set_option maxHeartbeats 600000 in
theorem endpoint_original (hv : Valid v δ)
    (hz : MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (hs : T.meanFromPilot ξ R) :
    endpoint d w j v k b ((T.withReadings h).map (T.basePair ξ a c)) =
      T.originalLaw ξ a c b := by
  have hm := T.original_meas ξ a c hz.measurable.snd.fst
  let : IsProbabilityMeasure ((e).law.map A) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hh (i : Fin l) : 1 ≤ (V) i :=
    le_trans (by linarith only [b.H_pos,b.D_ge]) (weak_margin v k b d w j hv i)
  have hr := aggregate (normal m b.d) V (X := T.refreshedPair ξ a c) (G := T.unitNoise)
    hh (T.refreshed_law ξ a c h hz hs)
  exact hr

end Six.FrameClean.Table
