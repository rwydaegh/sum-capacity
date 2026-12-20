import Six.DirectSimJointLow

/-! Full joint law on the original experiment. The low pilot remains
attached to the pair used for the weak transport minimum. -/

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
    {i z : Row} (h : PilotCharge.Record x k (design d w j x v) T.s v i z)
    {R : T.disclosure.experiment.Ω → unitInterval} {δ : ℝ}

set_option maxHeartbeats 600000 in
theorem originalLawLow_eq (hv : Valid v δ)
    (hz : MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (hs : T.meanFromPilot ξ R) :
    T.originalLawLow ξ a c b =
      (((T.withReadings h).map (fun u =>
        (T.basePair ξ a c u,lowSignal d w j x v (T.fullPilot ξ u)))).prod
        (((weakExtra d w j v k b).prod (normal m b.d)).prod (normal p (1-k.θ)))).map
          (fun z => z.1 + z.2) := by
  have hh (i : Fin l) : 1 ≤ weakHeat d w j v k b i :=
    le_trans (by linarith only [b.H_pos,b.D_ge]) (weak_margin v k b d w j hv i)
  have he := keep_aggregate (normal m b.d) (normal p (1-k.θ)) (weakHeat d w j v k b)
    (X := T.refreshedTriple ξ a c) (U := T.unitNoise) (Y := T.originalTriple ξ a c)
    hh (T.originalTriple_meas ξ a c hz.measurable.snd.fst) (T.refreshed_triple ξ a c h hz hs)
  exact he.symm

end Six.FrameClean.Table
