import Six.DirectSimReadings
import Six.DirectSimActual

/-! On every extension preserving the measured experiment, the noisy
input side of the high-coordinate coupling is exactly the target. -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs DirectSim
  Comparison FrameLabel Frames TerminalRows PilotCharge AngleBridge AngleGeometry FrameBridge
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment

variable {i z : Row} (h : PilotCharge.Record x k (design d w j x v) T.s v i z)
    {Z : T.disclosure.experiment.Ω → Space n} {R : T.disclosure.experiment.Ω → unitInterval}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : Ω → T.TestPoint} (b : Heats) {δ a c s : ℝ}

theorem input_target (hv : Valid v δ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (he : c^2*(v.g*v.r+h.r) ≤ s)
    (hz : MeasurePreserving (fun ω => ((e).msg ω,Z ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (hp : MeasurePreserving π μ (T.withReadings h)) :
    (μ.prod (topup d w j x v k b c s h.r)).map (fun z =>
      ((weakSignal d w j (x.X ((e).msg (π z.1).1.1.1)) + T.unitNoise (π z.1) + z.2.1.1,
        highSignal d w j a c (x.X ((e).msg (π z.1).1.1.1)) +
          highSignal d w j a 0 (T.pilotNoise Z (π z.1)) +
          warmNoise d w j c (π z.1).1.1.2 + z.2.1.2),
        lowSignal d w j x v (x.X ((e).msg (π z.1).1.1.1)) +
          lowSignal d w j x v (T.pilotNoise Z (π z.1)) + z.2.2)) =
      DirectSim.target d w j x v k b a c s :=
  actual d w j x v k b (M := fun ω => (e).msg (π ω).1.1.1)
    (Z := fun ω => T.pilotNoise Z (π ω)) (J := fun ω => T.unitNoise (π ω))
    (W := fun ω => (π ω).1.1.2) hv ha hc h.r_pos.le hs he ((T.readings_noise h hz).comp hp)

end Six.FrameClean.Table
