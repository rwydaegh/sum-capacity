import Six.DirectSimPhysical
import Six.WeakTransport

/-! # The common weak observation and the two high readings

The first trial fixes their law before the two experiments are
combined. The trial can use a different probability space at each
receiver.
-/

noncomputable section
namespace Six.HighShared

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim CrossWeak
open scoped Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference) (k : Constants) (b : Heats)
    (f : Frame) (i z : Row) (K : ℝ)

local notation "l" => Fintype.card (weak d w j)
local notation "m" => Fintype.card (parts d w (!j))
local notation "p" => Fintype.card (TerminalRows.lowSet x d w j v)
local notation "s" => (b.d/2)

inductive First (τ : Measure (Space l × Space m)) : Prop
  | intro {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {Z : Ω → Space l} {X Y : Ω → Space m} {U : Ω → Space p}
      (hz : Measurable Z) (hx : Measurable X) (hy : Measurable Y) (hu : Measurable U)
      (hi : Integrable (fun ω => ‖Z ω‖^2) μ)
      (hc : Integrable (fun ω => ‖Y ω - X ω‖^2) μ)
      (hs : μ.map (fun ω => ((Z ω,X ω),U ω)) =
        target d w j x v k b (dA k v b) (dE v b) s)
      (he : WeakTransport.observation μ Z Y s = τ)
      (hcost : (∫ ω, ‖Y ω - X ω‖^2 ∂μ) ≤
        s*K*v.g*(Comparison.residual v i z+k.θ*f.B)) :
      First τ

end Six.HighShared
