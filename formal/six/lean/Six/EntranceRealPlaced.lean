import Six.EntranceRealShift
import Six.EntranceRealActive
import Six.EntranceRealPlacement
import Six.RealFlowCompare
import Six.RealFlowReceiver
import Six.MeanDegradeFlow

/-! A placement of the physical channel and its joint-law interface
for the coupling of the two residuals. -/

noncomputable section
namespace Six.EntranceReal.Measured

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameLabel FrameClean MeanDegrade DirectSim RealFlow
  HeatBlocks FineRotation
open scoped Classical RealInnerProductSpace

section
variable {ι Λ κ Ω : Type} [Fintype ι] [Fintype κ] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace Λ] [MeasurableSpace Ω] {n l : ℕ}

structure Embedded (c : Classes ι (Fin l) (Space l) Λ)
    (k : Constants) (v : Reference) (b : Heats) (u : ℝ)
    (row : κ → Option Bool) (e : OrthonormalBasis κ ℝ (Space n)) (μ : Measure Ω)
    (S : κ → ℝ) (X Q : Ω → Space n) (J : Fin l ↪ κ) (I : Space l →L[ℝ] Space n)
    (Y : Ω × Space n → Space n) (Z : Ω × Space n → Space l) where
  p : Classes.Placement c k v b u row e μ S X Q
  g : Λ → Space n
  axis : p.axis = J
  mg : Measurable g
  mq : Measurable p.q
  observed : ∀ᵐ z ∂μ.prod (stdGaussian (Space n)), RealFlow.output e S X z =
    g (p.point z).1.1 + I (c.residual k v b u (p.point z))
  shift : ∀ᵐ z ∂μ.prod (stdGaussian (Space n)), g (p.point z).1.1 = Y z
  residual : ∀ᵐ z ∂μ.prod (stdGaussian (Space n)), c.residual k v b u (p.point z) = Z z

end

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    {ι Λ : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Λ]

local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "μ" => Measure.prod (Measure.prod T.disclosure.experiment.law U.disclosure.experiment.law)
  (normal q k.θ)
local notation "E" => FrameLabel.direct d w (!j)
local notation "R" => Stop.assigned d w (!j)

variable (c : Classes ι (Fin (Fintype.card (parts d w (!j)))) (Space (Fintype.card (parts d w (!j)))) Λ)
    (D : T.PilotDraw) (F : U.PilotDraw) (a : ℝ) (b : Heats) (u : ℝ)

local notation "S" => extend R (MeanDegrade.kept d w k v) (variance k v b u)
local notation "X" => RealFlow.Input.centers (RealFlow.receiver D F a) R E k v b (fun _ => 1) u

abbrev Placed :=
  Embedded c k v b u R E μ S X (movingWord T F a) (axis d w (!j))
    (insertHigh d w (!j)) (shift D F a b u) (physicalResidual T U a b u)

end Six.EntranceReal.Measured
