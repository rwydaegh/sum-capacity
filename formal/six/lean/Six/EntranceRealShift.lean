import Six.EntranceRealNoise
import Six.RealFlowRefresh
import Six.RealFlowRows
import Six.RealStopSlots

/-! The part of the receiver observation visible in the enlarged label.
The pilot and the posterior mean stay fixed as the moving signal changes. -/

noncomputable section
namespace Six.EntranceReal.Measured

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameLabel FrameClean MeanDegrade DirectSim RealFlow
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    (D : T.PilotDraw) (F : U.PilotDraw) (a : ℝ) (b : Heats) (u : ℝ)

local notation "A" => T.disclosure.experiment
local notation "B" => U.disclosure.experiment
local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "W" => (T.disclosure.experiment.Ω × U.disclosure.experiment.Ω) × Space q
local notation "E" => FrameLabel.direct d w (!j)
local notation "G" => design d w (!j) x v
local notation "σ" => Stop.axes d w (!j) x v
local notation "R" => Stop.assigned d w (!j)
local notation "β" => extend R (fun _ => 1) (amp k v b u)

def shiftData (z : W × Space n) :=
  (MeanDegrade.split (MeanDegrade.slots d w (!j)) ((G).pilot (T.pilotWord D.ξ z.1.1.1)) +
    (a • weakMap d w j (weakSignal d w j (y.X ((B).msg z.1.1.2))) + √v.g • (σ z.2).1.1,
     a • lowArrange d w j y v (lowSignal d w j y v (U.pilotWord F.ξ z.1.1.2)) +
       √(v.g*(1-k.θ)) • (σ z.2).1.2),
    T.directMean z.1.1.1 + (G).part (FineRotation.diag E β (movingWord T F a z.1)))

def shift (z : W × Space n) := (σ).symm (shiftData D F a b u z)

theorem shift_axes (z : W × Space n) :
    σ (shift D F a b u z) = shiftData D F a b u z := (σ).apply_symm_apply _

variable (T U)

def physicalResidual (z : W × Space n) :=
  ((G).part (x.X ((A).msg z.1.1.1)) - T.directMean z.1.1.1 +
    a • (show Space (G).dimV from HighShared.insertion d w (!j) (HighShared.restriction d w j
      ((design d w j y v).part (y.X ((B).msg z.1.1.2)) - U.directMean z.1.1.2)))) +
    HeatBlocks.rootMap (G).basis
      (fun i => variance k v b u (decide (i ∈ FrameCleanRef.shared d w (!j)))) ((G).part z.2)

end Six.EntranceReal.Measured
