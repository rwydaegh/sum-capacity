import Six.RealFlowRefresh
import Six.RealFlowActual
import Six.RealStopBase

/-! The physical receiver keeps the entire observed pilot in its
stationary center. Only the high signal changes amplitude. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison FrameLabel
  FrameClean Frames Real
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    (D : T.PilotDraw) (F : U.PilotDraw) (a : ℝ)

def receiver := actual (Stop.baseWord D F a) (movingWord T F a)
  (Stop.baseWord_meas D F a) (Stop.baseWord_lp D F a)
  (movingWord_meas T F a) (movingWord_lp T F a)

theorem receiver_one (row : d.Index → Option Bool) (b : Heats) :
    (receiver D F a).centers row (FrameLabel.direct d w (!j)) k v b (fun _ => 1) 1 =
      Stop.baseWord D F a :=
  actual_centers_one row (FrameLabel.direct d w (!j)) k v b _ _ _ _ _ _

end Six.EntranceReal.RealFlow
