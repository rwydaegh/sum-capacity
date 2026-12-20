import Six.RealStopBaseStart
import Six.RealFlowReceiver

/-! Initial observation of the physical receiver. The moving word
and its subtraction in the stationary center cancel at amplitude one. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory Letters.Channel Comparison Comparison.TwoRows FrameLabel FrameClean
open scoped Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    (D : T.PilotDraw) (F : U.PilotDraw)
    {b : Heats} {δ a : ℝ} (hv : Valid v δ) (m : Smoothing k b)

abbrev lawAtOne {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : RealFlow.Input (Space n) μ) (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool) (k : Constants) (v : Reference) (b : Heats) :=
  readingLaw (FrameLabel.direct d w i)
    (RealFlow.extend (assigned d w i) (initialKept d w k v) (variance k v b 1)) μ
    (X.centers (assigned d w i) (FrameLabel.direct d w i) k v b (fun _ => 1) 1)

include hv m in
theorem receiver_start (ha : a^2 = v.g) :
    lawAtOne (RealFlow.receiver D F a) d w (!j) k v b =
      startLaw (FrameLabel.direct d w (!j)) x y (tags d w (!j)) k v a := by
  unfold lawAtOne
  rw [RealFlow.receiver_one]
  exact baseWord_start D F b hv m ha

end Six.EntranceReal.Stop
