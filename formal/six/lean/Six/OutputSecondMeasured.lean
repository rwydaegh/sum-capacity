import Six.OutputSecondGround
import Six.OutputErrorIncrement

/-! The second output estimate for either orientation of the measured
frame. Both the posterior and the transmitted-message experiment are
constructed from the two tables. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel Comparison FrameClean FrameBridge

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {j : Bool}
    (T : Table t x d (width k v.g) (!j)) (U : Table t y d (width k v.g) j)
    (a : ℝ) (f : Frame) (i z : Row) (u : ℝ)

theorem actual_estimates (hv : Valid v (1/100)) (h : Facts T U a f i z u) :
    estimates T U a f i z u :=
  estimates_of_increment T U a f i z u hv h
    (OutputError.Reading.real_increment (j := j) T U a f i z u hv h)

end Six.OutputSecond
