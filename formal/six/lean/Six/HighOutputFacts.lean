import Six.OutputSecondSelect
import Six.HighRows

/-! # The data for the comparison at one receiver -/

noncomputable section
namespace Six.OutputSecond

open Real Comparison FrameClean FrameBridge FrameLabel PilotCharge
  Letters.Channel Frames FrameCov TerminalRows

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {j : Bool}
    (T : Table t x d (width k v.g) (!j)) (U : Table t y d (width k v.g) j)
    (a : ℝ) (f : Frame) (i z : Row) (u : ℝ)

local notation "ww" => width k v.g

structure Facts where
  left : PilotCharge.Record x k (design d ww (!j) x v) T.s v i z
  right : PilotCharge.Record y k (design d ww j y v) U.s v z i
  hB : f.B = Frames.B d ww
  hJ : z.J = U.change
  hD : z.D₁ = U.dev 1
  hres : z.D₁ ≤ k.res * Comparison.residual v z i
  hR : z.R = TerminalRows.charge (x := y) (d := d) (w := ww) (j := j) (v := v) (k := k) u
  direct : i.eB = T.disclosure.residualPower (highAxis d ww j)
  opposite : z.eB = U.disclosure.residualPower (highAxis d ww (!j))
  ha : a^2 = v.g
  hx : v.g*v.r ≤ t.ξ/8
  hw : ww ≤ 1/32
  hu : 0 ≤ u
  hu_pos : 0 < u
  hu' : k.θ + u < 1
  hs : 6*√v.g ≤ k.θ
  hθ : k.θ ≤ 1/2
  hβα : v.β ≤ v.α
  hα : v.α ≤ 10
  hrate : OutputError.constant k.θ u k.γ t.ξ k.res ≤ k.fine

end Six.OutputSecond
