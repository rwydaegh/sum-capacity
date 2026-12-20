import Six.HighPhysical
import Six.HighWitness
import Six.DirectSimKeepLow

/-! # The joint plan on the chosen pilot -/

noncomputable section
namespace Six.FrameClean.Table.PilotDraw

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim HighShared CrossWeak
  TerminalRows
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) (b : Heats)
    {i z : Row} {f : Frame} {δ : ℝ} {u : ℝ}

local notation "a" => dA k v b
local notation "c" => dE v b
local notation "s" => (b.d/2)
local notation "C" => HighShared.price k b t.W

def Joined (f : Frame) (i z : Row) :=
  Nonempty (CostLow.Joined (T.originalBase b) (T.originalX D.ξ a c) (T.originalU D.ξ)
    (v.t + WeakNoise.variance k v b) (1+v.p) (allowance v k f i z))

theorem joined (h : PilotCharge.Record x k (design d w j x v) T.s v i z)
    (hv : Valid v δ) (hg : 3*v.g*(b.D+5) ≤ s)
    (hb : i.eB = T.disclosure.residualPower (highAxis d w (!j)))
    (hf : f.B = Frames.B d w) (hw : h.W = t.W)
    (hbudget : Budget v k b f i z u (observedLow x d w j v (b.D+4) 1))
    (hfit : C+(b.D-1)/(1-(k.θ+u))+(1+v.g*v.r)*k.res ≤ k.low) :
    D.Joined b f i z := by
  have he : T.originalLawLow D.ξ a c b = T.finalTriple h D.ξ b :=
    T.originalLawLow_eq D.ξ a c b h hv D.joint D.mean
  exact T.physical_join h D.ξ b f hv hg hb hf D.joint D.known he hbudget
    (by rw [hw]; exact hfit) _

end Six.FrameClean.Table.PilotDraw
