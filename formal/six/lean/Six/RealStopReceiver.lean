import Six.RealStopReceiveStart
import Six.RealStopConcrete
import Six.RealStopBound
import Six.EntranceRealReceiver

/-! Assemble a receiver path from a refined pilot experiment and
the two endpoint laws. Its high energy is only needed when the
synchronized comparison asks for the path witness. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameLabel FrameClean Frames PilotCharge
  Classes Measured Set FrameBridge
open scoped Classical RealInnerProductSpace

variable {Ω Ξ A B : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace A] [MeasurableSpace B] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    (D : T.PilotDraw) (F : U.PilotDraw)
    {f : Frame} {i z : Row} {b : Heats} {δ a : ℝ}
    (r : Refinement (Measured.original T U a) A) (s : Refinement (interferer U) B)
    (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀) (m : Smoothing k b)
    (W : RealFlow.Input (Space n) ρ)

local notation "row" => assigned d w (!j)
local notation "e" => FrameLabel.direct d w (!j)
local notation "G" => Measured.original T U a
local notation "H" => initialKept d w k v


variable (p : RealFlow.Experiment r.full k v f i z b (assigned d w (!j)) (FrameLabel.direct d w (!j))
    (fun _ => 1) (initialKept d w k v) (RealFlow.receiver D F a) W.packed Ξ)

set_option maxHeartbeats 2400000 in
theorem receiver (o : Observation) (ha : a^2 = v.g)
    (hr : 8*t.r ≤ b.η₀) (hl : 1 ≤ m.late) (hδ : t.δ ≤ 1)
    (hsmall : 64*3*v.g ≤ t.δ*t.r) (hw : 32*3/t.r ≤ t.W)
    (hw' : t.W ≤ m.warm) (hk : t.W*t.δ ≤ k.res)
    (hE : i.Dstar = T.star U a) (hB : i.eB = T.disclosure.residualPower (highAxis d w j))
    (hwarm : U.dev t.r ≤ t.W * Comparison.residual v z i)
    (h₁ : r.Release ((G).S k v b 1) k f z)
    (h₂ : s.Release (fun _ => t.r) k f z)
    (h₃ : ∀ u ∈ Icc b.ell (1-b.η₀), r.Visible ((G).S k v b u) s.full
      (variance k v b u true / v.g))
    (hstart : StartBound x y d w (!j) k v a f i z)
    (hstop : o.ψ₀ = (normalized hv hg m x y p).φ b.ell +
      entropyShift k v f z b false + entropyShift k v f z b true)
    (he : o.highEnergy = terminalEnergy k v f z b false + terminalEnergy k v f z b true) :
    Nonempty (PathWitness k v f i z b m o) := by
  refine Measured.receiver T U a r s m hv hg (normalized hv hg m x y p) o ha
    hr hl hδ hsmall hw hw' hk hE ?_ hwarm h₁ h₂ h₃ ?_ hstop he
  · cases j <;> exact hB
  · rw [packed_start D F hv hg m W p ha]
    exact hstart

end Six.EntranceReal.Stop
