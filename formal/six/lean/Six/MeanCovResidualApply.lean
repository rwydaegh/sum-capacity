import Six.MeanCovResidualApplySides
import Six.MeanCov
import Six.MeanDegradeReal

/-! The covariance term in the synchronized receiver estimate is
computed on the same physical pilot draw and joining as the terminal
costs. The sender bit selects the opposite receiver's pilot order. -/

noncomputable section
namespace Six.MeanCov

open MeasureTheory ProbabilityTheory Letters.Channel Real Comparison SyncJoin
  FrameLabel Frames FrameClean CostLow MeanDegrade CrossWeak FrameBridge
  FrameCov SyncComplement TerminalRows PilotCharge
open scoped Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) (b : Heats)
    {r l E δ : ℝ} {z : Row} {f : Frame}
    (J : Joined (T.originalBase b) (T.originalX D.ξ (dA k v b) (dE v b)) (T.originalU D.ξ) r l E)
    (s : Setup (pilotSize d w (!j)) (highSize d w (!j)))

theorem physical_priced (hv : Valid v δ) (hδ : t.δ ≤ 1) (hq : s.q = b.q)
    (hb : z.eB = T.disclosure.residualPower (highAxis d w (!j)))
    (H : Side x d w j k v f) {c : Base} (p : Margin c) (hC : 768*p.C ≤ k.C₁) :
    p.C * s.cov J.law (MeanDegrade.physical D b s) ≤
      k.C₁*(k.γ*√v.g*f.u + v.g^2*(z.eB+k.θ*f.B)) :=
  priced T D.ξ b J s hv hδ hq D.joint D.known hb H.width_eq H.symm H.bound p hC

end Six.MeanCov
