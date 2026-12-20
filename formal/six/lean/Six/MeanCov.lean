import Six.MeanCovOriginal
import Six.MeanCovBlocks
import Six.MeanCovRaw

/-! Cross covariance for the actual coupled word. The coefficient is
uniform over all dimensions, words, gains and smoothing heats. -/

noncomputable section
namespace Six.MeanCov

open MeasureTheory ProbabilityTheory Letters.Channel Real Comparison SyncJoin
  FrameLabel Frames DirectSim FrameClean CostLow MeanDegrade CrossWeak FrameBridge
  FrameCov SyncComplement TerminalRows PilotCharge
open scoped Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (ξ : T.disclosure.experiment.Ω → Space n) (b : Heats)
    {r l E δ : ℝ} {z : Row} {f : Frame}
    (J : Joined (T.originalBase b) (T.originalX ξ (dA k v b) (dE v b)) (T.originalU ξ) r l E)
    (s : Setup (pilotSize d w (!j)) (Fintype.card (parts d w (!j))))
    {R : T.disclosure.experiment.Ω → unitInterval}

local notation "e" => T.disclosure.experiment
local notation "a" => dA k v b
local notation "c" => dE v b
local notation "X" => T.originalX ξ a c
local notation "U" => T.originalU ξ
local notation "S" => slots d w (!j)
local notation "A" => weakMap d w j
local notation "D" => lowArrange d w j x v
local notation "Z" => MeanDegrade.second S A D v.g s X U
variable (hv : Valid v δ) (hδ : t.δ ≤ 1) (hq : s.q = b.q)
    (hz : MeasurePreserving (fun ω => (T.disclosure.experiment.msg ω,ξ ω,R ω))
      T.disclosure.experiment.law (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (hp : T.knownPilot ξ) (hb : z.eB = T.disclosure.residualPower (highAxis d w (!j)))
    (hf : f.B = Frames.B d w) (hs : (lowProj d w j).IsSymmetric)
    (hc : crossSq x v.g (lowProj d w j) (FrameLabel.direct d w (!j)) ≤
      8^2 * (k.γ*√v.g*f.u))

include hv hδ hq hz hp hb hf hs hc

set_option maxHeartbeats 600000 in
theorem bound :
    s.cov J.law Z ≤ 768 * (k.γ*√v.g*f.u + v.g^2*(z.eB+k.θ*f.B)) := by
  rw [blocks T ξ a c b J s hv.hg.le hq hz,original_weak T ξ a c b hz,
    original_low T ξ a c b hz hp]
  exact raw_bound T ξ b hv hδ hz hp hb hf hs hc

theorem priced {u : Base} (p : Margin u) (hC : 768*p.C ≤ k.C₁) :
    p.C * s.cov J.law Z ≤ k.C₁*(k.γ*√v.g*f.u + v.g^2*(z.eB+k.θ*f.B)) :=
  price p hC (bound T ξ b J s hv hδ hq hz hp hb hf hs hc)

end Six.MeanCov
