import Six.MeanCovSignal
import Six.MeanCovPilot
import Six.MeanCovResidual
import Six.MeanCovPrice

/-! Cross covariance for the actual coupled word. The coefficient is
uniform over all dimensions, words, gains and smoothing heats. -/

noncomputable section
namespace Six.MeanCov

open MeasureTheory ProbabilityTheory Letters.Channel Real Comparison
  FrameLabel Frames DirectSim FrameClean CrossWeak FrameBridge
  FrameCov SyncComplement TerminalRows PilotCharge
open scoped Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (ξ : T.disclosure.experiment.Ω → Space n) (b : Heats)
    {δ : ℝ} {z : Row} {f : Frame}
    {R : T.disclosure.experiment.Ω → unitInterval}

local notation "e" => T.disclosure.experiment
local notation "a" => dA k v b
local notation "c" => dE v b
local notation "X" => T.originalPair ξ a c
local notation "M" => lowProj d w j
local notation "C" => crossSq x v.g M (FrameLabel.direct d w (!j))
local notation "Y" => corrected x d w j k a c (AngleTerminal.Experiment.msg e) ξ
local notation "W" => (fun ω => weakSignal d w j (Word.X x (AngleTerminal.Experiment.msg e ω)))
local notation "L" => (fun ω => lowSignal d w j x v (Table.pilotWord T ξ ω))

variable (hv : Valid v δ) (hδ : t.δ ≤ 1)
    (hz : MeasurePreserving (fun ω => (T.disclosure.experiment.msg ω,ξ ω,R ω))
      T.disclosure.experiment.law (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (hp : T.knownPilot ξ) (hb : z.eB = T.disclosure.residualPower (highAxis d w (!j)))
    (hf : f.B = Frames.B d w) (hs : (lowProj d w j).IsSymmetric)
    (hc : crossSq x v.g (lowProj d w j) (FrameLabel.direct d w (!j)) ≤
      8^2 * (k.γ*√v.g*f.u))

include hv hδ hz hp hb hf hs hc

set_option maxHeartbeats 600000 in
theorem raw_bound :
    (√b.q)⁻¹^2 * (v.g * (cross (e).law (Prod.fst ∘ X) (Prod.snd ∘ X) +
        cross (e).law L (Prod.snd ∘ X))) ≤ 768 * (k.γ*√v.g*f.u + v.g^2*(z.eB+k.θ*f.B)) := by
  have hn := T.ambient hz
  have hm := message_noise T ξ hz
  have ha := (dA_pos k v b hv).le
  have h₁ : v.g * cross (e).law W Y ≤ 3 * C := by
    rw [pilot_weak x d w j v k c ha hm]
    exact signal_bound x d w j v k b _ _ hv hs (weak_low d w j)
  have h₂ : v.g * cross (e).law L Y ≤ 3 * C := by
    have hu := pilot_common x d w j v k c ha hm
    exact (congrArg (v.g * ·) hu).trans_le
      (signal_bound x d w j v k b _ _ hv hs (pilot_low x d w j v))
  have hw : MemLp W 2 (e).law :=
    T.message_lp.continuousLinearMap_comp (weakSignal d w j).toContinuousLinearMap
  have hd := combine hv hw (T.low_lp ξ hn) (corrected_lp T ξ a c hn) (residual_lp T)
    h₁ h₂ (T.residual_cross ξ hn hp hδ hb hf) (T.low_residual_cross ξ hn hp) hc b
  rw [difference T ξ a c]
  exact hd

end Six.MeanCov
