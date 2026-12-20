import Six.DirectSimCanonical
import Six.WeakPaths

/-! # A single choice of pilot for both changes of observation -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim CrossWeak
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "e" => T.disclosure.experiment

structure PilotDraw where
  ξ : (e).Ω → Space n
  seed : (e).Ω → unitInterval
  joint : MeasurePreserving (fun ω => ((e).msg ω,ξ ω,seed ω)) (e).law
    (x.p.dist.prod ((stdGaussian (Space n)).prod volume))
  coords : ∀ ω i, ⟪highAxis d w j i,ξ ω⟫ = (e).noise ω i
  known : T.knownPilot ξ
  mean : T.meanFromPilot ξ seed

theorem pilot_draw : Nonempty T.PilotDraw := by
  obtain ⟨ξ,S,hz,he,hp,hm⟩ := T.physical_full
  exact ⟨ξ,S,hz,he,hp,hm⟩

namespace PilotDraw

variable {T} (D : T.PilotDraw) (b : Heats)

theorem measurable : Measurable D.ξ := D.joint.measurable.snd.fst

def law := T.originalLaw D.ξ (dA k v b) (dE v b) b

def cost := WeakNoise.minimum (D.law b) (v.t + WeakNoise.variance k v b)

theorem cost_nonneg : 0 ≤ D.cost b := WeakNoise.nonnegative _ _

end PilotDraw
end Six.FrameClean.Table
