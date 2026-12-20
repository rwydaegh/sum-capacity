import Six.HighClose
import Six.DirectSimCanonical

/-! # The first trial on the original weak and high observation -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim HighShared CrossWeak
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment
local notation "q" => Design.dimV F
local notation "m" => Fintype.card (parts d w (!j))
local notation "l" => Fintype.card (weak d w j)
local notation "p" => Fintype.card (TerminalRows.lowSet x d w j v)

variable {i z : Row} (h : PilotCharge.Record x k (design d w j x v) T.s v i z)
    (ξ : T.disclosure.experiment.Ω → Space n) (b : Heats)
    {R : T.disclosure.experiment.Ω → unitInterval} {δ : ℝ}

local notation "a" => dA k v b
local notation "c" => dE v b
local notation "s" => (b.d/2)

theorem original_trial (f : Frame) (hv : Valid v δ) (hg : 3*v.g*(b.D+5) ≤ s)
    (hb : i.eB = T.disclosure.residualPower (highAxis d w (!j)))
    (hf : f.B = Frames.B d w)
    (hz : MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (hp : T.knownPilot ξ) (hs : T.meanFromPilot ξ R) (hw : h.W = t.W) :
    HighShared.First d w j x v k b f i z (HighShared.price k b t.W)
      (T.originalLaw ξ a c b) := by
  rw [← T.endpoint_original ξ a c b h hv hz hs,← hw]
  exact T.first_trial h ξ b f hv hg hb hf hz hp

end Six.FrameClean.Table
