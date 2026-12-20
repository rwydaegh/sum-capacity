import Six.HighFirst
import Six.HighEnd
import Six.HighTrialLaw

/-! # The first coupled trial from the measured pilot table -/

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

set_option maxHeartbeats 600000 in
theorem first_trial (f : Frame) (hv : Valid v δ) (hg : 3*v.g*(b.D+5) ≤ s)
    (hb : i.eB = T.disclosure.residualPower (highAxis d w (!j)))
    (hf : f.B = Frames.B d w)
    (hz : MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (hp : T.knownPilot ξ) :
    HighShared.First d w j x v k b f i z (HighShared.price k b h.W) (T.firstLaw h ξ b) := by
  have hn : MeasurePreserving ξ (e).law (stdGaussian (Space n)) := by
    have hu : MeasurePreserving Prod.snd
        (x.p.dist.prod ((stdGaussian (Space n)).prod (volume : Measure unitInterval)))
        ((stdGaussian (Space n)).prod (volume : Measure unitInterval)) :=
      ⟨measurable_snd,Measure.snd_prod⟩
    have hr : MeasurePreserving Prod.fst
        ((stdGaussian (Space n)).prod (volume : Measure unitInterval)) (stdGaussian (Space n)) :=
      ⟨measurable_fst,Measure.fst_prod⟩
    exact hr.comp (hu.comp hz)
  obtain ⟨L,K,hl,he,hK,hμ,hjoint,hi,hcost⟩ := T.coupled_residual h f hv.hg hb hf hn
  obtain ⟨hw,hx,hy,hu,hm⟩ := T.trial_meas ξ b L he hp hl hn.measurable
  have ha := T.base_product ξ a c h L he hp hl hn.measurable hjoint
  have ho := T.trial_observation h ξ b hv hg hm ha
  have ht := T.trial_target h ξ b hv hg hz hμ
  obtain ⟨hd,hb'⟩ := T.trial_cost h ξ b f hv hx hy hi hcost
  exact HighShared.First.intro hw hx hy hu
    (target_integrable hw hx hu ht (weak_moment d w j x v k b a c s)) hd ht ho hb'

end Six.FrameClean.Table
