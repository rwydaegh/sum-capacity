import Six.HighWitness
import Six.DirectSimReplace
import Letters.JoinInput

/-! Initial samples for the amplitude path. The fresh Gaussian replaces
only the weak coordinates of the opposite pilot. Both pilot noises
remain independent of each other and of the two words. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Concatenation
  Real Comparison FrameLabel FrameClean Frames
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    (D : T.PilotDraw) (F : U.PilotDraw)

local notation "A" => T.disclosure.experiment
local notation "B" => U.disclosure.experiment
local notation "I" => active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "Ω" => (T.disclosure.experiment.Ω × U.disclosure.experiment.Ω) × Space q
local notation "μ" => Measure.prod (Measure.prod T.disclosure.experiment.law U.disclosure.experiment.law) (normal q k.θ)
local notation "N" => normal n k.θ
local notation "γ" => stdGaussian (Space n)

def rawPair (z : Ω) : (x.I × y.I) × Space n × Space n :=
  (((A).msg z.1.1,(B).msg z.1.2),√k.θ • D.ξ z.1.1,
    DirectSim.replace d w j k.θ (F.ξ z.1.2) z.2)

theorem rawPair_law : MeasurePreserving (rawPair D F) μ
    ((x.p.dist.prod y.p.dist).prod ((N).prod N)) := by
  have hn : MeasurePreserving (fun z : Space n => √k.θ • z) γ N :=
    ⟨measurable_id.const_smul (√k.θ),rfl⟩
  have ha := ((MeasurePreserving.id x.p.dist).prod
    (hn.comp (measurePreserving_fst (ν := (volume : Measure unitInterval))))).comp D.joint
  have hb : MeasurePreserving (fun z => ((B).msg z,F.ξ z)) (B).law (y.p.dist.prod γ) :=
    ((MeasurePreserving.id y.p.dist).prod measurePreserving_fst).comp F.joint
  have hr := ((MeasurePreserving.id y.p.dist).prod (DirectSim.replace_law d w j k.θ)).comp
    ((measurePreserving_prodAssoc y.p.dist γ (normal q k.θ)).comp
      (hb.prod (MeasurePreserving.id _)))
  exact (regroup_law x.p.dist N y.p.dist N).comp
    ((ha.prod hr).comp (measurePreserving_prodAssoc (A).law (B).law (normal q k.θ)))

end Six.EntranceReal.Stop
