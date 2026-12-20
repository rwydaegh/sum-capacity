import Six.HighArms
import Six.DirectSimEndpoint

/-! # The replacement side at the final noise level -/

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
    {ρ : Measure T.Paired} [IsProbabilityMeasure ρ]

local notation "a" => dA k v b
local notation "c" => dE v b
local notation "s" => (b.d/2)
local notation "N" => topup d w j x v k b c s h.r
local notation "μ" => ρ.prod N
local notation "Z" => T.trialWeak
local notation "X" => T.trialInput ξ b
local notation "Y" => T.trialNew ξ b
local notation "U" => T.trialLow ξ

def firstLaw :=
  endpoint d w j v k b ((T.withReadings h).map (T.basePair ξ a c))

theorem trial_observation (hv : Valid v δ) (hg : 3*v.g*(b.D+5) ≤ s)
    (hm : Measurable (T.basePair ξ a c))
    (hp : MeasurePreserving (fun u => (T.basePair ξ a c u.1,u.2)) ρ
      (((T.withReadings h).map (T.basePair ξ a c)).prod (warmRef x F h.r))) :
    WeakTransport.observation μ Z Y s = T.firstLaw h ξ b := by
  have : IsProbabilityMeasure ((T.withReadings h).map (T.basePair ξ a c)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  exact partner_observation d w j x v k b _
    («Z» := fun u : T.Paired => T.weakReading u.1)
    (W := fun u : T.Paired => T.baseHigh ξ a c u.1) («N» := Prod.snd)
    (dE_pos v b hv).le (add_nonneg h.private_nonnegative h.r_pos.le)
    (T.warm_margin h b hv hg) hp

end Six.FrameClean.Table
