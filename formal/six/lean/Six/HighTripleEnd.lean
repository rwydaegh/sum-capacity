import Six.HighTriple
import Six.HighArms

/-! # The whole joint law after replacement of the shared coordinates -/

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

def baseTriple (u : T.TestPoint) :=
  (T.basePair ξ a c u,lowSignal d w j x v (T.fullPilot ξ u))

def finalTriple :=
  (((T.withReadings h).map (T.baseTriple ξ b)).prod
    (((weakExtra d w j v k b).prod (normal m b.d)).prod (normal p (1-k.θ)))).map
      (fun z => z.1 + z.2)

set_option maxHeartbeats 600000 in
theorem triple_read (hv : Valid v δ) (hg : 3*v.g*(b.D+5) ≤ s)
    (L : (e).Ω → Tag x F) (hl : (e).labels = MeasurableSpace.comap L inferInstance)
    (hp : T.knownPilot ξ) (hm : Measurable L) (hz : Measurable ξ)
    (hs : MeasurePreserving (fun w => (T.observed L ξ w.1,w.2)) ρ
      (((T.withReadings h).map (T.observed L ξ)).prod (warmRef x F h.r))) :
    LowShift.read μ Z Y U s = T.finalTriple h ξ b := by
  have ha := T.obs_meas L ξ hm hz
  have hlaw : Measurable[T.retained L ξ] (T.baseTriple ξ b) :=
    (T.base_known ξ a c L hl hp).prodMk (T.low_known L ξ hl hp)
  have he := HighShared.retain ha hlaw hs
  have : IsProbabilityMeasure ((T.withReadings h).map (T.baseTriple ξ b)) :=
    (Measure.isProbabilityMeasure_map_iff (hlaw.mono ha.comap_le le_rfl).aemeasurable).mpr
      inferInstance
  have hh := heated_triple (L := weakExtra d w j v k b) («U» := normal p (1-k.θ))
    («Z» := fun u : T.Paired => T.weakReading u.1)
    (W := fun u : T.Paired => T.baseHigh ξ a c u.1)
    (R := fun u : T.Paired => lowSignal d w j x v (T.fullPilot ξ u.1))
    («N» := Prod.snd) (g := warmNoise d w j c) (HighShared.half_pos b).le he
    (partner_high d w j x v k (dE_pos v b hv).le
      (add_nonneg h.private_nonnegative h.r_pos.le) (T.warm_margin h b hv hg))
  rw [add_halves] at hh
  exact hh

end Six.FrameClean.Table
