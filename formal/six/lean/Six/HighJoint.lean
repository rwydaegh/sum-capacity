import Six.HighReady
import Six.HighFactor
import Six.DirectSimPhysical

/-! # The common weak and high readings

The replacement acts on the shared axes alone. Its joint law with
both readings is a product even though it can depend on the input.
-/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim HighShared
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

variable (ξ : T.disclosure.experiment.Ω → Space n) (a c : ℝ)

def baseHigh (u : T.TestPoint) := highSignal d w j a 0 (T.fullPilot ξ u) +
  warmNoise d w j c (T.directMean u.1.1.1)

def basePair (u : T.TestPoint) : Space l × Space m :=
  (T.weakReading u,T.baseHigh ξ a c u)

theorem base_known (L : (e).Ω → Tag x F)
    (hl : (e).labels = MeasurableSpace.comap L inferInstance) (hp : T.knownPilot ξ) :
    Measurable[T.retained L ξ] (T.basePair ξ a c) := by
  have hr := (restriction d w j).continuous_of_finiteDimensional.measurable
  have hi := (insertion d w (!j)).continuous_of_finiteDimensional.measurable
  have hd := T.direct_known.comp (T.labels_known L ξ hl)
  exact (T.weak_known L ξ hl hp).prodMk ((T.high_known L ξ hl hp a).add
    ((hi.comp (hr.comp hd)).const_smul c))

variable {i z : Row} (h : PilotCharge.Record x k (design d w j x v) T.s v i z)

theorem base_product (L : (e).Ω → Tag x F) (hl : (e).labels = MeasurableSpace.comap L inferInstance)
    (hp : T.knownPilot ξ) (hm : Measurable L) (hz : Measurable ξ)
    {ρ : Measure (T.TestPoint × Space q)}
    (hs : MeasurePreserving (fun w => (T.observed L ξ w.1,w.2)) ρ
      (((T.withReadings h).map (T.observed L ξ)).prod (warmRef x F h.r))) :
    MeasurePreserving (fun u => (T.basePair ξ a c u.1,u.2)) ρ
      (((T.withReadings h).map (T.basePair ξ a c)).prod (warmRef x F h.r)) :=
  retain (T.obs_meas L ξ hm hz) (T.base_known ξ a c L hl hp) hs

theorem base_restore (u : T.TestPoint) :
    T.baseHigh ξ a c u + warmNoise d w j c (T.shifted u.1.1) =
      highSignal d w j a c (x.X ((e).msg u.1.1.1)) +
      highSignal d w j a 0 (T.pilotNoise ξ u) + warmNoise d w j c u.1.1.2 := by
  rw [baseHigh,fullPilot,map_add (highSignal d w j a 0), single d w j x v a c]
  unfold warmNoise pilotNoise
  have he := congrArg (fun z => c • insertion d w (!j) z) (restore T u.1.1)
  simp only [map_add,smul_add] at he
  rw [add_assoc _ (c • _),he]
  abel

end Six.FrameClean.Table
