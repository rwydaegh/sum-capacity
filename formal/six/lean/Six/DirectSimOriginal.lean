import Six.DirectSimSource
import Six.DirectSimResample
import Six.HighJoint

/-! The refreshed pilot and the original pilot give equal laws together
with the posterior mean. Only direct pilot coordinates are kept
pointwise. The own pilot coordinates are compared in distribution. -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim HighShared Real
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment
local notation "m" => Fintype.card (parts d w (!j))
local notation "l" => Fintype.card (weak d w j)

variable (ξ : T.disclosure.experiment.Ω → Space n) (a c : ℝ)

def originalPair (ω : (e).Ω) : Space l × Space m :=
  (weakSignal d w j (x.X ((e).msg ω)),
    highSignal d w j a 0 (T.pilotWord ξ ω) + warmNoise d w j c (T.directMean ω))

def refreshedPair (ω : T.TestPoint) : Space l × Space m :=
  (weakSignal d w j (x.X ((e).msg ω.1.1.1)),T.baseHigh ξ a c ω)

theorem original_meas (hz : Measurable ξ) : Measurable (T.originalPair ξ a c) := by
  have hm := (e).msg_meas
  have hw := (measurable_of_finite x.X).comp hm
  have hh := (highSignal d w j a 0).continuous_of_finiteDimensional.measurable
  have hr := (restriction d w j).continuous_of_finiteDimensional.measurable
  have hi := (insertion d w (!j)).continuous_of_finiteDimensional.measurable
  exact ((weakSignal d w j).continuous_of_finiteDimensional.measurable.comp hw).prodMk
    ((hh.comp (hw.add (hz.const_smul (√k.θ)))).add
      ((hi.comp (hr.comp T.directMean_meas)).const_smul c))

variable {i z : Row} (h : PilotCharge.Record x k (design d w j x v) T.s v i z)
    {R : T.disclosure.experiment.Ω → unitInterval}

set_option maxHeartbeats 600000 in
theorem refreshed_law
    (hz : MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (hs : T.meanFromPilot ξ R) :
    MeasurePreserving (fun ω => (T.refreshedPair ξ a c ω, T.unitNoise ω))
      (T.withReadings h) (((e).law.map (T.originalPair ξ a c)).prod (normal l 1)) := by
  obtain ⟨Y,hY,hmean⟩ := hs
  let H (z : (x.I × unitInterval) × Space n) : Space l × Space m :=
    (weakSignal d w j (x.X z.1.1),
     highSignal d w j a 0 (x.X z.1.1 + z.2) + warmNoise d w j c (Y (z.1.1,(F).pilot z.2,z.1.2)))
  have hh : Measurable H := by
    have hw : Measurable (fun z : x.I × unitInterval => x.X z.1) :=
      (measurable_of_finite x.X).comp measurable_fst
    have ht := (highSignal d w j a 0).continuous_of_finiteDimensional.measurable
    have hr := (restriction d w j).continuous_of_finiteDimensional.measurable
    have hi := (insertion d w (!j)).continuous_of_finiteDimensional.measurable
    have hj := (F).pilot.continuous_of_finiteDimensional.measurable
    exact ((weakSignal d w j).continuous_of_finiteDimensional.measurable.comp
      (hw.comp measurable_fst)).prodMk
      ((ht.comp ((hw.comp measurable_fst).add measurable_snd)).add
        ((hi.comp (hr.comp (hY.comp (measurable_fst.fst.prodMk
          ((hj.comp measurable_snd).prodMk measurable_fst.snd))))).const_smul c))
  have hp := refreshed (M := fun ω => ((e).msg ω,R ω)) (Z := ξ) (F).dimV h.r
    (separate_seed hz) (replace_law d w j k.θ) (unpack_noise d w j 1) hh
  have he : T.originalPair ξ a c =
      fun ω => H (((e).msg ω,R ω),√k.θ • ξ ω) := by
    funext ω
    rw [originalPair,hmean]
    rfl
  have hf : T.refreshedPair ξ a c = fun ω : T.TestPoint =>
      H (((e).msg ω.1.1.1,R ω.1.1.1),DirectSim.replace d w j k.θ (ξ ω.1.1.1) ω.1.2) := by
    funext ω
    simp only [refreshedPair,baseHigh,fullPilot,H,replace_pilot,hmean]
  rw [he,hf]
  exact hp

end Six.FrameClean.Table
