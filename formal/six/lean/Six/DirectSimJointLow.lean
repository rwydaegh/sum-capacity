import Six.DirectSimOriginalLow
import Six.DirectSimKeep
import Six.DirectSimPartner

/-! The refreshed joint observation has the original pilot law including
the coordinates on L. Only the extra unit noise is still separate. -/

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

local notation "p" => Fintype.card (TerminalRows.lowSet x d w j v)

def originalTriple (ω : (e).Ω) : (Space l × Space m) × Space p :=
  (T.originalPair ξ a c ω, lowSignal d w j x v (T.pilotWord ξ ω))

def refreshedTriple (ω : T.TestPoint) : (Space l × Space m) × Space p :=
  (T.refreshedPair ξ a c ω,lowSignal d w j x v (T.fullPilot ξ ω))

theorem originalTriple_meas (hz : Measurable ξ) : Measurable (T.originalTriple ξ a c) := by
  have hw := (measurable_of_finite x.X).comp (e).msg_meas
  have hh := (lowSignal d w j x v).continuous_of_finiteDimensional.measurable
  exact (T.original_meas ξ a c hz).prodMk (hh.comp (hw.add (hz.const_smul (√k.θ))))

variable {i z : Row} (h : PilotCharge.Record x k (design d w j x v) T.s v i z)
    {R : T.disclosure.experiment.Ω → unitInterval}

set_option maxHeartbeats 600000 in
theorem refreshed_triple
    (hz : MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (hs : T.meanFromPilot ξ R) :
    MeasurePreserving (fun ω => (T.refreshedTriple ξ a c ω, T.unitNoise ω))
      (T.withReadings h) (((e).law.map (T.originalTriple ξ a c)).prod (normal l 1)) := by
  obtain ⟨Y,hY,hmean⟩ := hs
  let H₀ (z : (x.I × unitInterval) × Space n) : Space l × Space m :=
    (weakSignal d w j (x.X z.1.1),
     highSignal d w j a 0 (x.X z.1.1 + z.2) + warmNoise d w j c (Y (z.1.1,(F).pilot z.2,z.1.2)))
  have hh₀ : Measurable H₀ := by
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
  let H (z : (x.I × unitInterval) × Space n) :=
    (H₀ z,lowSignal d w j x v (x.X z.1.1 + z.2))
  have hh : Measurable H := hh₀.prodMk
    ((lowSignal d w j x v).continuous_of_finiteDimensional.measurable.comp
      (((measurable_of_finite x.X).comp measurable_fst.fst).add measurable_snd))
  have hp := keep_refreshed (M := fun ω => ((e).msg ω,R ω)) (Z := ξ) (F).dimV h.r
    (separate_seed hz) (replace_law d w j k.θ) (unpack_noise d w j 1) hh
  have he : T.originalTriple ξ a c =
      fun ω => H (((e).msg ω,R ω),√k.θ • ξ ω) := by
    funext ω
    rw [originalTriple,originalPair,hmean]
    rfl
  have hf : T.refreshedTriple ξ a c = fun ω : T.TestPoint =>
      H (((e).msg ω.1.1.1,R ω.1.1.1),DirectSim.replace d w j k.θ (ξ ω.1.1.1) ω.1.2) := by
    funext ω
    simp only [refreshedTriple,refreshedPair,baseHigh,fullPilot,H,H₀,replace_pilot,hmean]
  rw [he,hf]
  exact hp

end Six.FrameClean.Table
