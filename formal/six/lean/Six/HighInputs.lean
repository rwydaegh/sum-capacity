import Six.HighTable
import Six.HighTilt

/-! # The two extra signals on the selected experiment

The first is the error in the opposite high axes. In each paired
plane, rotate that error and the pilot noise to obtain the second
signal. The same pilot noise generates both observations.
-/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry
open scoped ENNReal ProbabilityTheory Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment
local notation "B" => highAxis d w (!j)
local notation "X" => axes x B ∘ AngleTerminal.Experiment.msg e
local notation "I" => active d w (!j)

def opposite (ω : (e).Ω) := (X) ω - (e).law[X | (e).labels] ω

theorem opposite_meas : Measurable T.opposite :=
  ((measurable_of_finite (axes x B)).comp (e).msg_meas).sub
    (stronglyMeasurable_condExp.mono (e).le).measurable

def rotated (noiseMap : (e).Ω → Space n) (ω : (e).Ω) :=
  AngleTerminal.pack (HighTilt.mix d w j k.θ (noiseMap ω) (T.opposite ω)) (0 : Space 0)


private theorem packed {Ω : Type} [MeasurableSpace Ω] {z : Ω → Space n} {u : Ω → V I}
    (hz : Measurable z) (hu : Measurable u) :
    Measurable (fun ω => AngleTerminal.pack (HighTilt.mix d w j k.θ (z ω) (u ω)) (0 : Space 0)) := by
  have hm := (HighTilt.measurable_mix d w j k.θ).comp (hz.prodMk hu)
  exact AngleTerminal.measurable_pack (u := fun ω => HighTilt.mix d w j k.θ (z ω) (u ω))
    (w := fun _ => (0 : Space 0)) hm measurable_const

theorem rotated_meas {noiseMap : T.disclosure.experiment.Ω → Space n} (hz : Measurable noiseMap) :
    Measurable (T.rotated noiseMap) := by
  unfold rotated
  exact packed (d := d) (w := w) (j := j) (k := k) (z := noiseMap) (u := T.opposite)
    hz T.opposite_meas

theorem rotated_cost {noiseMap : T.disclosure.experiment.Ω → Space n} (hz : MeasurePreserving noiseMap (e).law (stdGaussian (Space n))) :
    Integrable (fun ω => ‖T.rotated noiseMap ω‖^2) (e).law ∧
    (∫ ω, ‖T.rotated noiseMap ω‖^2 ∂(e).law) ≤
      2*k.θ*Frames.B d w + 2*T.disclosure.residualPower B := by
  simp only [rotated,AngleTerminal.norm_pack,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  exact HighTilt.cost d w j k.θ hz T.opposite_meas k.θ_nonneg
    (T.disclosure.residual_integrable B)

theorem ambient {noiseMap : T.disclosure.experiment.Ω → Space n} {R : (e).Ω → unitInterval}
    (h : MeasurePreserving (fun ω => ((e).msg ω,noiseMap ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume))) :
    MeasurePreserving noiseMap (e).law (stdGaussian (Space n)) := by
  have hs : MeasurePreserving Prod.snd
      (x.p.dist.prod ((stdGaussian (Space n)).prod (volume : Measure unitInterval)))
      ((stdGaussian (Space n)).prod (volume : Measure unitInterval)) :=
    ⟨measurable_snd,Measure.snd_prod⟩
  have hf : MeasurePreserving Prod.fst
      ((stdGaussian (Space n)).prod (volume : Measure unitInterval)) (stdGaussian (Space n)) :=
    ⟨measurable_fst,Measure.fst_prod⟩
  exact hf.comp (hs.comp h)

end Six.FrameClean.Table
