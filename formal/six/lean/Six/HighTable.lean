import Six.HighActual

/-! # The tag and the two physical residuals

The finite posterior gives a conditional mean in direct coordinates.
The other sender's high axes give the weak error on the same space.
Its second moment is exactly the entry measured in the row.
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
local notation "C" => Design.code F ∘ AngleTerminal.Experiment.msg e
local notation "B" => highAxis d w (!j)
local notation "X" => axes x B ∘ AngleTerminal.Experiment.msg e

def directMean := (e).law[(F).symbol ∘ C | (e).labels]

theorem directMean_meas : Measurable T.directMean :=
  (stronglyMeasurable_condExp.mono (e).le).measurable

def weakError (ω : (e).Ω) :=
  AngleTerminal.pack ((X) ω - (e).law[X | (e).labels] ω) (0 : Space 0)

theorem weakError_meas : Measurable T.weakError :=
  AngleTerminal.measurable_pack (((measurable_of_finite (axes x B)).comp (e).msg_meas).sub
    (stronglyMeasurable_condExp.mono (e).le).measurable) measurable_const

theorem weak_energy :
    Integrable (fun ω => ‖T.weakError ω‖^2) (e).law ∧
    (∫ ω, ‖T.weakError ω‖^2 ∂(e).law) = T.disclosure.residualPower B := by
  simp only [weakError,AngleTerminal.norm_pack,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  exact ⟨T.disclosure.residual_integrable B,rfl⟩

variable {i z : Row} (h : PilotCharge.Record x k (design d w j x v) T.s v i z)

def sample := (e).law.prod (normal (F).dimV h.r)

instance sample_probability : IsProbabilityMeasure (T.sample h) := by
  unfold sample
  infer_instance

def shifted (u : (e).Ω × Space (F).dimV) :=
  (F).part (x.X ((e).msg u.1)) - T.directMean u.1 + u.2

theorem shifted_meas : Measurable T.shifted :=
  ((((measurable_of_finite (fun i => (F).part (x.X i))).comp (e).msg_meas).sub
    T.directMean_meas).comp measurable_fst).add measurable_snd

theorem law_of_shift :
    ∃ L : (e).Ω → Tag x F, Measurable L ∧
      (e).labels = MeasurableSpace.comap L inferInstance ∧
      (T.sample h).map (fun z => (L z.1,T.shifted z)) =
        (warm x k F T.s h).map (warmResidual x k F T.s) := by
  obtain ⟨L,hl,hlabels,he⟩ := T.coupled
  have hc : Measurable (C) := (measurable_of_finite (F).code).comp (e).msg_meas
  have hj : (e).law.map (fun ω => (L ω,(C) ω)) = hotJoint x k F T.s h := he
  have hm : T.directMean =ᵐ[(e).law] tagMean x k F T.s ∘ L := by
    unfold directMean
    rw [hlabels]
    exact conditional_symbol x k F T.s h (e).law hl hc hj
  refine ⟨L,hl,hlabels,?_⟩
  have hy := noisy_law x k F T.s h (e).law hl hc hj hm
  simp only [Function.comp_apply,Design.signal] at hy
  exact hy

end Six.FrameClean.Table
