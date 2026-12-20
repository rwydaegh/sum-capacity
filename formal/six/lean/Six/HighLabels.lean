import Six.HighMeasured
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # The physical pilot is known from the retained label

The physical representation and the posterior representation may
give different names to the labels. They generate the same measurable
space, so every retained pilot coordinate is a function of either name.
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

def pilotWord (ξ : (e).Ω → Space n) (ω : (e).Ω) :=
  x.X ((e).msg ω) + Real.sqrt k.θ • ξ ω

def knownPilot (ξ : (e).Ω → Space n) :=
  Measurable[(e).labels] ((F).pilot ∘ T.pilotWord ξ)

theorem physical_pilot :
    ∃ (ξ : (e).Ω → Space n) (R : (e).Ω → unitInterval),
      MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω)) (e).law
        (x.p.dist.prod ((stdGaussian (Space n)).prod volume)) ∧
      (∀ ω i, inner ℝ (highAxis d w j i) (ξ ω) = (e).noise ω i) ∧
      T.knownPilot ξ := by
  obtain ⟨K,N,ξ,R,D,_,_,_,hl,hz,hN,hK,_⟩ := T.physical
  refine ⟨ξ,R,hz,hN,?_⟩
  have hp : Measurable[(e).labels] K := by
    rw [hl]
    exact measurable_fst.comp (comap_measurable (fun ω => (K ω,N ω)))
  have he : (F).pilot ∘ T.pilotWord ξ = fun ω => Real.sqrt k.θ • K ω := by
    funext ω
    rw [Function.comp_apply,pilotWord,map_add,map_smul,hK,smul_add,smul_inv_smul₀
      (Real.sqrt_pos.mpr t.θ_pos).ne']
  unfold knownPilot
  rw [he]
  exact hp.const_smul (Real.sqrt k.θ)

def oppositeMean := (e).law[X | (e).labels]

theorem mean_known : Measurable[(e).labels] T.oppositeMean :=
  stronglyMeasurable_condExp.measurable

theorem direct_known : Measurable[(e).labels] T.directMean :=
  stronglyMeasurable_condExp.measurable

end Six.FrameClean.Table
