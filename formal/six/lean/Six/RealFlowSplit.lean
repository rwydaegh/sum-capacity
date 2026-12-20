import Six.LowAxes

/-! Marginalization of the replacement experiment. The Gaussian
coordinates on the moving axes are independent of the retained
output and the moving signal. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory HeatBlocks FineRotation Letters.Channel FrameLabel
open scoped RealInnerProductSpace

variable {Ω κ : Type} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] {n : ℕ}
    (e : OrthonormalBasis κ ℝ (Space n)) (A : Finset κ)
    (T : κ → ℝ) (Y Q : Ω → Space n)

local notation "E" => Space n
local notation "γ" => stdGaussian (Space n)
local notation "U" => Space (Fintype.card ((Aᶜ : Finset κ)))
local notation "V" => Space (Fintype.card A)

def rest := diag e (fun j => if j ∈ A then 0 else 1)

def trialInfo (z : Ω × E) :=
  (Y z.1 + rest e A (rootMap e T z.2),Q z.1)

def trialSample (z : Ω × E) :=
  (trialInfo e A T Y Q z,project e A (rootMap e T z.2))

theorem trialInfo_meas (hy : Measurable Y) (hq : Measurable Q) :
    Measurable (trialInfo e A T Y Q) :=
  ((hy.comp measurable_fst).add ((rest e A).continuous.measurable.comp
    ((rootMap e T).continuous.measurable.comp measurable_snd))).prodMk (hq.comp measurable_fst)

theorem trialSample_meas (hy : Measurable Y) (hq : Measurable Q) :
    Measurable (trialSample e A T Y Q) :=
  (trialInfo_meas e A T Y Q hy hq).prodMk
    ((project e A).continuous_of_finiteDimensional.measurable.comp
      ((rootMap e T).continuous.measurable.comp measurable_snd))

theorem trialSample_law (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (hy : Measurable Y) (hq : Measurable Q) :
    MeasurePreserving (trialSample e A T Y Q) (ρ.prod γ)
      (((ρ.prod γ).map (trialInfo e A T Y Q)).prod (LowAxes.block A T)) := by
  let σ := LowAxes.split e A
  let G := LowAxes.block (Aᶜ : Finset κ) T
  let H := LowAxes.block A T
  let f (z : Ω × U) := (Y z.1 + σ.symm (z.2,0),Q z.1)
  have hf : Measurable f :=
    ((hy.comp measurable_fst).add (σ.symm.measurable.comp
      (measurable_snd.prodMk measurable_const))).prodMk (hq.comp measurable_fst)
  have hg : MeasurePreserving (rootMap e T) γ (gaussian e T) :=
    ⟨(rootMap e T).continuous.measurable,rfl⟩
  have hh : MeasurePreserving σ (gaussian e T) (G.prod H) :=
    ⟨σ.measurable,LowAxes.factor e A T⟩
  have hp := ((measurePreserving_prodAssoc ρ G H).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id ρ).prod (hh.comp hg))
  have hr (z : E) : σ.symm ((σ z).1,0) = rest e A z := by
    apply σ.injective
    rw [MeasurableEquiv.apply_symm_apply]
    exact (LowAxes.split_mask e A z).symm
  have h₁ : trialInfo e A T Y Q = f ∘ Prod.fst ∘
      (fun z : Ω × E => ((z.1,(σ (rootMap e T z.2)).1),(σ (rootMap e T z.2)).2)) := by
    funext z
    simp only [Function.comp_apply,f,hr,trialInfo]
  have h₂ : trialSample e A T Y Q = Prod.map f id ∘
      (fun z : Ω × E => ((z.1,(σ (rootMap e T z.2)).1),(σ (rootMap e T z.2)).2)) := by
    funext z
    exact Prod.ext (congrFun h₁ z) rfl
  have h₃ : (ρ.prod γ).map (trialInfo e A T Y Q) = (ρ.prod G).map f := by
    rw [h₁]
    exact ((show MeasurePreserving f (ρ.prod G) ((ρ.prod G).map f) from
      ⟨hf,rfl⟩).comp (measurePreserving_fst.comp hp)).map_eq
  rw [h₃,h₂]
  exact ((show MeasurePreserving f (ρ.prod G) ((ρ.prod G).map f) from
    ⟨hf,rfl⟩).prod (MeasurePreserving.id H)).comp hp

end Six.EntranceReal.RealFlow
