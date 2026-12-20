import Six.EntranceRealDraw
import Six.EntranceRealInformation

/-! The experiment used for score moments and the posterior kernel
used for divergence give the same physical joint law. A realization of
the labels and symbols works at every heat, without choosing a new
posterior as the heat changes. -/

noncomputable section
namespace Six.EntranceReal.Classes

open MeasureTheory ProbabilityTheory HeatBlocks Letters Letters.Channel
open scoped ENNReal ProbabilityTheory

variable {ι κ Ω W : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] {n : ℕ} (a : Classes ι κ (Space n) Ω)
    [MeasurableSpace ι] [MeasurableSingletonClass ι]

local notation "γ" => stdGaussian (Space n)
local notation "D" => (Ω × ι) × Space n

def output (T : κ → ℝ) (z : D) := a.X z.1.1 z.1.2 + rootMap a.e T z.2

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem output_eq (T : κ → ℝ) (z : D) :
    a.output T z = a.read T (z.1.1,z.1.2,z.2) := rfl

set_option maxHeartbeats 550000 in
theorem output_meas (T : κ → ℝ) : Measurable (a.output T) := by
  have hm : Measurable (fun w => ∑ j, (a.q w).prob j • a.x j) :=
    Finset.measurable_fun_sum _ fun j _ => ((measurable_pi_apply j).comp a.hq).smul measurable_const
  exact (((measurable_of_finite a.x).comp measurable_fst.snd).sub
    (hm.comp measurable_fst.fst)).add ((rootMap a.e T).continuous.measurable.comp measurable_snd)

theorem sample_law (T : κ → ℝ) :
    MeasurePreserving (fun z : D => (z.1.1,a.output T z)) a.draw (a.sample T) := by
  let := a.prob
  have hm := measurable_fst.fst.prodMk (a.output_meas T)
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have hg := hf.comp hm
  erw [draw,sample,lintegral_map hf hm,lintegral_prod _ hg.aemeasurable,
    Measure.lintegral_compProd hg.lintegral_prod_right',Measure.lintegral_compProd hf]
  refine lintegral_congr fun w => ?_
  have hu : Measurable (fun z : ι × Space n => a.X w z.1 + rootMap a.e T z.2) :=
    ((measurable_of_finite (a.X w)).comp measurable_fst).add
      ((rootMap a.e T).continuous.measurable.comp measurable_snd)
  erw [experiment_eq,HeatBlocks.law,lintegral_map (hf.comp measurable_prodMk_left) hu,
    lintegral_prod _ ((hf.comp measurable_prodMk_left).comp hu).aemeasurable]
  rfl

variable [MeasurableSpace W] (μ : Measure W) [SFinite μ] {L : W → Ω} {I : W → ι}

/-- The label and finite symbol are recorded before adding the noise. -/
def Tagged (L : W → Ω) (I : W → ι) :=
  MeasurePreserving (fun w => (L w,I w)) μ (a.μ ⊗ₘ a.posterior)

omit [MeasurableSingletonClass ι] in
theorem Tagged.draw (h : a.Tagged μ L I) :
    MeasurePreserving (fun z : W × Space n => ((L z.1,I z.1),z.2)) (μ.prod γ) a.draw :=
  MeasurePreserving.prod h (MeasurePreserving.id _)

theorem Tagged.represents (h : a.Tagged μ L I) (T : κ → ℝ) :
    a.Represents T (μ.prod γ) (L ∘ Prod.fst)
      (fun z => a.X (L z.1) (I z.1) + rootMap a.e T z.2) := by
  refine ⟨MeasurableEquiv.refl _,?_⟩
  have hh := (a.sample_law T).comp (Tagged.draw a μ h)
  change (a.sample T).map id = _
  rw [Measure.map_id]
  exact hh.map_eq.symm

end Six.EntranceReal.Classes
