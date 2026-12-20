import Six.NoisyDisclosure
import Six.LowDisintegrate

/-! Splitting a conditional Gaussian divergence after a disclosure.
The chain rule retains the information about all the other readings
given the low pilot. No density of those readings is required. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel MeasureTheory ProbabilityTheory InformationTheory HeatShift
open scoped ENNReal ProbabilityTheory

variable {Ω U V W : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → U} {X : Ω → V} {C : Ω → W}

theorem information_chain (Q : Measure V) [IsProbabilityMeasure Q]
    (hl : Measurable L) (hx : Measurable X) (hc : Measurable C) :
    klDiv (μ.map (fun ω => ((L ω,C ω),X ω))) ((μ.map (fun ω => (L ω,C ω))).prod Q) =
      klDiv (μ.map (fun ω => (L ω,X ω))) ((μ.map L).prod Q) +
        conditionalInfo μ L X C := by
  let e : (U × W) × V ≃ᵐ (U × V) × W :=
    ⟨⟨fun z => ((z.1.1,z.2),z.1.2), fun z => ((z.1.1,z.2),z.1.2),
      fun _ => rfl,fun _ => rfl⟩,(measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd,
      (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd⟩
  let κ := condDistrib C L μ
  let f := fun ω => (L ω,X ω)
  have hf : Measurable f := hl.prodMk hx
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map (fun ω => (L ω,C ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hl.prodMk hc).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map (fun ω => ((L ω,C ω),X ω))) :=
    (Measure.isProbabilityMeasure_map_iff ((hl.prodMk hc).prodMk hx).aemeasurable).mpr inferInstance
  have href : ((μ.map (fun ω => (L ω,C ω))).prod Q).map e =
      ((μ.map L).prod Q) ⊗ₘ Kernel.prodMkRight V κ := by
    have h := NoisyDisclosure.reference (μ.map L) Q κ (Kernel.prodMkRight V κ)
      measurable_id (fun _ _ => rfl)
    rw [Measure.map_id] at h
    rw [← compProd_map_condDistrib hl.aemeasurable hc.aemeasurable]
    exact h
  have ha := klDiv_compProd_eq_add (μ.map f) ((μ.map L).prod Q)
    (condDistrib C f μ) (Kernel.prodMkRight V κ)
  rw [compProd_map_condDistrib hf.aemeasurable hc.aemeasurable] at ha
  rw [kl_rearrange _ _ e, href, Measure.map_map e.measurable ((hl.prodMk hc).prodMk hx)]
  exact ha

end Six.OutputSecond
