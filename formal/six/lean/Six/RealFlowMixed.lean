import Six.MeanCovResidualRows
import Six.DirectSimMean

/-! A mixed moment on the physical four-factor space. The opposite
signal is independent of the direct residual and the Gaussian
increment, while the common residual is orthogonal to its predictor. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Letters.Channel DirectSim
open scoped RealInnerProductSpace

variable {U V W G : Type} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace W] [MeasurableSpace G]
    {μ : Measure U} [IsProbabilityMeasure μ] {ρ : Measure V} [IsProbabilityMeasure ρ]
    {η : Measure W} [IsProbabilityMeasure η] {γ : Measure G} [IsProbabilityMeasure γ]

set_option maxHeartbeats 650000 in
theorem mixed_zero {f : V × W → ℝ} {a : U → ℝ} {b : V → ℝ} {c : G → ℝ}
    (hf : MemLp f 2 (ρ.prod η)) (ha : Center μ a) (hb : MemLp b 2 ρ)
    (hc : Center γ c) (he : (∫ z, f z * b z.1 ∂ρ.prod η) = 0) :
    (∫ z, f (z.1.1.2,z.1.2) * (a z.1.1.1 + b z.1.1.2 + c z.2)
      ∂((μ.prod ρ).prod η).prod γ) = 0 := by
  let P := (μ.prod ρ).prod η
  let F (z : (U × V) × W) := f (z.1.2,z.2)
  let Y (z : (U × V) × W) := a z.1.1 + b z.1.2
  have hp := measurePreserving_prodAssoc μ ρ η
  have hi : MemLp F 2 P := (hf.comp_snd μ).comp_measurePreserving hp
  have hj : MemLp Y 2 P := ((ha.1.comp_fst ρ).add (hb.comp_snd μ)).comp_fst η
  have hx : Integrable (fun z : U × V × W => f z.2 * a z.1) (μ.prod (ρ.prod η)) :=
    (hf.comp_snd μ).integrable_mul (ha.1.comp_fst _)
  have hy : Integrable (fun z : V × W => f z * b z.1) (ρ.prod η) :=
    hf.integrable_mul (hb.comp_fst _)
  have hz : (∫ z, F z * Y z ∂P) = 0 := by
    have hu : (∫ z, f z.2 * a z.1 ∂μ.prod (ρ.prod η)) = 0 := by
      rw [integral_prod_symm _ hx]
      simp only [integral_const_mul,ha.2,mul_zero,integral_zero]
    have hv := measurePreserving_snd.comp hp
    simp only [Y,mul_add]
    erw [integral_add (hp.hasLaw.integrable_comp hx) (hv.hasLaw.integrable_comp hy),
      hp.hasLaw.integral_comp hx.aestronglyMeasurable,
      hv.hasLaw.integral_comp hy.aestronglyMeasurable,hu,he,zero_add]
  change (∫ z, F z.1 * (Y z.1 + c z.2) ∂P.prod γ) = 0
  have hh : Integrable (fun z => F z * Y z) P := hi.integrable_mul hj
  have hk : Integrable (fun z => F z.1 * c z.2) (P.prod γ) :=
    (hi.comp_fst γ).integrable_mul (hc.1.comp_snd P)
  simp only [mul_add]
  erw [integral_add (measurePreserving_fst.hasLaw.integrable_comp hh) hk,
    measurePreserving_fst.hasLaw.integral_comp hh.aestronglyMeasurable,
    integral_prod_mul F c,hz,hc.2,mul_zero,zero_add]

end Six.EntranceReal.RealFlow
