import Six.EntranceRealDensity

/-! Coordinate regression and the projection on the score itself. -/
noncomputable section
namespace Six.EntranceReal.Mixture

open Letters MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → E) (hX : Measurable X)

local notation "γ" => stdGaussian E
local notation "P" => μ.map X

include hX in
theorem self_regression :
    (∫ w, ‖score P (X w.1+w.2)‖^2 ∂μ.prod γ) =
      ∫ w, ⟪w.2,score P (X w.1+w.2)⟫ ∂μ.prod γ := by
  let := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
  simpa only [real_inner_self_eq_norm_sq] using
    regression μ X hX (score P) (score_measurable P) (score_lp μ X hX)

include hX in
theorem axis_regression (e : E) :
    (∫ w, ⟪e,score P (X w.1+w.2)⟫^2 ∂μ.prod γ) =
      ∫ w, ⟪e,w.2⟫ * ⟪e,score P (X w.1+w.2)⟫ ∂μ.prod γ := by
  let := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
  let L : E →L[ℝ] E := InnerProductSpace.rankOne ℝ e e
  have hh := regression μ X hX (fun y => L (score P y))
    (L.continuous.measurable.comp (score_measurable P))
    ((score_lp μ X hX).continuousLinearMap_comp L)
  have he (v z : E) : ⟪v,L z⟫ = ⟪e,v⟫ * ⟪e,z⟫ := by
    change ⟪v,⟪e,z⟫ • e⟫ = _
    rw [real_inner_smul_right,real_inner_comm e v,mul_comm]
  simpa only [he,← sq] using hh

end Six.EntranceReal.Mixture
