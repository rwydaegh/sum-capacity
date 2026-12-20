import Six.CoupledTangent

/-! Conditional entropy comparison on a common base measure.
The base can be the law of the kept observation times Lebesgue
measure on the remaining blocks. The two likelihoods need agree
neither on their support vectors nor on their smoothing variances. -/

noncomputable section
namespace Six.EntranceReal

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

variable {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure E}
    {Y Z : Ω → E} {f g : E → ℝ} {D : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem observe (hf : Measurable f) (hn : ∀ y, 0 < f y)
    (h : HasLaw Y (ν.withDensity (fun y => ENNReal.ofReal (f y))) μ)
    (hg : Measurable g) :
    (Integrable (fun w => g (Y w)) μ ↔ Integrable (fun y => f y * g y) ν) ∧
    (∫ w, g (Y w) ∂μ) = ∫ y, f y * g y ∂ν := by
  have ha : Integrable (fun w => g (Y w)) μ ↔
      Integrable g (ν.withDensity (fun y => ENNReal.ofReal (f y))) := by
    rw [← h.map_eq, integrable_map_measure hg.aestronglyMeasurable h.aemeasurable]
    rfl
  have hb : (∫ w, g (Y w) ∂μ) =
      ∫ y, g y ∂ν.withDensity (fun y => ENNReal.ofReal (f y)) :=
    h.integral_comp hg.aestronglyMeasurable
  have ht : ∀ᵐ y ∂ν, ENNReal.ofReal (f y) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [ha,hb,integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal ht,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal ht]
  simp only [ENNReal.toReal_ofReal (hn _).le,smul_eq_mul,iff_self,and_self]

/-- Integrate a pointwise upper support for the negative log trial
density. The true-law expectation of the likelihood ratio is one. -/
theorem entropy_compare (hf : Measurable f) (hn : ∀ y, 0 < f y)
    (hy : HasLaw Y (ν.withDensity (fun y => ENNReal.ofReal (f y))) μ)
    (hg : Measurable g) (hp : ∀ y, 0 < g y)
    (hz : HasLaw Z (ν.withDensity (fun y => ENNReal.ofReal (g y))) μ)
    (hi : Integrable (fun w => -log (f (Y w))) μ)
    (hj : Integrable (fun w => -log (g (Z w))) μ) (hd : Integrable D μ)
    (h : ∀ᵐ w ∂μ, -log (g (Y w)) ≤ -log (g (Z w)) + D w) :
    (∫ w, -log (f (Y w)) ∂μ) ≤ (∫ w, -log (g (Z w)) ∂μ) + ∫ w, D w ∂μ := by
  have hmass := (observe hg hp hz (g := fun _ => (1:ℝ)) measurable_const).2
  simp only [integral_const,probReal_univ,one_smul,mul_one] at hmass
  have hr := observe hf hn hy (g := fun y => g y/f y) (hg.div hf)
  simp only [mul_div_cancel₀ _ (hn _).ne'] at hr
  have hi' := hr.1.mpr (Integrable.of_integral_ne_zero (hmass.symm.trans_ne one_ne_zero))
  have h₁ := (hi'.sub' (integrable_const (1:ℝ)))
  have h₂ : (∫ w, -log (f (Y w)) ∂μ) ≤
      ∫ w, -log (g (Z w)) + D w + (g (Y w) / f (Y w) - 1) ∂μ := by
    refine integral_mono_ae hi ((hj.add hd).add h₁) ?_
    filter_upwards [h] with w hw
    have hu := log_le_sub_one_of_pos (div_pos (hp (Y w)) (hn (Y w)))
    rw [log_div (hp _).ne' (hn _).ne'] at hu
    linarith only [hu,hw]
  rw [integral_add (hj.fun_add hd) h₁,integral_add hj hd,integral_sub hi' (integrable_const _),
    hr.2,← hmass,integral_const,probReal_univ,one_smul,sub_self,add_zero] at h₂
  exact h₂

end Six.EntranceReal
