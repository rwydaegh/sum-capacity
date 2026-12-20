import Six.RealFlowBasic
import Six.EntranceRealDensity

/-! Coordinate identities for a mixture with a general law of centers.
The noise projection and the observational score have the same inner
products with square-integrable functions of the observation. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Real Mixture FineRotation
open scoped RealInnerProductSpace

variable {E Ω κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [Fintype κ] (e : OrthonormalBasis κ ℝ E)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → E}

local notation "γ" => stdGaussian E

def axis (X : Ω → E) (k : κ) (w : Ω × E) :=
  ⟪e k, score (μ.map X) (X w.1+w.2)⟫

theorem axis_lp (hX : Measurable X) (k : κ) :
    MemLp (axis e μ X k) 2 (μ.prod γ) :=
  (score_lp μ X hX).continuousLinearMap_comp (innerSL ℝ (e k))

theorem test_axis (hX : Measurable X) (k : κ) (g : E → E) (hg : Measurable g)
    (hi : MemLp (fun w : Ω × E => g (X w.1+w.2)) 2 (μ.prod γ)) :
    (∫ w, axis e μ X k w * ⟪e k, g (X w.1+w.2)⟫ ∂μ.prod γ) =
      ∫ w, ⟪e k, w.2⟫ * ⟪e k, g (X w.1+w.2)⟫ ∂μ.prod γ := by
  have ht := regression μ X hX (fun y => proj e k (g y))
    ((proj e k).continuous.measurable.comp hg) (hi.continuousLinearMap_comp (proj e k))
  have he (v w : E) : ⟪v, proj e k w⟫ = ⟪e k, v⟫ * ⟪e k, w⟫ := by
    rw [proj_eq, real_inner_smul_right, real_inner_comm (e k) v, mul_comm]
  simpa only [he, axis] using ht

theorem axis_noise (hX : Measurable X) (k : κ) :
    (∫ w, axis e μ X k w * ⟪e k, w.2⟫ ∂μ.prod γ) =
      ∫ w, axis e μ X k w ^ 2 ∂μ.prod γ := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have he := test_axis e μ hX k (score (μ.map X)) (score_measurable _) (score_lp μ X hX)
  simp only [axis, ← sq, mul_comm ⟪e k, _⟫ ⟪e k, score _ _⟫] at he ⊢
  exact he.symm

theorem axis_observation (hX : Measurable X) (hi : MemLp X 2 μ) (k : κ) :
    (∫ w, axis e μ X k w * ⟪e k, X w.1+w.2⟫ ∂μ.prod γ) = 1 := by
  have hu : MemLp (fun w : Ω × E => X w.1+w.2) 2 (μ.prod γ) :=
    (hi.comp_fst γ).add ((IsGaussian.memLp_two_id (μ := γ)).comp_snd μ)
  rw [test_axis e μ hX k (fun y => y) measurable_id hu]
  have he (y : E) : (∫ z, ⟪e k, z⟫ * ⟪e k, y + z⟫ ∂γ) = 1 := by
    simp only [inner_add_right, mul_add, ← sq]
    have hn := HeatBlocks.noise_lp e k
    rw [integral_add ((hn.integrable (by simp)).mul_const _) hn.integrable_sq,
      integral_mul_const, HeatBlocks.noise_mean, zero_mul, zero_add, HeatBlocks.noise_second]
  have hv : MemLp (fun w : Ω × E => ⟪e k, X w.1+w.2⟫) 2 (μ.prod γ) :=
    hu.continuousLinearMap_comp (innerSL ℝ (e k))
  have hh : Integrable (fun w : Ω × E => ⟪e k,w.2⟫ * ⟪e k,X w.1+w.2⟫) (μ.prod γ) :=
    ((HeatBlocks.noise_lp e k).comp_snd μ).integrable_mul hv
  rw [integral_prod _ hh]
  simp only [he, integral_const,probReal_univ,one_smul]

theorem axis_center (hX : Measurable X) (hi : MemLp X 2 μ) (k : κ) :
    (∫ w, axis e μ X k w * ⟪e k, X w.1⟫ ∂μ.prod γ) =
      1 - ∫ w, axis e μ X k w ^ 2 ∂μ.prod γ := by
  have hc : MemLp (fun w : Ω × E => ⟪e k, X w.1⟫) 2 (μ.prod γ) :=
    (hi.comp_fst γ).continuousLinearMap_comp (innerSL ℝ (e k))
  have ha := axis_lp e μ hX k
  have h₁ : Integrable (fun w => axis e μ X k w * ⟪e k,X w.1⟫) (μ.prod γ) :=
    ha.integrable_mul hc
  have h₂ : Integrable (fun w => axis e μ X k w * ⟪e k,w.2⟫) (μ.prod γ) :=
    ha.integrable_mul ((HeatBlocks.noise_lp e k).comp_snd μ)
  rw [← axis_noise e μ hX k,eq_sub_iff_add_eq,← axis_observation e μ hX hi k,
    ← integral_add h₁ h₂]
  simp only [inner_add_right,mul_add]

open HeatBlocks (inverseRoot)

theorem component_lp (hX : Measurable X) (S : κ → ℝ) (k : κ) :
    MemLp (component e μ X S k) 2 (μ.prod γ) :=
  (axis_lp e μ ((inverseRoot e S).continuous.measurable.comp hX) k).const_mul (√(S k))⁻¹

omit [IsProbabilityMeasure μ] [BorelSpace E] in
theorem component_sq (X : Ω → E) (S : κ → ℝ) (k : κ) (hs : 0 < S k) :
    (∫ w, component e μ X S k w ^ 2 ∂μ.prod γ) =
      (S k)⁻¹ * ∫ w, axis e μ (inverseRoot e S ∘ X) k w ^ 2 ∂μ.prod γ := by
  simp only [component,axis,Function.comp_apply,mul_pow,inv_pow,sq_sqrt hs.le,integral_const_mul]

theorem component_noise (hX : Measurable X) (S : κ → ℝ) (k : κ) (hs : 0 < S k) :
    (∫ w, component e μ X S k w * (√(S k) * ⟪e k, w.2⟫) ∂μ.prod γ) =
      S k * ∫ w, component e μ X S k w ^ 2 ∂μ.prod γ := by
  rw [component_sq e μ X S k hs, mul_inv_cancel_left₀ hs.ne',
    ← axis_noise e μ ((inverseRoot e S).continuous.measurable.comp hX) k]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [component,axis,Function.comp_apply]
  have hr := sqrt_pos.mpr hs
  field_simp

theorem component_observation (hX : Measurable X) (hi : MemLp X 2 μ)
    (S : κ → ℝ) (k : κ) (hs : 0 < S k) :
    (∫ w, component e μ X S k w * ⟪e k, X w.1 + HeatBlocks.rootMap e S w.2⟫ ∂μ.prod γ) =
      1 := by
  rw [← axis_observation e μ ((inverseRoot e S).continuous.measurable.comp hX)
    (hi.continuousLinearMap_comp (inverseRoot e S)) k]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [component,axis,Function.comp_apply,inner_add_right,HeatBlocks.rootMap,inverseRoot,
    diag_inner]
  have hr := sqrt_pos.mpr hs
  field_simp

end Six.EntranceReal.RealFlow
