import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Gaussian projections in the marked-direction receiver of Proposition 3. -/
noncomputable section

namespace Letters.Projection
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At zero we use the fixed reference direction e. -/
def direction (e x : E) : E := by
  classical
  exact if x = 0 then e else NormedSpace.normalize x

theorem norm_direction {e : E} (he : ‖e‖ = 1) (x : E) : ‖direction e x‖ = 1 := by
  by_cases hx : x = 0
  · simp [direction, hx, he]
  · simp [direction, hx]

theorem direction_inner (e x : E) : ⟪direction e x, x⟫_ℝ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [direction, ite_eq_right hx, NormedSpace.normalize, real_inner_smul_left,
      real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_direction (e : E) : Measurable (direction e) := by
  classical
  exact Measurable.ite (measurableSet_singleton (0 : E)) measurable_const
    (measurable_id.norm.inv.smul measurable_id)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D X Y : Ω → E}

/-- A fixed unit projection has variance one. -/
theorem fixed {d : E} (hd : ‖d‖ = 1) (hX : HasLaw X (stdGaussian E) μ) :
    HasLaw (fun ω => ⟪d, X ω⟫_ℝ) (gaussianReal 0 1) μ := by
  have h : HasLaw (innerSL ℝ d) (gaussianReal 0 1) (stdGaussian E) := by
    refine ⟨(innerSL ℝ d).continuous.aemeasurable, ?_⟩
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, hd]
    simp
  exact h.fun_comp hX

variable [IsProbabilityMeasure μ]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Average the same law over all independent unit directions. -/
private theorem mix {F : Type*} [MeasurableSpace F] {T : Ω → F} {ν : Measure ℝ}
    (hD : Measurable D) (hu : ∀ ω, ‖D ω‖ = 1) (hT : AEMeasurable T μ)
    (hi : IndepFun D T μ) (f : E × F → ℝ) (hf : Measurable f)
    (h : ∀ d : E, ‖d‖ = 1 → HasLaw (fun ω => f (d, T ω)) ν μ) :
    HasLaw (fun ω => f (D ω, T ω)) ν μ := by
  have hp : HasLaw (fun ω => (D ω, T ω)) ((μ.map D).prod (μ.map T)) μ :=
    ⟨hD.aemeasurable.prodMk hT, hi.map_prod_eq_prod_map_map hD.aemeasurable hT⟩
  suffices hh : HasLaw f ν ((μ.map D).prod (μ.map T)) from hh.fun_comp hp
  refine ⟨hf.aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
  have he : ∀ᵐ d ∂μ.map D, ‖d‖ = 1 :=
    (ae_map_iff hD.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)).2
      (Filter.Eventually.of_forall hu)
  have : IsProbabilityMeasure (μ.map D) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  calc
    _ = ∫⁻ _ : E, ν s ∂μ.map D := by
      apply lintegral_congr_ae
      filter_upwards [he] with d hd
      rw [Measure.map_apply_of_aemeasurable hT (measurable_prodMk_left (hf hs))]
      exact (h d hd).measure_eq (p := fun z => z ∈ s) hs
    _ = ν s := by simp

theorem projected (hD : Measurable D) (hu : ∀ ω, ‖D ω‖ = 1)
    (hX : HasLaw X (stdGaussian E) μ) (hi : IndepFun D X μ) :
    HasLaw (fun ω => ⟪D ω, X ω⟫_ℝ) (gaussianReal 0 1) μ :=
  mix hD hu hX.aemeasurable hi (fun p => ⟪p.1, p.2⟫_ℝ)
    (by fun_prop : Continuous (fun p : E × E => ⟪p.1, p.2⟫_ℝ)).measurable
    (fun _ hd => fixed hd hX)

omit [IsProbabilityMeasure μ] in
private theorem scaled {d : E} (hd : ‖d‖ = 1) (hX : HasLaw X (stdGaussian E) μ) (a : ℝ) :
    HasLaw (fun ω => ⟪d, a • X ω⟫_ℝ) (gaussianReal 0 (a ^ 2).toNNReal) μ := by
  have hv : NNReal.mk (a ^ 2) (sq_nonneg a) = (a ^ 2).toNNReal :=
    NNReal.eq (Real.coe_toNNReal _ (sq_nonneg a)).symm
  rw [← hv]
  simpa only [real_inner_smul_right, mul_zero, mul_one] using
    gaussianReal_const_mul (fixed hd hX) a

/-- This covers both a wrong list entry with channel noise and the sum of
private and channel noise along the selected direction. -/
theorem projected_sum (hD : Measurable D) (hu : ∀ ω, ‖D ω‖ = 1)
    (hX : HasLaw X (stdGaussian E) μ) (hY : HasLaw Y (stdGaussian E) μ)
    (hXY : IndepFun X Y μ) (hi : IndepFun D (fun ω => (X ω, Y ω)) μ) (a b : ℝ) :
    HasLaw (fun ω => ⟪D ω, a • X ω + b • Y ω⟫_ℝ)
      (gaussianReal 0 ((a ^ 2).toNNReal + (b ^ 2).toNNReal)) μ := by
  let f : E × E × E → ℝ := fun p => ⟪p.1, a • p.2.1 + b • p.2.2⟫_ℝ
  have hf : Continuous f := by unfold f; fun_prop
  refine mix hD hu (hX.aemeasurable.prodMk hY.aemeasurable) hi f hf.measurable ?_
  intro d hd
  have hi' := hXY.comp (φ := fun x => ⟪d, a • x⟫_ℝ) (ψ := fun y => ⟪d, b • y⟫_ℝ)
    (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))
  have ha := scaled hd hX a
  have hb := scaled hd hY b
  simp only [f, inner_add_right]
  refine ⟨ha.aemeasurable.add hb.aemeasurable, ?_⟩
  have hsum :=
    gaussianReal_add_gaussianReal_of_indepFun hi' ha hb
  rw [zero_add] at hsum
  exact hsum

end Letters.Projection
