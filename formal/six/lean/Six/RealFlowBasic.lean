import Six.EntranceRealMixture

/-!
For a general law of the centers the score need not be bounded.
The upper support for the negative log likelihood gives a linear
bound, locally uniform when the centers vary continuously.
-/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Filter Real Mixture HeatBlocks
open scoped RealInnerProductSpace Topology

variable {E Ω κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [Fintype κ]

local notation "γ" => stdGaussian E

def entropy (μ : Measure Ω) (X : Ω → E) :=
  ∫ w, -log (density (μ.map X) (X w.1 + w.2)) ∂μ.prod γ

def pairing (μ : Measure Ω) (X V : Ω → E) :=
  ∫ w, ⟪score (μ.map X) (X w.1 + w.2), V w.1⟫ ∂μ.prod γ

def H (e : OrthonormalBasis κ ℝ E) (μ : Measure Ω) (X : Ω → E) (S : κ → ℝ) :=
  2 * entropy μ (inverseRoot e S ∘ X) + ∑ j, log (S j)

def component (e : OrthonormalBasis κ ℝ E) (μ : Measure Ω) (X : Ω → E) (S : κ → ℝ)
    (k : κ) (w : Ω × E) :=
  (√(S k))⁻¹ * ⟪e k, score (μ.map (inverseRoot e S ∘ X)) (inverseRoot e S (X w.1) + w.2)⟫

variable (P : Measure E) [IsProbabilityMeasure P]

theorem loss_nonneg (y : E) : 0 ≤ -log (density P y) := by
  apply neg_nonneg.mpr
  refine log_nonpos (positive P y).le ?_
  have h := integral_mono (kernel_int P y) (integrable_const (1 : ℝ))
    (fun x => exp_le_one_iff.mpr (show -‖y-x‖^2 / 2 ≤ 0 by
      linarith only [sq_nonneg ‖y-x‖]))
  simpa only [integral_const,probReal_univ,one_smul,density] using h

theorem score_sq_le (y : E) : ‖score P y‖^2 ≤ 2 * (-log (density P y)) := by
  have h := tangent P y (-score P y)
  rw [inner_neg_right,real_inner_self_eq_norm_sq,norm_neg] at h
  linarith only [loss_nonneg P (y + -score P y),h]

theorem loss_upper (y : E) :
    -log (density P y) ≤ 2 * (-log (density P 0)) + ‖y‖^2 := by
  have h := tangent P 0 y
  rw [zero_add] at h
  linarith only [h, real_inner_le_norm (score P 0) y, score_sq_le P 0,
    sq_nonneg (‖score P 0‖ - ‖y‖)]

theorem score_bound (y : E) :
    ‖score P y‖ ≤ 2 * (-log (density P 0) + 1 + ‖y‖) := by
  have hb := loss_nonneg P 0
  have hn := norm_nonneg y
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [score_sq_le P y, loss_upper P y, hb, hn, sq_nonneg ‖y‖,
    sq_nonneg (-log (density P 0)), mul_nonneg hb hn]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem first_le (y x : E) : ‖first y x‖ ≤ 1 := by
  rw [first,kernel,norm_smul,Real.norm_of_nonneg (exp_pos _).le,neg_div,exp_neg]
  exact (inv_mul_le_iff₀ (exp_pos _)).mpr (by
    linarith only [sq_nonneg (‖y-x‖-1),add_one_le_exp (‖y-x‖^2/2)])

variable {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : α → Ω → E} {X₀ : Ω → E} {y : α → E} {y₀ : E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem density_tendsto (hm : ∀ t, Measurable (X t)) (hm₀ : Measurable X₀)
    (hx : ∀ w, Tendsto (fun t => X t w) l (𝓝 (X₀ w))) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun t => density (μ.map (X t)) (y t)) l (𝓝 (density (μ.map X₀) y₀)) := by
  have he (f : Ω → E) (hf : Measurable f) (z : E) :
      density (μ.map f) z = ∫ w, kernel z (f w) ∂μ :=
    integral_map hf.aemeasurable (show Measurable (kernel z) by unfold kernel; fun_prop).aestronglyMeasurable
  simp_rw [he X₀ hm₀,fun t => he (X t) (hm t)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ae_of_all _ fun w => ?_)
    (integrable_const _) (ae_of_all _ fun w => ?_)
  · exact ((show Measurable (kernel (y t)) by unfold kernel; fun_prop).comp
      (hm t)).aestronglyMeasurable
  · rw [kernel,Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (by linarith only [sq_nonneg ‖y t-X t w‖])
  · exact ((((hy.sub (hx w)).norm.pow 2).neg).div_const 2).rexp

theorem score_tendsto (hm : ∀ t, Measurable (X t)) (hm₀ : Measurable X₀)
    (hx : ∀ w, Tendsto (fun t => X t w) l (𝓝 (X₀ w))) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun t => score (μ.map (X t)) (y t)) l (𝓝 (score (μ.map X₀) y₀)) := by
  have : IsProbabilityMeasure (μ.map X₀) :=
    (Measure.isProbabilityMeasure_map_iff hm₀.aemeasurable).mpr inferInstance
  unfold score
  refine ((density_tendsto μ hm hm₀ hx hy).inv₀ (positive _ _).ne').smul ?_
  have he (f : Ω → E) (hf : Measurable f) (z : E) :
      (∫ x, first z x ∂μ.map f) = ∫ w, first z (f w) ∂μ :=
    integral_map hf.aemeasurable (show Measurable (first z) by unfold first kernel; fun_prop).aestronglyMeasurable
  simp_rw [he X₀ hm₀,fun t => he (X t) (hm t)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ae_of_all _ fun w =>
      first_le _ _) (integrable_const _) (ae_of_all _ fun w => ?_)
  · exact ((show Measurable (first (y t)) by unfold first kernel; fun_prop).comp
      (hm t)).aestronglyMeasurable
  · exact ((((hy.sub (hx w)).norm.pow 2).neg).div_const 2).rexp.smul (hy.sub (hx w))

end Six.EntranceReal.RealFlow
