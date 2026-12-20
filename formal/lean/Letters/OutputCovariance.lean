import Letters.Channel
import Letters.Localization
import Mathlib.Probability.Moments.CovarianceBilin

/-! Directional second moments of the Gaussian channel. The covariance
operator uses the centered input law, even for inputs of nonzero mean.
The two inputs and the noise are sampled from their product measure. -/

noncomputable section

namespace Letters.Channel

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The operator representing the centered covariance form of the input. -/
def Input.covariance (x : Input n) : Space n →L[ℝ] Space n :=
  continuousLinearMapOfBilin (covarianceBilin (x.μ.map x.X))

theorem Input.covariance_positive (x : Input n) : x.covariance.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  constructor
  · intro u v
    change ⟪x.covariance u, v⟫ = ⟪u, x.covariance v⟫
    rw [real_inner_comm _ u, Input.covariance, continuousLinearMapOfBilin_apply,
      continuousLinearMapOfBilin_apply, covarianceBilin_comm]
  · intro u
    rw [Input.covariance, continuousLinearMapOfBilin_apply]
    exact covarianceBilin_self_nonneg _

private theorem input_lp (x : Input n) : MemLp x.X 2 x.μ :=
  (memLp_two_iff_integrable_sq_norm x.measurable_X.aestronglyMeasurable).mpr x.energy

theorem Input.covariance_inner (x : Input n) (u v : Space n) :
    ⟪x.covariance u, v⟫ = ∫ w, ⟪u, x.X w - ∫ t, x.X t ∂x.μ⟫ *
      ⟪v, x.X w - ∫ t, x.X t ∂x.μ⟫ ∂x.μ := by
  have hm := x.measurable_X.aemeasurable (μ := x.μ)
  have hl : MemLp id 2 (x.μ.map x.X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hm).mpr (input_lp x)
  rw [Input.covariance, continuousLinearMapOfBilin_apply, covarianceBilin_apply hl,
    integral_map hm aestronglyMeasurable_id, integral_map hm (by fun_prop)]
  rfl

theorem Input.covariance_sq (x : Input n) (hx : (∫ w, x.X w ∂x.μ) = 0) (u : Space n) :
    ⟪x.covariance u, u⟫ = ∫ w, ⟪u, x.X w⟫ ^ 2 ∂x.μ := by
  rw [x.covariance_inner, hx]
  simp only [sub_zero, sq]

private theorem sq_add_prod {Ω Θ : Type} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Θ → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 ν)
    (hy : (∫ w, Y w ∂ν) = 0) :
    (∫ w, (X w.1 + Y w.2) ^ 2 ∂μ.prod ν) =
      (∫ w, X w ^ 2 ∂μ) + ∫ w, Y w ^ 2 ∂ν := by
  have hxy := (hX.integrable (by simp)).mul_prod (hY.integrable (by simp))
  have hx₂ := hX.integrable_sq.comp_fst ν
  have hy₂ := hY.integrable_sq.comp_snd μ
  simp_rw [add_sq, mul_assoc]
  rw [integral_add (hx₂.fun_add (hxy.const_mul 2)) hy₂, integral_add hx₂ (hxy.const_mul 2),
    integral_const_mul, integral_prod_mul, hy, integral_fun_fst (fun w => X w ^ 2),
    integral_fun_snd (fun w => Y w ^ 2), probReal_univ, probReal_univ]
  simp

private theorem gaussian_sq (u : Space n) :
    (∫ z, ⟪u, z⟫ ^ 2 ∂stdGaussian (Space n)) = ‖u‖ ^ 2 := by
  have h := congrArg (fun F : Space n →L[ℝ] Space n →L[ℝ] ℝ => F u u)
    (covarianceBilin_stdGaussian (E := Space n))
  change covarianceBilin (stdGaussian (Space n)) u u = innerSL ℝ u u at h
  rw [covarianceBilin_apply IsGaussian.memLp_two_id, innerSL_apply_apply,
    real_inner_self_eq_norm_sq] at h
  simpa only [id_eq, integral_id_stdGaussian, sub_zero, sq] using h

/-- At each receiver the projected input variances add with weights
one and the squared cross coefficient. A unit projection of the noise
adds one. -/
theorem directional_moment (a : ℝ) (x y : Input n)
    (hx : (∫ w, x.X w ∂x.μ) = 0) (hy : (∫ w, y.X w ∂y.μ) = 0)
    (u : Space n) :
    (∫ w, ⟪u, x.X w.1.1 + a • y.X w.1.2 + w.2⟫ ^ 2
      ∂(x.μ.prod y.μ).prod (stdGaussian (Space n))) =
      ‖u‖ ^ 2 + ⟪x.covariance u, u⟫ + a ^ 2 * ⟪y.covariance u, u⟫ := by
  let γ := stdGaussian (Space n)
  have hX : MemLp (fun w => ⟪u, x.X w⟫) 2 x.μ := (input_lp x).const_inner u
  have hY : MemLp (fun w => a * ⟪u, y.X w⟫) 2 y.μ :=
    ((input_lp y).const_inner (𝕜 := ℝ) u).const_mul a
  have hZ : MemLp (fun z => ⟪u, z⟫) 2 γ := IsGaussian.memLp_two_id.const_inner u
  have hXY : MemLp (fun w => ⟪u, x.X w.1⟫ + a * ⟪u, y.X w.2⟫) 2 (x.μ.prod y.μ) :=
    (hX.comp_fst y.μ).add (hY.comp_snd x.μ)
  have hY₀ : (∫ w, a * ⟪u, y.X w⟫ ∂y.μ) = 0 := by
    rw [integral_const_mul, integral_inner ((input_lp y).integrable (by simp)), hy,
      inner_zero_right, mul_zero]
  have hZ₀ : (∫ z, ⟪u, z⟫ ∂γ) = 0 := by
    have hi : Integrable (fun z => z) γ := IsGaussian.integrable_id
    rw [integral_inner hi, integral_id_stdGaussian, inner_zero_right]
  simp_rw [inner_add_right, real_inner_smul_right]
  rw [sq_add_prod hXY hZ hZ₀, sq_add_prod hX hY hY₀, gaussian_sq, x.covariance_sq hx,
    y.covariance_sq hy]
  simp_rw [mul_pow, integral_const_mul]
  ring

end Letters.Channel
