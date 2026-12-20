import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Negative score of a finite Gaussian mixture

Fix a label and let `x i` be the possible inputs. The weights `w i` may
include the common Gaussian normalizing constant. Only their nonnegativity
and positive total mass matter. All identities are pointwise in the observation.
-/

noncomputable section

namespace Letters.Score

open scoped RealInnerProductSpace
open Finset

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Joint density contribution of one input at observation `y`. -/
def component (v w : ℝ) (x y : E) : ℝ :=
  w * Real.exp ((-(2 * v)⁻¹) * ‖y - x‖ ^ 2)

def density (v : ℝ) (w : ι → ℝ) (x : ι → E) (y : E) : ℝ :=
  ∑ i, component v (w i) (x i) y

def posterior (v : ℝ) (w : ι → ℝ) (x : ι → E) (y : E) (i : ι) : ℝ :=
  component v (w i) (x i) y / density v w x y

/-- Posterior mean of the additive noise, divided by the noise variance. -/
def negScore (v : ℝ) (w : ι → ℝ) (x : ι → E) (y : E) : E :=
  ∑ i, posterior v w x y i • (v⁻¹ • (y - x i))

variable {v : ℝ} {w : ι → ℝ} (x : ι → E) (y : E)

omit [InnerProductSpace ℝ E] in
theorem density_pos (hw : ∀ i, 0 ≤ w i) (hm : 0 < ∑ i, w i) :
    0 < density v w x y := by
  have hex : ∃ i, 0 < w i := by
    by_contra! h
    exact hm.not_ge (sum_nonpos fun i _ => h i)
  obtain ⟨i, hi⟩ := hex
  exact sum_pos' (fun j _ => mul_nonneg (hw j) (Real.exp_pos _).le)
    ⟨i, mem_univ _, mul_pos hi (Real.exp_pos _)⟩

omit [InnerProductSpace ℝ E] in
theorem posterior_nonneg (hw : ∀ i, 0 ≤ w i) (hm : 0 < ∑ i, w i) (i : ι) :
    0 ≤ posterior v w x y i :=
  div_nonneg (mul_nonneg (hw i) (Real.exp_pos _).le) (density_pos x y hw hm).le

omit [InnerProductSpace ℝ E] in
theorem sum_posterior (hw : ∀ i, 0 ≤ w i) (hm : 0 < ∑ i, w i) :
    ∑ i, posterior v w x y i = 1 := by
  unfold posterior
  rw [← sum_div]
  exact div_self (density_pos x y hw hm).ne'

theorem negScore_eq (hw : ∀ i, 0 ≤ w i) (hm : 0 < ∑ i, w i) :
    negScore v w x y = v⁻¹ • (y - ∑ i, posterior v w x y i • x i) := by
  unfold negScore
  simp_rw [smul_comm (posterior v w x y _) v⁻¹, ← Finset.smul_sum, smul_sub,
    sum_sub_distrib, ← sum_smul, sum_posterior x y hw hm, one_smul, smul_sub]

private theorem component_deriv (v w : ℝ) (x y : E) :
    HasFDerivAt (component v w x)
      ((-component v w x y) • innerSL ℝ (v⁻¹ • (y - x))) y := by
  have hd := ((((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).norm_sq.const_mul
    (-(2 * v)⁻¹)).exp.const_mul w)
  convert! hd using 1
  ext h
  simp only [component, id_eq, smul_apply, two_smul, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, mul_inv_rev]
  ring

/-- Fréchet derivative without a completeness assumption on the ambient space. -/
theorem negLog_hasFDerivAt (hw : ∀ i, 0 ≤ w i) (hm : 0 < ∑ i, w i) :
    HasFDerivAt (fun z => -Real.log (density v w x z)) (innerSL ℝ (negScore v w x y)) y := by
  have hd : HasFDerivAt (density v w x)
      (∑ i, (-component v (w i) (x i) y) • innerSL ℝ (v⁻¹ • (y - x i))) y :=
    HasFDerivAt.fun_sum fun i _ => component_deriv v (w i) (x i) y
  convert (hd.log (density_pos x y hw hm).ne').neg using 1
  ext h
  simp only [innerSL_apply_apply, negScore, sum_inner, real_inner_smul_left,
    neg_apply, smul_apply, sum_apply,
    smul_eq_mul, mul_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  unfold posterior
  ring

/-- In a real Hilbert space, this posterior mean is the gradient of minus log density. -/
theorem negLog_hasGradientAt [CompleteSpace E] (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < ∑ i, w i) :
    HasGradientAt (fun z => -Real.log (density v w x z)) (negScore v w x y) y :=
  negLog_hasFDerivAt x y hw hm

/-- For positive variance the score is the conditional mean of the standardized
Gaussian noise divided by its standard deviation. -/
theorem gradient_eq_meanNoise [CompleteSpace E] (hv : 0 < v) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < ∑ i, w i) :
    gradient (fun z => -Real.log (density v w x z)) y =
      (Real.sqrt v)⁻¹ • ∑ i, posterior v w x y i • ((Real.sqrt v)⁻¹ • (y - x i)) := by
  rw [(negLog_hasGradientAt x y hw hm).gradient, negScore, Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_comm (Real.sqrt v)⁻¹ (posterior v w x y i), smul_smul (Real.sqrt v)⁻¹,
    ← mul_inv, Real.mul_self_sqrt hv.le]

private theorem mean_sq_decomposition (b : ι → ℝ) (z : ι → E) (m : E)
    (hb : ∑ i, b i = 1) (hm : ∑ i, b i • z i = m) :
    (∑ i, b i * ‖z i‖ ^ 2) = ‖m‖ ^ 2 + ∑ i, b i * ‖z i - m‖ ^ 2 := by
  have he : ∑ i, b i * ⟪z i, m⟫ = ‖m‖ ^ 2 := by
    simp_rw [← real_inner_smul_left, ← sum_inner, hm, real_inner_self_eq_norm_sq]
  have hexp (i : ι) : b i * ‖z i - m‖ ^ 2 =
      b i * ‖z i‖ ^ 2 - 2 * (b i * ⟪z i, m⟫) + b i * ‖m‖ ^ 2 := by
    rw [norm_sub_sq_real]
    ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, he, hb]
  ring

/-- Exact Jensen gap, the posterior variance of the component scores. -/
theorem score_sq_decomposition (hw : ∀ i, 0 ≤ w i) (hm : 0 < ∑ i, w i) :
    (∑ i, posterior v w x y i * ‖v⁻¹ • (y - x i)‖ ^ 2) =
      ‖negScore v w x y‖ ^ 2 +
        ∑ i, posterior v w x y i * ‖v⁻¹ • (y - x i) - negScore v w x y‖ ^ 2 :=
  mean_sq_decomposition _ _ _ (sum_posterior x y hw hm) rfl

theorem score_sq_le (hw : ∀ i, 0 ≤ w i) (hm : 0 < ∑ i, w i) :
    ‖negScore v w x y‖ ^ 2 ≤ ∑ i, posterior v w x y i * ‖v⁻¹ • (y - x i)‖ ^ 2 := by
  rw [score_sq_decomposition x y hw hm]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
    mul_nonneg (posterior_nonneg x y hw hm i) (sq_nonneg _))

/-- The density-weighted form has no posterior denominators and can be integrated
componentwise. -/
theorem density_mul_score_sq_le (hw : ∀ i, 0 ≤ w i) (hm : 0 < ∑ i, w i) :
    density v w x y * ‖negScore v w x y‖ ^ 2 ≤
      ∑ i, component v (w i) (x i) y * ‖v⁻¹ • (y - x i)‖ ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (score_sq_le x y hw hm) (density_pos x y hw hm).le).trans_eq ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc, posterior, mul_div_cancel₀ _ (density_pos x y hw hm).ne']

/-- Global Taylor upper bound for minus log density. Jensen on the exponential
of the log likelihood ratio avoids integrating a Hessian along the segment. -/
theorem negLog_add_le (hw : ∀ i, 0 ≤ w i) (hm : 0 < ∑ i, w i) (h : E) :
    -Real.log (density v w x (y + h)) ≤ -Real.log (density v w x y) +
      ⟪negScore v w x y, h⟫ + ‖h‖ ^ 2 / (2 * v) := by
  let t (i : ι) := -⟪v⁻¹ • (y - x i), h⟫ - ‖h‖ ^ 2 / (2 * v)
  have step (i : ι) :
      component v (w i) (x i) (y + h) = component v (w i) (x i) y * Real.exp (t i) := by
    rw [component, component, mul_assoc, ← Real.exp_add, add_sub_right_comm, norm_add_sq_real]
    congr 2
    simp only [t, real_inner_smul_left, div_eq_mul_inv, mul_inv_rev]
    ring
  have ratio : ∑ i, posterior v w x y i * Real.exp (t i) =
      density v w x (y + h) / density v w x y := by
    unfold density
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    rw [posterior, step, div_mul_eq_mul_div]
    rfl
  have avg : ∑ i, posterior v w x y i * t i =
      -⟪negScore v w x y, h⟫ - ‖h‖ ^ 2 / (2 * v) := by
    simp only [t, mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib, ← sum_mul,
      sum_posterior x y hw hm, one_mul, negScore, sum_inner, real_inner_smul_left]
  have hp := density_pos (v := v) x y hw hm
  have hq := density_pos (v := v) x (y + h) hw hm
  have hj := convexOn_exp.map_sum_le (p := t)
    (fun i _ => posterior_nonneg (v := v) x y hw hm i)
    (sum_posterior x y hw hm) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ratio, avg] at hj
  rw [← Real.le_log_iff_exp_le (div_pos hq hp), Real.log_div hq.ne' hp.ne'] at hj
  linarith

/-- Differentiating a posterior weight subtracts the mean log likelihood derivative. -/
theorem posterior_hasFDerivAt (hw : ∀ i, 0 ≤ w i) (hm : 0 < ∑ i, w i) (i : ι) :
    HasFDerivAt (fun z => posterior v w x z i)
      (posterior v w x y i • innerSL ℝ (negScore v w x y - v⁻¹ • (y - x i))) y := by
  have hd := (component_deriv v (w i) (x i) y).fun_mul
    (negLog_hasFDerivAt (v := v) x y hw hm).exp
  have he (z : E) : Real.exp (-Real.log (density v w x z)) = (density v w x z)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (density_pos x z hw hm)]
  simp only [he] at hd
  simp only [posterior, div_eq_mul_inv]
  convert! hd using 1
  ext h
  simp only [smul_apply, add_apply, innerSL_apply_apply, inner_sub_left, smul_eq_mul]
  ring

/-- Derivative of the negative score, written as a sum of the component derivatives. -/
theorem negScore_hasFDerivAt (hw : ∀ i, 0 ≤ w i) (hm : 0 < ∑ i, w i) :
    HasFDerivAt (negScore v w x)
      (∑ i, (posterior v w x y i • (v⁻¹ • ContinuousLinearMap.id ℝ E) +
        (posterior v w x y i • innerSL ℝ (negScore v w x y - v⁻¹ • (y - x i))).smulRight
          (v⁻¹ • (y - x i)))) y := by
  exact HasFDerivAt.fun_sum fun i _ =>
    (posterior_hasFDerivAt (v := v) x y hw hm i).fun_smul
      (((hasFDerivAt_id (𝕜 := ℝ) y).sub_const (x i)).fun_const_smul v⁻¹)

/-- The Hessian quadratic form is the noise precision times the squared
direction length minus the posterior variance of the directional score. -/
theorem hessian_quad (hw : ∀ i, 0 ≤ w i) (hm : 0 < ∑ i, w i) (h : E) :
    ⟪fderiv ℝ (negScore v w x) y h, h⟫ =
      v⁻¹ * ‖h‖ ^ 2 - ∑ i, posterior v w x y i *
        (⟪v⁻¹ • (y - x i), h⟫ - ⟪negScore v w x y, h⟫) ^ 2 := by
  let b := posterior v w x y
  let r (i : ι) := v⁻¹ * (⟪y, h⟫ - ⟪x i, h⟫)
  let m := ⟪negScore v w x y, h⟫
  have hb : ∑ i, b i = 1 := sum_posterior x y hw hm
  have hmean : ∑ i, b i * r i = m := by
    simp only [m, negScore, sum_inner, real_inner_smul_left, inner_sub_left, r, b]
  rw [(negScore_hasFDerivAt (v := v) x y hw hm).fderiv]
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sum_inner, inner_add_left,
    inner_sub_left, smul_eq_mul, real_inner_smul_left, real_inner_self_eq_norm_sq]
  change (∑ i, (b i * (v⁻¹ * ‖h‖ ^ 2) + b i * (m - r i) * r i)) =
    v⁻¹ * ‖h‖ ^ 2 - ∑ i, b i * (r i - m) ^ 2
  have he (i : ι) : b i * (m - r i) * r i =
      m * (b i * m - b i * r i) - b i * (r i - m) ^ 2 := by ring
  simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul, hb, hmean]
  ring

theorem hessian_quad_le (hw : ∀ i, 0 ≤ w i) (hm : 0 < ∑ i, w i) (h : E) :
    ⟪fderiv ℝ (negScore v w x) y h, h⟫ ≤ v⁻¹ * ‖h‖ ^ 2 := by
  rw [hessian_quad x y hw hm h]
  exact sub_le_self _ (sum_nonneg fun i _ =>
    mul_nonneg (posterior_nonneg x y hw hm i) (sq_nonneg _))

end Letters.Score
