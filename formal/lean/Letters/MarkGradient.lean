import Letters.Marks
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Log likelihood and score for a Gaussian vector observed through logistic marks. -/
noncomputable section

namespace Letters.Marks
open Real Finset
open scoped InnerProductSpace

/-- Probability of the observed bit at projection t. -/
def bitProb (x b : ℝ) (bit : Bool) (t : ℝ) : ℝ :=
  if bit then mark x b t else 1 - mark x b t

theorem bitProb_pos (x b : ℝ) (bit : Bool) (t : ℝ) : 0 < bitProb x b bit t := by
  unfold bitProb
  split
  · exact mark_pos _ _ _
  · unfold mark
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (exp_pos _)))

theorem log_bitProb (x b : ℝ) (bit : Bool) (t : ℝ) :
    log (bitProb x b bit t) =
      (if bit then 0 else 1) * (2*x*(b-t)) - log (1 + exp (2*x*(b-t))) := by
  have h : 0 < 1 + exp (2*x*(b-t)) := by positivity
  cases bit
  · have e : 1 - mark x b t = exp (2*x*(b-t)) / (1 + exp (2*x*(b-t))) := by
      unfold mark
      field_simp
      ring
    simp [bitProb, e, log_div (exp_pos _).ne' h.ne']
  · simp [bitProb, mark, log_inv]

theorem log_bitProb_deriv (x b : ℝ) (bit : Bool) (t : ℝ) :
    HasDerivAt (fun s => log (bitProb x b bit s))
      (2*x*((if bit then 1 else 0) - mark x b t)) t := by
  have hd : HasDerivAt (fun s : ℝ => 2*x*(b-s)) (2*x*(-1)) t :=
    ((hasDerivAt_id' t).const_sub b).const_mul (2*x)
  have h : 0 < 1 + exp (2*x*(b-t)) := by positivity
  simp_rw [log_bitProb]
  convert! (hd.const_mul (if bit then 0 else 1)).sub
    ((hd.exp.const_add 1).log h.ne') using 1
  unfold mark
  split <;> field_simp <;> ring

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Joint probability of the bit vector given the directions and private point. -/
def likelihood (x b : ℝ) (e : ι → E) (bit : ι → Bool) (z : E) : ℝ :=
  ∏ i, bitProb x b (bit i) ⟪e i, z⟫_ℝ

theorem likelihood_pos (x b : ℝ) (e : ι → E) (bit : ι → Bool) (z : E) :
    0 < likelihood x b e bit z :=
  prod_pos fun _ _ => bitProb_pos _ _ _ _

theorem likelihood_sum (x b : ℝ) (e : ι → E) (z : E) [DecidableEq ι] :
    ∑ bit, likelihood x b e bit z = 1 := by
  unfold likelihood
  rw [← Fintype.prod_sum (fun (i : ι) (d : Bool) => bitProb x b d ⟪e i, z⟫_ℝ)]
  apply prod_eq_one
  intro i _
  simp [bitProb]

theorem log_likelihood (x b : ℝ) (e : ι → E) (bit : ι → Bool) (z : E) :
    log (likelihood x b e bit z) = ∑ i, log (bitProb x b (bit i) ⟪e i, z⟫_ℝ) :=
  log_prod fun _ _ => (bitProb_pos _ _ _ _).ne'

/-- The offset absorbs the Gaussian normalizer and log evidence, both
constant when differentiating in the private vector. -/
theorem score_hasFDerivAt (x b offset : ℝ) (e : ι → E) (bit : ι → Bool) (z : E) :
    HasFDerivAt (fun y => offset - ‖y‖^2 / 2 + log (likelihood x b e bit y))
      (innerSL ℝ (-z + (2*x) • ∑ i,
        ((if bit i then 1 else 0) - mark x b ⟪e i, z⟫_ℝ) • e i)) z := by
  have hg : HasFDerivAt (fun y : E => offset - ‖y‖^2 / 2) (innerSL ℝ (-z)) z := by
    simp_rw [div_eq_inv_mul]
    convert! (((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq.const_mul (2:ℝ)⁻¹).const_sub offset)
      using 1
    ext h
    simp only [id_eq, smul_apply, two_smul, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_neg_left, neg_apply, smul_eq_mul]
    ring
  have hl : HasFDerivAt (fun y => ∑ i, log (bitProb x b (bit i) ⟪e i, y⟫_ℝ))
      (∑ i, (2*x*((if bit i then 1 else 0) - mark x b ⟪e i, z⟫_ℝ)) • innerSL ℝ (e i)) z :=
    HasFDerivAt.fun_sum fun i _ =>
      (log_bitProb_deriv x b (bit i) ((innerSL ℝ (e i)) z)).comp_hasFDerivAt z
        (innerSL ℝ (e i)).hasFDerivAt
  simp_rw [log_likelihood]
  convert! hg.add hl using 1
  ext h
  simp only [innerSL_apply_apply, inner_add_left, sum_inner, real_inner_smul_left,
    add_apply, smul_apply, sum_apply, smul_eq_mul, mul_sum, mul_assoc]

theorem score_gradient [CompleteSpace E] (x b offset : ℝ) (e : ι → E) (bit : ι → Bool) (z : E) :
    gradient (fun y => offset - ‖y‖^2 / 2 + log (likelihood x b e bit y)) z =
      -z + (2*x) • ∑ i, ((if bit i then 1 else 0) - mark x b ⟪e i, z⟫_ℝ) • e i := by
  apply HasGradientAt.gradient
  exact score_hasFDerivAt x b offset e bit z

end Letters.Marks
