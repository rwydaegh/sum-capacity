import Letters.ProjectedShift

/-! A uniform error when the rare shifts are restored. -/
noncomputable section
namespace Letters.ShiftLaw
open Real MeasureTheory Entropy Filter Finset
open scoped Classical
variable {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem rare_cost (p : Law ι) (x v : ι → F) (L : F →L[ℝ] E) {P : ℝ} (hP : 2 ≤ P)
    (hL : ‖L‖ ≤ P) (n : ℕ)
    (hc : ∑ i, p.prob i * (if v i ≠ x i then 1 + ‖x i‖^2 else 0) ≤ P ^ (-0.48 : ℝ)) :
    1/P + (∑ i, p.prob i * (if v i ≠ x i then
      (n:ℝ) * log P + ‖L (x i)‖^2 / P^2 - log (1/P) else 0)) ≤
      P ^ (-0.48 : ℝ) * (2 + (n+1:ℝ)*log P) := by
  let c := 1 + (n+1:ℝ) * log P
  have hp : 0 < P := by linarith
  have hlog := log_nonneg (by linarith : 1 ≤ P)
  have hc' : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have hh (i : ι) : ‖L (x i)‖^2 / P^2 ≤ ‖x i‖^2 := by
    rw [div_le_iff₀ (by positivity),mul_comm,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) _
  have hi : 1/P ≤ P ^ (-0.48 : ℝ) := by
    rw [one_div, ← rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [show 2 + (n+1:ℝ)*log P = 1 + c by unfold c; ring, mul_add,mul_one]
  refine add_le_add hi (le_trans ?_ (mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ c)))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (p.nonneg i)
  split
  · rw [one_div,log_inv]
    have h := mul_le_mul_of_nonneg_left hc' (sq_nonneg ‖x i‖)
    unfold c at *
    linarith only [h,hh i]
  · simp

theorem error_rate (n : ℕ) : ∀ᶠ P : ℝ in atTop,
    2 * (P ^ (-0.48 : ℝ) * (2 + (n+1:ℝ)*log P)) ≤ P ^ (-0.15 : ℝ) := by
  have hh := (isLittleO_log_rpow_rpow_atTop 1
    (by norm_num : (0:ℝ) < 0.33)).const_mul_left (2 * ((n:ℝ)+3))
  filter_upwards [hh.def one_pos,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (1:ℝ)] with P h hl hp
  have hP := zero_lt_one.trans_le hp
  have hl' : 0 ≤ log P := by linarith
  rw [one_mul,rpow_one,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at h
  rw [show (-0.15:ℝ) = -0.48 + 0.33 by norm_num,rpow_add hP]
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Letters.ShiftLaw
