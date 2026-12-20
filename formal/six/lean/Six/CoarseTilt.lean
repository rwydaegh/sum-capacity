import Six.KernelInfo
import Six.CoarseCost

noncomputable section
namespace Six.Label
open Letters.Entropy Finset Real
open scoped RealInnerProductSpace
variable {ι α : Type} [Fintype ι] [Fintype α]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem avg_pos_of_pos (p : Law ι) (k : ι → Law α) {i : ι} {a : α}
    (hi : 0 < p.prob i) (ha : 0 < (k i).prob a) : 0 < (avg p k).prob a :=
  (mul_pos hi ha).trans_le (single_le_sum (f := fun j => p.prob j * (k j).prob a)
    (fun j _ => mul_nonneg (p.nonneg j) ((k j).nonneg a)) (mem_univ i))

/-- The expected log likelihood ratio includes rows or columns of zero mass. -/
theorem mutual_eq (p : Law ι) (k : ι → Law α) :
    mutualInfo p k = 2 * ∑ i, p.prob i * ∑ a, (k i).prob a *
      Real.log ((k i).prob a / (avg p k).prob a) := by
  have split (i : ι) (a : α) :
      p.prob i * ((k i).prob a * Real.log ((k i).prob a / (avg p k).prob a)) =
      -(p.prob i * (k i).prob a) * log ((avg p k).prob a) -
        p.prob i * negMulLog ((k i).prob a) := by
    rcases (p.nonneg i).eq_or_lt with hi | hi
    · simp [← hi]
    rcases ((k i).nonneg a).eq_or_lt with ha | ha
    · simp [← ha, negMulLog]
    rw [Real.log_div ha.ne' (avg_pos_of_pos p k hi ha).ne', negMulLog]
    ring
  unfold mutualInfo
  congr 1
  simp_rw [mul_sum, split, sum_sub_distrib]
  rw [sum_comm (f := fun i a => -(p.prob i * (k i).prob a) * log ((avg p k).prob a))]
  simp only [disc, negMulLog, ← sum_mul, sum_neg_distrib, ← mul_sum, avg]


private theorem tangent_exp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < a → 0 < b) (y : ℝ) :
    a * y ≤ a * log (a / b) - a + b * exp y := by
  rcases ha.eq_or_lt with he | hp
  · rw [← he]
    simpa using mul_nonneg hb (exp_pos y).le
  have hp' := h hp
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (y - log (a / b))) hp.le
  rw [exp_sub, exp_log (div_pos hp hp'), div_div_eq_mul_div, mul_div_cancel₀ _ hp.ne'] at ht
  linarith

/-- An exponential test for each output symbol. The reference law is the
input marginal and the test for each symbol may be different. -/
theorem finite_test (p : Law ι) (k : ι → Law α) (f : ι → α → ℝ)
    (h : ∀ a, ∑ i, p.prob i * exp (f i a) ≤ 1) :
    2 * ∑ i, p.prob i * ∑ a, (k i).prob a * f i a ≤ mutualInfo p k := by
  have row (i : ι) :
      p.prob i * (∑ a, (k i).prob a * f i a) ≤
      p.prob i * ∑ a, ((k i).prob a * log ((k i).prob a / (avg p k).prob a) -
        (k i).prob a + (avg p k).prob a * exp (f i a)) := by
    rcases (p.nonneg i).eq_or_lt with he | hp
    · simp [← he]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
      tangent_exp ((k i).nonneg a) ((avg p k).nonneg a)
        (fun ha => avg_pos_of_pos p k hp ha) _) hp.le
  have upper : (∑ i, p.prob i * ∑ a, (avg p k).prob a * exp (f i a)) ≤ 1 := by
    rw [show (1 : ℝ) = ∑ a, (avg p k).prob a from (avg p k).total.symm]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    simp_rw [mul_left_comm (p.prob _) ((avg p k).prob a)]
    rw [← mul_sum]
    exact mul_le_of_le_one_right ((avg p k).nonneg _) (h a)
  have hlo := sum_le_sum (s := univ) fun i _ => row i
  simp only [sum_add_distrib, sum_sub_distrib, mul_add, mul_sub, Law.total, mul_one] at hlo
  rw [mutual_eq]
  linarith

private def test (x m r : E) : ℝ :=
  ⟪(1/16 : ℝ) • (m - r), x - r⟫ - 3 * ‖(1/16 : ℝ) • (m - r)‖^2 / 2

private theorem test_eq (x m r : E) :
    ‖x - r‖ ^ 2 / 8 + 13/128 * ‖r - m‖ ^ 2 =
      4 * test x m r + ‖x - m‖ ^ 2 / 8 := by
  unfold test
  rw [real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/16),
    norm_sub_rev r m, show x - m = x - r - (m - r) by abel,
    norm_sub_sq_real (x - r) (m - r), real_inner_comm (m - r)]
  ring

/-- Within one fine class, the loss from describing the residual is
bounded by information plus distortion of the reproduction points. -/
theorem class_cost (p : Law ι) (k : ι → Law α) (x : ι → E) (m : α → E) (r : E)
    (h : ∀ v : E, ∑ i, p.prob i * exp ⟪v, x i - r⟫ ≤ exp (3 * ‖v‖^2 / 2)) :
    (∑ i, p.prob i * ‖x i - r‖ ^ 2) / 8 +
      13/128 * (∑ a, (avg p k).prob a * ‖r - m a‖^2) ≤
    2 * mutualInfo p k + risk p x m k / 8 := by
  have htest (a : α) : ∑ i, p.prob i * exp (test (x i) (m a) r) ≤ 1 := by
    unfold test
    simp_rw [exp_sub, ← mul_div_assoc]
    rw [← sum_div]
    exact div_le_one_of_le₀ (h _) (exp_pos _).le
  have ht := finite_test p k (fun i a => test (x i) (m a) r) htest
  have hrow (i : ι) :
      ‖x i - r‖^2 / 8 + 13/128 * (∑ a, (k i).prob a * ‖r - m a‖^2) =
      4 * (∑ a, (k i).prob a * test (x i) (m a) r) +
        (∑ a, (k i).prob a * ‖x i - m a‖^2) / 8 := by
    have he := sum_congr (s₁ := univ) (s₂ := univ) rfl fun a _ =>
      congrArg ((k i).prob a * ·) (test_eq (x i) (m a) r)
    simp only [mul_add, ← mul_div_assoc, mul_left_comm ((k i).prob _) (13/128),
      mul_left_comm ((k i).prob _) 4, sum_add_distrib, ← mul_sum, ← sum_div, ← sum_mul,
      (k i).total, one_mul] at he
    exact he
  have hd : (∑ a, (avg p k).prob a * ‖r - m a‖^2) =
      ∑ i, p.prob i * ∑ a, (k i).prob a * ‖r - m a‖^2 := by
    simp only [avg, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  rw [hd, risk]
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl fun i _ =>
    congrArg (p.prob i * ·) (hrow i)
  simp only [mul_add, ← mul_div_assoc, mul_left_comm (p.prob _) (13/128),
    mul_left_comm (p.prob _) 4, sum_add_distrib, ← mul_sum, ← sum_div] at he
  linarith

end Six.Label
