import Six.Label
import Letters.ScoreTest

/-! A Gaussian exponential test for the probabilities of a finite label
conditioned on one input word. The reference vector can be chosen after
averaging over the noise. -/

noncomputable section
namespace Six.Label.Resample
open Letters Letters.Entropy MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal RealInnerProductSpace

variable {α : Type} [Fintype α] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

private theorem tangent {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) (u : ℝ) :
    t * u - t * log t ≤ q * exp u - t * (1 + log q) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]
    simpa using mul_nonneg hq.le (exp_pos u).le
  have hq' := mul_pos hq (exp_pos u)
  have he := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (div_pos hq' h)) h.le
  rw [log_div hq'.ne' h.ne', log_mul hq.ne' (exp_pos u).ne', log_exp, sub_mul, sub_mul,
    div_mul_cancel₀ _ h.ne'] at he
  linarith

private theorem exp_mean (v : E) :
    (∫ g, exp (⟪v,g⟫ - ‖v‖^2 / 2) ∂γ) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (exp_pos _).le) (by fun_prop)]
  rw [show (∫⁻ g, ENNReal.ofReal (exp (⟪v,g⟫ - ‖v‖^2 / 2)) ∂γ) = 1 from
    ScoreTest.gaussian_weight v, ENNReal.toReal_one]

theorem inner_int (v : E) : Integrable (fun g => ⟪v,g⟫) γ :=
  IsGaussian.integrable_id.const_inner v

theorem inner_mean (v : E) : (∫ g, ⟪v,g⟫ ∂γ) = 0 := by
  have hi : Integrable (fun g : E => g) γ := IsGaussian.integrable_id
  rw [integral_inner hi, integral_id_stdGaussian, inner_zero_right]

variable (R : E → Law α) (hR : ∀ a, Continuous (fun g => (R g).prob a))

theorem prob_le (p : Law α) (a : α) : p.prob a ≤ 1 :=
  (single_le_sum (f := p.prob) (fun b _ => p.nonneg b) (mem_univ a)).trans_eq p.total

include hR in
theorem prob_int (a : α) : Integrable (fun g => (R g).prob a) γ :=
  (integrable_const (1 : ℝ)).mono' (hR a).aestronglyMeasurable
    (ae_of_all _ fun g => by rw [Real.norm_of_nonneg ((R g).nonneg a)]; exact prob_le _ _)

include hR in
theorem log_int (a : α) :
    Integrable (fun g => (R g).prob a * log ((R g).prob a)) γ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun t : ℝ => t * log t) continuous_mul_log.continuousOn
  exact (integrable_const C).mono' (continuous_mul_log.comp (hR a)).aestronglyMeasurable
    (ae_of_all _ fun g => hC _ ⟨(R g).nonneg a, prob_le (R g) a⟩)

include hR in
theorem prod_int (a : α) {f : E → ℝ} (hf : Integrable f γ) :
    Integrable (fun g => (R g).prob a * f g) γ := by
  refine hf.norm.mono' ((hR a).aestronglyMeasurable.mul hf.1) (ae_of_all _ fun g => ?_)
  rw [norm_mul, Real.norm_of_nonneg ((R g).nonneg a)]
  exact mul_le_of_le_one_left (norm_nonneg _) (prob_le _ _)

def row : Law α where
  prob a := ∫ g, (R g).prob a ∂γ
  nonneg a := integral_nonneg fun g => (R g).nonneg a
  total := by
    rw [← integral_finsetSum _ (fun a _ => prob_int R hR a)]
    simp [Law.total]

def logAvg (a : α) := ∫ g, (R g).prob a * log ((R g).prob a) ∂γ
def corr (a : α) (v : E) := ∫ g, (R g).prob a * ⟪v,g⟫ ∂γ

include hR in
theorem tilt (a : α) (v : E) :
    corr R a v - (row R hR).prob a * (‖v‖^2 / 2) ≤
      logAvg R a - (row R hR).prob a * log ((row R hR).prob a) := by
  let q := (row R hR).prob a
  rcases ((row R hR).nonneg a).eq_or_lt with h | h
  · have hz := (integral_eq_zero_iff_of_nonneg (fun g => (R g).nonneg a)
      (prob_int R hR a)).mp h.symm
    rw [← h, zero_mul, zero_mul, sub_zero, sub_zero]
    exact le_of_eq (integral_congr_ae (by filter_upwards [hz] with g hg; simp [hg]))
  have hi := prod_int R hR a (inner_int v)
  have hj := prob_int R hR a
  have hk := log_int R hR a
  have hx := integrable_of_integral_eq_one (exp_mean v)
  have he := integral_mono ((hi.sub (hj.mul_const (‖v‖^2 / 2))).sub hk)
    ((hx.const_mul q).sub (hj.mul_const (1 + log q))) (fun g => by
      simp only [Pi.sub_apply]
      rw [← mul_sub]
      exact tangent ((R g).nonneg a) h _)
  rw [integral_sub' (hi.sub (hj.mul_const _)) hk, integral_sub' hi (hj.mul_const _),
    integral_sub' (hx.const_mul _) (hj.mul_const _),
    integral_const_mul, exp_mean, integral_mul_const, integral_mul_const] at he
  change corr R a v - q * (‖v‖^2 / 2) - logAvg R a ≤ q * 1 - q * (1 + log q) at he
  change corr R a v - q * (‖v‖^2 / 2) ≤ logAvg R a - q * log q
  linarith

include hR in
theorem sum_corr (r : E) : ∑ a, corr R a r = 0 := by
  unfold corr
  rw [← integral_finsetSum _ (fun a _ => prod_int R hR a (inner_int r))]
  simp only [← sum_mul, Law.total, one_mul, inner_mean]

include hR in
private theorem corr_test (a : α) (m r : E) :
    corr R a ((3/32 : ℝ) • (m-r)) = 3/32 * (corr R a m - corr R a r) := by
  unfold corr
  rw [← integral_sub (prod_int R hR a (inner_int m)) (prod_int R hR a (inner_int r)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with g
  rw [real_inner_smul_left, inner_sub_left]
  ring

include hR in
theorem row_estimate (m : α → E) (r : E) :
    0 ≤ 8 * ((∑ a, logAvg R a) + disc (row R hR).prob) -
      3/4 * (∑ a, corr R a (m a)) +
      9/256 * ∑ a, (row R hR).prob a * ‖r - m a‖^2 := by
  have he (a : α) :
      0 ≤ 8 * (logAvg R a + negMulLog ((row R hR).prob a)) -
        3/4 * (corr R a (m a) - corr R a r) + 9/256 * ((row R hR).prob a * ‖r-m a‖^2) := by
    have hu := tilt R hR a ((3/32 : ℝ) • (m a-r))
    rw [corr_test R hR, norm_smul, norm_sub_rev (m a), Real.norm_of_nonneg (by norm_num :
      (0 : ℝ) ≤ 3/32)] at hu
    unfold negMulLog
    linarith
  have h := sum_nonneg (s := univ) (fun a _ => he a)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_corr R hR, sub_zero] at h
  exact h

end Six.Label.Resample
