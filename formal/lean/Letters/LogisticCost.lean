import Letters.MarkGradient

/-! The expected cost of evaluating the mark likelihood at a trial vector. -/
noncomputable section

namespace Letters.Marks
open Real MeasureTheory Finset
open scoped InnerProductSpace

/-- Bernoulli log partition function for the logistic mark at t. -/
def logPartition (x b t : ℝ) : ℝ := log (1 + exp (2*x*(t-b)))

private theorem partition_shift (x b t : ℝ) :
    log (1 + exp (2*x*(b-t))) = 2*x*(b-t) + logPartition x b t := by
  have he : 1 + exp (2*x*(b-t)) =
      exp (2*x*(b-t)) * (1 + exp (2*x*(t-b))) := by
    rw [mul_add, mul_one, ← exp_add, show 2*x*(b-t) + 2*x*(t-b) = 0 by ring,
      exp_zero, add_comm]
  rw [he, log_mul (exp_pos _).ne' (by positivity), log_exp, logPartition]

theorem log_bitProb_partition (x b : ℝ) (bit : Bool) (t : ℝ) :
    log (bitProb x b bit t) =
      (if bit then 1 else 0) * (2*x*(t-b)) - logPartition x b t := by
  rw [log_bitProb, partition_shift]
  cases bit <;> simp
  ring

private theorem abs_softplus (u : ℝ) : |log (1 + exp u)| ≤ 1 + |u| := by
  rw [abs_of_nonneg (log_nonneg (le_add_of_nonneg_right (exp_pos _).le))]
  have h : 1 + exp u ≤ 2 * exp |u| := by
    rw [two_mul]
    exact add_le_add (one_le_exp (abs_nonneg _)) (exp_le_exp.mpr (le_abs_self _))
  refine (log_le_log (by positivity) h).trans ?_
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
  exact add_le_add (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]) le_rfl

theorem abs_logPartition_le (x b t : ℝ) :
    |logPartition x b t| ≤ 1 + |2*x*(t-b)| := abs_softplus _

theorem abs_log_bitProb_le (x b : ℝ) (bit : Bool) (t : ℝ) :
    |log (bitProb x b bit t)| ≤ 1 + |2*x*(b-t)| := by
  cases bit
  · rw [log_bitProb_partition]
    simp only [Bool.false_eq_true, ite_false, zero_mul, zero_sub, abs_neg]
    rw [← neg_sub t b, mul_neg, abs_neg]
    exact abs_logPartition_le _ _ _
  · rw [log_bitProb]
    simp only [ite_true, zero_mul, zero_sub, abs_neg]
    exact abs_softplus _

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem abs_log_likelihood_le (x b : ℝ) (e : ι → E) (bit : ι → Bool) (z : E) :
    |log (likelihood x b e bit z)| ≤ ∑ i, (1 + |2*x*(b-⟪e i, z⟫_ℝ)|) := by
  rw [log_likelihood]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_log_bitProb_le _ _ _ _)

section Integration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem measurable_likelihood_of_projections (x b : ℝ) (e : ι → E) (bit : ι → Bool)
    {Z : Ω → E} (hZ : ∀ i, Measurable (fun ω => ⟪e i, Z ω⟫_ℝ)) :
    Measurable (fun ω => likelihood x b e bit (Z ω)) := by
  have hb (d : Bool) : Measurable (bitProb x b d) := by
    unfold bitProb mark
    cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  unfold likelihood
  exact Finset.measurable_prod univ fun i _ => (hb (bit i)).comp (hZ i)

theorem integrable_logPartition {T : Ω → ℝ} (x b : ℝ) (hT : Integrable T μ) :
    Integrable (fun ω => logPartition x b (T ω)) μ := by
  have hc : Continuous (logPartition x b) := by
    unfold logPartition
    exact Continuous.log (by fun_prop) (fun _ => by positivity)
  have hi := (integrable_const (μ := μ) (1:ℝ)).add
    (((hT.sub (integrable_const b)).const_mul (2*x)).abs)
  refine hi.mono' (hc.comp_aestronglyMeasurable hT.aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact abs_logPartition_le _ _ _

theorem integrable_log_likelihood (x b : ℝ) (e : ι → E) (bit : ι → Bool) {Z : Ω → E}
    (hZ : ∀ i, Integrable (fun ω => ⟪e i, Z ω⟫_ℝ) μ) :
    Integrable (fun ω => log (likelihood x b e bit (Z ω))) μ := by
  simp_rw [log_likelihood, log_bitProb_partition]
  refine integrable_finsetSum univ fun i _ => ?_
  exact ((((hZ i).sub (integrable_const b)).const_mul (2*x)).const_mul
    (if bit i then 1 else 0)).sub (integrable_logPartition x b (hZ i))

end Integration

variable [DecidableEq ι]

/-- Summing over the other bits leaves the one-bit law. -/
theorem likelihood_marginal (x b : ℝ) (e : ι → E) (z : E) (i : ι) (g : Bool → ℝ) :
    ∑ bit, likelihood x b e bit z * g (bit i) =
      ∑ d, bitProb x b d ⟪e i, z⟫_ℝ * g d := by
  let f (j : ι) (d : Bool) := bitProb x b d ⟪e j, z⟫_ℝ * (if i = j then g d else 1)
  calc
    _ = ∑ bit : ι → Bool, ∏ j, f j (bit j) := by
      apply sum_congr rfl
      intro bit _
      simp only [f, prod_mul_distrib, Fintype.prod_ite_eq, likelihood]
    _ = ∏ j, ∑ d, f j d := (Fintype.prod_sum f).symm
    _ = ∏ j, if i = j then (∑ d, bitProb x b d ⟪e j, z⟫_ℝ * g d) else 1 := by
      apply prod_congr rfl
      intro j _
      by_cases h : i = j
      · simp only [f, h, ite_true]
      · simp [f, h, bitProb]
    _ = _ := Fintype.prod_ite_eq i (fun j => ∑ d, bitProb x b d ⟪e j, z⟫_ℝ * g d)

private theorem bit_cost (x b t u : ℝ) :
    ∑ d, bitProb x b d t * (log (bitProb x b d t) - log (bitProb x b d u)) =
      2*x*mark x b t*(t-u) + logPartition x b u - logPartition x b t := by
  simp_rw [log_bitProb_partition]
  simp [bitProb]
  ring

/-- Relative entropy of the two product laws of marks at z and y. -/
theorem likelihood_cost (x b : ℝ) (e : ι → E) (z y : E) :
    ∑ bit, likelihood x b e bit z *
      (log (likelihood x b e bit z) - log (likelihood x b e bit y)) =
    ∑ i, (2*x*mark x b ⟪e i, z⟫_ℝ*(⟪e i, z⟫_ℝ - ⟪e i, y⟫_ℝ) +
      logPartition x b ⟪e i, y⟫_ℝ - logPartition x b ⟪e i, z⟫_ℝ) := by
  simp_rw [log_likelihood, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact (likelihood_marginal x b e z i (fun d =>
    log (bitProb x b d ⟪e i, z⟫_ℝ) - log (bitProb x b d ⟪e i, y⟫_ℝ))).trans
      (bit_cost x b _ _)

end Letters.Marks
