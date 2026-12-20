import Six.LabelSDPI
import Letters.GaussianBlock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Exponential tests on a finite alphabet and its image under the
additive standard Gaussian channel. The divergences here are in nats. -/

noncomputable section

namespace Six.Label

open Letters Entropy Real Finset MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type} {E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Class residual on the finite input alphabet. -/
def centered (p : Law ι) (x : ι → E) (i : ι) : E := x i - ∑ j, p.prob j • x j

def logLaplace (p : Law ι) (f : ι → ℝ) : ℝ := Real.log (∑ i, p.prob i * exp (f i))

theorem laplace_pos (p : Law ι) (f : ι → ℝ) : 0 < ∑ i, p.prob i * exp (f i) := by
  have hex : ∃ i, 0 < p.prob i := by
    by_contra! h
    have hh := sum_nonpos (s := univ) (fun i _ => h i)
    rw [p.total] at hh
    norm_num at hh
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (p.nonneg j) (exp_pos _).le)
    ⟨i, mem_univ _, mul_pos hi (exp_pos _)⟩

def tilt (p : Law ι) (f : ι → ℝ) : Law ι where
  prob i := p.prob i * exp (f i - logLaplace p f)
  nonneg i := mul_nonneg (p.nonneg _) (exp_pos _).le
  total := by
    simp_rw [Real.exp_sub, ← mul_div_assoc]
    rw [← sum_div, logLaplace, Real.exp_log (laplace_pos p f), div_self (laplace_pos p f).ne']

theorem tilt_support (p : Law ι) (f : ι → ℝ) (i : ι) (hi : p.prob i = 0) :
    (tilt p f).prob i = 0 := by simp [tilt, hi]

theorem tilt_kl (p : Law ι) (f : ι → ℝ) :
    (∑ i, (tilt p f).prob i * (Real.log ((tilt p f).prob i) - Real.log (p.prob i))) =
      (∑ i, (tilt p f).prob i * f i) - logLaplace p f := by
  have he (i : ι) : (tilt p f).prob i * (Real.log ((tilt p f).prob i) - Real.log (p.prob i)) =
      (tilt p f).prob i * f i - (tilt p f).prob i * logLaplace p f := by
    by_cases h : p.prob i = 0
    · simp [tilt_support p f i h]
    simp only [tilt, Real.log_mul h (exp_pos _).ne', Real.log_exp]
    ring
  simp_rw [he]
  rw [sum_sub_distrib, ← sum_mul, (tilt p f).total, one_mul]

theorem logLaplace_sub_const (p : Law ι) (f : ι → ℝ) (a : ℝ) :
    logLaplace p (fun i => f i - a) = logLaplace p f - a := by
  unfold logLaplace
  simp_rw [exp_sub, ← mul_div_assoc]
  rw [← sum_div, Real.log_div (laplace_pos p f).ne' (exp_pos a).ne', Real.log_exp]

theorem logLaplace_deriv_zero (p : Law ι) (f : ι → ℝ) :
    HasDerivAt (fun t : ℝ => logLaplace p (fun i => t * f i)) (∑ i, p.prob i * f i) 0 := by
  have hd : HasDerivAt (fun t : ℝ => ∑ i, p.prob i * exp (t * f i))
      (∑ i, p.prob i * f i) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (f i)).exp.const_mul (p.prob i))
  have hl := hd.log (laplace_pos p (fun i => 0 * f i)).ne'
  simpa only [zero_mul, Real.exp_zero, mul_one, p.total, div_one] using! hl

/-- Subtract the quadratic fixed point of the recursion. Its remainder
has increasing secant slopes along the geometric sequence approaching zero. -/
theorem geometric_bound {M : ℝ → ℝ} {ρ A : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (h0 : M 0 = 0) (hd : HasDerivAt M 0 0)
    (h : ∀ t, ρ * (M t - A * t^2) ≤ M (ρ * t) - A * (ρ * t)^2) :
    M 1 ≤ A := by
  let F := fun t => M t - A * t^2
  have hF : HasDerivAt F 0 0 := by
    simpa using! hd.sub (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul A)
  have he : F 0 = 0 := by simp [F, h0]
  have hi (n : ℕ) : ρ^n * F 1 ≤ F (ρ^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hρ.le).trans (h (ρ^n))
  have ht := hF.tendsto_slope_zero_right.comp
    (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one hρ hρ')
  have hf : F 1 ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards with n
    simp only [Function.comp_apply, zero_add, he, sub_zero, smul_eq_mul]
    exact (le_inv_mul_iff₀ (pow_pos hρ n)).mpr (hi n)
  simpa [F] using hf

private theorem cosh_lower (t : ℝ) : 1 + t^2 / 2 ≤ Real.cosh t := by
  have hh : (t/2)^2 ≤ Real.sinh (t/2)^2 := by
    rw [← sq_abs, ← sq_abs (Real.sinh _), Real.abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.self_le_sinh_iff.mpr (abs_nonneg _)) 2
  have ht := Real.cosh_two_mul (t/2)
  rw [show 2 * (t/2) = t by ring, Real.cosh_sq] at ht
  linarith

theorem second_moment {p : Law ι} {f : ι → ℝ} {A : ℝ}
    (h : ∀ t : ℝ, (∑ i, p.prob i * exp (t * f i)) ≤ exp (A * t^2 / 2)) :
    (∑ i, p.prob i * f i ^ 2) ≤ A := by
  let D := ∑ i, p.prob i * f i ^ 2
  have hb (t : ℝ) : 1 + D / 2 * t^2 ≤ exp (A * t^2 / 2) := by
    have hc (i : ι) : p.prob i + p.prob i * f i ^ 2 / 2 * t^2 ≤
        (p.prob i * exp (t * f i) + p.prob i * exp (-t * f i)) / 2 := by
      have hh := mul_le_mul_of_nonneg_left (cosh_lower (t * f i)) (p.nonneg i)
      rw [Real.cosh_eq] at hh
      rw [neg_mul]
      linarith
    have ht := sum_le_sum (s := univ) (fun i _ => hc i)
    rw [sum_add_distrib, p.total, ← sum_mul, ← sum_div, ← sum_div, sum_add_distrib] at ht
    have hn := h (-t)
    rw [neg_sq] at hn
    unfold D
    linarith [h t]
  have hd : HasDerivAt (fun u : ℝ => exp (A * u / 2)) (A / 2) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul A).div_const 2).exp
  have he : D / 2 ≤ A / 2 := by
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with u hu
    change 0 < u at hu
    simp only [zero_add, mul_zero, zero_div, Real.exp_zero, smul_eq_mul]
    rw [le_inv_mul_iff₀ hu]
    have hh := hb (Real.sqrt u)
    rw [Real.sq_sqrt hu.le] at hh
    linarith
  exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp he

end Six.Label
