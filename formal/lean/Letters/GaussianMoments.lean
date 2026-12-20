import Letters.Truncation
import Letters.ScalarMoments
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Gaussian scalar moments and the change of scale for the weaker input.
These use the same moment coefficients as the Taylor estimate. -/
noncomputable section

namespace Letters.GaussianMoments
open Real MeasureTheory ProbabilityTheory Filter Asymptotics Truncation

def M (j : ℕ) (t : ℝ) :=
  ∫ z : ℝ, z^j * exp (t*z) ∂gaussianReal 0 1

theorem derivative (j : ℕ) (t : ℝ) : HasDerivAt (M j) (M (j+1) t) t := by
  have ht : t ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by simp
  exact hasDerivAt_integral_pow_mul_exp_real ht j

theorem base : M 0 = fun t => exp (t^2/2) := by
  have h := mgf_fun_id_gaussianReal (μ := 0) (v := 1)
  funext t
  simpa [mgf,M] using congrFun h t

theorem first : M 1 = fun t => t*M 0 t := by
  funext t
  have h : HasDerivAt (M 0) (t*M 0 t) t := by
    rw [base]
    convert (((hasDerivAt_pow 2 t).div_const 2).exp) using 1
    norm_num
    ring
  exact (derivative 0 t).unique h

theorem recurrence (n : ℕ) : M (n+2) =
    fun t => t*M (n+1) t + (n+1:ℝ)*M n t := by
  induction n with
  | zero =>
    funext t
    have h := (hasDerivAt_id' t).mul (derivative 0 t)
    have h' := derivative 1 t
    rw [first] at h'
    simpa [add_comm] using h'.unique h
  | succ n ih =>
    funext t
    have h := ((hasDerivAt_id' t).mul (derivative (n+1) t)).add
      ((derivative n t).const_mul ((n:ℝ)+1))
    have h' := derivative (n+2) t
    rw [ih] at h'
    refine (h'.unique h).trans ?_
    push_cast
    ring

theorem coeff (n : ℕ) : gaussian (n+2) = (n+1:ℝ) * gaussian n := by
  unfold gaussian
  by_cases h : n%2 = 0
  · rw [ite_eq_left (by omega),ite_eq_left h,
      show (n+2)/2=n/2+1 by omega, Nat.factorial_succ (n+1),
      Nat.factorial_succ n,Nat.factorial_succ (n/2),pow_succ]
    have he : (n:ℝ) = 2 * ((n/2 : ℕ) : ℝ) := by exact_mod_cast (show n = 2*(n/2) by omega)
    push_cast
    field_simp
    rw [he]
    ring
  · rw [ite_eq_right (by omega),ite_eq_right h,mul_zero]

theorem standard (j : ℕ) :
    (∫ z : ℝ, z^j ∂gaussianReal 0 1) = Truncation.gaussian j := by
  suffices hh : M j 0 = gaussian j by simpa [M] using hh
  induction j using Nat.twoStepInduction with
  | zero => simp [base,gaussian]
  | one => simp [first,gaussian]
  | more n h _ =>
    simp only [recurrence n,zero_mul,zero_add,h,coeff n]

end Letters.GaussianMoments
