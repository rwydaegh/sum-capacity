import Letters.Marks
import Mathlib.Analysis.Real.Sqrt

/-! Explicit bounds at the threshold in Proposition 3. Here x = log M,
βx = log (M/N) and u is the reciprocal of the private power w. -/
noncomputable section

namespace Letters.Detection
open Real MeasureTheory ProbabilityTheory

def threshold (β x : ℝ) := √(2 * β * x) + 1
def amplitude (β x N : ℝ) := (threshold β x + 4 * √(log x)) / √N

structure Large (β x N : ℝ) : Prop where
  beta : 1/2 ≤ β
  one : β ≤ 1
  size : 400 ≤ x
  margin : 9 ≤ log x
  root : 3 * log x ≤ √x
  dim : x ^ 4 ≤ N

variable {β x N : ℝ}

theorem threshold_bounds (h : Large β x N) :
    0 ≤ threshold β x ∧ threshold β x ≤ 2*x ∧
    β*x + √x ≤ threshold β x ^ 2 / 2 := by
  have hx : 400 ≤ x := h.size
  have hx' : 0 < x := by linarith
  have hh : x ≤ 2*β*x := by nlinarith [h.beta]
  have hl := sqrt_le_sqrt hh
  have hs := sq_sqrt (hx'.le.trans hh)
  unfold threshold
  refine ⟨by positivity, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right h.one hx'.le, sq_nonneg (√(2*β*x) - 1)]
  · nlinarith

theorem signal (h : Large β x N) :
    0 < amplitude β x N ∧ threshold β x + 2 + 3*√(log x) ≤ amplitude β x N * √N - 1 := by
  have hx := h.size
  have hn := h.dim
  have hx' : 0 < x := by linarith
  have hn' : 0 < N := lt_of_lt_of_le (by positivity) hn
  unfold amplitude
  constructor
  · unfold threshold
    positivity
  · rw [div_mul_cancel₀ _ (by positivity)]
    nlinarith [sq_sqrt (show 0 ≤ log x by linarith [h.margin]), h.margin, sqrt_nonneg (log x)]

theorem small_variance (h : Large β x N) : 2 * amplitude β x N ^ 2 ≤ 1 / x^2 := by
  have hx := h.size
  have hx' : 0 < x := by linarith
  have hn : 0 < N := lt_of_lt_of_le (by positivity) h.dim
  have ha : √(2*β*x) ≤ 2*√x := by
    have hh : x ≤ 2*β*x := by nlinarith [h.beta]
    nlinarith [sq_sqrt (hx'.le.trans hh), sq_sqrt hx'.le, sqrt_nonneg x,
      mul_le_mul_of_nonneg_right h.one hx'.le]
  have hb : 1 ≤ √x := by nlinarith [sq_sqrt hx'.le, sqrt_nonneg x]
  have hc := sqrt_le_sqrt (show log x ≤ x by linarith [log_le_sub_one_of_pos hx'])
  have ht : (threshold β x + 4*√(log x))^2 ≤ 49*x := by
    have ht' : threshold β x + 4*√(log x) ≤ 7*√x := by unfold threshold; linarith
    have hh := pow_le_pow_left₀ (by unfold threshold; positivity) ht' 2
    nlinarith [sq_sqrt hx'.le]
  rw [amplitude, div_pow, sq_sqrt hn.le, ← mul_div_assoc, div_le_div_iff₀ hn (by positivity)]
  calc
    _ ≤ 98 * x * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ x ^ 4 := by
      linarith only [mul_le_mul_of_nonneg_right (show 98 ≤ x by linarith) (pow_nonneg hx'.le 3)]
    _ ≤ _ := by simpa using h.dim

theorem mark_cost (h : Large β x N) :
    exp (β*x) * exp (-(threshold β x ^ 2)/2) ≤ 1 / x^3 := by
  have hx : 0 < x := by linarith [h.size]
  rw [← exp_add, one_div, ← exp_log (pow_pos hx 3), ← exp_neg, log_pow, exp_le_exp]
  norm_num
  linarith [(threshold_bounds h).2.2, h.root]

/-- The factor 1/N is decisive in this estimate. -/
theorem fisher (h : Large β x N) :
    4*x^2 * exp (β*x) *
      (∫ z, Marks.mark x (threshold β x) z * (1 - Marks.mark x (threshold β x) z)
        ∂gaussianReal 0 1) ≤ 4 / x := by
  have hx : 0 < x := by linarith [h.size]
  obtain ⟨hb, hl, _⟩ := threshold_bounds h
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (Marks.mark_variance hb hl) (exp_pos _).le).trans (mark_cost h)) (by positivity)).trans_eq ?_
  field_simp

theorem tail_sum (h : Large β x N) {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (hv' : v ≤ 2 * amplitude β x N ^ 2) (hw' : w ≤ 2) :
    exp x * (exp (-(2*x)) + exp (-1/(2*v))) + exp (-(threshold β x ^ 2)/2) +
      2 * amplitude β x N ^ 2 + exp (-((3*√(log x))^2)/(2*w)) ≤ 5 / x^2 := by
  have hx0 := h.size
  have hx : 0 < x := by linarith
  have hl := h.margin
  have hlog : 2*log x ≤ √x := by linarith [h.root]
  have hr : √x ≤ x := by nlinarith [sq_sqrt hx.le, sq_nonneg (√x - 1)]
  have he {t : ℝ} (ht : t ≤ -(2*log x)) : exp t ≤ 1 / x^2 := by
    rw [one_div, ← exp_log (pow_pos hx 2), ← exp_neg, log_pow, exp_le_exp]
    norm_num
    exact ht
  have hvv : 2*x*(2*v) ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < x^2)).mp (hv'.trans (small_variance h))
    nlinarith only [hh, mul_le_mul_of_nonneg_right (show 4*x ≤ x^2 by nlinarith) hv.le]
  have h1 := he (show x + -(2*x) ≤ -(2 * log x) by linarith)
  have h2 := he (show x + -1/(2*v) ≤ -(2*log x) by
    have hh : -1/(2*v) ≤ -(2*x) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith)
  have h3 := he (show -(threshold β x ^ 2)/2 ≤ -(2*log x) by
    have hp : 0 ≤ β := by linarith [h.beta]
    linarith [(threshold_bounds h).2.2, mul_nonneg hp hx.le])
  have h4 := he (show -((3*√(log x))^2)/(2*w) ≤ -(2*log x) by
    rw [div_le_iff₀ (by positivity)]
    have hp : 0 ≤ log x := by linarith
    nlinarith [sq_sqrt hp, mul_le_mul_of_nonneg_left hw' hp])
  rw [mul_add, ← exp_add, ← exp_add]
  rw [show 5 / x^2 = 5 * (1 / x^2) by ring]
  linarith only [h1,h2,h3,h4,small_variance h]

end Letters.Detection
