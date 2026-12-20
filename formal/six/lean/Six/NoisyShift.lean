import Six.NoisyLaw
import Six.HeatShift
import Six.VectorTransport

/-! A Gaussian approximation for one interfering word, followed by
independent heat. The divergence on the right is for the original
two-word output before replacing the interference. -/

noncomputable section

namespace Six.NoisyShift

open Letters Letters.Channel Letters.Channel.GaussianInputs MeasureTheory ProbabilityTheory
open InformationTheory
open scoped ENNReal

variable {n : ℕ} (x y : Word n) {a g q d A : ℝ}

/-- An independent noise increment of variance d permits a Gaussian
replacement with cost proportional to the clean divergence. -/
theorem replacement (ha : a^2 = g) (hg : 0 < g) (hq : 0 < q) (hd : 0 < d) (hA : 0 < A) :
    x.D (g*q+d) (A+d) ≤ (x.join y a).D g A + g/d * (q*y.D 1 q) := by
  obtain ⟨η, hη, h₁, h₂, hc⟩ := VectorTransport.coupling (y.law 1) hq
  have hy := y.D_nonneg one_pos hq
  rw [y.D_kl one_pos hq, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*q),
    show 2*q*(y.D 1 q/2) = q*y.D 1 q by ring] at hc
  obtain ⟨U, V, hu, hv, hi, he⟩ :=
    Noisy.replace_interference x y ha hq.le η h₁ h₂ (mul_nonneg hq.le hy) hc
  have h := HeatShift.gaussian (x.p.dist.prod η) hu.measurable hv.measurable hA.le hd hi
  rw [hu.map_eq, hv.map_eq, Noisy.continue_law x (mul_nonneg hg.le hq.le) hd.le,
    x.D_kl (by positivity) (by positivity), (x.join y a).D_kl hg hA] at h
  have hj := (x.join y a).D_nonneg hg hA
  refine (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  refine h.trans ((add_le_add le_rfl (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right he (by positivity : 0 ≤ 2*d)))).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Six.NoisyShift

