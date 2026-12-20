import Letters.Clip
import Letters.Projection

/-! A finite divergence from the standard real Gaussian controls the
second moment, without a prior moment hypothesis on the other law. -/

namespace Six.KLMoment

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

theorem standard_real : stdGaussian ℝ = gaussianReal 0 1 := by
  have h := Letters.Projection.fixed (norm_one (α := ℝ)) HasLaw.id
  simpa only [Real.inner_apply, one_mul, Measure.map_id] using h.map_eq

private theorem tail_zero : Letters.Clip.tail 0 = (fun x : ℝ => x ^ 2) := by
  funext x
  by_cases hx : x = 0
  · simp [hx, Letters.Clip.tail]
  · rw [Letters.Clip.tail, ite_eq_left (norm_pos_iff.mpr hx), Real.norm_eq_abs, sq_abs]

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem integrable_sq (h : klDiv μ (gaussianReal 0 1) ≠ ∞) :
    Integrable (fun x : ℝ => x ^ 2) μ := by
  rw [← standard_real] at h
  rw [← tail_zero]
  exact (Letters.Clip.output_tail h le_rfl).1

theorem second_moment_le (h : klDiv μ (gaussianReal 0 1) ≠ ∞) :
    (∫ x, x ^ 2 ∂μ) ≤ 4 * (klDiv μ (gaussianReal 0 1)).toReal + 8 := by
  rw [← standard_real] at h ⊢
  have ht := (Letters.Clip.output_tail h le_rfl).2
  rw [tail_zero] at ht
  norm_num at ht
  exact ht

end Six.KLMoment
