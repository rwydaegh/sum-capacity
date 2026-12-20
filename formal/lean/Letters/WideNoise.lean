import Letters.ShiftLaw
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A single comparison density for all translates of a Gaussian mixture. -/

noncomputable section
namespace Letters.ShiftLaw

open MeasureTheory Entropy

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem wide_exponent {P : ℝ} (hP : 2 ≤ P) (y u x : E) :
    -(2 * (1 : ℝ))⁻¹ * ‖y - u - x‖ ^ 2 ≤
      -(2 * (1 : ℝ))⁻¹ * ‖P⁻¹ • y - P⁻¹ • x‖ ^ 2 + ‖u‖ ^ 2 / P ^ 2 := by
  have hp : 0 < P := by linarith
  have ht : ‖y - x‖ ≤ ‖y - u - x‖ + ‖u‖ := by
    simpa only [show y - u - x + u = y - x by abel] using norm_add_le (y - u - x) u
  have hs : ‖y - x‖ ^ 2 ≤ 2 * ‖y - u - x‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (‖y - u - x‖ - ‖u‖)]
  have hb : 2 ≤ P ^ 2 := by nlinarith
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), mul_pow, inv_pow]
  field_simp
  linarith only [hs, mul_le_mul_of_nonneg_right hb (sq_nonneg ‖y - u - x‖)]

variable (q : Law κ) (z : κ → E)

private theorem wide_pdf {P : ℝ} (hP : 2 ≤ P) (u y : E) :
    pdf q z (y - u) ≤
      pdf q (fun i => P⁻¹ • z i) (P⁻¹ • y) * Real.exp (‖u‖ ^ 2 / P ^ 2) := by
  unfold pdf Score.density
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hw : 0 ≤ weight q E i := by
    simpa [atom, Score.component] using atom_nonneg q z i (z i)
  unfold Score.component
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (wide_exponent hP y u (z i))) hw

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Widen each component to standard deviation P, keeping its mean fixed.
The same normalized density controls every translate of the original mixture. -/
theorem wide_noise {P : ℝ} (hP : 2 ≤ P) :
    ∃ g : E → ℝ, (∀ y, 0 < g y) ∧ Integrable g ∧ (∫ y, g y) = 1 ∧
      ∀ u y : E, Real.log (pdf q z (y - u)) ≤ Real.log (g y) +
        (Module.finrank ℝ E : ℝ) * Real.log P + ‖u‖ ^ 2 / P ^ 2 := by
  have hp : 0 < P := by linarith
  have hn := pow_pos hp (Module.finrank ℝ E)
  let a := fun i => P⁻¹ • z i
  let g := fun y : E => pdf q a (P⁻¹ • y) / P ^ Module.finrank ℝ E
  have hg : (∫ y, g y) = 1 := by
    unfold g
    rw [integral_div, Measure.integral_comp_inv_smul_of_nonneg volume (pdf q a) hp.le,
      integral_pdf, smul_eq_mul, mul_one, div_self hn.ne']
  refine ⟨g, fun y => div_pos (pdf_pos q a _) hn,
    Integrable.of_integral_ne_zero (hg.trans_ne one_ne_zero), hg, ?_⟩
  intro u y
  have ht := pdf_pos q a (P⁻¹ • y)
  have he := Real.log_le_log (pdf_pos q z (y - u)) (wide_pdf q z hP u y)
  rw [Real.log_mul ht.ne' (Real.exp_pos _).ne', Real.log_exp] at he
  unfold g
  rw [Real.log_div ht.ne' hn.ne', Real.log_pow, sub_add_cancel]
  exact he

end Letters.ShiftLaw
