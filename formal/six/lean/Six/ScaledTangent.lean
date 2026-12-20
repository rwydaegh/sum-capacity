import Letters.ConditionalShift

/-! The negative log density of a Gaussian mixture admits a quadratic
upper support at every point. Here s is the noise standard deviation. -/

noncomputable section
namespace Six
open Letters Letters.Entropy Letters.ShiftLaw
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem scaled_tangent (s : ℝ) (hs : 0 < s) (q : Law ι) (z : ι → E) (y y' : E) :
    -Real.log (scaledPdf s q z y') ≤ -Real.log (scaledPdf s q z y) +
      ⟪s⁻¹ • score q (units s z) (s⁻¹ • y), y' - y⟫ + ‖y' - y‖^2 / (2*s^2) := by
  have hw (i : ι) : 0 ≤ weight q E i := by
    simpa [atom, Score.component] using atom_nonneg q (fun _ => (0 : E)) i 0
  have hm : 0 < ∑ i, weight q E i := by
    simpa [Entropy.pdf, Score.density, Score.component] using pdf_pos q (fun _ => (0 : E)) 0
  have ht := Score.negLog_add_le (v := 1) (units s z) (s⁻¹ • y) hw hm (s⁻¹ • (y' - y))
  rw [← smul_add, add_sub_cancel, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, show (s⁻¹)^2 * ‖y' - y‖^2 / (2*1) = ‖y' - y‖^2 / (2*s^2) by ring] at ht
  rw [scaledPdf, scaledPdf, Real.log_div (pdf_pos _ _ _).ne' (pow_pos hs _).ne',
    Real.log_div (pdf_pos _ _ _).ne' (pow_pos hs _).ne', real_inner_smul_left]
  unfold Entropy.pdf score
  linarith

end Six
