import Six.OutputErrorOrient

/-! # The amplitude correction for a projected private alphabet

Zero sine is allowed on unmatched axes. The two noise estimates
therefore need only the energy of the projected, sine-weighted
vectors, even when those vectors have a singular Gaussian law.
-/

noncomputable section
namespace Six.OutputError.Reading

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real Comparison
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {O N B H D G : Ω → E} {t : ℝ} {j : Row} {f : Frame}

omit [MeasurableSpace Ω] in
theorem correction_point (x y z g : E) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    ‖y + √t • g - (x + z)‖^2 ≤ 3 * (‖x-y‖^2 + 2 * ‖g‖^2 + ‖z‖^2) := by
  have he : y + √t • g - (x + z) = (y-x) + √t • g - z := by abel
  rw [he]
  have ha := (norm_sub_le ((y-x) + √t • g) z).trans (add_le_add
    (norm_add_le (y-x) (√t • g)) le_rfl)
  refine (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans ?_
  have hb : ‖√t • g‖^2 ≤ 2*‖g‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt ht]
    exact mul_le_mul_of_nonneg_right ht' (sq_nonneg _)
  rw [norm_sub_rev y x]
  nlinarith only [hb,sq_nonneg (‖x-y‖ - ‖√t • g‖),sq_nonneg (‖x-y‖ - ‖z‖),
    sq_nonneg (‖√t • g‖ - ‖z‖)]

theorem correction_energy (hB : MemLp B 2 μ) (hH : MemLp H 2 μ)
    (hD : MemLp D 2 μ) (hG : MemLp G 2 μ)
    (hO : ∀ z, O z = B z + D z) (hN : ∀ z, N z = H z + √t • G z)
    (ht : 0 ≤ t) (ht' : t ≤ 2)
    (h₁ : (∫ z, ‖B z-H z‖^2 ∂μ) ≤ j.eB)
    (h₂ : (∫ z, ‖D z‖^2 ∂μ) ≤ f.B)
    (h₃ : (∫ z, ‖G z‖^2 ∂μ) ≤ f.B) :
    (∫ z, ‖N z-O z‖^2 ∂μ) ≤ (3*(√f.B+√j.eB))^2 := by
  have hi : Integrable (fun z => ‖B z-H z‖^2) μ := (hB.sub hH).norm.integrable_sq
  have hj := hG.norm.integrable_sq.const_mul 2
  have hk := (hi.fun_add hj).fun_add hD.norm.integrable_sq
  have ha : 0 ≤ f.B := (integral_nonneg (fun _ => sq_nonneg _)).trans h₂
  have hb : 0 ≤ j.eB := (integral_nonneg (fun _ => sq_nonneg _)).trans h₁
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (hk.const_mul 3) (ae_of_all _ fun z => ?_)).trans ?_
  · rw [hO,hN]
    exact correction_point (B z) (H z) (D z) (G z) ht ht'
  · rw [integral_const_mul,integral_add (hi.fun_add hj) hD.norm.integrable_sq,
      integral_add hi hj,integral_const_mul]
    nlinarith only [h₁,h₂,h₃,sq_sqrt ha,sq_sqrt hb,hb,
      mul_nonneg (sqrt_nonneg f.B) (sqrt_nonneg j.eB)]

end Six.OutputError.Reading
