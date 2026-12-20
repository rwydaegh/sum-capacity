import Letters.SenderRegression
import Letters.ScoreAxes

/-! Fisher traces of the label-conditioned finite sender, expressed both
as integrals of the score along samples and as integrals of the density. -/
noncomputable section

namespace Letters.Sender

open Real MeasureTheory Entropy Channel Finset
open scoped RealInnerProductSpace

variable {n : ℕ} (u : Sender n) {t : ℝ}

/-- Precision is the argument of information, variance the argument of K. -/
def profile (hn : 0 < (n : ℝ)) : TwoObservations.Profile n :=
  InformationDerivative.Labels.profile u.r
    (fun w => InformationDerivative.profile (u.q w) u.X hn)

theorem profile_info (hn : 0 < (n : ℝ)) : (u.profile hn).info = u.info := rfl

theorem profile_K_density (hn : 0 < (n : ℝ)) (ht : 0 < t) :
    (u.profile hn).K t =
      (∑ w, u.r.prob w * ShiftLaw.scaledFisher (√t) (u.q w) u.X) / n := by
  change (∑ w, u.r.prob w * (ShiftLaw.fisher (u.q w) (√(t⁻¹) • u.X) / (n * t))) = _
  rw [sum_div]
  refine sum_congr rfl fun w _ => ?_
  rw [ShiftLaw.scaledFisher_eq (sqrt_pos.mpr ht), sq_sqrt ht.le, sqrt_inv]
  change u.r.prob w * (ShiftLaw.fisher (u.q w) (ShiftLaw.units (√t) u.X) / (n * t)) = _
  ring

section Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : Space n →L[ℝ] E)

private theorem projected_integrable {s : ℝ} (p : Law u.I) :
    Integrable (fun y => Entropy.pdf p (ShiftLaw.units s u.X) y *
      ‖R (s⁻¹ • ShiftLaw.score p (ShiftLaw.units s u.X) y)‖ ^ 2) := by
  let z := ShiftLaw.units s u.X
  have hp : Continuous (Entropy.pdf p z) := by
    unfold Entropy.pdf Score.density Score.component
    fun_prop
  have hm : Continuous (fun x : Space n => ‖R (s⁻¹ • x)‖ ^ 2) := by fun_prop
  have hi := (ShiftLaw.integrable_fisher p z).const_mul ((‖R‖ * ‖s⁻¹‖) ^ 2)
  refine hi.mono' (hp.measurable.mul
    (hm.measurable.comp (ShiftLaw.measurable_score p z))).aestronglyMeasurable ?_
  filter_upwards with y
  have h := R.le_opNorm (s⁻¹ • ShiftLaw.score p z y)
  rw [norm_smul, ← mul_assoc] at h
  have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (pdf_pos p z y).le
  rw [Real.norm_of_nonneg (mul_nonneg (pdf_pos _ _ _).le (sq_nonneg _))]
  exact h'.trans_eq (by ring)

private theorem change_units {s : ℝ} (hs : 0 < s) (p : Law u.I) :
    (∫ y, ShiftLaw.scaledPdf s p u.X y *
      ‖R (gradient (fun x => -log (ShiftLaw.scaledPdf s p u.X x)) y)‖ ^ 2) =
    ∫ y, Entropy.pdf p (ShiftLaw.units s u.X) y *
      ‖R (s⁻¹ • ShiftLaw.score p (ShiftLaw.units s u.X) y)‖ ^ 2 := by
  let z := ShiftLaw.units s u.X
  let g := fun y => Entropy.pdf p z y * ‖R (s⁻¹ • ShiftLaw.score p z y)‖ ^ 2
  simp_rw [ShiftLaw.scaled_gradient hs, ShiftLaw.scaledPdf, div_mul_eq_mul_div]
  rw [integral_div, Measure.integral_comp_inv_smul_of_nonneg volume g hs.le, smul_eq_mul,
    mul_div_cancel_left₀ _ (pow_pos hs _).ne']


/-- Average the squared projected score over the same finite labels and
input letters used for the sender's observation. -/
theorem integral_f_projected (ht : 0 < t) (R : Space n →L[ℝ] E) :
    (∫ p, ‖R (u.f t p.1 p.2)‖ ^ 2 ∂u.law) =
      ∑ w, u.r.prob w * ∫ y, ShiftLaw.scaledPdf (√t) (u.q w) u.X y *
        ‖R (gradient (fun x => -log (ShiftLaw.scaledPdf (√t) (u.q w) u.X x)) y)‖ ^ 2 := by
  let z := ShiftLaw.units (√t) u.X
  let G := fun w y => ‖R ((√t)⁻¹ • ShiftLaw.score (u.q w) z y)‖ ^ 2
  have hm (w) : Measurable (G w) := by
    have hc : Continuous (fun x : Space n => ‖R ((√t)⁻¹ • x)‖ ^ 2) := by fun_prop
    exact hc.measurable.comp (ShiftLaw.measurable_score _ _)
  have hi (w) : Integrable (fun y => Entropy.pdf (u.q w) z y * G w y) :=
    u.projected_integrable R _
  simp_rw [u.change_units R (sqrt_pos.mpr ht)]
  exact u.integral_normalized ht G hm hi

end Density

section Axes

variable {ι : Type*} [Fintype ι]

theorem projected_sum (ht : 0 < t) (b : OrthonormalBasis ι ℝ (Space n)) :
    (∑ i, u.projected t (b i)) =
      ∑ w, u.r.prob w * ShiftLaw.scaledFisher (√t) (u.q w) u.X := by
  have hf := u.memLp_f ht
  unfold projected
  rw [← integral_finsetSum _ (fun i _ => (hf.const_inner (𝕜 := ℝ) (b i)).integrable_sq)]
  simp_rw [b.sum_sq_inner_right]
  exact u.integral_f_projected ht (ContinuousLinearMap.id ℝ _)

theorem profile_K (hn : 0 < (n : ℝ)) (ht : 0 < t) (b : OrthonormalBasis ι ℝ (Space n)) :
    (u.profile hn).K t = (∑ i, u.projected t (b i)) / n := by
  rw [u.profile_K_density hn ht, u.projected_sum ht b]

/-- At log precision s the corresponding physical noise variance is exp (-s). -/
theorem log_precision_derivative (hn : 0 < (n : ℝ)) (b : OrthonormalBasis ι ℝ (Space n))
    (s : ℝ) :
    HasDerivAt (fun x => 2 / (n : ℝ) * u.info (exp x))
      (1 - exp (-s) * ((∑ i, u.projected (exp (-s)) (b i)) / n)) s := by
  rw [← u.profile_K hn (exp_pos _) b]
  exact (TwoObservations.derivative hn (u.profile hn) s).1

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : Space n ≃ₗᵢ[ℝ] WithLp 2 (H × E)}

/-- Any selection of basis vectors spanning the active block gives the
same trace used in the conditional shift inequality. -/
theorem projected_active (ht : 0 < t) (b : OrthonormalBasis ι ℝ (Space n)) (s : Finset ι)
    (h : ∀ x : Space n, ∑ i ∈ s, ⟪b i, x⟫ ^ 2 = ‖ShiftLaw.active U x‖ ^ 2) :
    (∑ i ∈ s, u.projected t (b i)) =
      ∑ w, u.r.prob w * ShiftLaw.projectedFisher U (√t) (u.q w) u.X := by
  have hf := u.memLp_f ht
  unfold projected
  rw [← integral_finsetSum _ (fun i _ => (hf.const_inner (𝕜 := ℝ) (b i)).integrable_sq)]
  simp_rw [h]
  exact u.integral_f_projected ht (ShiftLaw.active U)

/-- Coordinates from an orthonormal basis of the active factor need
no additional relation between the basis and the split. -/
theorem projected_active_basis (ht : 0 < t) (U : Space n ≃ₗᵢ[ℝ] WithLp 2 (H × E))
    (b : OrthonormalBasis ι ℝ E) :
    (∑ i, u.projected t (U.symm (WithLp.toLp 2 (0, b i)))) =
      ∑ w, u.r.prob w * ShiftLaw.projectedFisher U (√t) (u.q w) u.X := by
  have hf := u.memLp_f ht
  have he (i : ι) (x : Space n) :
      ⟪U.symm (WithLp.toLp 2 (0, b i)), x⟫ = ⟪b i, ShiftLaw.active U x⟫ := by
    rw [← U.inner_map_map, U.apply_symm_apply, WithLp.prod_inner_apply,
      WithLp.ofLp_toLp, inner_zero_left, zero_add]
    rfl
  unfold projected
  rw [← integral_finsetSum _ (fun i _ =>
    (hf.const_inner (𝕜 := ℝ) (U.symm (WithLp.toLp 2 (0, b i)))).integrable_sq)]
  simp_rw [he, b.sum_sq_inner_right]
  exact u.integral_f_projected ht (ShiftLaw.active U)

end Axes

/-- The selected axes in the private-information estimate give the same
trace as the physical Gaussian mixture in the common-information bound. -/
theorem projected_axes (ht : 0 < t) (b : OrthonormalBasis (Fin n) ℝ (Space n))
    (s : Finset (Fin n)) :
    (∑ i ∈ s, u.projected t (b i)) = ∑ w, u.r.prob w *
      ShiftLaw.projectedFisher (ScoreAxes.coords b s) (√t) (u.q w) u.X :=
  u.projected_active ht b s (ScoreAxes.sum_sq_active b s)

end Letters.Sender
