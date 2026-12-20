import Letters.PackingAverage
import Letters.PackingFormula

/-!
# Four likelihood tests for a finite Gaussian letter

The numerator conditions on the candidate input and the other label.
The denominator retains only the common labels indicated by the two flags.
The weights of the candidate data are identical under the two measures.
-/

noncomputable section

namespace Letters.Packing

open MeasureTheory Channel Entropy

variable {n : ℕ} (u v : Sender n)

def logRatio (a : ℝ) (s t : Bool) (p : Sample u v) :=
  Real.log (numerator u v a p / denominator u v a s t p)

theorem measurable_logRatio (a : ℝ) (s t : Bool) : Measurable (logRatio u v a s t) :=
  ((numerator_meas u v a).div (denominator_meas u v a s t)).log

theorem numerator_pos (a : ℝ) (p : Sample u v) : 0 < numerator u v a p :=
  Entropy.pdf_pos _ _ _

theorem denominator_pos (a : ℝ) (s t : Bool) (p : Sample u v) :
    0 < denominator u v a s t p :=
  Entropy.pdf_pos _ _ _

section Tables

variable {D : Type} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
    {μ : Measure D} [IsProbabilityMeasure μ] {p q : D × Space n → ℝ}

private theorem table_entropy (hp : Measurable p)
    (hi : ∀ d, Integrable (fun y => p (d,y) * -Real.log (p (d,y)))) :
    Integrable (fun z => p z * -Real.log (p z)) (μ.prod volume) :=
  (integrable_prod_iff (hp.mul hp.log.neg).aestronglyMeasurable).mpr
    ⟨ae_of_all _ hi, Integrable.of_finite⟩

/-- Average over the finite coordinates first. Apply the same identity
to the absolute loss before using Fubini for the signed loss. -/
private theorem transfer (hp : Measurable p) (hq : Measurable q)
    (hp' : ∀ z, 0 < p z) (hq' : ∀ z, 0 < q z)
    (he : ∀ (y : Space n) (φ : ℝ → ℝ),
      (∫ d, p (d,y) * φ (q (d,y)) ∂μ) = ∫ d, q (d,y) * φ (q (d,y)) ∂μ)
    (hi : Integrable (fun z => q z * -Real.log (q z)) (μ.prod volume)) :
    Integrable (fun z => p z * -Real.log (q z)) (μ.prod volume) ∧
      (∫ z, p z * -Real.log (q z) ∂μ.prod volume) =
        ∫ z, q z * -Real.log (q z) ∂μ.prod volume := by
  have ht : Integrable (fun z => p z * -Real.log (q z)) (μ.prod volume) := by
    refine (integrable_prod_iff' (hp.mul hq.log.neg).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun _ => Integrable.of_finite, ?_⟩
    refine hi.integral_norm_prod_right.congr (ae_of_all _ fun y => ?_)
    simp only [Pi.mul_apply, Pi.neg_apply, norm_mul, Real.norm_of_nonneg (hp' _).le, Real.norm_of_nonneg (hq' _).le]
    exact (he y (fun r => ‖-Real.log r‖)).symm
  refine ⟨ht, ?_⟩
  rw [integral_prod_symm _ ht, integral_prod_symm _ hi]
  exact integral_congr_ae (ae_of_all _ fun y => he y (fun r => -Real.log r))

end Tables

private def base := (u.joint.dist.prod v.r.dist).prod (volume : Measure (Space n))

private theorem residual_loss (a : ℝ) (hm : Measurable (numerator u v a)) :
    Integrable (fun p => numerator u v a p * -Real.log (numerator u v a p)) (base u v) ∧
      (∫ p, numerator u v a p * -Real.log (numerator u v a p) ∂base u v) = v.residual a := by
  have hi : Integrable (fun p => numerator u v a p * -Real.log (numerator u v a p))
      (base u v) := by
    refine table_entropy hm (fun d => ?_)
    exact (integrable_pdf_loss (v.q d.2) (a • v.X) (a • v.X)).comp_sub_right (u.X d.1.2)
  have he (d : (u.W × u.I) × v.W) :
      (∫ y, numerator u v a (d,y) * -Real.log (numerator u v a (d,y))) =
        Entropy.entropy (v.q d.2) (a • v.X) :=
    integral_sub_right_eq_self (fun y => Entropy.pdf (v.q d.2) (a • v.X) y *
      Entropy.loss (v.q d.2) (a • v.X) y) (u.X d.1.2)
  refine ⟨hi, ?_⟩
  unfold base at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [he]
  rw [candidate_sum]
  simp only [← Finset.sum_mul, Law.total, one_mul, Sender.residual]

private theorem output_loss (a : ℝ) (s t : Bool) (hm : Measurable (numerator u v a))
    (hd : Measurable (denominator u v a s t)) :
    Integrable (fun p => numerator u v a p * -Real.log (denominator u v a s t p)) (base u v) ∧
      (∫ p, numerator u v a p * -Real.log (denominator u v a s t p) ∂base u v) =
        u.output v a s t := by
  have hi : Integrable (fun p => denominator u v a s t p * -Real.log (denominator u v a s t p))
      (base u v) := by
    refine table_entropy hd (fun d => ?_)
    exact integrable_pdf_loss (ShiftLaw.mix (u.selected s d.1.1) (v.selected t d.2))
      (fun ij => u.X ij.1 + a • v.X ij.2) (fun ij => u.X ij.1 + a • v.X ij.2)
  obtain ⟨ht, he⟩ := transfer hm hd (numerator_pos u v a) (denominator_pos u v a s t)
    (density_balance u v a s t) hi
  refine ⟨ht, he.trans ?_⟩
  unfold base at hi
  rw [integral_prod _ hi, candidate_sum]
  simp only [denominator, ← Finset.sum_mul, Law.total, one_mul]
  rfl

private theorem moments (a : ℝ) (s t : Bool) :
    Integrable (logRatio u v a s t) (truth u v a) ∧
      (∫ p, logRatio u v a s t p ∂truth u v a) = u.output v a s t - v.residual a := by
  have hm := numerator_meas u v a
  obtain ⟨hi, he⟩ := output_loss u v a s t hm (denominator_meas u v a s t)
  obtain ⟨hj, hj'⟩ := residual_loss u v a hm
  have h (p : Sample u v) : numerator u v a p * logRatio u v a s t p =
      numerator u v a p * -Real.log (denominator u v a s t p) -
        numerator u v a p * -Real.log (numerator u v a p) := by
    rw [logRatio, Real.log_div (numerator_pos u v a p).ne' (denominator_pos u v a s t p).ne']
    ring
  rw [truth_density, integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (numerator_pos u v a _).le, smul_eq_mul, h]
  refine ⟨hi.sub hj, ?_⟩
  unfold base at hi hj he hj'
  rw [integral_sub hi hj, he, hj']

theorem integrable_logRatio (a : ℝ) (s t : Bool) :
    Integrable (logRatio u v a s t) (truth u v a) :=
  (moments u v a s t).1

/-- Under the actual law the mean is the information in one block,
in ordinary nats before the factor of two and division by length. -/
theorem integral_logRatio (a : ℝ) (s t : Bool) :
    (∫ p, logRatio u v a s t p ∂truth u v a) = u.output v a s t - v.residual a :=
  (moments u v a s t).2

/-- Under a competing law the denominator cancels. Its strict positivity
keeps every candidate in the calculation. -/
theorem integral_exp_logRatio (a : ℝ) (s t : Bool) :
    (∫ p, Real.exp (logRatio u v a s t p) ∂wrong u v a s t) = 1 := by
  have h : (∫ _p, (1 : ℝ) ∂truth u v a) = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  refine Eq.trans ?_ h
  rw [wrong_density, truth_density,
    integral_withDensity_eq_integral_toReal_smul (denominator_meas u v a s t).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (numerator_meas u v a).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have hp := numerator_pos u v a p
  have hq := denominator_pos u v a s t p
  dsimp only
  rw [ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hp.le, logRatio,
    Real.exp_log (div_pos hp hq), smul_eq_mul, smul_eq_mul, mul_div_cancel₀ _ hq.ne', mul_one]

theorem integrable_exp_logRatio (a : ℝ) (s t : Bool) :
    Integrable (fun p => Real.exp (logRatio u v a s t p)) (wrong u v a s t) :=
  Integrable.of_integral_ne_zero ((integral_exp_logRatio u v a s t).trans_ne one_ne_zero)

/-- For finite inputs and labels, this mean recovers the corresponding
channel row in the normalization of the Han–Kobayashi region. -/
theorem integral_logRatio_channel (a : ℝ) (s t : Bool) (x y : Input n)
    (hx : (Set.range x.X).Finite) (hy : (Set.range y.X).Finite)
    (hw : (Set.range x.label).Finite) (hv : (Set.range y.label).Finite) (hn : 0 < n) :
    let U := x.sender hx hw
    let V := y.sender hy hv
    (∫ p, logRatio U V a s t p ∂truth U V a) = (n : ℝ) / 2 * Channel.row a x y s t := by
  dsimp only
  rw [integral_logRatio, sender_output, sender_residual a x y, Channel.row]
  field_simp

end Letters.Packing
