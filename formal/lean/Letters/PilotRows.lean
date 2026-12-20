import Letters.PilotBasic
import Letters.JoinInput
import Letters.PilotParts

/-!
# Pilot inputs and their channel rows

The public label determines the predictable component of each input.
When a label is known, subtract that component before evaluating the
smoothed entropy. The residual components keep their original scales.
-/

noncomputable section
namespace Letters.Pilot

open MeasureTheory ProbabilityTheory Channel Smoothed FourProfiles Real
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The input before adding the independent perturbations. -/
def Parts.raw (x : Parts n) (c l : ℝ) : Input n where
  Ω := x.Ω
  μ := x.μ
  W := x.W
  label := x.D
  X := fun z => c • (x.M z + τ l • x.V z)
  measurable_label := x.mD
  measurable_X := (x.mM.add (x.mV.const_smul (τ l))).const_smul c
  energy := by
    have hm := (memLp_two_iff_integrable_sq_norm x.mM.aestronglyMeasurable).mpr x.iM
    have hv := (memLp_two_iff_integrable_sq_norm x.mV.aestronglyMeasurable).mpr x.iV
    have hf := (hm.add (hv.const_smul (τ l))).const_smul c
    exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

/-- Orthogonality makes the power split exact, including at zero gain. -/
theorem raw_power (x : Parts n) (c l : ℝ) :
    (x.raw c l).power = c ^ 2 * (x.p + (τ l) ^ 2 * x.q) := by
  have hm := (memLp_two_iff_integrable_sq_norm x.mM.aestronglyMeasurable).mpr x.iM
  have hv := (memLp_two_iff_integrable_sq_norm x.mV.aestronglyMeasurable).mpr x.iV
  change (∫ z, ‖c • (x.M z + τ l • x.V z)‖ ^ 2 ∂x.μ) / n = _
  simp_rw [norm_smul c, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_const_mul, split_energy hm hv x.orthogonal, Parts.p, Parts.q,
    ← mul_div_assoc, ← add_div, mul_div_assoc]

private def unmask (x : Input n) : x.W ⊕ Unit → x.W :=
  Sum.elim id (fun _ => x.label (Classical.choice (nonempty_of_isProbabilityMeasure x.μ)))

private theorem measurable_unmask (x : Input n) : Measurable (unmask x) :=
  measurable_id.sumElim measurable_const

/-- All four choices of known labels fit one fixed product space.
For each choice the extra coordinates are constant. -/
theorem masked_output (a : ℝ) (x y : Input n) (u v : Bool) :
    Channel.output a x y u v =
      entropyGiven (x.μ.prod y.μ) (fun z => (mask u (x.label z.1), mask v (y.label z.2)))
        (Concatenation.signal a x y) := by
  have hm := Concatenation.signal_measurable a x y
  have hi := Channel.signal_energy a x y
  let V := (x.W ⊕ Unit) × (y.W ⊕ Unit)
  symm
  cases u <;> cases v <;> simp only [Channel.output, mask, ite_true, Bool.false_eq_true, ite_false]
  · have h := Concatenation.relabel (measurable_const (a := ())) hm hi
      (measurable_const (a := ((Sum.inr (), Sum.inr ()) : V)))
      (measurable_const (a := ())) (fun _ => rfl)
    exact h
  · have hf : Measurable (fun w : y.W => ((Sum.inr (), Sum.inl w) : V)) :=
      measurable_const.prodMk measurable_inl
    have h := Concatenation.relabel (y.measurable_label.comp measurable_snd) hm hi hf
      ((measurable_unmask y).comp measurable_snd) (fun _ => rfl)
    exact h
  · have hf : Measurable (fun w : x.W => ((Sum.inl w, Sum.inr ()) : V)) :=
      measurable_inl.prodMk measurable_const
    have h := Concatenation.relabel (x.measurable_label.comp measurable_fst) hm hi hf
      ((measurable_unmask x).comp measurable_fst) (fun _ => rfl)
    exact h
  · have hf : Measurable (fun w : x.W × y.W => ((Sum.inl w.1, Sum.inl w.2) : V)) :=
      (measurable_inl.comp measurable_fst).prodMk (measurable_inl.comp measurable_snd)
    have h := Concatenation.relabel (x.measurable_label.prodMap y.measurable_label) hm hi hf
      ((measurable_unmask x).prodMap (measurable_unmask y)) (fun _ => rfl)
    exact h

private def known (x : Parts n) (c : ℝ) : x.W ⊕ Unit → Space n :=
  Sum.elim (fun w => c • x.predict w) (fun _ => 0)

private theorem known_meas (x : Parts n) (c : ℝ) : Measurable (known x c) :=
  (x.mp.const_smul c).sumElim measurable_const

private theorem known_split (x : Parts n) (c l : ℝ) (u : Bool) (z : x.Ω) :
    c • (x.M z + τ l • x.V z) =
      x.combo (if u then 0 else c) (c * τ l) z + known x c (mask u (x.D z)) := by
  cases u <;> simp [Parts.combo, Parts.M, known, mask, smul_add, smul_smul, add_comm]

private def shift (x y : Parts n) (c d : ℝ) (w : (x.W ⊕ Unit) × (y.W ⊕ Unit)) :=
  known x c w.1 + known y d w.2

private theorem shift_meas (x y : Parts n) (c d : ℝ) : Measurable (shift x y c d) :=
  ((known_meas x c).comp measurable_fst).add ((known_meas y d).comp measurable_snd)

private theorem raw_signal (x y : Parts n) (a c d l m : ℝ) (u v : Bool) :
    Concatenation.signal a (x.raw c l) (y.raw d m) =
      fun z => signal x y (coeff c (a * d) l m u v) z +
        shift x y c (a * d) (labels x y u v z) := by
  change (fun z : x.Ω × y.Ω => c • (x.M z.1 + τ l • x.V z.1) +
    a • (d • (y.M z.2 + τ m • y.V z.2))) = _
  funext z
  rw [smul_smul a d, known_split x c l u, known_split y (a * d) m v, add_add_add_comm]
  rfl

/-- Only predictable components whose labels were not supplied remain
in the signal after a known translation. -/
theorem raw_output (x y : Parts n) (a c d l m : ℝ) (u v : Bool) :
    Channel.output a (x.raw c l) (y.raw d m) u v =
      entropyGiven (x.μ.prod y.μ) (labels x y u v)
        (signal x y (coeff c (a * d) l m u v)) := by
  rw [masked_output, raw_signal x y a c d l m u v]
  exact entropyGiven_translate (μ := x.μ.prod y.μ) (labels_meas x y u v)
    (signal_meas x y _) (shift_meas x y c (a * d))

/-- The subtracted entropy is the same calculation with zero desired
input and only the interfering label revealed. -/
theorem raw_residual (x y : Parts n) (a c d l m : ℝ) :
    Channel.residual a (x.raw c l) (y.raw d m) =
      entropyGiven (x.μ.prod y.μ) (labels x y false true)
        (signal x y (coeff 0 (a * d) l m false true)) := by
  rw [← raw_output x y a 0 d l m false true]
  simp only [Channel.residual, Channel.output, Parts.raw, zero_smul, zero_add]
  rfl

/-- Every unsmoothed channel row is the difference of two evaluations
at unit noise variance. This includes absent labels and signed gains. -/
theorem raw_row (x y : Parts n) (a c d l m : ℝ) (u v : Bool) :
    Channel.row a (x.raw c l) (y.raw d m) u v =
      H (x.μ.prod y.μ) (labels x y u v) (signal x y (coeff c (a * d) l m u v)) 1 -
      H (x.μ.prod y.μ) (labels x y false true) (signal x y (coeff 0 (a * d) l m false true)) 1 := by
  rw [Channel.row, raw_output, raw_residual]
  simp only [H, log_one, sqrt_one, inv_one, one_smul, zero_add]
  ring

end Letters.Pilot
