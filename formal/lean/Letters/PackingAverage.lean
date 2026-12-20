import Letters.PackingLaw
import Letters.MixtureFisher

/-!
# Averaging the denominator in a packing test

For fixed received vector, average over the candidate labels and the
candidate private index. Each function of the denominator has the same
weighted sum with either density. This applies also to the absolute value
of its logarithm, so integrability transfers along with the expectation.
-/

noncomputable section

namespace Letters.Packing

open MeasureTheory Channel Entropy

variable {n : ℕ} (u v : Sender n)

theorem candidate_sum (F : (u.W × u.I) × v.W → ℝ) :
    (∫ d, F d ∂u.joint.dist.prod v.r.dist) =
      ∑ w, u.r.prob w * ∑ i, (u.q w).prob i * ∑ l, v.r.prob l * F ((w,i),l) := by
  rw [integral_prod _ (Integrable.of_finite (f := F)), Law.integral_dist, Fintype.sum_prod_type]
  simp only [Law.integral_dist, Sender.joint, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem own_sum (s : Bool) (F : Law u.I → u.I → ℝ) :
    (∑ w, u.r.prob w * ∑ i, (u.q w).prob i * F (u.selected s w) i) =
      ∑ w, u.r.prob w * ∑ i, (u.selected s w).prob i * F (u.selected s w) i := by
  cases s
  · simp only [Sender.selected, Bool.false_eq_true, ite_false, ← Finset.sum_mul, u.r.total, one_mul]
    simp only [Sender.marginal, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  · rfl

private theorem marginal_pdf (z : v.I → Space n) (y : Space n) :
    (∑ l, v.r.prob l * Entropy.pdf (v.q l) z y) = Entropy.pdf v.marginal z y := by
  simp only [Entropy.pdf, Score.density, Score.component, weight, Sender.marginal,
    Finset.sum_div, Finset.sum_mul, Finset.mul_sum, mul_div_assoc, mul_assoc]
  rw [Finset.sum_comm]

private theorem other_sum (t : Bool) (z : v.I → Space n) (y : Space n)
    (F : Law v.I → ℝ) :
    (∑ l, v.r.prob l * (Entropy.pdf (v.q l) z y * F (v.selected t l))) =
      ∑ l, v.r.prob l * (Entropy.pdf (v.selected t l) z y * F (v.selected t l)) := by
  cases t
  · simp only [Sender.selected, Bool.false_eq_true, ite_false, ← mul_assoc, ← Finset.sum_mul,
      marginal_pdf, v.r.total, one_mul]
  · rfl

private theorem mixture (p : Law u.I) (q : Law v.I) (a : ℝ) (y : Space n) :
    (∑ i, p.prob i * Entropy.pdf q (a • v.X) (y - u.X i)) =
      Entropy.pdf (ShiftLaw.mix p q) (fun ij => u.X ij.1 + a • v.X ij.2) y := by
  have he : (fun ij : u.I × v.I => u.X ij.1 + a • v.X ij.2) =
      ShiftLaw.clouds (a • v.X) u.X 1 := by
    funext ij
    simp only [ShiftLaw.clouds, Pi.smul_apply, one_smul, add_comm]
  rw [he, ← ShiftLaw.avg_eq_pdf]
  simp only [ShiftLaw.avg, ShiftLaw.row, one_smul]

private theorem conditional_sum (p : Law u.I) (t : Bool) (a : ℝ) (y : Space n)
    (F : Law v.I → ℝ) :
    (∑ i, p.prob i * ∑ l, v.r.prob l *
      (Entropy.pdf (v.q l) (a • v.X) (y - u.X i) * F (v.selected t l))) =
      ∑ l, v.r.prob l *
        (Entropy.pdf (ShiftLaw.mix p (v.selected t l)) (fun ij => u.X ij.1 + a • v.X ij.2) y *
          F (v.selected t l)) := by
  simp_rw [other_sum v t (a • v.X) _ F, ← mixture u v]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- All four choices of retained common indices, with no division by
candidate probabilities. Labels and letters of zero mass are permitted. -/
theorem density_balance (a : ℝ) (s t : Bool) (y : Space n) (φ : ℝ → ℝ) :
    (∫ d, numerator u v a (d,y) * φ (denominator u v a s t (d,y))
        ∂u.joint.dist.prod v.r.dist) =
      ∫ d, denominator u v a s t (d,y) * φ (denominator u v a s t (d,y))
        ∂u.joint.dist.prod v.r.dist := by
  let G := fun (p : Law u.I) (q : Law v.I) =>
    Entropy.pdf (ShiftLaw.mix p q) (fun ij => u.X ij.1 + a • v.X ij.2) y
  let F := fun (p : Law u.I) (i : u.I) =>
    ∑ l, v.r.prob l * (Entropy.pdf (v.q l) (a • v.X) (y - u.X i) * φ (G p (v.selected t l)))
  rw [candidate_sum, candidate_sum]
  refine (own_sum u s F).trans ?_
  refine Finset.sum_congr rfl fun w _ => congrArg (u.r.prob w * ·) ?_
  have h := conditional_sum u v (u.selected s w) t a y (fun q => φ (G (u.selected s w) q))
  refine h.trans ?_
  simp only [denominator, G, ← Finset.sum_mul, (u.q w).total, one_mul]

end Letters.Packing
