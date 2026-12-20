import Letters.ShiftLaw

/-! A finite increment estimate for the entropy of translated Gaussian mixtures. -/

noncomputable section
namespace Letters.ShiftLaw

open MeasureTheory Entropy Finset
open scoped RealInnerProductSpace

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Law ι) (q : Law κ) (z : κ → E) (t : ι → E) (b h : ℝ)

private theorem inc_weight_nonneg (i : ι) : 0 ≤ weight p E i := by
  simpa [atom, Score.component] using atom_nonneg p (fun _ => (0 : E)) i 0

private theorem inc_sum_weight_pos : 0 < ∑ i, weight p E i := by
  simpa [pdf, Score.density, Score.component] using pdf_pos p (fun _ => (0 : E)) 0

private theorem inc_row_eq (i : ι) (y : E) :
    p.prob i * row q z t b i y =
      ∑ j, atom (mix p q) (clouds z t b) (i,j) y := by
  unfold row pdf Score.density
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [atom, Score.component, clouds, weight, mix]
  rw [show y - b • t i - z j = y - (z j + b • t i) by abel]
  ring

private theorem inc_pdf_eq (y : E) :
    pdf (mix p q) (clouds z t b) y = ∑ i, p.prob i * row q z t b i y := by
  change (∑ ij, atom (mix p q) (clouds z t b) ij y) = _
  rw [Fintype.sum_prod_type]
  simp_rw [inc_row_eq]

private def incLoss (y : E) :=
  ∑ i, p.prob i * row q z t b i y * loss (mix p q) (clouds z t b) (y + h • t i)

private def incCost (y : E) := ∑ i, p.prob i * row q z t b i y * ‖t i‖ ^ 2

private theorem inc_pointwise (y : E) :
    incLoss p q z t b h y ≤
      pdf (mix p q) (clouds z t b) y * loss (mix p q) (clouds z t b) y +
      h * dot p (row q z t b) t (score (mix p q) (clouds z t b)) y +
      h ^ 2 / 2 * incCost p q z t b y := by
  rw [inc_pdf_eq]
  unfold incLoss dot incCost
  simp only [sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hu := Score.negLog_add_le (v := 1) (clouds z t b) y
    (inc_weight_nonneg (E := E) (mix p q)) (inc_sum_weight_pos (E := E) (mix p q)) (h • t i)
  rw [mul_one, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hu
  have hw : 0 ≤ p.prob i * row q z t b i y :=
    mul_nonneg (p.nonneg i) (pdf_pos q z _).le
  unfold score loss pdf
  linarith only [mul_le_mul_of_nonneg_left hu hw]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem inc_integrable_row_loss (i : ι) :
    Integrable (fun y => p.prob i * row q z t (b+h) i y * loss (mix p q) (clouds z t b) y) := by
  simp_rw [inc_row_eq, sum_mul]
  exact integrable_finsetSum _ (fun j _ =>
    integrable_atom_loss (mix p q) (clouds z t (b+h)) (clouds z t b) (i,j))

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem inc_row_shift (i : ι) (y : E) :
    row q z t b i y = row q z t (b+h) i (y + h • t i) := by
  unfold row
  rw [add_smul, add_sub_add_right_eq_sub]

private theorem inc_integrable_loss : Integrable (incLoss p q z t b h) := by
  unfold incLoss
  apply integrable_finsetSum
  intro i _
  simp_rw [inc_row_shift q z t b h]
  exact (inc_integrable_row_loss p q z t b h i).comp_add_right (h • t i)

private theorem inc_integral_loss :
    (∫ y, incLoss p q z t b h y) =
      cross (mix p q) (clouds z t (b+h)) (clouds z t b) := by
  unfold incLoss cross
  simp_rw [inc_pdf_eq, sum_mul, inc_row_shift q z t b h]
  rw [integral_finsetSum _ (fun i _ =>
    (inc_integrable_row_loss p q z t b h i).comp_add_right (h • t i)),
    integral_finsetSum _ (fun i _ => inc_integrable_row_loss p q z t b h i)]
  apply sum_congr rfl
  intro i _
  exact integral_add_right_eq_self (fun y =>
    p.prob i * row q z t (b+h) i y * loss (mix p q) (clouds z t b) y) (h • t i)

private theorem inc_integrable_cost : Integrable (incCost p q z t b) :=
  integrable_finsetSum _ (fun i _ =>
    (((integrable_pdf q z).comp_sub_right (b • t i)).const_mul (p.prob i)).mul_const (‖t i‖ ^ 2))

private theorem inc_integral_cost :
    (∫ y, incCost p q z t b y) = ∑ i, p.prob i * ‖t i‖ ^ 2 := by
  unfold incCost row
  rw [integral_finsetSum _ (fun i _ =>
    (((integrable_pdf q z).comp_sub_right (b • t i)).const_mul (p.prob i)).mul_const (‖t i‖ ^ 2))]
  simp_rw [integral_mul_const, integral_const_mul, integral_sub_right_eq_self (pdf q z),
    integral_pdf, mul_one]

/-- The upper estimates at steps 1 and -1 trap the score term between two
integrable functions. -/
theorem integrable_increment_dot :
    Integrable (dot p (row q z t b) t (score (mix p q) (clouds z t b))) := by
  have hc : Continuous (score (mix p q) (clouds z t b)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (Score.negScore_hasFDerivAt (v := 1) (clouds z t b) y
        (inc_weight_nonneg (E := E) (mix p q)) (inc_sum_weight_pos (E := E) (mix p q))).continuousAt
  have hd : Continuous (dot p (row q z t b) t (score (mix p q) (clouds z t b))) := by
    unfold dot row pdf Score.density Score.component
    fun_prop
  have hf := (integrable_pdf_loss (mix p q) (clouds z t b) (clouds z t b)).add
    ((inc_integrable_cost p q z t b).const_mul (1/2))
  refine integrable_of_le_of_le hd.aestronglyMeasurable ?_ ?_
    ((inc_integrable_loss p q z t b 1).sub hf)
    (hf.sub (inc_integrable_loss p q z t b (-1)))
  · filter_upwards with y
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith only [inc_pointwise p q z t b 1 y]
  · filter_upwards with y
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith only [inc_pointwise p q z t b (-1) y]

/-- The displacement may have either sign. The linear term uses the score
of the original mixture. -/
theorem info_increment_le :
    info p q z t (b+h) ≤ info p q z t b +
      h * (∫ y, dot p (row q z t b) t (score (mix p q) (clouds z t b)) y) +
      h ^ 2 * (∑ i, p.prob i * ‖t i‖ ^ 2) / 2 := by
  have hx := integrable_pdf_loss (mix p q) (clouds z t b) (clouds z t b)
  have hy := (integrable_increment_dot p q z t b).const_mul h
  have hz := (inc_integrable_cost p q z t b).const_mul (h ^ 2 / 2)
  have hu := integral_mono (inc_integrable_loss p q z t b h)
    ((hx.add hy).add hz) (inc_pointwise p q z t b h)
  rw [inc_integral_loss, integral_add' (hx.add hy) hz, integral_add' hx hy,
    integral_const_mul, integral_const_mul, inc_integral_cost] at hu
  have he := (entropy_le_cross (mix p q) (clouds z t (b+h)) (clouds z t b)).trans hu
  unfold info entropy
  unfold entropy at he
  linarith only [he]

theorem info_at_zero : info p q z t 0 = 0 := by
  have he : pdf (mix p q) (clouds z t 0) = pdf q z := by
    ext y
    rw [inc_pdf_eq]
    simp [row, ← sum_mul, p.total]
  unfold info entropy loss
  rw [he, sub_self]

/-- Centering makes the score term vanish pointwise at zero displacement. -/
theorem info_quadratic_le (ht : ∑ i, p.prob i • t i = 0) :
    info p q z t b ≤ b ^ 2 * (∑ i, p.prob i * ‖t i‖ ^ 2) / 2 := by
  have hd (H : E → E) (y : E) : dot p (row q z t 0) t H y = 0 := by
    unfold dot row
    simp only [zero_smul, sub_zero, mul_right_comm (p.prob _) (pdf q z y), ← sum_mul,
      ← real_inner_smul_right, ← inner_sum, ht, inner_zero_right, zero_mul]
  simpa only [zero_add, info_at_zero, hd, integral_zero, mul_zero] using
    info_increment_le p q z t 0 b

end Letters.ShiftLaw
