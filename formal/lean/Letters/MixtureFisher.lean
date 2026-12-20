import Letters.ShiftLaw

/-! Fisher information under a finite random translation of a Gaussian mixture. -/

noncomputable section
namespace Letters.ShiftLaw

open MeasureTheory Entropy Finset
open scoped RealInnerProductSpace

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Jensen's inequality for the squared norm, with the density left in the weights. -/
private theorem weighted_score_sq_le (w : ι → ℝ) (x : ι → E) (d : ℝ) (m : E)
    (hw : ∀ i, 0 ≤ w i) (hd : ∑ i, w i = d) (hm : ∑ i, w i • x i = d • m) :
    d * ‖m‖ ^ 2 ≤ ∑ i, w i * ‖x i‖ ^ 2 := by
  have he : ∑ i, w i * ⟪x i, m⟫ = d * ‖m‖ ^ 2 := by
    simp_rw [← real_inner_smul_left, ← sum_inner, hm, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have hi (i : ι) : 2 * (w i * ⟪x i, m⟫) ≤ w i * ‖x i‖ ^ 2 + w i * ‖m‖ ^ 2 := by
    have hu := mul_nonneg (hw i) (sq_nonneg ‖x i - m‖)
    rw [norm_sub_sq_real] at hu
    linarith only [hu]
  have h := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [← mul_sum, he, sum_add_distrib, ← sum_mul, hd] at h
  linarith

private theorem score_smul_atoms (q : Law κ) (z : κ → E) (y : E) :
    pdf q z y • score q z y = ∑ j, atom q z j y • (y - z j) := by
  unfold score Score.negScore
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  change pdf q z y • ((atom q z j y / pdf q z y) • ((1 : ℝ)⁻¹ • (y - z j))) = _
  rw [inv_one, one_smul, smul_smul, mul_div_cancel₀ _ (pdf_pos q z y).ne']

private theorem clouds_atom (p : Law ι) (q : Law κ) (z : κ → E) (t : ι → E)
    (b : ℝ) (i : ι) (j : κ) (y : E) :
    atom (mix p q) (clouds z t b) (i,j) y = p.prob i * atom q z j (y - b • t i) := by
  simp only [atom, Score.component, weight, mix, clouds,
    show y - (z j + b • t i) = y - b • t i - z j by abel,
    mul_div_assoc, mul_assoc]

theorem avg_eq_pdf (p : Law ι) (q : Law κ) (z : κ → E) (t : ι → E) (b : ℝ) :
    avg p (row q z t b) = pdf (mix p q) (clouds z t b) := by
  funext y
  change (∑ i, p.prob i * ∑ j, atom q z j (y - b • t i)) =
    ∑ ij, atom (mix p q) (clouds z t b) ij y
  rw [Fintype.sum_prod_type]
  simp_rw [clouds_atom, mul_sum]

/-- Multiplication by the density cancels the denominator of the posterior mean. -/
theorem mixture_score_identity (p : Law ι) (q : Law κ) (z : κ → E) (t : ι → E)
    (b : ℝ) (y : E) :
    pdf (mix p q) (clouds z t b) y • score (mix p q) (clouds z t b) y =
      ∑ i, (p.prob i * row q z t b i y) • score q z (y - b • t i) := by
  rw [score_smul_atoms, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [row, mul_smul, score_smul_atoms, Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  rw [clouds_atom, mul_smul, clouds, show y - (z j + b • t i) = y - b • t i - z j by abel]

theorem measurable_score [MeasurableSpace E] [BorelSpace E]
    (q : Law κ) (z : κ → E) : Measurable (score q z) := by
  have ha (j : κ) : Continuous (atom q z j) := by
    unfold atom Score.component
    fun_prop
  have hp : Continuous (pdf q z) := continuous_finsetSum _ fun j _ => ha j
  apply Continuous.measurable
  unfold score Score.negScore
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((ha j).div hp (fun y => (pdf_pos q z y).ne')).smul
    (continuous_const.smul (continuous_id.sub continuous_const))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_fisher (q : Law κ) (z : κ → E) :
    Integrable (fun y => pdf q z y * ‖score q z y‖ ^ 2) := by
  have hi : Integrable (fun y => ∑ j, atom q z j y * ‖y - z j‖ ^ 2) :=
    integrable_finsetSum _ fun j _ => integrable_atom_second q z j
  refine hi.mono' ((integrable_pdf q z).aestronglyMeasurable.mul
    ((measurable_score q z).norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_nonneg (pdf_pos q z y).le (sq_nonneg _))]
  exact weighted_score_sq_le (fun j => atom q z j y) (fun j => y - z j) _ _
    (fun j => atom_nonneg q z j y) rfl (score_smul_atoms q z y).symm

/-- Independent finite translations cannot increase the Fisher trace. -/
theorem fisher_mixture (p : Law ι) (q : Law κ) (z : κ → E) (t : ι → E) (b : ℝ) :
    fisher (mix p q) (clouds z t b) ≤ fisher q z := by
  let f (y : E) := pdf q z y * ‖score q z y‖ ^ 2
  have hi (i : ι) : Integrable (fun y => p.prob i * f (y - b • t i)) :=
    ((integrable_fisher q z).comp_sub_right (b • t i)).const_mul _
  calc
    _ ≤ ∫ y, ∑ i, p.prob i * f (y - b • t i) := by
      apply integral_mono (integrable_fisher _ _) (integrable_finsetSum _ fun i _ => hi i)
      intro y
      have hd : ∑ i, p.prob i * row q z t b i y = pdf (mix p q) (clouds z t b) y :=
        congrFun (avg_eq_pdf p q z t b) y
      simpa only [f, row, mul_assoc] using
        weighted_score_sq_le (fun i => p.prob i * row q z t b i y)
          (fun i => score q z (y - b • t i)) _ _
          (fun i => mul_nonneg (p.nonneg i) (pdf_pos q z _).le) hd
          (mixture_score_identity p q z t b y).symm
    _ = fisher q z := by
      rw [integral_finsetSum _ fun i _ => hi i]
      simp_rw [integral_const_mul, integral_sub_right_eq_self f, ← sum_mul, p.total, one_mul]
      rfl

end Letters.ShiftLaw
