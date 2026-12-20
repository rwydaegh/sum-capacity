import Letters.ProjectedShift

/-! The squared score after applying the adjoint of the displacement map.
A random translation decreases this trace for each fixed map. -/
noncomputable section

namespace Letters.ShiftLaw
open MeasureTheory Entropy Finset
open scoped RealInnerProductSpace

variable {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F]

def weighted (L : F →L[ℝ] E) (q : Law κ) (z : κ → E) :=
  ∫ y, pdf q z y * ‖liftScore L q z y‖ ^ 2

theorem weighted_nonneg (L : F →L[ℝ] E) (q : Law κ) (z : κ → E) :
    0 ≤ weighted L q z :=
  integral_nonneg fun _ => mul_nonneg (pdf_pos _ _ _).le (sq_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem lift_bound (L : F →L[ℝ] E) (q : Law κ) (z : κ → E) (y : E) :
    pdf q z y * ‖liftScore L q z y‖^2 ≤ ‖L‖^2 * (pdf q z y * ‖score q z y‖^2) := by
  have h : ‖liftScore L q z y‖ ≤ ‖L‖ * ‖score q z y‖ := by
    simpa only [liftScore, ContinuousLinearMap.adjoint.norm_map] using
      L.adjoint.le_opNorm (score q z y)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (pdf_pos q z y).le).trans_eq (by ring)

theorem integrable_weighted (L : F →L[ℝ] E) (q : Law κ) (z : κ → E) :
    Integrable (fun y => pdf q z y * ‖liftScore L q z y‖^2) := by
  have hm : Continuous (fun x : E => ‖L.adjoint x‖^2) := by fun_prop
  refine ((integrable_fisher q z).const_mul (‖L‖^2)).mono'
    ((integrable_pdf q z).aestronglyMeasurable.mul
      (hm.measurable.comp (measurable_score q z)).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_nonneg (pdf_pos q z y).le (sq_nonneg _))]
  exact lift_bound L q z y

theorem weighted_le (L : F →L[ℝ] E) (q : Law κ) (z : κ → E) :
    weighted L q z ≤ ‖L‖^2 * fisher q z := by
  refine (integral_mono (integrable_weighted L q z)
    ((integrable_fisher q z).const_mul (‖L‖^2)) (lift_bound L q z)).trans_eq ?_
  rw [integral_const_mul]
  rfl


omit [FiniteDimensional ℝ F] in
private theorem mean_energy_le (w : ι → ℝ) (x : ι → F) (d : ℝ) (m : F)
    (hw : ∀ i, 0 ≤ w i) (hd : ∑ i, w i = d) (hm : ∑ i, w i • x i = d • m) :
    d * ‖m‖ ^ 2 ≤ ∑ i, w i * ‖x i‖ ^ 2 := by
  have he : ∑ i, w i * ⟪x i, m⟫ = d * ‖m‖ ^ 2 := by
    simp_rw [← real_inner_smul_left, ← sum_inner, hm, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have h : 0 ≤ ∑ i, w i * ‖x i - m‖ ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  simp_rw [norm_sub_sq_real, mul_add, mul_sub, mul_left_comm (w _) 2, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, ← sum_mul, hd, he] at h
  linarith only [h]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem lift_pointwise (L : F →L[ℝ] E) (p : Law ι) (q : Law κ) (z : κ → E)
    (t : ι → E) (b : ℝ) (y : E) :
    pdf (mix p q) (clouds z t b) y * ‖liftScore L (mix p q) (clouds z t b) y‖^2 ≤
      ∑ i, p.prob i * row q z t b i y * ‖liftScore L q z (y - b • t i)‖^2 := by
  apply mean_energy_le
  · exact fun i => mul_nonneg (p.nonneg i) (pdf_pos _ _ _).le
  · exact congrFun (avg_eq_pdf p q z t b) y
  · have h := congrArg L.adjoint (mixture_score_identity p q z t b y)
    simp only [map_smul, map_sum] at h
    exact h.symm

/-- A finite mixture of independent translations contracts the score
energy measured after any fixed adjoint map. -/
theorem weighted_mixture (L : F →L[ℝ] E) (p : Law ι) (q : Law κ) (z : κ → E)
    (t : ι → E) (b : ℝ) :
    weighted L (mix p q) (clouds z t b) ≤ weighted L q z := by
  let f (y : E) := pdf q z y * ‖liftScore L q z y‖ ^ 2
  have hi (i : ι) : Integrable (fun y => p.prob i * f (y - b • t i)) :=
    ((integrable_weighted L q z).comp_sub_right (b • t i)).const_mul _
  calc
    _ ≤ ∫ y, ∑ i, p.prob i * f (y - b • t i) := by
      apply integral_mono (integrable_weighted _ _ _) (integrable_finsetSum _ fun i _ => hi i)
      intro y
      simpa only [f, row, mul_assoc] using lift_pointwise L p q z t b y
    _ = weighted L q z := by
      rw [integral_finsetSum _ fun i _ => hi i]
      simp_rw [integral_const_mul, integral_sub_right_eq_self f, ← sum_mul, p.total, one_mul]
      rfl

/-- Integrated form at the shifted output, retaining the anisotropic
weight through the whole comparison. -/
theorem lift_weighted (L : F →L[ℝ] E) (p : Law ι) (q : Law κ) (z : κ → E)
    (t : ι → E) (b : ℝ) :
    let H := liftScore L (mix p q) (clouds z t b)
    let r := row q z t b
    Integrable (fun y => avg p r y * ‖H y‖^2) ∧
    (∫ y, avg p r y * ‖H y‖^2) ≤ weighted L q z := by
  dsimp only
  rw [avg_eq_pdf]
  exact ⟨integrable_weighted _ _ _, weighted_mixture L p q z t b⟩

end Letters.ShiftLaw
