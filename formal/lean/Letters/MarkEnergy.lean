import Letters.MarkLaw
import Letters.Ensemble
import Letters.Projection
import Mathlib.Probability.Independence.Integration

/-! Average the squared score of the marked list over the independent draws.
The directions need unit norm but can be correlated or even identical. -/
noncomputable section

namespace Letters.Marks
open MeasureTheory ProbabilityTheory Finset Ensemble
open scoped InnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem energy_expand (z : E) (e : ι → E) (a : ι → ℝ) (c : ℝ) :
    ‖-z + c • ∑ i, a i • e i‖^2 =
      ‖z‖^2 + 2 * (c * ∑ i, a i * ⟪-z, e i⟫_ℝ) +
      c^2 * ∑ i, ∑ j, a i * a j * ⟪e i, e j⟫_ℝ := by
  rw [norm_add_sq_real, norm_neg, real_inner_smul_right, inner_sum,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq (∑ i, a i • e i), sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm]

/-- At fixed private vector and list, all mixed terms vanish on averaging. -/
theorem score_energy (x b : ℝ) (e : ι → E) (he : ∀ i, ‖e i‖ = 1) (z : E) :
    (∫ u, ‖-z + (2*x) • ∑ i,
      ((if u i < mark x b ⟪e i, z⟫_ℝ then 1 else 0) - mark x b ⟪e i, z⟫_ℝ) • e i‖^2
      ∂draws ι) =
    ‖z‖^2 + (2*x)^2 * ∑ i, mark x b ⟪e i, z⟫_ℝ * (1 - mark x b ⟪e i, z⟫_ℝ) := by
  classical
  let p (i : ι) := mark x b ⟪e i, z⟫_ℝ
  let f (i : ι) (t : ℝ) := (if t < p i then 1 else 0) - p i
  let A (i : ι) (u : ι → ℝ) := f i (u i)
  have hl (i : ι) : HasLaw (fun u : ι → ℝ => u i) uniform (draws ι) :=
    (measurePreserving_eval (fun _ : ι => uniform) i).hasLaw
  have hi : iIndepFun (fun (i : ι) (u : ι → ℝ) => u i) (draws ι) :=
    (iIndepFun_iff_hasLaw_pi_pi hl).2 HasLaw.id
  have hf (i : ι) : Measurable (f i) :=
    (Measurable.ite measurableSet_Iio measurable_const measurable_const).sub measurable_const
  have hm (i : ι) : Measurable (A i) := (hf i).comp (measurable_pi_apply i)
  have ha (i : ι) : (∫ u, A i u ∂draws ι) = 0 :=
    ((hl i).integral_comp (hf i).aestronglyMeasurable).trans (centered_mark_mean x b _)
  have hb (i : ι) (u : ι → ℝ) : ‖A i u‖ ≤ 1 := by
    have hp : 0 < p i := mark_pos _ _ _
    have hq : p i ≤ 1 := mark_le_one _ _ _
    simp only [A, f, Real.norm_eq_abs, abs_le]
    split <;> constructor <;> linarith
  have ha' (i : ι) : Integrable (A i) (draws ι) :=
    (integrable_const (1:ℝ)).mono' (hm i).aestronglyMeasurable
      (Filter.Eventually.of_forall (hb i))
  let B (i j : ι) (u : ι → ℝ) := A i u * A j u * ⟪e i, e j⟫_ℝ
  have hb' (i j : ι) : Integrable (B i j) (draws ι) := by
    have h : Integrable (fun u => A i u * A j u) (draws ι) := by
      refine (integrable_const (1:ℝ)).mono' ((hm i).mul (hm j)).aestronglyMeasurable ?_
      filter_upwards with u
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hb j u)).trans (hb i u)
    exact h.mul_const _
  have diag (i : ι) : (∫ u, ∑ j, B i j u ∂draws ι) = p i * (1-p i) := by
    rw [integral_finsetSum univ (fun j _ => hb' i j), sum_eq_single i]
    · simp only [B, real_inner_self_eq_norm_sq, he, one_pow, mul_one, ← sq]
      exact ((hl i).integral_comp ((hf i).pow_const 2).aestronglyMeasurable).trans
        (centered_mark_sq x b _)
    · intro j _ hji
      have h : IndepFun (A i) (A j) (draws ι) := (hi.indepFun hji.symm).comp (hf i) (hf j)
      unfold B
      rw [integral_mul_const, h.integral_fun_mul_eq_mul_integral
        (hm i).aestronglyMeasurable (hm j).aestronglyMeasurable, ha, zero_mul, zero_mul]
    · simp
  have hlin : Integrable (fun u => ∑ i, A i u * ⟪-z, e i⟫_ℝ) (draws ι) :=
    integrable_finsetSum univ fun i _ => (ha' i).mul_const ⟪-z, e i⟫_ℝ
  have hrow (i : ι) : Integrable (fun u => ∑ j, B i j u) (draws ι) :=
    integrable_finsetSum univ fun j _ => hb' i j
  have hquad : Integrable (fun u => ∑ i, ∑ j, B i j u) (draws ι) :=
    integrable_finsetSum univ fun i _ => hrow i
  simp_rw [energy_expand]
  change (∫ u, ‖z‖^2 + 2 * (2*x * ∑ i, A i u * ⟪-z, e i⟫_ℝ) +
    (2*x)^2 * ∑ i, ∑ j, B i j u ∂draws ι) = _
  have hlin' := (hlin.const_mul (2*x)).const_mul 2
  have hsum : Integrable (fun u => ‖z‖^2 + 2 * (2*x * ∑ i, A i u * ⟪-z, e i⟫_ℝ))
      (draws ι) := (integrable_const (‖z‖^2)).add hlin'
  rw [integral_add hsum (hquad.const_mul ((2*x)^2)),
    integral_add (integrable_const _) hlin', integral_const_mul, integral_const_mul,
    integral_const_mul, integral_finsetSum univ (fun i _ => (ha' i).mul_const ⟪-z, e i⟫_ℝ),
    integral_finsetSum univ (fun i _ => hrow i)]
  simp only [integral_mul_const, ha, diag]
  simp [p]


/-- Average the increase over the Gaussian score energy. The distribution
of the projections is all that enters after averaging the marks. -/
theorem score_excess [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {x b : ℝ} (hb : 0 ≤ b) (hx : b ≤ 2*x) (e : ι → E) (he : ∀ i, ‖e i‖ = 1) :
    (∫ z, (∫ u, ‖-z + (2*x) • ∑ i,
      ((if u i < mark x b ⟪e i, z⟫_ℝ then 1 else 0) - mark x b ⟪e i, z⟫_ℝ) • e i‖^2
      ∂draws ι) - ‖z‖^2 ∂stdGaussian E) ≤
      (2*x)^2 * Fintype.card ι * Real.exp (-(b^2)/2) := by
  let V (t : ℝ) := mark x b t * (1 - mark x b t)
  have hv : Integrable V (gaussianReal 0 1) := by
    have hm := mark_integrable x b
    refine hm.mono' (hm.aestronglyMeasurable.mul
      (aestronglyMeasurable_const.sub hm.aestronglyMeasurable)) ?_
    filter_upwards with t
    have hp := (mark_pos x b t).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (sub_nonneg.mpr (mark_le_one x b t)))]
    exact mul_le_of_le_one_right hp (sub_le_self _ hp)
  have hl (i : ι) : HasLaw (fun z => ⟪e i, z⟫_ℝ) (gaussianReal 0 1) (stdGaussian E) :=
    Projection.fixed (he i) HasLaw.id
  have hi (i : ι) : Integrable (fun z => V ⟪e i, z⟫_ℝ) (stdGaussian E) :=
    (hl i).integrable_comp hv
  have h (i : ι) : (∫ z, V ⟪e i, z⟫_ℝ ∂stdGaussian E) ≤ Real.exp (-(b^2)/2) :=
    ((hl i).integral_comp hv.aestronglyMeasurable).trans_le (mark_variance hb hx)
  simp_rw [score_energy x b e he, add_sub_cancel_left]
  change (∫ z, (2*x)^2 * ∑ i, V ⟪e i, z⟫_ℝ ∂stdGaussian E) ≤ _
  rw [integral_const_mul, integral_finsetSum univ (fun i _ => hi i), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [sum_const, card_univ, nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => h i)

end Letters.Marks
