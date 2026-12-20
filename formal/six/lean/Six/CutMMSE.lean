import Six.Basic
import Letters.GaussianBlock
import Letters.InformationDerivative

/-! The projected posterior mean has no larger mean square error than
the projected noisy observation. The latter error has variance one. -/

noncomputable section
namespace Six.CutMMSE

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {n : ℕ}
    (p : Law ι) (z : ι → Space n) (v : Space n)

private theorem projected_second :
    (∫ x, ⟪v, x⟫ ^ 2 ∂stdGaussian (Space n)) = ‖v‖ ^ 2 := by
  have h := congrArg (fun F : Space n →L[ℝ] Space n →L[ℝ] ℝ => F v v)
    (covarianceBilin_stdGaussian (E := Space n))
  change covarianceBilin (stdGaussian (Space n)) v v = innerSL ℝ v v at h
  rw [covarianceBilin_apply IsGaussian.memLp_two_id, innerSL_apply_apply,
    real_inner_self_eq_norm_sq] at h
  simpa only [id_eq, integral_id_stdGaussian, sub_zero, sq] using h

private theorem noise_term (hv : ‖v‖ = 1) (i : ι) :
    Integrable (fun y => atom p z i y * ⟪v, y - z i⟫ ^ 2) ∧
      (∫ y, atom p z i y * ⟪v, y - z i⟫ ^ 2) = p.prob i := by
  constructor
  · have hm : Continuous (fun y => atom p z i y * ⟪v, y - z i⟫ ^ 2) := by
      unfold atom Score.component
      fun_prop
    refine (integrable_atom_second p z i).mono' hm.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (atom_nonneg _ _ _ _) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (atom_nonneg _ _ _ _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans_eq
      (by rw [hv, one_mul])) 2
  · simp_rw [GaussianBlock.atom_eq, mul_assoc]
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun x => GaussianList.pdf 1 x * ⟪v, x⟫ ^ 2) (z i),
      ← GaussianList.integral_gaussian one_pos (fun x => ⟪v, x⟫ ^ 2),
      GaussianList.gaussian_one, projected_second, hv, one_pow, mul_one]

private theorem posterior_le (y : Space n) :
    Entropy.pdf p z y * (∑ i, post p z y i * ⟪v, z i - mean p z y z⟫ ^ 2) ≤
      ∑ i, atom p z i y * ⟪v, y - z i⟫ ^ 2 := by
  let c := ⟪v, y - mean p z y z⟫
  let a := fun i => ⟪v, z i - mean p z y z⟫
  have hz : (∑ i, post p z y i * a i) = 0 := by
    simp only [a, inner_sub_right, mul_sub, sum_sub_distrib, ← sum_mul,
      post_sum, one_mul, mean, inner_sum, real_inner_smul_right, sub_self]
  have he (i : ι) : ⟪v, y - z i⟫ = c - a i := by
    simp only [c, a, inner_sub_right, sub_sub_sub_cancel_right]
  have hl : (∑ i, post p z y i * a i ^ 2) ≤ ∑ i, post p z y i * (c - a i) ^ 2 := by
    calc
      _ = ∑ i, (post p z y i * a i ^ 2 - 2 * c * (post p z y i * a i)) := by
        rw [sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero]
      _ ≤ _ := sum_le_sum fun i _ => by
        linarith only [mul_nonneg (post_nonneg p z y i) (sq_nonneg c)]
  have hh := mul_le_mul_of_nonneg_left hl (pdf_pos p z y).le
  simp only [mul_sum, ← mul_assoc, pdf_post] at hh
  simp only [he, mul_sum, ← mul_assoc, pdf_post]
  exact hh

theorem bound (hv : ‖v‖ = 1) :
    (∫ y, Entropy.pdf p z y * ∑ i, post p z y i * ⟪v, z i - mean p z y z⟫ ^ 2) ≤ 1 := by
  have hi (i : ι) := (noise_term p z v hv i).1
  refine (integral_mono_of_nonneg ?_ (integrable_finsetSum _ fun i _ => hi i)
    (ae_of_all _ (posterior_le p z v))).trans_eq ?_
  · exact ae_of_all _ fun y => mul_nonneg (pdf_pos _ _ _).le
      (sum_nonneg fun i _ => mul_nonneg (post_nonneg _ _ _ _) (sq_nonneg _))
  · rw [integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [fun i => (noise_term p z v hv i).2, p.total]

end Six.CutMMSE
