import Letters.MehlerResidual
import Letters.SenderRegression
import Mathlib.Probability.Moments.Variance

/-!
# Correlation of the two receiver scores

Each sender has a finite label and input. Integrating out these private
draws leaves a function of its Gaussian noise. The first moment operator
of this function is the Fisher matrix of the original score.
-/

noncomputable section
namespace Letters.Sender

open MeasureTheory ProbabilityTheory InnerProductSpace Channel Mehler
open scoped RealInnerProductSpace

variable {n : ℕ} (u : Sender n) {t : ℝ}

local notation "γ" => stdGaussian (Space n)
local notation "γ₂" => Measure.prod (stdGaussian (Space n)) (stdGaussian (Space n))

/-- The score second moment operator at noise variance `t`. -/
def matrix (t : ℝ) : Space n →L[ℝ] Space n :=
  ∫ p, rankOne ℝ (u.f t p.1 p.2) (u.f t p.1 p.2) ∂u.law

private theorem score_outer_integrable (ht : 0 < t) :
    Integrable (fun p => rankOne ℝ (u.f t p.1 p.2) (u.f t p.1 p.2)) u.law := by
  have hr : Continuous (fun z : Space n =>
      (rankOne ℝ z : Space n →L[ℝ] (Space n →L[ℝ] Space n))) :=
    (rankOne ℝ).continuous
  have hc : Continuous (fun z : Space n => rankOne ℝ z z) := hr.clm_apply continuous_id
  have hf := u.memLp_f ht
  refine hf.norm.integrable_sq.mono' (hc.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
  exact ae_of_all _ fun p => by simp only [norm_rankOne, sq, le_refl]

theorem matrix_inner (ht : 0 < t) (v w : Space n) :
    ⟪v, u.matrix t w⟫ = ∫ p, ⟪v, u.f t p.1 p.2⟫ * ⟪w, u.f t p.1 p.2⟫ ∂u.law := by
  have hi := u.score_outer_integrable ht
  have hj : Integrable (fun p => rankOne ℝ (u.f t p.1 p.2) (u.f t p.1 p.2) w) u.law :=
    (ContinuousLinearMap.apply ℝ (Space n) w).integrable_comp hi
  rw [matrix, ContinuousLinearMap.integral_apply hi, ← integral_inner hj]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [inner_right_rankOne_apply, real_inner_comm w]

theorem matrix_projected (ht : 0 < t) (v : Space n) :
    ⟪v, u.matrix t v⟫ = u.projected t v := by
  simp only [u.matrix_inner ht, projected, sq]

theorem matrix_symmetric (ht : 0 < t) :
    (u.matrix t).IsSymmetric := by
  intro v w
  change ⟪u.matrix t v, w⟫ = ⟪v, u.matrix t w⟫
  rw [real_inner_comm w, u.matrix_inner ht, u.matrix_inner ht]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem matrix_positive (ht : 0 < t) :
    (u.matrix t).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨u.matrix_symmetric ht, fun v => ?_⟩
  rw [real_inner_comm, u.matrix_projected ht]
  exact integral_nonneg (fun _ => sq_nonneg _)

theorem matrix_trace (ht : 0 < t) :
    tr (u.matrix t) = ∫ p, ‖u.f t p.1 p.2‖ ^ 2 ∂u.law := by
  let b := stdOrthonormalBasis ℝ (Space n)
  rw [tr, LinearMap.trace_eq_sum_inner _ b]
  change (∑ i, ⟪b i, u.matrix t (b i)⟫) = _
  simp_rw [u.matrix_projected ht, projected]
  rw [← integral_finsetSum _ (fun i _ => ((u.memLp_f ht).const_inner (𝕜 := ℝ) (b i)).integrable_sq)]
  exact integral_congr_ae (ae_of_all _ fun p => b.sum_sq_inner_right _)

private theorem conditional_sq (t : ℝ) (z : Space n) :
    ‖u.conditional t z‖ ^ 2 ≤ ∫ i, ‖u.f t i z‖ ^ 2 ∂u.joint.dist := by
  let X (i : u.W × u.I) := ‖u.f t i z‖
  have hx : MemLp X 2 u.joint.dist :=
    (memLp_two_iff_integrable_sq (Integrable.of_finite (f := X)).aestronglyMeasurable).mpr
      Integrable.of_finite
  have hv := variance_nonneg X u.joint.dist
  rw [variance_eq_sub hx] at hv
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
    (sub_nonneg.mp hv)

private theorem conditional_bound (ht : 0 < t) :
    MemLp (u.conditional t) 2 γ ∧ (∫ z, ‖u.conditional t z‖ ^ 2 ∂γ) ≤ tr (u.matrix t) := by
  have hm : AEStronglyMeasurable (u.conditional t) γ :=
    (u.memLp_f ht).aestronglyMeasurable.prod_swap.integral_prod_right'
  have hi : Integrable (fun p => ‖u.f t p.1 p.2‖ ^ 2) (u.joint.dist.prod γ) :=
    (u.memLp_f ht).norm.integrable_sq
  have hj : Integrable (fun z => ‖u.conditional t z‖ ^ 2) γ :=
    hi.integral_prod_right.mono' (hm.norm.pow 2) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact u.conditional_sq t z)
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hj, ?_⟩
  rw [u.matrix_trace ht, law, integral_prod_symm _ hi]
  exact integral_mono hj hi.integral_prod_right (u.conditional_sq t)

private theorem conditional_first (ht : 0 < t)
    (v w : Space n) :
    (∫ z, ⟪v, u.conditional t z⟫ * ⟪z, w⟫ ∂γ) =
      ∫ p, ⟪v, u.f t p.1 p.2⟫ * ⟪p.2, w⟫ ∂u.law := by
  have hz : MemLp (fun p => ⟪p.2, w⟫) 2 (u.joint.dist.prod γ) :=
    (IsGaussian.memLp_two_id.inner_const w).comp_snd u.joint.dist
  have hi : Integrable (fun p => ⟪v, u.f t p.1 p.2⟫ * ⟪p.2, w⟫) (u.joint.dist.prod γ) :=
    ((u.memLp_f ht).const_inner v).integrable_mul hz
  rw [law, integral_prod_symm _ hi]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [conditional, integral_mul_const, integral_inner Integrable.of_finite]

/-- At unit variance, the linear projection of the averaged score is
the score second moment operator applied to the noise. -/
theorem score_data : ScoreData (u.conditional 1) (u.matrix 1) := by
  obtain ⟨hm, he⟩ := u.conditional_bound one_pos
  refine ⟨hm, ?_, u.matrix_symmetric one_pos, ?_, he⟩
  · have hi : Integrable (fun p => u.f 1 p.1 p.2) (u.joint.dist.prod γ) :=
      (u.memLp_f one_pos).integrable (by simp)
    exact (integral_prod_symm _ hi).symm.trans (u.integral_f one_pos)
  · intro v w
    rw [u.conditional_first one_pos, u.f_inner_noise, u.matrix_inner one_pos]

variable (v : Sender n) {ρ : ℝ}

/-- Once the two Gaussian noises are fixed, the two senders average
independently over their own label and letter. -/
theorem conditional_pair (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    (∫ p, ⟪u.f 1 p.1.1 p.2.1, v.f 1 p.1.2 (ρ • p.2.1 + Real.sqrt (1 - ρ ^ 2) • p.2.2)⟫
      ∂(u.joint.dist.prod v.joint.dist).prod γ₂) =
      ∫ p, ⟪u.conditional 1 p.1, v.conditional 1 (ρ • p.1 + Real.sqrt (1 - ρ ^ 2) • p.2)⟫
        ∂γ₂ := by
  let μ := (u.joint.dist.prod v.joint.dist).prod γ₂
  let Y (z : Space n × Space n) := ρ • z.1 + Real.sqrt (1 - ρ ^ 2) • z.2
  have hf : MeasurePreserving (fun p => (p.1.1, p.2.1)) μ u.law :=
    measurePreserving_fst.prod measurePreserving_fst
  have hg : MeasurePreserving (fun p => (p.1.2, Y p.2)) μ v.law :=
    measurePreserving_snd.prod (Chaos.mix_stdGaussian hρ hρ1)
  have hu' := (u.memLp_f one_pos).comp_measurePreserving hf
  have hv' := (v.memLp_f one_pos).comp_measurePreserving hg
  have hi : Integrable (fun p => ⟪u.f 1 p.1.1 p.2.1, v.f 1 p.1.2 (Y p.2)⟫) μ :=
    (hu'.norm.integrable_mul hv'.norm).mono'
      (hu'.aestronglyMeasurable.inner hv'.aestronglyMeasurable)
      (ae_of_all _ fun _ => norm_inner_le_norm _ _)
  refine (integral_prod_symm _ hi).trans ?_
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hb := integral_prod_bilin (μ := u.joint.dist) (ν := v.joint.dist)
    (innerSL ℝ (E := Space n))
    (Integrable.of_finite (f := fun i => u.f 1 i z.1))
    (Integrable.of_finite (f := fun j => v.f 1 j (Y z)))
  exact hb

/-- Lower bound for the actual score pairing at the two receivers. As
with `matrix_trace`, all three terms are in units per vector. -/
theorem score_correlation (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ρ * tr (u.matrix 1 * v.matrix 1) -
      ρ ^ 2 * Real.sqrt ((tr (u.matrix 1) - tr (u.matrix 1 * u.matrix 1)) *
        (tr (v.matrix 1) - tr (v.matrix 1 * v.matrix 1))) ≤
      ∫ p, ⟪u.f 1 p.1.1 p.2.1, v.f 1 p.1.2 (ρ • p.2.1 + Real.sqrt (1 - ρ ^ 2) • p.2.2)⟫
        ∂(u.joint.dist.prod v.joint.dist).prod γ₂ := by
  rw [u.conditional_pair v hρ hρ1]
  exact Mehler.score_correlation u.score_data v.score_data hρ hρ1

end Letters.Sender
