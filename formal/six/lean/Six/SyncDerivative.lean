import Six.HeatScore

/-! Continuity of the entropy derivative with moving centers and velocities. -/

noncomputable section

namespace Six.Sync

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative Letters.ShiftLaw
open MeasureTheory ProbabilityTheory Filter Finset
open scoped RealInnerProductSpace Topology

variable {ι : Type} [Fintype ι] {n : ℕ} (p : Law ι)

/-- Evaluate the same derivative on an affine path in the two coordinate systems. -/
private theorem velocity_eq (x h : ι → Space n) :
    (∫ y, pdf p x y * ∑ i, post p x y i * ⟪x i - mean p x y x, h i⟫) =
      ∑ i, p.prob i * ∫ z, ⟪score p x (x i + z), h i⟫ ∂stdGaussian (Space n) := by
  have hx : HasDerivAt (fun s : ℝ => s • h + x) h 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const h).add_const x
  simpa only [zero_smul, zero_add, sub_zero] using
    (entropy_derivative p hx (fun _ => 0)).2.unique (Heat.entropy_path p hx)

private theorem score_bound (x : ι → Space n) (i : ι) (z : Space n) :
    ‖score p x (x i + z)‖ ≤ 2 * ‖x‖ + ‖z‖ := by
  have hm : ‖mean p x (x i + z) x‖ ≤ ‖x‖ := by
    unfold mean
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j, post p x (x i + z) j * ‖x‖ := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (post_nonneg _ _ _ _)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (post_nonneg _ _ _ _)
      _ = _ := by rw [← sum_mul, post_sum, one_mul]
  rw [score_eq]
  exact (norm_sub_le _ _).trans (by linarith [norm_add_le (x i) z, norm_le_pi_norm x i])

variable {U V : ℝ → ι → Space n} {S : Set ℝ}

private theorem score_cont (hu : ContinuousOn U S) (i : ι) (z : Space n) :
    ContinuousOn (fun t => score p (U t) (U t i + z)) S := by
  have hU (j : ι) : ContinuousOn (fun t => U t j) S :=
    (continuous_apply j).comp_continuousOn hu
  have hA (j : ι) : ContinuousOn (fun t => atom p (U t) j (U t i + z)) S := by
    unfold atom Score.component
    fun_prop
  have hpdf : ContinuousOn (fun t => pdf p (U t) (U t i + z)) S :=
    continuousOn_finsetSum _ fun j _ => hA j
  have hpost (j : ι) : ContinuousOn (fun t => post p (U t) (U t i + z) j) S :=
    (hA j).div hpdf (fun _ _ => (pdf_pos _ _ _).ne')
  simp_rw [score_eq, mean]
  exact ((hU i).add continuousOn_const).sub
    (continuousOn_finsetSum _ fun j _ => (hpost j).smul (hU j))

/-- The center derivative is continuous on any set on which both the
centers and their prescribed velocities vary continuously. -/
theorem velocity_cont (hu : ContinuousOn U S) (hv : ContinuousOn V S) :
    ContinuousOn (fun t => ∫ y, pdf p (U t) y * ∑ i, post p (U t) y i *
      ⟪U t i - mean p (U t) y (U t), V t i⟫) S := by
  simp_rw [velocity_eq]
  refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
  intro a ha
  have hi : Integrable (fun z : Space n => ‖z‖) (stdGaussian (Space n)) :=
    IsGaussian.integrable_id.norm
  have hb := ((integrable_const (2 * (‖U a‖ + 1))).fun_add hi).mul_const (‖V a‖ + 1)
  refine continuousWithinAt_of_dominated
    (F := fun t z => ⟪score p (U t) (U t i + z), V t i⟫)
    (Eventually.of_forall fun t =>
      (Heat.pair_int (Heat.S_lp p (U t) i) (memLp_const (V t i))).aestronglyMeasurable) ?_ hb ?_
  · filter_upwards [(hu a ha).norm.eventually (gt_mem_nhds (show ‖U a‖ < ‖U a‖ + 1 by linarith)),
      (hv a ha).norm.eventually (gt_mem_nhds (show ‖V a‖ < ‖V a‖ + 1 by linarith))] with t ht ht'
    refine ae_of_all _ fun z => (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul ((score_bound p (U t) i z).trans (by linarith))
      ((norm_le_pi_norm (V t) i).trans ht'.le) (norm_nonneg _) (by positivity)
  · refine ae_of_all _ fun z => ?_
    have hV : ContinuousOn (fun t => V t i) S := (continuous_apply i).comp_continuousOn hv
    exact ((score_cont p hu i z).inner hV) a ha

end Six.Sync
