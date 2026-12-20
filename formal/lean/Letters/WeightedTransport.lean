import Letters.WeightedMixture
import Letters.ProjectedShift

/-!
# Translation along the image of a linear map

Keep the direction of translation inside the score pairing until applying
the adjoint. This charges only the Fisher information in the directions
used by the map. The map can be singular.
-/

noncomputable section
namespace Letters.ShiftLaw

open MeasureTheory Entropy
open scoped RealInnerProductSpace

private theorem path_sq_le {f g h : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (hh : Continuous h) (hle : ∀ t, g t ^ 2 ≤ h t) :
    (f 1 - f 0) ^ 2 ≤ ∫ t in Set.Ioc (0 : ℝ) 1, h t := by
  let : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hg.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  rw [← he]
  have hi := (hg.pow 2).integrableOn_Ioc (μ := volume) (a := 0) (b := 1)
  refine le_trans ?_ (integral_mono hi (hh.integrableOn_Ioc) hle)
  exact (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le
    (continuous_id.pow 2).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hg.integrableOn_Ioc hi

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : Law κ) (z : κ → E)

private theorem path_weights :
    (∀ i, 0 ≤ weight q E i) ∧ 0 < ∑ i, weight q E i := by
  constructor
  · intro i
    simpa [atom, Score.component] using atom_nonneg q (fun _ => (0 : E)) i 0
  · simpa [Entropy.pdf, Score.density, Score.component] using pdf_pos q (fun _ => (0 : E)) 0

private theorem path_continuous : Continuous (pdf q z) := by
  unfold Entropy.pdf Score.density Score.component
  fun_prop

private theorem path_score_continuous : Continuous (score q z) := by
  obtain ⟨hw, hm⟩ := path_weights (E := E) q
  exact continuous_iff_continuousAt.mpr fun y =>
    (Score.negScore_hasFDerivAt (v := 1) z y hw hm).continuousAt

private theorem path_deriv (y v d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sqrt (pdf q z (y - (v + s • d))))
      (Real.sqrt (pdf q z (y - (v + t • d))) * (⟪score q z (y - (v + t • d)), d⟫ / 2)) t := by
  obtain ⟨hw, hm⟩ := path_weights (E := E) q
  have hp : HasDerivAt (fun s : ℝ => y - (v + s • d)) (-d) t := by
    simpa using (((hasDerivAt_id' t).smul_const d).const_add v).const_sub y
  have hd : HasDerivAt (fun s : ℝ => -Real.log (pdf q z (y - (v + s • d))))
      ⟪score q z (y - (v + t • d)), -d⟫ t :=
    (Score.negLog_hasFDerivAt (v := 1) z _ hw hm).comp_hasDerivAt t hp
  have he := (hd.neg.div_const 2).exp
  simp only [Pi.neg_apply, neg_neg, Real.exp_half, Real.exp_log (pdf_pos q z _), inner_neg_right] at he
  exact he

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Integrating a density along a segment of translates preserves its mass. -/
private theorem path_integral (w : E → ℝ) (hw : Continuous w) (hi : Integrable w)
    (v d : E) :
    Integrable (fun y => ∫ t in Set.Ioc (0 : ℝ) 1, w (y - (v + t • d))) ∧
    (∫ y, ∫ t in Set.Ioc (0 : ℝ) 1, w (y - (v + t • d))) = ∫ y, w y := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let W := fun (t : ℝ) (y : E) => w (y - (v + t • d))
  have hc : Continuous (Function.uncurry W) :=
    hw.comp (show Continuous (fun p : ℝ × E => p.2 - (v + p.1 • d)) by fun_prop)
  have hW : Integrable (Function.uncurry W) (μ.prod volume) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun t => hi.comp_sub_right (v + t • d)
    · have hnorm (t : ℝ) : (∫ y, ‖W t y‖) = ∫ y, ‖w y‖ :=
        integral_sub_right_eq_self (fun y => ‖w y‖) (v + t • d)
      change Integrable (fun t => ∫ y, ‖W t y‖) μ
      simp_rw [hnorm]
      exact integrable_const _
  refine ⟨hW.integral_prod_right, ?_⟩
  change (∫ y, ∫ t, W t y ∂μ) = _
  rw [← integral_integral_swap hW]
  have he (t : ℝ) : (∫ y, W t y) = ∫ y, w y := integral_sub_right_eq_self w (v + t • d)
  simp_rw [he]
  rw [integral_const, probReal_univ, one_smul]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem directional_sq (L : F →L[ℝ] E) (x : E) (d : F) :
    (Real.sqrt (pdf q z x) * (⟪score q z x, L d⟫ / 2)) ^ 2 ≤
      ‖d‖ ^ 2 / 4 * (pdf q z x * ‖liftScore L q z x‖ ^ 2) := by
  have he : ⟪liftScore L q z x, d⟫ = ⟪score q z x, L d⟫ :=
    ContinuousLinearMap.adjoint_inner_left L _ _
  have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (liftScore L q z x) d) 2
  rw [sq_abs, he, mul_pow] at hs
  rw [mul_pow, Real.sq_sqrt (pdf_pos q z x).le, div_pow]
  linarith only [mul_le_mul_of_nonneg_left hs (pdf_pos q z x).le]

/-- Along a displacement `L d`, the Hellinger bound uses the second moment
of the score after applying the adjoint of `L`. -/
theorem weighted_hellinger (L : F →L[ℝ] E) (u v : E) (d : F) (hd : L d = u - v) :
    Integrable (fun y => (Real.sqrt (pdf q z (y - u)) - Real.sqrt (pdf q z (y - v))) ^ 2) ∧
    (∫ y, (Real.sqrt (pdf q z (y - u)) - Real.sqrt (pdf q z (y - v))) ^ 2) ≤
      ‖d‖ ^ 2 * weighted L q z / 4 := by
  have hp := path_continuous q z
  have hs := path_score_continuous q z
  have hl : Continuous (liftScore L q z) := L.adjoint.continuous.comp hs
  obtain ⟨hInt, he⟩ := path_integral
    (fun x => ‖d‖ ^ 2 / 4 * (pdf q z x * ‖liftScore L q z x‖ ^ 2))
    (continuous_const.mul (hp.mul (hl.norm.pow 2)))
    ((integrable_weighted L q z).const_mul _) v (L d)
  have hi := (hellinger q z u v (integrable_fisher q z)).1
  refine ⟨hi, (integral_mono hi hInt ?_).trans_eq ?_⟩
  · intro y
    have hc : Continuous (fun t : ℝ => y - (v + t • L d)) := by fun_prop
    have h := path_sq_le (path_deriv q z y v (L d))
      ((hp.comp hc).sqrt.mul (((hs.comp hc).inner continuous_const).div_const 2))
      (continuous_const.mul ((hp.comp hc).mul ((hl.comp hc).norm.pow 2)))
      (fun t => directional_sq q z L (y - (v + t • L d)) d)
    simpa only [one_smul, zero_smul, add_zero, show v + L d = u by rw [hd, add_sub_cancel],
      Pi.mul_apply, Pi.pow_apply, Function.comp_apply] using h
  · rw [he, integral_const_mul, weighted]
    ring

variable {ι : Type*} [Fintype ι]

/-- Centering has no effect on a pairwise displacement. The bound is
uniform in the center and in the signs of both the map and the scale. -/
theorem weighted_transport (p : Law ι) (x : ι → F) (L : F →L[ℝ] E) (q : Law κ)
    (z : κ → E) (b : ℝ) (i j : ι) :
    let r := row q z (image p x L) b
    let d := fun y => (Real.sqrt (r i y) - Real.sqrt (r j y)) ^ 2
    Integrable d ∧ (∫ y, d y) ≤ b ^ 2 * ‖x i - x j‖ ^ 2 * weighted L q z / 4 := by
  have he : L (b • (x i - x j)) = b • image p x L i - b • image p x L j := by
    rw [map_smul, ← smul_sub, image, image, ← map_sub, center, center, sub_sub_sub_cancel_right]
  have h := weighted_hellinger q z L _ _ _ he
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  exact h

end Letters.ShiftLaw
