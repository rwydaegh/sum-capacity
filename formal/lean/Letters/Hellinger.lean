import Letters.ShiftLaw
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! Squared Hellinger distance between two translates of a Gaussian mixture.
The convention here is the squared L² distance of the square roots. -/

noncomputable section
namespace Letters.ShiftLaw

open MeasureTheory Entropy
open scoped RealInnerProductSpace

private theorem segment_sq_le {f g h : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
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

private theorem root_weights :
    (∀ i, 0 ≤ weight q E i) ∧ 0 < ∑ i, weight q E i := by
  constructor
  · intro i
    simpa [atom, Score.component] using atom_nonneg q (fun _ => (0 : E)) i 0
  · simpa [pdf, Score.density, Score.component] using pdf_pos q (fun _ => (0 : E)) 0

private theorem root_continuous : Continuous (pdf q z) := by
  unfold pdf Score.density Score.component
  fun_prop

private theorem root_score_continuous : Continuous (score q z) := by
  obtain ⟨hw, hm⟩ := root_weights (E := E) q
  exact continuous_iff_continuousAt.mpr fun y =>
    (Score.negScore_hasFDerivAt (v := 1) z y hw hm).continuousAt

private theorem root_deriv (y v d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sqrt (pdf q z (y - (v + s • d))))
      (Real.sqrt (pdf q z (y - (v + t • d))) * (⟪score q z (y - (v + t • d)), d⟫ / 2)) t := by
  obtain ⟨hw, hm⟩ := root_weights (E := E) q
  have hp : HasDerivAt (fun s : ℝ => y - (v + s • d)) (-d) t := by
    simpa using (((hasDerivAt_id' t).smul_const d).const_add v).const_sub y
  have hd : HasDerivAt (fun s : ℝ => -Real.log (pdf q z (y - (v + s • d))))
      ⟪score q z (y - (v + t • d)), -d⟫ t :=
    (Score.negLog_hasFDerivAt (v := 1) z _ hw hm).comp_hasDerivAt t hp
  have he := (hd.neg.div_const 2).exp
  simp only [Pi.neg_apply, neg_neg, Real.exp_half, Real.exp_log (pdf_pos q z _), inner_neg_right] at he
  exact he

private theorem root_sq_le (x d : E) :
    (Real.sqrt (pdf q z x) * (⟪score q z x, d⟫ / 2)) ^ 2 ≤
      ‖d‖ ^ 2 / 4 * (pdf q z x * ‖score q z x‖ ^ 2) := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (score q z x) d) 2
  rw [sq_abs, mul_pow] at hs
  rw [mul_pow, Real.sq_sqrt (pdf_pos q z x).le, div_pow]
  linarith only [mul_le_mul_of_nonneg_left hs (pdf_pos q z x).le]

private theorem root_segment (u v y : E) :
    (Real.sqrt (pdf q z (y - u)) - Real.sqrt (pdf q z (y - v))) ^ 2 ≤
      ∫ t in Set.Ioc (0 : ℝ) 1, ‖u - v‖ ^ 2 / 4 *
        (pdf q z (y - (v + t • (u - v))) * ‖score q z (y - (v + t • (u - v)))‖ ^ 2) := by
  have hc : Continuous (fun t : ℝ => y - (v + t • (u - v))) := by fun_prop
  have hp := (root_continuous q z).comp hc
  have hs := (root_score_continuous q z).comp hc
  have h := segment_sq_le (root_deriv q z y v (u - v))
    (hp.sqrt.mul ((hs.inner continuous_const).div_const 2))
    (continuous_const.mul (hp.mul (hs.norm.pow 2)))
    (fun t => root_sq_le q z (y - (v + t • (u - v))) (u - v))
  simpa only [one_smul, zero_smul, add_zero, add_sub_cancel, Pi.mul_apply, Pi.pow_apply,
    Function.comp_apply] using h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Integrating a density along a segment of translates preserves its mass. -/
private theorem segment_integral (w : E → ℝ) (hw : Continuous w) (hi : Integrable w)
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

/-- A translation costs at most one quarter of the total Fisher information
times the squared length of the displacement in squared Hellinger distance. -/
theorem hellinger (u v : E) (hi : Integrable (fun y => pdf q z y * ‖score q z y‖ ^ 2)) :
    Integrable (fun y => (Real.sqrt (pdf q z (y - u)) - Real.sqrt (pdf q z (y - v))) ^ 2) ∧
    (∫ y, (Real.sqrt (pdf q z (y - u)) - Real.sqrt (pdf q z (y - v))) ^ 2) ≤
      ‖u - v‖ ^ 2 * fisher q z / 4 := by
  have hp := root_continuous q z
  have hs := root_score_continuous q z
  obtain ⟨hInt, he⟩ := segment_integral
    (fun x => ‖u - v‖ ^ 2 / 4 * (pdf q z x * ‖score q z x‖ ^ 2))
    (continuous_const.mul (hp.mul (hs.norm.pow 2))) (hi.const_mul _) v (u - v)
  have hc : Continuous (fun y => (Real.sqrt (pdf q z (y - u)) - Real.sqrt (pdf q z (y - v))) ^ 2) :=
    (((hp.comp (continuous_id.sub continuous_const)).sqrt).sub
      (hp.comp (continuous_id.sub continuous_const)).sqrt).pow 2
  have hi' := hInt.mono' hc.aestronglyMeasurable (by
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact root_segment q z u v y)
  refine ⟨hi', (integral_mono hi' hInt (root_segment q z u v)).trans_eq ?_⟩
  rw [he, integral_const_mul, fisher]
  ring

end Letters.ShiftLaw
