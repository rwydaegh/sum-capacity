import Six.FineBlockNoise
import Letters.ListIndex

/-! Changing the reference covariance on the pilot outside L. The
side law may be arbitrary and the pilot need not have a discrete input.
Only its coordinate second moments enter the difference. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  HeatBlocks Real Finset
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ (Space n))
    (μ : Measure (Space n)) [IsProbabilityMeasure μ] (B C : κ → ℝ)

def moment (i : κ) := ∫ z, ⟪e i,z⟫^2 ∂μ

def price := ∑ i, (log (B i) + moment e μ i / B i)

private theorem loss_price (hB : ∀ i, 0 < B i)
    (hi : ∀ i, Integrable (fun z => ⟪e i,z⟫^2) μ) :
    Integrable (fun y => -log (gaussianPdf e B y)) μ ∧
    2 * (∫ y, -log (gaussianPdf e B y) ∂μ) =
      (Module.finrank ℝ (Space n) : ℝ) * log (2 * π) + price e μ B := by
  have hj (i : κ) (_ : i ∈ univ) : Integrable (fun y => log (B i) + ⟪e i,y⟫^2/B i) μ :=
    (integrable_const _).add ((hi i).div_const _)
  have hs := integrable_finsetSum _ hj
  simp_rw [gaussian_loss e B hB]
  refine ⟨((integrable_const _).add hs).div_const _,?_⟩
  rw [integral_div,integral_add (integrable_const _) hs,integral_const,probReal_univ,one_smul,
    integral_finsetSum _ hj]
  simp_rw [integral_add (integrable_const _) ((hi _).div_const _),integral_const,probReal_univ,
    one_smul,integral_div]
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

private theorem likelihood (hμ : μ ≪ volume) (hB : ∀ i, 0 < B i) :
    μ ≪ HeatBlocks.gaussian e B ∧
    llr μ (HeatBlocks.gaussian e B) =ᵐ[μ]
      fun z => -log (gaussianPdf e B z) + llr μ volume z := by
  have hf : Measurable (fun y => ENNReal.ofReal (gaussianPdf e B y)) := by
    have hc : Continuous (gaussianPdf e B) :=
      continuous_const.mul ((GaussianList.continuous_pdf 1).comp (inverseRoot e B).continuous)
    exact hc.measurable.ennreal_ofReal
  have hp (y : Space n) : 0 < gaussianPdf e B y :=
    mul_pos (inv_pos.mpr (prod_pos fun i _ => sqrt_pos.mpr (hB i))) (GaussianList.pdf_pos one_pos _)
  have hn : ∀ᵐ y : Space n, ENNReal.ofReal (gaussianPdf e B y) ≠ 0 :=
    ae_of_all _ fun y => (ENNReal.ofReal_pos.mpr (hp y)).ne'
  rw [gaussian_density e B hB]
  refine ⟨hμ.trans (withDensity_absolutelyContinuous' hf.aemeasurable hn),?_⟩
  filter_upwards [hμ.ae_le (Measure.rnDeriv_withDensity_right μ volume hf.aemeasurable hn
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)),Measure.rnDeriv_pos hμ,
    hμ.ae_le (Measure.rnDeriv_lt_top μ volume)] with y hy hy₁ hy₂
  rw [llr_def,llr_def]
  simp only [hy, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (hp y).le,
    log_mul (inv_ne_zero (hp y).ne') (ENNReal.toReal_pos hy₁.ne' hy₂.ne).ne', log_inv]

theorem reference_change (hB : ∀ i, 0 < B i) (hC : ∀ i, 0 < C i)
    (hi : ∀ i, Integrable (fun z => ⟪e i,z⟫^2) μ)
    (hf : klDiv μ (HeatBlocks.gaussian e B) ≠ ∞) :
    klDiv μ (HeatBlocks.gaussian e C) ≠ ∞ ∧
    2 * (klDiv μ (HeatBlocks.gaussian e C)).toReal -
      2 * (klDiv μ (HeatBlocks.gaussian e B)).toReal = price e μ C - price e μ B := by
  obtain ⟨ha,hb⟩ := klDiv_ne_top_iff.mp hf
  have hμ : μ ≪ volume := by
    rw [gaussian_density e B hB] at ha
    exact ha.trans (withDensity_absolutelyContinuous _ _)
  obtain ⟨_,he⟩ := likelihood e μ B hμ hB
  obtain ⟨hc,he'⟩ := likelihood e μ C hμ hC
  obtain ⟨h₁,h₁'⟩ := loss_price e μ B hB hi
  obtain ⟨h₂,h₂'⟩ := loss_price e μ C hC hi
  have hv : Integrable (llr μ volume) μ := by
    refine ((hb.congr he).sub h₁).congr ?_
    filter_upwards with y
    exact add_sub_cancel_left _ _
  refine ⟨klDiv_ne_top hc ((h₂.add hv).congr he'.symm),?_⟩
  rw [toReal_klDiv_of_measure_eq hc (by simp),toReal_klDiv_of_measure_eq ha (by simp),
    integral_congr_ae he,integral_congr_ae he',integral_add h₁ hv,integral_add h₂ hv]
  linear_combination h₂' - h₁'

end Six.MeanDegrade
