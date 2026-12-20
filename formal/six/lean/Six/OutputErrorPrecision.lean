import Six.OutputErrorMMSE
import Six.OutputErrorPilot
import Six.FineReading
import Six.EntranceRealDensity

/-! # The short precision interval for an arbitrary bounded mean

The law of the tags may be continuous. The two information values are
the actual Gaussian observation divergences, with the same tag on both
sides of the comparison.
-/

noncomputable section
namespace Six.OutputError

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real
  FineInformation FineBlock
open scoped ENNReal ProbabilityTheory

variable {α β κ : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [Fintype κ] {n : ℕ}
    (e : OrthonormalBasis κ ℝ (Space n)) (μ : Measure α) [IsProbabilityMeasure μ]
    {X : α → Space n} {u w : ℝ}

omit [StandardBorelSpace α] [Nonempty α] in
theorem regression (hX : Measurable X) : Regression μ X := by
  have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
  exact ⟨EntranceReal.Mixture.score_measurable _,EntranceReal.Mixture.score_lp μ X hX,
    EntranceReal.Mixture.regression μ X hX⟩

def reading (X : α → Space n) (w : ℝ) :=
  2 * (ListIndex.info (block e μ X id (fun _ => w)) μ).toReal

omit [StandardBorelSpace α] [Nonempty α] in
theorem reading_eq (hX : Measurable X) (hi : MemLp X 2 μ) (hw : 0 < w) :
    reading e μ X w = 2 * (Smoothed.entropy μ (fun a => (√w)⁻¹ • X a) -
      Smoothed.entropyGiven μ id (fun _ => (0 : Space n))) := by
  have he := (added_info μ hX measurable_id hw
    (hi.const_smul (√w)⁻¹).norm.integrable_sq).2
  rw [Measure.map_id] at he
  have ht := Smoothed.entropyGiven_translate (μ := μ) measurable_id
    (measurable_const (a := (0 : Space n))) (hX.const_smul (√w)⁻¹)
  simp only [id_eq,zero_add,Pi.smul_apply] at ht
  rw [reading,block_const,he,ht]

omit [StandardBorelSpace α] [Nonempty α] in
theorem precision_gap (hX : Measurable X) (hi : MemLp X 2 μ)
    (hw : 0 < w) (hwu : w ≤ u) {R : ℝ} (hR : RiskFloor μ X (√w)⁻¹ R) :
    (1/w-1/u)*R ≤ reading e μ X w - reading e μ X u := by
  have hu := hw.trans_le hwu
  have h₀ : (√u)⁻¹ ≤ (√w)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (sqrt_pos.mpr hw) (sqrt_le_sqrt hwu)
  have he := information_risk μ hX hi (inv_pos.mpr (sqrt_pos.mpr hu)) h₀ hR (fun s _ => regression μ (hX.const_smul s))
  rw [inv_pow,inv_pow,sq_sqrt hw.le,sq_sqrt hu.le] at he
  rw [reading_eq e μ hX hi hw,reading_eq e μ hX hi hu,one_div,one_div]
  linarith only [he]

variable (K : Kernel β α) [IsMarkovKernel K] (ν : Measure β) [IsProbabilityMeasure ν]

theorem reading_int {M : ℝ} (hX : Measurable X) (hM : ∀ a, ‖X a‖^2 ≤ M)
    (hw : 0 < w) : Integrable (fun y => reading e (K y) X w) ν := by
  let L := K.prod (Kernel.const β (Measure.dirac (0 : Space n)))
  have he (y) : (L y).fst = K y := by
    simp only [L,Kernel.prod_apply,Kernel.const_apply,Measure.fst_prod]
  have hm := measurable_meanRead e (fun _ => w) L hX
  simp only [meanRead,he] at hm
  refine (integrable_const (2 * (ENNReal.ofReal (M/(2*w))).toReal)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [reading,Real.norm_of_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (mean_cap e (K y) hX hw hM)) zero_le_two

theorem conditional_gap {M ξ : ℝ} (hX : Measurable X) (hM : ∀ a, ‖X a‖ ≤ M)
    (hξ : 0 < ξ) {R : β → ℝ} (hi : Integrable R ν)
    (hR : ∀ᵐ y ∂ν, RiskFloor (K y) X (√(1+ξ/4))⁻¹ (R y)) :
    gap ξ * (∫ y, R y ∂ν) ≤
      (∫ y, reading e (K y) X (1+ξ/4) ∂ν) -
      ∫ y, reading e (K y) X (1+3*ξ/4) ∂ν := by
  have h₂ (a) := pow_le_pow_left₀ (norm_nonneg _) (hM a) 2
  have hu := reading_int e K ν hX h₂ (by positivity : 0 < 1+ξ/4)
  have hv := reading_int e K ν hX h₂ (by positivity : 0 < 1+3*ξ/4)
  rw [← integral_const_mul,← integral_sub hu hv]
  refine integral_mono_ae (hi.const_mul _) (hu.sub' hv) ?_
  filter_upwards [hR] with y hy
  exact precision_gap e (K y) hX
    (MemLp.of_bound hX.aestronglyMeasurable M (ae_of_all _ hM))
    (by positivity : 0 < 1+ξ/4) (by linarith only [hξ] : 1+ξ/4 ≤ 1+3*ξ/4) hy

end Six.OutputError
