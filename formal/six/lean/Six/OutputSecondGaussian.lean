import Six.OutputSecondDisclose

/-! Gaussian reference comparison after subtracting known means.
The upper bound uses a trial predictor, and the identity uses the
actual conditionally independent innovation. -/

noncomputable section
namespace Six.OutputSecond

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

variable {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] {m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → U} {X Y : Ω → Space m}
    {D : U → Space m} {t q A B : ℝ}

theorem cap_prediction (ht : 0 < t) (hq : 0 < q)
    (hs : Measurable S) (hx : Measurable X) (hd : Measurable D)
    (hx' : MemLp X 2 μ) (hd' : MemLp (D ∘ S) 2 μ) (hf : conditionalKL μ X S q ≠ ∞)
    (he : (∫ z, ‖X z - D (S z)‖^2 ∂μ) ≤ m*t + (1-t)*B + A) :
    conditionalH μ X S q ≤ m * log t + ((1/t-1)*B + A/t) := by
  have hh := conditionalH_translate ht hq hs hx hd.neg hx' hd'.neg hf
  rw [← hh, conditionalH]
  change (∫ z, ‖X z + (-D) (S z)‖^2 ∂μ) ≤ m*t + (1-t)*B + A at he
  have ha := div_le_div_of_nonneg_right he ht.le
  have hb : (m*t + (1-t)*B + A)/t = m + ((1/t-1)*B + A/t) := by
    field_simp
    ring
  rw [hb] at ha
  exact (sub_le_self _ (by positivity)).trans (by linarith only [ha])

theorem gaussian_given (hs : Measurable S)
    (hy : MeasurePreserving Y μ (stdGaussian (Space m))) (hi : IndepFun Y S μ) :
    conditionalKL μ Y S 1 = 0 ∧ conditionalH μ Y S 1 = 0 := by
  have hm : normal m 1 = stdGaussian (Space m) := by
    simp [normal,show (fun z : Space m => z) = id from rfl]
  have hk : conditionalKL μ Y S 1 = 0 := by
    rw [conditionalKL,hi.map_prod_eq_prod_map_map hy.measurable.aemeasurable hs.aemeasurable,
      hy.map_eq,hm,klDiv_self]
  have he : (∫ ω, ‖Y ω‖^2 ∂μ) = m := by
    have h := hy.hasLaw.integral_comp (f := fun z => ‖z‖^2) (by fun_prop)
    rw [MarkFisher.second] at h
    simpa only [Space,finrank_euclideanSpace_fin,Function.comp_apply] using h
  exact ⟨hk,by simp [conditionalH,he,hk]⟩

set_option maxHeartbeats 85000 in
theorem innovation_entropy (ht : 0 < t) (hq : 0 < q)
    (hs : Measurable S) (hd : Measurable D) (hd' : MemLp (D ∘ S) 2 μ)
    (hy : MeasurePreserving Y μ (stdGaussian (Space m))) (hi : IndepFun Y S μ)
    (he : ∀ z, X z = √t • Y z + D (S z)) :
    conditionalKL μ X S q ≠ ∞ ∧ conditionalH μ X S q = m * log t := by
  obtain ⟨hk,hh⟩ := gaussian_given hs hy hi
  have hy' : MemLp Y 2 μ := IsGaussian.memLp_two_id.comp_measurePreserving hy
  have hr := conditionalKL_scale (μ := μ) (sqrt_pos.mpr ht).ne' one_pos hs hy.measurable
  have hr' := conditionalH_scale (μ := μ) (sqrt_pos.mpr ht).ne' one_pos hs hy.measurable
  rw [sq_sqrt ht.le,mul_one,hk] at hr
  rw [sq_sqrt ht.le,mul_one,hh,add_zero] at hr'
  have hf := hr.trans_ne ENNReal.zero_ne_top
  have hw : Measurable (fun z => √t • Y z) := hy.measurable.const_smul (√t)
  have hw' : MemLp (fun z => √t • Y z) 2 μ := hy'.const_smul (√t)
  have h₁ := conditionalKL_translate_finite (μ := μ) hq ht hs hw hd hw' hd' hf
  have h₂ := conditionalH_translate (μ := μ) hq ht hs hw hd hw' hd' hf
  rw [funext he]
  exact ⟨h₁,h₂.trans hr'⟩

end Six.OutputSecond
