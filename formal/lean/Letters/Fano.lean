import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count

/-! Fano's bound in nats for a decoder with at most one answer.
The reference law makes the index uniform and independent of the output.
When the joint law has uniform first marginal, this KL is mutual information. -/

noncomputable section
namespace Letters.Fano
open MeasureTheory InformationTheory Set
open scoped ENNReal

def uniform (ι : Type*) [Fintype ι] [MeasurableSpace ι] : Measure ι :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • Measure.count

variable {ι Y : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSpace Y]
variable (μ : Measure (ι × Y))

def reference := (uniform ι).prod μ.snd

variable [Nonempty ι] [MeasurableSingletonClass ι]

instance : IsProbabilityMeasure (uniform ι) where
  measure_univ := by
    rw [uniform, smul_apply, smul_eq_mul, ← Finset.coe_univ,
      Measure.count_apply_finset, Finset.card_univ]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

variable [IsProbabilityMeasure μ]

instance : IsProbabilityMeasure (reference μ) := by
  unfold reference
  infer_instance

omit [MeasurableSingletonClass ι] in
private theorem scale_reference :
    (Fintype.card ι : ℝ≥0∞) • reference μ = Measure.count.prod μ.snd := by
  rw [reference, uniform, Measure.prod_smul_left, smul_smul,
    ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_smul]

theorem dominated : μ ≤ (Fintype.card ι : ℝ≥0∞) • reference μ := by
  rw [scale_reference]
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.prod_apply_symm hs, Measure.snd,
    lintegral_map (measurable_measure_prodMk_right hs) measurable_snd,
    ← lintegral_indicator_one hs]
  apply lintegral_mono
  intro p
  by_cases hp : p ∈ s
  · rw [indicator_of_mem hp]
    exact (Measure.count_singleton p.1).symm.le.trans (measure_mono
      (singleton_subset_iff.mpr (show (p.1, p.2) ∈ s from hp)))
  · rw [indicator_of_notMem hp]
    exact zero_le

theorem ac : μ ≪ reference μ := by
  intro s hs
  have h := Measure.le_iff'.mp (dominated μ) s
  rw [smul_apply, smul_eq_mul, hs, mul_zero] at h
  exact nonpos_iff_eq_zero.mp h

theorem success {A : Set (ι × Y)} (hA : MeasurableSet A)
    (hone : ∀ y, Set.Subsingleton {i | (i,y) ∈ A}) :
    (Fintype.card ι : ℝ) * (reference μ).real A ≤ 1 := by
  have h : ((Fintype.card ι : ℝ≥0∞) • reference μ) A ≤ 1 := by
    rw [scale_reference, Measure.prod_apply_symm hA]
    refine le_trans (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) ?_) (by simp)
    intro y
    change Measure.count {i | (i,y) ∈ A} ≤ 1
    rcases subsingleton_iff_eq_empty_or_singleton.mp (hone y) with h | ⟨i,h⟩
    · simp [h]
    · rw [h, Measure.count_singleton]
  rw [smul_apply, smul_eq_mul] at h
  simpa [ENNReal.toReal_mul, measureReal_def] using ENNReal.toReal_mono (by simp) h

private theorem majorant :
    ∀ᵐ p ∂reference μ, klFun (μ.rnDeriv (reference μ) p).toReal ≤
      Real.log (Fintype.card ι) * (μ.rnDeriv (reference μ) p).toReal + 1 -
        (μ.rnDeriv (reference μ) p).toReal := by
  have h : μ.rnDeriv (reference μ) ≤ᵐ[reference μ] fun _ => (Fintype.card ι : ℝ≥0∞) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv _) fun s _ _ => ?_
    rw [Measure.setLIntegral_rnDeriv (ac μ), setLIntegral_const]
    exact Measure.le_iff'.mp (dominated μ) s
  filter_upwards [h] with p hp
  have he : (μ.rnDeriv (reference μ) p).toReal ≤ (Fintype.card ι : ℝ) := by
    simpa using ENNReal.toReal_mono (by finiteness : (Fintype.card ι : ℝ≥0∞) ≠ ∞) hp
  rw [klFun_apply, mul_comm]
  have ht : 0 ≤ (μ.rnDeriv (reference μ) p).toReal := ENNReal.toReal_nonneg
  rcases ht.eq_or_lt with hz | hz
  · simp [← hz]
  refine sub_le_sub ?_ le_rfl
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_right _ hz.le
  exact Real.log_le_log hz he

private theorem integrable :
    Integrable (fun p => klFun (μ.rnDeriv (reference μ) p).toReal) (reference μ) := by
  have hd : Integrable (fun p => (μ.rnDeriv (reference μ) p).toReal) (reference μ) :=
    Measure.integrable_toReal_rnDeriv
  refine (((hd.const_mul (Real.log (Fintype.card ι))).add (integrable_const (1 : ℝ))).sub hd
    ).mono' (measurable_klFun.comp (μ.measurable_rnDeriv _).ennreal_toReal).aestronglyMeasurable ?_
  filter_upwards [majorant μ] with p hp
  rwa [Real.norm_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]

theorem fano_ne_top : klDiv μ (reference μ) ≠ ∞ :=
  klDiv_ne_top (ac μ) ((integrable_klFun_rnDeriv_iff (ac μ)).mp (integrable μ))

theorem fano_upper : (klDiv μ (reference μ)).toReal ≤ Real.log (Fintype.card ι) := by
  rw [toReal_klDiv_eq_integral_klFun (ac μ)]
  have hd : Integrable (fun p => (μ.rnDeriv (reference μ) p).toReal) (reference μ) :=
    Measure.integrable_toReal_rnDeriv
  have hl := hd.const_mul (Real.log (Fintype.card ι))
  have ho := integrable_const (μ := reference μ) (1 : ℝ)
  refine (integral_mono_ae (integrable μ) ((hl.add ho).sub hd) (majorant μ)).trans ?_
  rw [integral_sub' (hl.add ho) hd, integral_add' hl ho, integral_const_mul,
    Measure.integral_toReal_rnDeriv (ac μ)]
  simp

private theorem tangent {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t) :
    Real.log n * t - n ≤ klFun t := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, klFun_zero, mul_zero]
    linarith
  have hb := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hn h)) h.le
  rw [Real.log_div hn.ne' h.ne', sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at hb
  rw [klFun_apply]
  nlinarith

theorem fano_lower {A : Set (ι × Y)} (hA : MeasurableSet A)
    (hone : ∀ y, Set.Subsingleton {i | (i,y) ∈ A}) :
    Real.log (Fintype.card ι) * μ.real A - 1 ≤ (klDiv μ (reference μ)).toReal := by
  rw [toReal_klDiv_eq_integral_klFun (ac μ)]
  have hd : Integrable (fun p => (μ.rnDeriv (reference μ) p).toReal) (reference μ) :=
    Measure.integrable_toReal_rnDeriv
  have hl := (hd.const_mul (Real.log (Fintype.card ι))).integrableOn (s := A)
  have hc := integrable_const (μ := (reference μ).restrict A) (Fintype.card ι : ℝ)
  refine le_trans ?_ (setIntegral_le_integral (s := A) (integrable μ)
    (ae_of_all _ fun _ => klFun_nonneg ENNReal.toReal_nonneg))
  refine le_trans ?_ (integral_mono (hl.sub hc) (integrable μ).integrableOn
    (fun _ => tangent (by positivity) ENNReal.toReal_nonneg))
  rw [integral_sub' hl hc, integral_const_mul, Measure.setIntegral_toReal_rnDeriv (ac μ),
    setIntegral_const, smul_eq_mul, mul_comm ((reference μ).real A)]
  exact sub_le_sub le_rfl (success μ hA hone)

end Letters.Fano
