import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith

/-! Conditional entropy cost for a finite alphabet. A trial law that uses only
the observation bounds the cost of replacing the full law by its conditional mean. -/

namespace Letters.ConditionalCost

open MeasureTheory Real

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]

private theorem integrable_entropy {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω => f ω * log (f ω)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (continuous_mul_log.measurable.comp hf).aestronglyMeasurable ?_
  filter_upwards [hb] with ω h
  rw [Real.norm_eq_abs, abs_le]
  have h₀ := h.1
  have h₁ := h.2
  constructor
  · linarith [self_sub_one_le_mul_log h₀]
  · exact (mul_nonpos_of_nonneg_of_nonpos h₀ (log_nonpos h₀ h₁)).trans zero_le_one

private theorem gibbs (r q : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hq : ∀ i, 0 < q i)
    (hrs : ∑ i, r i = 1) (hqs : ∑ i, q i = 1) :
    ∑ i, r i * log (q i) ≤ ∑ i, r i * log (r i) := by
  have h (i : ι) : r i * log (q i) ≤ r i * log (r i) + (q i - r i) := by
    rcases (hr i).eq_or_lt with hz | hi
    · simp [← hz, (hq i).le]
    have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hq i) hi)) hi.le
    rw [log_div (hq i).ne' hi.ne', mul_sub (r i) (q i / r i), mul_div_cancel₀ _ hi.ne'] at ht
    linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rwa [Finset.sum_add_distrib, Finset.sum_sub_distrib, hrs, hqs, sub_self, add_zero] at hh

/-- The expected entropy increases when only the observation σ-field is retained.
The expected divergence to any observation-measurable trial law bounds the increase. -/
theorem sandwich (hm : m ≤ mΩ) (p q : ι → Ω → ℝ)
    (hp : ∀ i ω, 0 < p i ω) (hps : ∀ ω, ∑ i, p i ω = 1)
    (hpm : ∀ i, Measurable (p i))
    (hq : ∀ i ω, 0 < q i ω) (hqs : ∀ ω, ∑ i, q i ω = 1)
    (hqm : ∀ i, Measurable[m] (q i))
    (hqi : ∀ i, Integrable (fun ω => log (q i ω)) μ) :
    let r := fun i => μ[p i | m]
    let cost := (∫ ω, ∑ i, p i ω * log (p i ω) ∂μ) -
      (∫ ω, ∑ i, r i ω * log (r i ω) ∂μ)
    0 ≤ cost ∧ cost ≤ ∫ ω, ∑ i, p i ω * (log (p i ω) - log (q i ω)) ∂μ := by
  let r := fun i => μ[p i | m]
  have hb (i : ι) (ω : Ω) : p i ω ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨(hp i ω).le, ?_⟩
    exact (Finset.single_le_sum (f := fun j => p j ω)
      (fun j _ => (hp j ω).le) (Finset.mem_univ i)).trans_eq (hps ω)
  have hn (i : ι) : ∀ᵐ ω ∂μ, ‖p i ω‖ ≤ 1 := by
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb i ω).1]
      exact (hb i ω).2
  have hi (i : ι) : Integrable (p i) μ :=
    (integrable_const (1 : ℝ)).mono' (hpm i).aestronglyMeasurable (hn i)
  have hr (i : ι) : ∀ᵐ ω ∂μ, r i ω ∈ Set.Icc (0 : ℝ) 1 := by
    have hu := condExp_mono (m := m) (hi i) (integrable_const (1 : ℝ))
      (ae_of_all _ fun ω => (hb i ω).2)
    rw [condExp_const hm] at hu
    have hl := condExp_nonneg (μ := μ) (m := m) (f := p i)
      (ae_of_all _ fun ω => (hb i ω).1)
    filter_upwards [hl, hu] with ω ha hb'
    exact ⟨ha, hb'⟩
  have hrs : ∀ᵐ ω ∂μ, ∑ i, r i ω = 1 := by
    have h := condExp_finsetSum (s := Finset.univ) (f := p) (fun i _ => hi i) m
    have he : ∑ i, p i = fun _ => 1 := by
      ext ω
      rw [Finset.sum_apply, hps]
    rw [he, condExp_const hm] at h
    filter_upwards [h] with ω hω
    simpa only [Finset.sum_apply] using hω.symm
  have hip (i : ι) : Integrable (fun ω => p i ω * log (p i ω)) μ :=
    integrable_entropy (hpm i) (ae_of_all _ (hb i))
  have hir (i : ι) : Integrable (fun ω => r i ω * log (r i ω)) μ :=
    integrable_entropy (stronglyMeasurable_condExp.measurable.mono hm le_rfl) (hr i)
  have hipq (i : ι) : Integrable (fun ω => p i ω * log (q i ω)) μ :=
    (hqi i).bdd_mul (hpm i).aestronglyMeasurable (hn i)
  have hout (i : ι) : μ[(fun ω => p i ω * log (q i ω)) | m] =ᵐ[μ]
      fun ω => r i ω * log (q i ω) :=
    condExp_mul_of_stronglyMeasurable_right
      (Real.measurable_log.comp (hqm i)).stronglyMeasurable (hipq i) (hi i)
  have hirq (i : ι) : Integrable (fun ω => r i ω * log (q i ω)) μ :=
    integrable_condExp.congr (hout i)
  constructor
  · apply sub_nonneg.mpr
    rw [integral_finsetSum _ (fun i _ => hir i), integral_finsetSum _ (fun i _ => hip i)]
    refine Finset.sum_le_sum fun i _ => ?_
    have hj := convexOn_mul_log.map_condExp_le hm
      (continuous_mul_log.lowerSemicontinuous.lowerSemicontinuousOn (Set.Ici 0))
      (ae_of_all _ fun ω => (hb i ω).1) isClosed_Ici (hi i) (hip i)
    exact (integral_mono_ae (hir i) integrable_condExp hj).trans_eq (integral_condExp hm)
  · have hg : (∫ ω, ∑ i, r i ω * log (q i ω) ∂μ) ≤
        ∫ ω, ∑ i, r i ω * log (r i ω) ∂μ := by
      refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hirq i))
        (integrable_finsetSum _ (fun i _ => hir i)) ?_
      filter_upwards [ae_all_iff.mpr hr, hrs] with ω h1 h2
      exact gibbs (fun i => r i ω) (fun i => q i ω) (fun i => (h1 i).1)
        (fun i => hq i ω) h2 (hqs ω)
    have he : (∫ ω, ∑ i, r i ω * log (q i ω) ∂μ) =
        ∫ ω, ∑ i, p i ω * log (q i ω) ∂μ := by
      rw [integral_finsetSum _ (fun i _ => hirq i), integral_finsetSum _ (fun i _ => hipq i)]
      exact Finset.sum_congr rfl fun i _ =>
        (integral_congr_ae (hout i).symm).trans (integral_condExp hm)
    rw [he] at hg
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [integral_sub (integrable_finsetSum _ (fun i _ => hip i))
      (integrable_finsetSum _ (fun i _ => hipq i))]
    exact sub_le_sub_left hg _

end Letters.ConditionalCost
