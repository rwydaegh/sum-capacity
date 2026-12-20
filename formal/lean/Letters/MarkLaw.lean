import Letters.Marks
import Mathlib.MeasureTheory.Integral.Prod

/-! Construction of a public mark with an independent uniform draw. -/
noncomputable section

namespace Letters.Marks
open Real MeasureTheory ProbabilityTheory Set

private theorem slice_probability {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    (μ.prod ν).real s = ∫ z, ν.real {u | (z,u) ∈ s} ∂μ := by
  rw [← integral_indicator_one hs]
  refine (integral_prod (s.indicator 1) ((integrable_const (1:ℝ)).indicator hs)).trans ?_
  apply integral_congr_ae
  filter_upwards with z
  have hm : MeasurableSet {u | (z,u) ∈ s} :=
    hs.preimage (measurable_const.prodMk measurable_id)
  rw [← integral_indicator_one hm]
  apply integral_congr_ae
  filter_upwards with u
  by_cases h : (z,u) ∈ s <;> simp [indicator, h]

private theorem uniform_lt {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (volume.restrict (Icc (0:ℝ) 1)).real (Iio p) = p := by
  have e : Iio p ∩ Icc (0:ℝ) 1 = Ico 0 p := by
    ext u
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.le.trans hp'⟩⟩
  rw [Measure.real, Measure.restrict_apply measurableSet_Iio, e, Real.volume_Ico,
    sub_zero, ENNReal.toReal_ofReal hp]

private theorem uniform_ge {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (volume.restrict (Icc (0:ℝ) 1)).real (Iio p)ᶜ = 1 - p := by
  rw [measureReal_compl measurableSet_Iio, uniform_lt hp hp']
  simp [Measure.real, Real.volume_Icc]

/-- The probability of a mark and the joint probability of no mark and
a large private projection. These are the two mark inputs to `error_bound`. -/
theorem mark_law (x b : ℝ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z U : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) μ)
    (hU : HasLaw U (volume.restrict (Icc (0:ℝ) 1)) μ) (hi : IndepFun Z U μ) :
    μ.real {ω | U ω < mark x b (Z ω)} = (∫ z, mark x b z ∂gaussianReal 0 1) ∧
    μ.real {ω | ¬ U ω < mark x b (Z ω) ∧ b+1 < Z ω} =
      ∫ z in Ioi (b+1), 1 - mark x b z ∂gaussianReal 0 1 := by
  have hj := hi.hasLaw_prod hZ hU
  have hm : MeasurableSet {q : ℝ × ℝ | q.2 < mark x b q.1} := by
    unfold mark
    exact measurableSet_lt measurable_snd (by fun_prop)
  constructor
  · rw [hj.measureReal_eq (p := fun q => q.2 < mark x b q.1) hm, slice_probability hm]
    apply integral_congr_ae
    filter_upwards with z
    exact uniform_lt (mark_pos x b z).le (mark_le_one x b z)
  · have hu : MeasurableSet {q : ℝ × ℝ | ¬ q.2 < mark x b q.1 ∧ b+1 < q.1} :=
      hm.compl.inter (measurableSet_lt measurable_const measurable_fst)
    rw [hj.measureReal_eq (p := fun q => ¬ q.2 < mark x b q.1 ∧ b+1 < q.1) hu,
      slice_probability hu, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : b+1 < z
    · simp only [h, and_true, indicator_of_mem (show z ∈ Ioi (b+1) from h)]
      exact uniform_ge (mark_pos x b z).le (mark_le_one x b z)
    · simp [indicator, h]

/-- Test the Bernoulli law at a fixed private projection. -/
theorem mark_test (x b z : ℝ) (f : ℝ → ℝ) :
    (∫ u in Icc (0:ℝ) 1, f (if u < mark x b z then 1 else 0)) =
      mark x b z * f 1 + (1 - mark x b z) * f 0 := by
  classical
  let p := mark x b z
  have e : (fun u : ℝ => f (if u < p then 1 else 0)) =
      (Iio p).piecewise (fun _ => f 1) (fun _ => f 0) := by
    ext u
    by_cases h : u < p <;> simp [piecewise,h]
  rw [e, integral_piecewise measurableSet_Iio (integrable_const _).integrableOn
    (integrable_const _).integrableOn, setIntegral_const, setIntegral_const,
    uniform_lt (mark_pos x b z).le (mark_le_one x b z),
    uniform_ge (mark_pos x b z).le (mark_le_one x b z), smul_eq_mul, smul_eq_mul]

theorem centered_mark_mean (x b z : ℝ) :
    (∫ u in Icc (0:ℝ) 1, (if u < mark x b z then 1 else 0) - mark x b z) = 0 := by
  refine (mark_test x b z (fun a => a - mark x b z)).trans ?_
  ring

/-- For fixed projection, average over the auxiliary uniform variable alone. -/
theorem centered_mark_sq (x b z : ℝ) :
    (∫ u in Icc (0:ℝ) 1, ((if u < mark x b z then 1 else 0) - mark x b z)^2) =
      mark x b z * (1 - mark x b z) := by
  refine (mark_test x b z (fun a => (a - mark x b z)^2)).trans ?_
  ring

end Letters.Marks
