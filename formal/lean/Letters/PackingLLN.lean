import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Pi

/-! Probability estimates on finite product spaces with a varying number
of coordinates. Use an infinite sequence only to prove the limit. -/
noncomputable section

namespace Letters.PackingLLN
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {a : ℝ}

/-- If almost every sequence eventually avoids the bad prefix events,
their probabilities under the finite product laws tend to zero. -/
theorem prefix_limit (bad : (m : ℕ) → Set (Fin m → Ω))
    (hm : ∀ m, MeasurableSet (bad m))
    (he : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => μ),
      ∀ᶠ m in atTop, (fun i : Fin m => ω i) ∉ bad m) :
    Tendsto (fun m => (Measure.pi (fun _ : Fin m => μ)).real (bad m)) atTop (𝓝 0) := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let r (m : ℕ) (ω : ℕ → Ω) := fun i : Fin m => ω i
  have hr (m) : Measurable (r m) := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hp (m) : P.map (r m) = Measure.pi (fun _ : Fin m => μ) := by
    unfold P r
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := Fin.val) Fin.val_injective,
      Measure.infinitePi_eq_pi]
  have h : Tendsto (fun m => P (r m ⁻¹' bad m)) atTop (𝓝 (P ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      MeasurableSet.empty (fun m => (hm m).preimage (hr m)) ?_
    filter_upwards [he] with ω hω
    filter_upwards [hω] with m hh
    exact iff_of_false hh (notMem_empty _)
  rw [measure_empty] at h
  have ht := (ENNReal.tendsto_toReal_zero_iff (fun m => measure_ne_top P (r m ⁻¹' bad m))).mpr h
  refine ht.congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [← hp m,map_measureReal_apply (hr m) (hm m)]
  rfl

/-- An upper-tail test, in units of total energy over the blocks. -/
theorem upper (hm : Measurable f) (hi : Integrable f μ) (ha : (∫ x, f x ∂μ) < a) :
    Tendsto (fun m : ℕ => (Measure.pi (fun _ : Fin m => μ)).real
      {x | (m:ℝ) * a < ∑ i, f (x i)}) atTop (𝓝 0) := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let X (i : ℕ) (ω : ℕ → Ω) := f (ω i)
  have he (i : ℕ) : HasLaw (fun ω : ℕ → Ω => ω i) μ P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).hasLaw
  have hl (i) : HasLaw (X i) (μ.map f) P :=
    (show HasLaw f (μ.map f) μ from ⟨hm.aemeasurable,rfl⟩).fun_comp (he i)
  have hx : iIndepFun X P := iIndepFun_infinitePi (X := fun _ : ℕ => f) (fun _ => hm)
  have ht := strong_law_ae_real X ((he 0).integrable_comp hi)
    (fun _ _ h => hx.indepFun h) (fun i => (hl i).identDistrib (hl 0))
  have hi' : (∫ ω, X 0 ω ∂P) < a := ((he 0).integral_comp hi.aestronglyMeasurable).trans_lt ha
  refine prefix_limit (μ := μ) (fun m => {x | (m:ℝ) * a < ∑ i, f (x i)}) ?_ ?_
  · intro m
    exact measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ =>
      hm.comp (measurable_pi_apply i))
  filter_upwards [ht] with ω hω
  filter_upwards [hω.eventually (gt_mem_nhds hi'),eventually_gt_atTop 0] with m h hm'
  have hu := (div_lt_iff₀ (by exact_mod_cast hm' : 0 < (m:ℝ))).mp h
  change ¬ (m:ℝ) * a < ∑ i : Fin m, f (ω i)
  rw [Fin.sum_univ_eq_sum_range (fun i => f (ω i)),mul_comm]
  exact hu.not_gt

/-- A lower-tail test for sums of information densities. -/
theorem lower (hm : Measurable f) (hi : Integrable f μ) (ha : a < ∫ x, f x ∂μ) :
    Tendsto (fun m : ℕ => (Measure.pi (fun _ : Fin m => μ)).real
      {x | (∑ i, f (x i)) < (m:ℝ) * a}) atTop (𝓝 0) := by
  have hh : (∫ x, -f x ∂μ) < -a := by rw [integral_neg]; exact neg_lt_neg ha
  simpa only [Finset.sum_neg_distrib,mul_neg,neg_lt_neg_iff] using
    upper (f := fun x => -f x) hm.neg hi.neg hh


end Letters.PackingLLN
