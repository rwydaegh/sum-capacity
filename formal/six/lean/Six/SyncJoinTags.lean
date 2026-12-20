import Six.MeanDegradeInfo
import Six.FineReading

/-! The information in a fresh noisy measurement of the label mean.
The mean need only be measurable and bounded. Its conditional law can
assign positive mass to repeated values. -/

noncomputable section
namespace Six.SyncJoin

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  FineInformation Real
open scoped ENNReal

variable {α β Ω : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]
    {n : ℕ} {u : α → Space n} {C w : ℝ}

theorem entropy_map (μ : Measure Ω) {X : Ω → α} (hx : Measurable X) (hu : Measurable u) :
    Smoothed.entropy (μ.map X) u = Smoothed.entropy μ (u ∘ X) := by
  have he : Smoothed.density (μ.map X) u = Smoothed.density μ (u ∘ X) := by
    funext y
    have hm : Measurable (fun ω => GaussianList.pdf 1 (y - u ω)) :=
      (GaussianList.continuous_pdf 1).measurable.comp (measurable_const.sub hu)
    exact integral_map hx.aemeasurable hm.aestronglyMeasurable
  simp only [Smoothed.entropy, he]

theorem bounded_lp (μ : Measure α) [IsProbabilityMeasure μ]
    (hu : Measurable u) (hb : ∀ a, ‖u a‖ ≤ C) :
    MemLp u 2 μ := MemLp.of_bound hu.aestronglyMeasurable C (ae_of_all _ hb)

theorem tag_information (μ : Measure α) [IsProbabilityMeasure μ]
    (hu : Measurable u) (hb : ∀ a, ‖u a‖ ≤ C) (hw : 0 < w) :
    2 * (ListIndex.info (added μ u id w) μ).toReal =
      2 * Smoothed.entropy μ (fun a => (√w)⁻¹ • u a) - n * (1+log (2*π)) := by
  have hm : Measurable (fun a => (√w)⁻¹ • u a) := hu.const_smul (√w)⁻¹
  have h := added_info μ hu measurable_id hw
    ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp
      ((bounded_lp μ hu hb).const_smul (√w)⁻¹))
  rw [Measure.map_id] at h
  have he := Smoothed.entropyGiven_translate (μ := μ) measurable_id
    (measurable_const (a := (0 : Space n))) hm
  have hn : Smoothed.entropy (Measure.dirac (0 : Space n)) id = n/2 * (1+log (2*π)) := by
    rw [← OutputDivergence.noise_eq, OutputDivergence.noise]
    simp [Smoothed.entropy, Smoothed.density]
  simp only [id_eq, zero_add, entropyGiven_zero μ measurable_id, hn] at he
  rw [h.2, he]
  ring

theorem tag_average {ι : Type} [MeasurableSpace ι] (ν : Measure β) [IsProbabilityMeasure ν]
    (K : Kernel β (α × ι)) [IsMarkovKernel K]
    (hu : Measurable u) (hb : ∀ a, ‖u a‖ ≤ C) (hw : 0 < w) :
    (∫ y, 2 * (ListIndex.info (added (K y).fst u id w) (K y).fst).toReal ∂ν) =
    2 * Smoothed.conditional ν K (fun a => (√w)⁻¹ • u a.1) - n * (1+log (2*π)) := by
  let f : α × ι → Space n := fun a => (√w)⁻¹ • u a.1
  have hm : Measurable f := (hu.comp measurable_fst).const_smul (√w)⁻¹
  have hl : MemLp f 2 (K ∘ₘ ν) :=
    (bounded_lp (K ∘ₘ ν) (hu.comp measurable_fst) (fun a => hb a.1)).const_smul (√w)⁻¹
  have hi := Smoothed.conditional_integrable (ν := ν) (K := K) hm
    ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hl)
  have he (y) : 2 * (ListIndex.info (added (K y).fst u id w) (K y).fst).toReal =
    2 * Smoothed.entropy (K y) f - n * (1+log (2*π)) := by
    rw [tag_information _ hu hb hw, Measure.fst, entropy_map _ measurable_fst
      (show Measurable (fun a => (√w)⁻¹ • u a) from hu.const_smul (√w)⁻¹)]
    rfl
  simp_rw [he]
  rw [integral_sub (hi.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  rfl

end Six.SyncJoin
