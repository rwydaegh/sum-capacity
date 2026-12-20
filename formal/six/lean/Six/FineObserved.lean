import Six.FineReading
import Six.FineCoupled

/-! Identify the two readings of the coupling. On the true side the
observer sees the original word through noise. On the comparison side
the label determines the center of the Gaussian mixture. -/

noncomputable section

namespace Six.FineInformation

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
open scoped ENNReal ProbabilityTheory

variable {α : Type} [Fintype α] {n : ℕ} {t : ℝ} (x : Word n)

theorem sample_info [MeasurableSpace α] [MeasurableSingletonClass α] (s : Split x.p α)
    (ht : 0 < t) :
    let I := ListIndex.info (added (sample s) (x.X ∘ Prod.snd) Prod.fst t) s.weight.dist
    I ≠ ∞ ∧ 2 * I.toReal = s.outputInfo (units (√t) x.X) := by
  have hk := added_info (sample s) (X := x.X ∘ Prod.snd) (L := Prod.fst)
    (measurable_of_finite _) measurable_fst ht Integrable.of_finite
  rw [sample_fst] at hk
  refine ⟨hk.1, ?_⟩
  rw [hk.2]
  change 2 * (Smoothed.entropy (sample s) (units (√t) x.X ∘ Prod.snd) -
    Smoothed.entropyGiven (sample s) Prod.fst (units (√t) x.X ∘ Prod.snd)) = _
  rw [sample_entropy, sample_given, Split.outputInfo]
  simp only [gaussian_eq]

private theorem mean_noise :
    Smoothed.entropy (Measure.dirac (0 : Space n)) id = n/2 * (1 + log (2*π)) := by
  rw [← OutputDivergence.noise_eq, OutputDivergence.noise]
  simp [Smoothed.entropy, Smoothed.density]

theorem word_info (ht : 0 < t) :
    let I := ListIndex.info (added x.p.dist x.X id t) x.p.dist
    I ≠ ∞ ∧ 2 * I.toReal = x.H t - n*log t := by
  have hk := added_info x.p.dist (X := x.X) (L := id)
    (measurable_of_finite _) measurable_id ht Integrable.of_finite
  rw [Measure.map_id] at hk
  have he := Smoothed.entropyGiven_translate (μ := x.p.dist) measurable_id
    (measurable_const (a := (0 : Space n))) (measurable_of_finite (units (√t) x.X))
  simp only [id_eq, zero_add, entropyGiven_zero x.p.dist measurable_id, mean_noise] at he
  refine ⟨hk.1, ?_⟩
  rw [hk.2, x.H_eq_smoothed ht]
  change 2 * (Smoothed.entropy x.p.dist (units (√t) x.X) -
    Smoothed.entropyGiven x.p.dist id (units (√t) x.X)) = _
  rw [he]
  ring

end Six.FineInformation
