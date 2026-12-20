import Six.OutputErrorBackward
import Six.FineBlockPilot
import Six.TerminalAverage

/-! # Comparisons averaged over a noisy pilot

The two ends of the interval use the same posterior of the tags.
Only the variance of the fresh noise on the mean changes.
-/

noncomputable section
namespace Six.OutputError

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs FineBlock FineInformation Real PilotCharge Comparison
open scoped ENNReal ProbabilityTheory

variable {α β κ ι : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [Fintype κ] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} (e : OrthonormalBasis κ ℝ (Space n)) {m : α → Space n}
    (X : ι → Space n) (K : Kernel β (α × ι)) [IsMarkovKernel K]
    (ν : Measure β) [IsProbabilityMeasure ν] {b w h t R : ℝ}

def meanInfo (e : OrthonormalBasis κ ℝ (Space n)) (K : Kernel β (α × ι))
    (ν : Measure β) (m : α → Space n) (w : ℝ) :=
  ∫ y, 2 * (ListIndex.info (block e (K y).fst m id (fun _ => w)) (K y).fst).toReal ∂ν

omit [StandardBorelSpace α] [Nonempty α] [IsProbabilityMeasure ν] in
theorem meanInfo_eq (hm : Measurable m) (t w : ℝ) :
    meanInfo e K ν m w =
      ∫ y, meanRead e (fun _ => w) (heated X K hm t y) m ∂ν := by
  simp only [meanInfo, meanRead, heated_fst]
  rfl

theorem backward_average (T : κ → ℝ) (hm : Measurable m) (hw : 0 < w)
    (hM : ∀ a, ‖m a‖^2 ≤ R) (hlow : ∀ i, w ≤ T i)
    (hub : ∀ i, T i ≤ b) (hb : 0 ≤ b)
    (hd : (∫⁻ y, divergence e T (heated X K hm w y) ∂ν) ≠ ∞)
    (hh : 0 < h) :
    (∫ y, observed (heated X K hm (w+h) y) m ∂ν) ≤ meanInfo e K ν m w +
      b * (∫⁻ y, divergence e T (heated X K hm w y) ∂ν).toReal / h := by
  let Y := heated X K hm w
  have hD := measurable_divergence e T Y
  have hi := integrable_toReal_of_lintegral_ne_top hD.aemeasurable hd
  have hcap (y) := mean_cap e (Y y).fst hm hw hM
  have hu : Integrable (fun y => meanRead e (fun _ => w) (Y y) m) ν := by
    refine (integrable_const (2 * (ENNReal.ofReal (R/(2*w))).toReal)).mono'
      (measurable_meanRead e (fun _ => w) Y hm).aestronglyMeasurable ?_
    refine ae_of_all _ fun y => ?_
    rw [meanRead,Real.norm_of_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg)]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcap y)) zero_le_two
  rw [meanInfo_eq e X K ν hm w w, ← integral_toReal hD.aemeasurable
    (ae_lt_top hD hd), ← integral_const_mul, ← integral_div, ← integral_add hu
    ((hi.const_mul b).div_const h)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ =>
    mul_nonneg zero_le_two ENNReal.toReal_nonneg) (hu.add ((hi.const_mul b).div_const h)) ?_
  filter_upwards [ae_lt_top hD hd] with y hy
  have hc := backward e T (Y y) hm hw hlow hub hb
    (ENNReal.ofReal_toReal hy.ne).symm.le ENNReal.toReal_nonneg
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcap y)) hh
  have hz : Measurable (X ∘ (Prod.snd : α × ι → ι)) :=
    (measurable_of_finite X).comp measurable_snd
  rw [FineBlock.observed,heated_restore,heated_fst]
  unfold Y at hc
  rw [heated_restore, extend_added _ hz measurable_fst hw.le hh.le,heated_fst] at hc
  exact hc

theorem forward_average (T : κ → ℝ) (hm : Measurable m) (ht : 0 < t)
    (hlow : ∀ i, 0 < T i) (hub : ∀ i, T i ≤ b) (hb : 0 ≤ b)
    (hd : (∫⁻ y, divergence e T (heated X K hm t y) ∂ν) ≠ ∞)
    (hh : 0 < h) (hw : ∀ i, T i + h ≤ w) :
    meanInfo e K ν m w ≤ (∫ y, observed (heated X K hm t y) m ∂ν) +
      b * (∫⁻ y, divergence e T (heated X K hm t y) ∂ν).toReal / h := by
  have hD := measurable_divergence e T (heated X K hm t)
  obtain ⟨_,he,hc⟩ := forward_conditional ν e T (heated X K hm t) hm hlow hub hb hd
    (source_finite X K hm ht ν) hh hw
  rw [meanInfo_eq e X K ν hm t w, ← integral_toReal hD.aemeasurable (ae_lt_top hD hd)]
  exact he.trans (mean hc hh)

end Six.OutputError
