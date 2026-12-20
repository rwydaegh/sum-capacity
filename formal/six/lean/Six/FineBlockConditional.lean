import Six.FineBlockKernel

/-! A side observation selects a conditional joint distribution of
the label and its heated residual. Averaging the forward comparison
does not require a finite set of labels or side observations. -/
noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
  FineInformation
open scoped ENNReal ProbabilityTheory

variable {α β κ : Type} [MeasurableSpace α] [MeasurableSpace β] [Fintype κ]
    {n : ℕ} {b h w : ℝ} (ν : Measure β) [IsProbabilityMeasure ν]

theorem average_ae {U V C : β → ℝ} (hu : Integrable U ν) (hv : Integrable V ν)
    (hc : Integrable C ν) (hs : ∀ᵐ i ∂ν, Continuation (U i) (V i) h (C i)) :
    Continuation (∫ i, U i ∂ν) (∫ i, V i ∂ν) h (∫ i, C i ∂ν) := by
  classical
  obtain ⟨j,hj⟩ := hs.exists
  let f (i : β) := if Continuation (U i) (V i) h (C i) then i else j
  have he (F : β → ℝ) : F =ᵐ[ν] F ∘ f := by
    filter_upwards [hs] with i hi
    simp only [Function.comp_apply, f, ite_eq_left hi]
  rw [integral_congr_ae (he U), integral_congr_ae (he V), integral_congr_ae (he C)]
  refine Continuation.average ν (hu.congr (he U)) (hv.congr (he V)) (hc.congr (he C)) ?_
  intro i
  simp only [Function.comp_apply, f]
  split <;> assumption

variable [StandardBorelSpace α] [Nonempty α]
  (e : OrthonormalBasis κ ℝ (Space n)) (T : κ → ℝ)
  (K : Kernel β (α × Space n)) [IsMarkovKernel K]

theorem forward_conditional {m : α → Space n} (hm : Measurable m)
    (ht : ∀ i, 0 < T i) (hub : ∀ i, T i ≤ b) (hb : 0 ≤ b)
    (hd : (∫⁻ i, divergence e T (K i) ∂ν) ≠ ∞)
    (hf : (∫⁻ i, ListIndex.info (restore (K i) m) (K i).fst ∂ν) ≠ ∞)
    (hh : 0 < h) (hw : ∀ i, T i + h ≤ w) :
    ∃ U, (∫ i, meanRead e (fun _ => w) (K i) m ∂ν) ≤ U ∧
      Continuation (∫ i, observed (K i) m ∂ν) U h
        (b * ∫ i, (divergence e T (K i)).toReal ∂ν) := by
  let X i := observed (K i) m
  let D i := (divergence e T (K i)).toReal
  let A i := meanRead e (fun j => T j+h) (K i) m
  let W i := meanRead e (fun _ => w) (K i) m
  have hD := measurable_divergence e T K
  have hX := measurable_restored K hm
  have hi : Integrable D ν := integrable_toReal_of_lintegral_ne_top hD.aemeasurable hd
  have hx : Integrable X ν :=
    (integrable_toReal_of_lintegral_ne_top hX.aemeasurable hf).const_mul 2
  have ha : ∀ᵐ i ∂ν, W i ≤ A i ∧ Continuation (X i) (A i) h (b*D i) := by
    filter_upwards [ae_lt_top hD hd, ae_lt_top hX hf] with i hd' hf'
    have he : divergence e T (K i) ≤ ENNReal.ofReal (D i) :=
      (ENNReal.ofReal_toReal hd'.ne).symm.le
    exact forward e T (K i) hm ht hub hb he ENNReal.toReal_nonneg hf'.ne hh hw
  have hu : Integrable A ν := by
    refine (hx.add ((hi.const_mul b).div_const h)).mono'
      (measurable_meanRead e (fun j => T j+h) K hm).aestronglyMeasurable ?_
    filter_upwards [ha] with i hi'
    have hpos : 0 ≤ A i := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    exact mean hi'.2 hh
  have hv : Integrable W ν := by
    refine hu.mono' (measurable_meanRead e (fun _ => w) K hm).aestronglyMeasurable ?_
    filter_upwards [ha] with i hi'
    have hpos : 0 ≤ W i := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    exact hi'.1
  refine ⟨_, integral_mono_ae hv hu (ha.mono fun _ hi' => hi'.1), ?_⟩
  rw [← integral_const_mul]
  exact average_ae ν hx hu (hi.const_mul b) (ha.mono fun _ hi' => hi'.2)

end Six.FineBlock
