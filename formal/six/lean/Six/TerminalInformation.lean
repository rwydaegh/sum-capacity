import Six.PilotCharge
import Six.FineReading

/-!
# Information in a terminal pilot fiber

The tag can be continuous. Only the symbol drawn conditionally on the
tag has to be finite. Restoring the tag mean cancels the translation
in the heated reading, leaving a difference of two mixture entropies.
-/

noncomputable section
namespace Six.FineBlock

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.ShiftLaw Real Label
open scoped ProbabilityTheory

variable {α β ι : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} {t : ℝ}

private theorem finite_gaussian {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {I : Ω → ι} (hI : Measurable I)
    (p : Law ι) (hp : μ.map I = p.dist) (z : ι → Space n) :
    Smoothed.entropy μ (z ∘ I) = gaussian z p.prob := by
  classical
  have he : (Smoothed.law μ I).prob = p.prob := by
    funext i
    change (μ.map I).real {i} = p.prob i
    have ha : p.dist {i} = ENNReal.ofReal (p.prob i) := by
      simp [Law.dist, Set.indicator, Set.mem_singleton_iff]
    rw [measureReal_def, hp, ha, ENNReal.toReal_ofReal (p.nonneg _)]
  rw [Smoothed.finite_entropy hI z, ← gaussian_eq, he]

/-- A factorization of the joint measure gives a common conditional
law for every finite Gaussian mixture built from the same symbols. -/
theorem conditional_gaussian (μ : Measure (α × ι)) [IsProbabilityMeasure μ]
    (P : Kernel α ι) [IsMarkovKernel P] (q : α → Law ι) (hP : ∀ a, P a = (q a).dist)
    (hfactor : μ = μ.fst ⊗ₘ P) (z : ι → Space n) :
    Smoothed.entropyGiven μ Prod.fst (z ∘ Prod.snd) =
      ∫ a, gaussian z (q a).prob ∂μ.fst := by
  let : Nonempty ι := Nonempty.map Prod.snd (nonempty_of_isProbabilityMeasure μ)
  have he : condDistrib Prod.snd Prod.fst μ =ᵐ[μ.map Prod.fst] P := by
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_fst measurable_snd ?_
    exact Measure.map_id.trans hfactor
  rw [Smoothed.entropyGiven_comp measurable_fst measurable_snd (measurable_of_finite z),
    Smoothed.conditional]
  refine integral_congr_ae ?_
  filter_upwards [he] with a ha
  exact finite_gaussian _ measurable_id (q a) (Measure.map_id.trans (ha.trans (hP a))) z

theorem observed_gaussian (X : ι → Space n) (K : Kernel β (α × ι)) [IsMarkovKernel K]
    {m : α → Space n} (hm : Measurable m) (y : β) (p : Law ι)
    (P : Kernel α ι) [IsMarkovKernel P] (q : α → Law ι) (hP : ∀ a, P a = (q a).dist)
    (ht : 0 < t) (hfactor : K y = (K y).fst ⊗ₘ P) (hsnd : (K y).snd = p.dist) :
    observed (heated X K hm t y) m =
      2 * (gaussian (units (√t) X) p.prob -
        ∫ a, gaussian (units (√t) X) (q a).prob ∂(K y).fst) := by
  have hi : Integrable ((fun i => ‖(√t)⁻¹ • X i‖^2) ∘ Prod.snd) (K y) :=
    Integrable.of_finite.comp_measurable measurable_snd
  have hk := FineInformation.added_info (K y) (X := X ∘ Prod.snd) (L := Prod.fst)
    ((measurable_of_finite X).comp measurable_snd) measurable_fst ht hi
  rw [observed, heated_restore, heated_fst, hk.2]
  change 2 * (Smoothed.entropy (K y) (units (√t) X ∘ Prod.snd) -
    Smoothed.entropyGiven (K y) Prod.fst (units (√t) X ∘ Prod.snd)) = _
  rw [finite_gaussian (K y) measurable_snd p hsnd,
    conditional_gaussian (K y) P q hP hfactor]

end Six.FineBlock

namespace Six.PilotCharge

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.ShiftLaw Real Label Comparison
open scoped ProbabilityTheory

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j) (T : ℝ) {t : ℝ}

/-- In a terminal fiber, the symbol marginal fixes the unconditional
entropy. The original tag table fixes the conditional entropy. -/
theorem observed_eq (y : Space d.dimK) (p : Law (Fin d.count)) (ht : 0 < t)
    (hfactor : terminalPrior x k d s h T y =
      (terminalPrior x k d s h T y).fst ⊗ₘ postKernel x k d s h)
    (hsnd : (terminalPrior x k d s h T y).snd = p.dist) :
    FineBlock.observed (heatedTrial x k d s h T t y) (tagMean x k d s) =
      2 * (gaussian (units (√t) d.symbol) p.prob -
        ∫ z, gaussian (units (√t) d.symbol) ((s z.1).post z.2).prob
          ∂(terminalPrior x k d s h T y).fst) :=
  FineBlock.observed_gaussian d.symbol (terminalPrior x k d s h T)
    (tagMean_meas x k d s h) y p (postKernel x k d s h) (fun z => (s z.1).post z.2)
    (postKernel_eq x k d s h) ht hfactor hsnd

end Six.PilotCharge
