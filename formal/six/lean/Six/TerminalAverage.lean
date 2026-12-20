import Six.TerminalPrior
import Six.TerminalRefine
import Six.TerminalInformation
import Six.PilotClean

/-! Average the conditional information of the retained pilot and its
label. The law of this pair is independent of the additional pilot
noise, so only the first entropy varies with that noise. -/

noncomputable section
namespace Six.PilotCharge

open Letters Letters.Entropy Letters.Channel Letters.ShiftLaw
open Label Comparison MeasureTheory ProbabilityTheory Real

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j)
    {T t : ℝ}

/-- Integrating any continuous function of the finite posterior against
the retained tags recovers the original split average. -/
theorem terminal_tag_average (T : ℝ) {f : (Fin d.count → ℝ) → ℝ}
    (hf : ContinuousOn f (FiniteLabels.laws (Fin d.count))) :
    let g := fun z : Tag x d => f ((s z.1).post z.2).prob
    let a := fun y => ∫ z, g z ∂(terminalPrior x k d s h T y).fst
    Integrable a (terminalLaw x k d s h T) ∧
      (∫ y, a y ∂terminalLaw x k d s h T) =
        ∫ y, ∑ l, (s y).weight.prob l * f ((s y).post l).prob ∂law x k d := by
  intro g a
  have hp : Measurable (fun z : Tag x d => ((s z.1).post z.2).prob) :=
    measurable_from_prod_countable_left fun l =>
      (measurable_pi_apply l).comp h.measurable_post
  have hi : Integrable g (law x k d ⊗ₘ weights x k d s h) :=
    integrable_posterior _ (fun z : Tag x d => (s z.1).post z.2) hp hf
  have he : (∫ z, g z ∂law x k d ⊗ₘ weights x k d s h) =
      ∫ y, ∑ l, (s y).weight.prob l * f ((s y).post l).prob ∂law x k d := by
    rw [Measure.integral_compProd hi]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [weights_eq, Law.integral_dist]
    rfl
  rw [← terminal_tag_law x k d s h T, Measure.comp_eq_comp_const_apply] at hi he
  rw [Kernel.integral_comp hi, Kernel.const_apply] at he
  have hia := hi.integral_comp
  rw [Kernel.const_apply] at hia
  have ha : a = fun y => ∫ z, g z ∂((terminalPrior x k d s h T).map Prod.fst) y := by
    funext y
    rw [Kernel.map_apply _ measurable_fst]
    rfl
  rw [ha]
  exact ⟨hia,he⟩

/-- A normalized posterior supplied by the law of the terminal
observation can be averaged before or after rescaling that observation. -/
theorem trialInfo_integrate
    (μ : Measure (Space d.dimK)) [IsProbabilityMeasure μ]
    (p : Space d.dimK → Law (Fin d.count))
    (hp : Measurable (fun y => (p y).prob))
    {u : Space d.dimK → Space d.dimK}
    (hu : MeasurePreserving u (terminalLaw x k d s h T) μ)
    (hs : ∀ᵐ y ∂terminalLaw x k d s h T, (terminalPrior x k d s h T y).snd = (p (u y)).dist)
    (ht : 0 < t) :
    trialInfo x k d s h T t = 2 * ((∫ y, gaussian (units (√t) d.symbol) (p y).prob ∂μ) -
      ∫ y, ∑ l, (s y).weight.prob l * gaussian (units (√t) d.symbol) ((s y).post l).prob
        ∂law x k d) := by
  have ho : ∀ᵐ y ∂terminalLaw x k d s h T,
      FineBlock.observed (heatedTrial x k d s h T t y) (tagMean x k d s) =
        2 * (gaussian (units (√t) d.symbol) (p (u y)).prob -
          ∫ z, gaussian (units (√t) d.symbol) ((s z.1).post z.2).prob
            ∂(terminalPrior x k d s h T y).fst) := by
    filter_upwards [terminal_factor x k d s h T, hs] with y hy hs'
    exact observed_eq x k d s h T y _ ht hy hs'
  have hc : ContinuousOn (gaussian (units (√t) d.symbol)) (FiniteLabels.laws (Fin d.count)) :=
    FiniteLabels.continuousOn_entropy _
  have hi := integrable_posterior μ p hp hc
  obtain ⟨hj, he⟩ := terminal_tag_average x k d s h T hc
  have hi' := integrable_posterior (terminalLaw x k d s h T) (fun y => p (u y))
    (hp.comp hu.measurable) hc
  erw [trialInfo, integral_congr_ae ho, integral_const_mul, integral_sub hi' hj, he,
    hu.hasLaw.integral_comp hi.aestronglyMeasurable]


include h in
private theorem mid_unit (t : ℝ) :
    midInfo x k d s 1 t = bU x k d s t := by
  rw [bU_eq x k d s h.measurable_weight h.measurable_post]
  have hu : midCenters x d 1 = unitCenters x d := by
    funext i
    simp only [midCenters,units,sqrt_one,inv_one,one_smul]
  unfold midInfo midPrior midLaw
  rw [hu]
  rfl

include h in
private theorem mid_initial (t : ℝ) :
    midInfo x k d s k.θ t = ∫ y, outputInfo x k d s t y ∂law x k d := by
  have he : earlyBonus x k d k.θ t = 0 := sub_self _
  rw [midInfo_eq x k d s h.measurable_weight h.measurable_post, he, mul_zero, add_zero]



/-- The entropy difference at intermediate pilot heat. The posteriors
in the second term are exactly those used to choose the label. -/
theorem trialInfo_eq (hθ : 0 < k.θ) (hT : 0 ≤ T) (ht : 0 < t) :
    trialInfo x k d s h T t = 2 * ((∫ y, gaussian (units (√t) d.symbol)
      (midPrior x d (k.θ+T) y).prob ∂midLaw x d (k.θ+T)) -
      ∫ y, ∑ a, (s y).weight.prob a * gaussian (units (√t) d.symbol) ((s y).post a).prob
        ∂law x k d) := by
  exact trialInfo_integrate x k d s h (midLaw x d (k.θ+T)) (midPrior x d (k.θ+T))
    (midPrior_meas x d (k.θ+T))
    (terminal_normal x k d s h hθ hT) (terminal_snd x k d s h hθ hT) ht

theorem trialInfo_mid (hθ : 0 < k.θ) (hT : 0 ≤ T) (ht : 0 < t) :
    trialInfo x k d s h T t = midInfo x k d s (k.θ+T) t :=
  trialInfo_eq x k d s h hθ hT ht

/-- At unit pilot heat the trial information is precisely the charge
in the clean entropy identity. -/
theorem trialInfo_one (hθ : 0 < k.θ) (ht : 0 < t) :
    trialInfo x k d s h (1-k.θ) t = bU x k d s t := by
  rw [trialInfo_mid x k d s h hθ (sub_nonneg.mpr k.θ_le) ht,
    show k.θ + (1-k.θ) = 1 by ring, mid_unit x k d s h]

/-- At the initial heat the pilot is already given. Only the finite
random label contributes to the conditional information. -/
theorem trialInfo_zero (hθ : 0 < k.θ) (ht : 0 < t) :
    trialInfo x k d s h 0 t = ∫ y, outputInfo x k d s t y ∂law x k d := by
  rw [trialInfo_mid x k d s h hθ le_rfl ht, add_zero, mid_initial x k d s h]

end Six.PilotCharge
