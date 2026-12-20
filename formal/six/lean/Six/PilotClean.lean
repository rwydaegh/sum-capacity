import Six.PilotChain
import Six.PilotDeviation
import Six.FineProfile
import Six.LabelIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The clean observation in the direct coordinates. A late pilot
forgets information from the early pilot. This change contributes a
nonnegative term that decreases as the other reading is heated. -/

noncomputable section

namespace Six.PilotCharge

open Letters Letters.Entropy Letters.Channel Letters.ShiftLaw
open Six.Label Six.Comparison
open MeasureTheory ProbabilityTheory Real Finset

section Refinement

variable {ι α : Type} [Fintype ι] [Fintype α] {m : ℕ}

private theorem split_heat (p : Law ι) (s : Split p α) (z : ι → Space m) :
    AntitoneOn (fun t => s.outputInfo (units (√t) z)) (Set.Ioi 0) := by
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let w : Word m := {
    I := ι
    p := p
    X := center p z
    centered := by simp only [center,smul_sub,sum_sub_distrib,← sum_smul,p.total,one_smul,sub_self] }
  have he (t : ℝ) : s.outputInfo (units (√t) w.X) = s.outputInfo (units (√t) z) := by
    let a := (√t)⁻¹ • (∑ i, p.prob i • z i)
    have h : units (√t) w.X = fun i => units (√t) z i - a := by
      funext i
      exact smul_sub _ _ _
    rw [h]
    simp only [Split.outputInfo, gaussian_eq, entropy_sub]
  have ha := (FineInformation.profile w s (q := 0) le_rfl zero_le_one).b_anti
  exact (funext he : (fun t => s.outputInfo (units (√t) w.X)) =
    (fun t => s.outputInfo (units (√t) z))) ▸ ha

variable {Y : Type} [MeasurableSpace Y] {μ ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p q : Y → Law ι} {κ : Kernel Y Y} [IsMarkovKernel κ]

/-- It suffices to check a continuous payoff under each finite split.
For each observation separately the finite convex hull captures
the posterior barycentre and the value of the payoff at once. -/
private theorem avg_le_of_split
    (hp : Measurable (fun y => (p y).prob)) (hq : Measurable (fun y => (q y).prob))
    (hm : κ ∘ₘ μ = ν)
    (hb : ∀ᵐ u ∂μ, ∀ i, ∫ y, (q y).prob i ∂κ u = (p u).prob i)
    {F : (ι → ℝ) → ℝ} (hf : ContinuousOn F (FiniteLabels.laws ι))
    (hs : ∀ (a : Law ι) {β : Type} [Fintype β] (t : Split a β), t.avg F ≤ F a.prob) :
    (∫ y, F (q y).prob ∂ν) ≤ ∫ u, F (p u).prob ∂μ := by
  have hi := integrable_posterior ν q hq hf
  have hj := integrable_posterior μ p hp hf
  rw [← hm, Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi]
  refine integral_mono_ae hi.integral_comp hj ?_
  rw [Kernel.const_apply]
  filter_upwards [hb] with u hu
  obtain ⟨β, _, t, _, _, h⟩ := finite_posterior (κ u) q hq (p := p u) hu hf
  exact h ▸ hs (p u) t

/-- Forgetting a part of the conditioning signal makes the second
reading more uncertain. The entropy increase decreases with its heat.
The same posterior kernel is used for both heats. -/
theorem conditional_bonus (z : ι → Space m)
    (hp : Measurable (fun y => (p y).prob)) (hq : Measurable (fun y => (q y).prob))
    (hm : κ ∘ₘ μ = ν)
    (hb : ∀ᵐ u ∂μ, ∀ i, ∫ y, (q y).prob i ∂κ u = (p u).prob i) :
    let B := fun t => (∫ y, gaussian (units (√t) z) (p y).prob ∂μ) -
      (∫ y, gaussian (units (√t) z) (q y).prob ∂ν)
    (∀ t, 0 ≤ B t) ∧ AntitoneOn B (Set.Ioi 0) := by
  let G := fun t => gaussian (units (√t) z)
  have hc (t : ℝ) : ContinuousOn (G t) (FiniteLabels.laws ι) :=
    FiniteLabels.continuousOn_entropy _
  constructor
  · intro t
    apply sub_nonneg.mpr
    apply avg_le_of_split hp hq hm hb (hc t)
    intro a β _ s
    have hh := s.outputInfo_nonneg (units (√t) z)
    change 0 ≤ 2 * (G t a.prob - s.avg (G t)) at hh
    linarith
  · intro t ht u hu htu
    have hi := avg_le_of_split hp hq hm hb ((hc t).sub (hc u)) (by
      intro a β _ s
      have hh := split_heat a s z ht hu htu
      change 2 * (G u a.prob - s.avg (G u)) ≤ 2 * (G t a.prob - s.avg (G t)) at hh
      simp only [Split.avg, Pi.sub_apply, mul_sub, sum_sub_distrib] at hh ⊢
      linarith)
    simp only [Pi.sub_apply] at hi
    rw [integral_sub (integrable_posterior ν q hq (hc t)) (integrable_posterior ν q hq (hc u)),
      integral_sub (integrable_posterior μ p hp (hc t)) (integrable_posterior μ p hp (hc u))] at hi
    change (∫ y, G u (p y).prob ∂μ) - (∫ y, G u (q y).prob ∂ν) ≤
      (∫ y, G t (p y).prob ∂μ) - (∫ y, G t (q y).prob ∂ν)
    linarith

end Refinement

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x)
    (s : Labels x k d)

theorem measured_output
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) (t : ℝ) :
    Integrable (outputInfo x k d s t) (law x k d) := by
  have hm : Measurable (fun y => (prior x k d y).prob) :=
    (pilotPrior_continuous x.p (centers x k d) d.code).measurable
  have hc := FiniteLabels.continuousOn_entropy (units (√t) d.symbol)
  have ha := integrable_posterior (law x k d) (prior x k d) hm hc
  have hb := integrable_avg s (law x k d) hw hp hc
  exact (ha.sub hb).const_mul 2

private theorem unit_signal :
    units (√(1 : ℝ)) d.symbol = d.symbol := by
  funext i
  simp [units]

private theorem at_pilot (y : Space d.dimK) :
    postH x k d s y + outputInfo x k d s 1 y =
      2 * gaussian d.symbol (prior x k d y).prob - d.dimV * (1 + log (2 * π)) := by
  unfold postH outputInfo Split.outputInfo
  rw [unit_signal]
  simp only [gaussian_eq, mul_sub, sum_sub_distrib,
    mul_left_comm ((s y).weight.prob _) 2, ← mul_sum, ← sum_mul, (s y).weight.total]
  ring

theorem given_after_label
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) :
    givenH x d (centers x k d) = (∫ y, postH x k d s y ∂law x k d) +
      (∫ y, outputInfo x k d s 1 y ∂law x k d) := by
  have hi : Integrable (fun y => gaussian d.symbol (prior x k d y).prob) (law x k d) :=
    integrable_given x d (centers x k d)
  rw [← integral_add (integrable_postH x k d s hw hp) (measured_output x k d s hw hp 1)]
  simp_rw [at_pilot]
  rw [integral_sub (hi.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  rfl

theorem clean_chain
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) :
    x.H 1 = pilotH x d + (∫ y, postH x k d s y ∂law x k d) + bU x k d s 1 := by
  have hg : givenH x d (unitCenters x d) = givenH x d (centers x k d) +
      2 * bonus x k d 1 := by
    unfold bonus
    rw [unit_signal]
    unfold givenH unitCenters prior law cleanLaw cleanPrior
    ring
  rw [given_after_label x k d s hw hp] at hg
  rw [bU]
  linarith only [pilot_chain x d, hg]

/-- Clean entropy identity. The same label tables determine all the
moment corrections, the unit-heat divergence and the information charge. -/
theorem clean (E : Finset (Fin d.dimV)) {q : ℝ} (hq : 0 ≤ q)
    (hQ : ∀ l, d.Q l = if l ∈ E then q else 0)
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) :
    x.H 1 = pilotH x d + E.card*log (1+q) +
      ((∫ y, partEnergy x k d s E y ∂law x k d) - E.card*q)/(1+q) +
      (∫ y, partEnergy x k d s Eᶜ y ∂law x k d) -
      (∫ y, deviation x k d s 1 y ∂law x k d) + bU x k d s 1 := by
  rw [clean_chain x k d s hw hp, average_postH x k d s E hq hQ hw hp]
  ring

theorem measured_input
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) :
    Integrable (inputInfo x k d s) (law x k d) := by
  have hm : Measurable (fun y => (prior x k d y).prob) :=
    (pilotPrior_continuous x.p (centers x k d) d.code).measurable
  have ha := integrable_posterior (law x k d) (prior x k d) hm continuous_disc.continuousOn
  have hb := integrable_avg s (law x k d) hw hp continuous_disc.continuousOn
  exact (ha.sub hb).const_mul 2

theorem output_anti
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) :
    AntitoneOn (fun t => ∫ y, outputInfo x k d s t y ∂law x k d) (Set.Ioi 0) := by
  intro t ht u hu htu
  exact integral_mono (measured_output x k d s hw hp u) (measured_output x k d s hw hp t)
    fun y => split_heat (prior x k d y) (s y) d.symbol ht hu htu

/-- At every noise level the charge equals the information about the
second observation beyond what its late pilot already discloses. -/
theorem bU_eq
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) (t : ℝ) :
    bU x k d s t = 2 * ((∫ y, gaussian (units (√t) d.symbol)
      (cleanPrior x d y).prob ∂cleanLaw x d) -
      ∫ y, ∑ a, (s y).weight.prob a * gaussian (units (√t) d.symbol) ((s y).post a).prob
        ∂law x k d) := by
  have hm : Measurable (fun y => (prior x k d y).prob) :=
    (pilotPrior_continuous x.p (centers x k d) d.code).measurable
  have hc : ContinuousOn (gaussian (units (√t) d.symbol)) (FiniteLabels.laws (Fin d.count)) :=
    FiniteLabels.continuousOn_entropy _
  have hi := integrable_posterior (law x k d) (prior x k d) hm hc
  have hj := integrable_avg s (law x k d) hw hp hc
  unfold bU bonus outputInfo Split.outputInfo
  rw [integral_const_mul, integral_sub hi hj]
  ring

private theorem bonus_of_refinement {κ : Kernel (Space d.dimK) (Space d.dimK)}
    [IsMarkovKernel κ] (hm : κ ∘ₘ cleanLaw x d = law x k d)
    (hb : ∀ᵐ u ∂cleanLaw x d, ∀ i, ∫ y, (prior x k d y).prob i ∂κ u =
      (cleanPrior x d u).prob i) :
    (∀ t, 0 ≤ bonus x k d t) ∧ AntitoneOn (bonus x k d) (Set.Ioi 0) := by
  have hp : Measurable (fun y => (cleanPrior x d y).prob) :=
    (pilotPrior_continuous x.p (unitCenters x d) d.code).measurable
  have hq : Measurable (fun y => (prior x k d y).prob) :=
    (pilotPrior_continuous x.p (centers x k d) d.code).measurable
  exact conditional_bonus d.symbol hp hq hm hb

theorem bonus_bounds (hθ : 0 < k.θ) :
    (∀ t, 0 ≤ bonus x k d t) ∧ AntitoneOn (bonus x k d) (Set.Ioi 0) := by
  obtain ⟨κ, _, hm, hb⟩ := refinement x k d hθ
  exact bonus_of_refinement x k d hm hb

theorem output_le_bU (hθ : 0 < k.θ) (t : ℝ) :
    (∫ y, outputInfo x k d s t y ∂law x k d) ≤ bU x k d s t :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) ((bonus_bounds x k d hθ).1 t))

theorem bU_nonneg (hθ : 0 < k.θ) (t : ℝ) : 0 ≤ bU x k d s t :=
  (integral_nonneg (fun y => (s y).outputInfo_nonneg (units (√t) d.symbol))).trans
    (output_le_bU x k d s hθ t)

theorem bU_anti (hθ : 0 < k.θ)
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) :
    AntitoneOn (bU x k d s) (Set.Ioi 0) := by
  intro t ht u hu htu
  exact add_le_add (output_anti x k d s hw hp ht hu htu)
    (mul_le_mul_of_nonneg_left ((bonus_bounds x k d hθ).2 ht hu htu) (by norm_num))

/-- The measured loss after the later pilot pays for the same heat
increment after the early pilot. -/
theorem drop (hθ : 0 < k.θ) {ξ : ℝ} (hξ : 0 < ξ) :
    (∫ y, outputInfo x k d s 1 y ∂law x k d) -
      (∫ y, outputInfo x k d s (1+ξ) y ∂law x k d) ≤
        bU x k d s 1 - bU x k d s (1+ξ) := by
  have hh : bonus x k d (1+ξ) ≤ bonus x k d 1 :=
    (bonus_bounds x k d hθ).2 (Set.mem_Ioi.mpr zero_lt_one)
      (Set.mem_Ioi.mpr (by positivity)) (by linarith)
  unfold bU
  linarith

end Six.PilotCharge
