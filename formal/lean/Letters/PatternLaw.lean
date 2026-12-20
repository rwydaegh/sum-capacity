import Letters.MarkFisher
import Letters.MarkPrediction
import Mathlib.Probability.ConditionalExpectation

/-! The finite law in the entropy calculation comes from the same
independent uniform draws as the decoder. We identify the probabilities
of joint events involving a mark pattern and an observation. -/
noncomputable section

namespace Letters.PatternLaw
open MeasureTheory ProbabilityTheory Set Real Ensemble Marks MarkFisher MarkMoment MarkPrediction
open scoped InnerProductSpace

theorem bit_probability (x b t : ℝ) (d : Bool) :
    uniform.real {u : ℝ | decide (u < mark x b t) = d} = bitProb x b d t := by
  let p := mark x b t
  have hp : 0 ≤ p := (mark_pos x b t).le
  have hu : p ≤ 1 := mark_le_one x b t
  have he : Iio p ∩ Icc (0:ℝ) 1 = Ico 0 p := by
    ext u
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.le.trans hu⟩⟩
  have hl : uniform.real (Iio p) = p := by
    rw [Measure.real, uniform, Measure.restrict_apply measurableSet_Iio, he,
      Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hp]
  cases d
  · have hs : {u : ℝ | decide (u < mark x b t) = false} = (Iio p)ᶜ := by
      ext u
      simp [p]
    rw [hs, measureReal_compl measurableSet_Iio, hl, probReal_univ]
    rfl
  · have hs : {u : ℝ | decide (u < mark x b t) = true} = Iio p := by
      ext u
      simp [p]
    rw [hs]
    exact hl

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem draw_probability (x b : ℝ) (e : ι → E) (d : ι → Bool) (z : E) :
    (draws ι).real {u | bits x b e z u = d} = likelihood x b e d z := by
  let sets := fun i => {u : ℝ | decide (u < mark x b ⟪e i,z⟫_ℝ) = d i}
  have he : {u | bits x b e z u = d} = Set.pi univ sets := by
    ext u
    simp [bits, Set.mem_pi, sets, funext_iff]
  rw [Measure.real, he, draws, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => bit_probability x b _ (d i)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem joint (x b : ℝ) (e : ι → E) (d : ι → Bool) {s : Set (E × E)}
    (hs : MeasurableSet s) :
    ((pair E).prod (draws ι)).real {ω | ω.1 ∈ s ∧ bits x b e ω.1.1 ω.2 = d} =
      ∫ ω in s, likelihood x b e d ω.1 ∂pair E := by
  let A : Set ((E × E) × (ι → ℝ)) := {ω | ω.1 ∈ s ∧ bits x b e ω.1.1 ω.2 = d}
  have ha : MeasurableSet A := by
    change MeasurableSet ((Prod.fst ⁻¹' s) ∩
      {ω : (E × E) × (ι → ℝ) | bits x b e ω.1.1 ω.2 = d})
    refine (hs.preimage measurable_fst).inter ?_
    have he : {ω : (E × E) × (ι → ℝ) | bits x b e ω.1.1 ω.2 = d} =
        ⋂ i, {ω | bits x b e ω.1.1 ω.2 i = d i} := by
      ext ω
      simp [funext_iff]
    rw [he]
    apply MeasurableSet.iInter
    intro i
    have hm : MeasurableSet {ω : (E × E) × (ι → ℝ) | ω.2 i < mark x b ⟪e i,ω.1.1⟫_ℝ} :=
      measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) (by unfold mark; fun_prop)
    cases d i
    · simp only [bits, decide_eq_false_iff_not]
      exact hm.compl
    · simp only [bits, decide_eq_true_eq]
      exact hm
  rw [← integral_indicator_one ha, ← integral_indicator hs]
  refine (integral_prod (A.indicator 1) ((integrable_const (1:ℝ)).indicator ha)).trans ?_
  apply integral_congr_ae
  filter_upwards with ω
  have hm : MeasurableSet {u | (ω,u) ∈ A} :=
    ha.preimage (measurable_const.prodMk measurable_id)
  have he : (∫ u, A.indicator (1 : (E × E) × (ι → ℝ) → ℝ) (ω,u) ∂draws ι) =
      (draws ι).real {u | (ω,u) ∈ A} := by
    rw [← integral_indicator_one hm]
    apply integral_congr_ae
    filter_upwards with u
    by_cases h : (ω,u) ∈ A <;> simp [indicator,h]
  rw [he]
  by_cases h : ω ∈ s
  · simpa [A,h] using draw_probability x b e d ω.1
  · simp [A,h]

/-- For every observable event, integration of the conditional probabilities
used in the entropy gives the joint probability under the sampling law. -/
theorem conditional (x b ρ c : ℝ) (e : ι → E) (d : ι → Bool) {s : Set E}
    (hs : MeasurableSet s) :
    ((pair E).prod (draws ι)).real
      {ω | noisy ρ c ω.1 ∈ s ∧ bits x b e ω.1.1 ω.2 = d} =
      ∫ ω in noisy ρ c ⁻¹' s, ((pair E)[(fun y => likelihood x b e d y.1) |
        observed E ρ c]) ω ∂pair E := by
  have hm : Measurable (noisy (E := E) ρ c) := by unfold noisy; fun_prop
  have ho : Measurable[observed E ρ c] (noisy (E := E) ρ c) := Measurable.of_comap_le le_rfl
  refine (joint x b e d (hs.preimage hm)).trans ?_
  exact (setIntegral_condExp hm.comap_le (fst_law.integrable_comp (likelihood_integrable x b e d))
    (hs.preimage ho)).symm

theorem independent_prediction (x b : ℝ) (e : ι → E) (d : ι → Bool) :
    (pair E)[(fun y => likelihood x b e d y.1) | observed E 0 1] =ᵐ[pair E]
      fun _ => evidence x b e d := by
  have hm : Measurable (likelihood x b e d) :=
    measurable_likelihood_of_projections x b e d (Z := id)
      (fun i => measurable_const.inner measurable_id)
  have hn : noisy (E := E) 0 1 = Prod.snd := by ext ω; simp [noisy]
  unfold observed
  rw [hn]
  have hi : IndepFun (fun ω : E × E => likelihood x b e d ω.1) Prod.snd (pair E) :=
    indepFun_prod hm measurable_id
  have h₁ : Measurable (fun ω : E × E => likelihood x b e d ω.1) :=
    hm.comp measurable_fst
  have h₂ : Measurable (Prod.snd : E × E → E) := measurable_snd
  have hh := condExp_indep_eq (μ := pair E) (f := fun ω => likelihood x b e d ω.1)
    h₁.comap_le h₂.comap_le (Measurable.of_comap_le le_rfl).stronglyMeasurable hi
  refine hh.trans ?_
  filter_upwards with ω
  exact fst_law.integral_comp hm.aestronglyMeasurable

/-- Subtracting the two prediction costs removes the entropy conditional
on the private vector. The remaining information is the entropy of the
marks minus their conditional entropy given the noisy observation. -/
theorem prediction_gain [DecidableEq ι] (x b ρ c : ℝ) (e : ι → E) :
    let r := fun d => (pair E)[(fun y => likelihood x b e d y.1) | observed E ρ c]
    loss x b e 0 1 - loss x b e ρ c =
      (∫ ω, ∑ d, r d ω * log (r d ω) ∂pair E) -
        ∑ d, evidence x b e d * log (evidence x b e d) := by
  let r₀ := fun d => (pair E)[(fun y => likelihood x b e d y.1) | observed E 0 1]
  have hr : ∀ᵐ ω ∂pair E, ∀ d, r₀ d ω = evidence x b e d :=
    ae_all_iff.mpr (independent_prediction x b e)
  have he : (∫ ω, ∑ d, r₀ d ω * log (r₀ d ω) ∂pair E) =
      ∑ d, evidence x b e d * log (evidence x b e d) := by
    calc
      _ = ∫ _ : E × E, ∑ d, evidence x b e d * log (evidence x b e d) ∂pair E := by
          apply integral_congr_ae
          filter_upwards [hr] with ω h
          simp only [h]
      _ = _ := by simp
  dsimp only [loss]
  rw [← he]
  ring

end Letters.PatternLaw
