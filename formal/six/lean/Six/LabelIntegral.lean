import Six.LabelOptimal
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! A label with an arbitrary observation space can compete in the
finite optimization. Its posterior mean and expected objective are
simultaneously attained by a finite decomposition. -/

noncomputable section
namespace Six.Label
open Letters Letters.Entropy MeasureTheory
open Letters.FiniteLabels (laws)

variable {ι α : Type} [Fintype ι] [Fintype α] {p : Law ι}
    {Ω : Type*} [MeasurableSpace Ω]

theorem integrable_posterior (ν : Measure Ω) [IsProbabilityMeasure ν]
    (posterior : Ω → Law ι) (hpost : Measurable (fun ω => (posterior ω).prob))
    {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f (laws ι)) :
    Integrable (fun ω => f (posterior ω).prob) ν := by
  let P (ω : Ω) := (posterior ω).prob
  have hc := compact_laws ι
  have hm : ∀ᵐ q ∂ν.map P, q ∈ laws ι := by
    refine (ae_map_iff hpost.aemeasurable hc.measurableSet).mpr ?_
    exact Filter.Eventually.of_forall fun ω => ⟨(posterior ω).nonneg, (posterior ω).total⟩
  have hi : IntegrableOn f (laws ι) (ν.map P) := hf.integrableOn_compact hc
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hi
  exact hi.comp_measurable hpost

theorem integral_mem_hull (ν : Measure Ω) [IsProbabilityMeasure ν]
    (posterior : Ω → Law ι) (hpost : Measurable (fun ω => (posterior ω).prob))
    (hbary : ∀ i, ∫ w, (posterior w).prob i ∂ν = p.prob i)
    {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f (laws ι)) :
    point p.prob (∫ w, f (posterior w).prob ∂ν) ∈ hull f := by
  let graph (w : Ω) := point (posterior w).prob (f (posterior w).prob)
  have hi (i : ι) : Integrable (fun ω => (posterior ω).prob i) ν :=
    integrable_posterior ν posterior hpost (continuous_apply i).continuousOn
  have hf' := integrable_posterior ν posterior hpost hf
  have hg (i : ι) : Integrable (graph · i) ν := (hi i).add hf'
  have he : point p.prob (∫ w, f (posterior w).prob ∂ν) = ∫ w, graph w ∂ν := by
    funext i
    rw [eval_integral hg]
    unfold graph point
    rw [integral_add (hi i) hf', hbary]
  rw [he]
  refine (convex_convexHull ℝ _).integral_mem (hull_compact hf).isClosed ?_
    (Integrable.of_eval hg)
  exact Filter.Eventually.of_forall fun w => point_mem (posterior w) f

theorem finite_posterior (ν : Measure Ω) [IsProbabilityMeasure ν]
    (posterior : Ω → Law ι) (hpost : Measurable (fun ω => (posterior ω).prob))
    (hbary : ∀ i, ∫ w, (posterior w).prob i ∂ν = p.prob i)
    {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f (laws ι)) :
    ∃ (β : Type) (_ : Fintype β) (t : Split p β),
      Fintype.card β ≤ Fintype.card ι + 1 ∧ (∀ b, 0 < t.weight.prob b) ∧
        t.avg f = ∫ w, f (posterior w).prob ∂ν :=
  split_of_point_mem (integral_mem_hull ν posterior hpost hbary hf)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {x : ι → E} {c : ℝ} {s : Split p α}

theorem Split.Optimal.integral (hs : s.Optimal x c)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (posterior : Ω → Law ι) (hpost : Measurable (fun ω => (posterior ω).prob))
    (hbary : ∀ i, ∫ w, (posterior w).prob i ∂ν = p.prob i) :
    c * (2 * (gaussian x p.prob - ∫ w, gaussian x (posterior w).prob ∂ν)) -
    (c - 1) * (2 * (disc p.prob - ∫ w, disc (posterior w).prob ∂ν)) ≤
    c * s.outputInfo x - (c - 1) * s.inputInfo := by
  have h := hs.dominates (integral_mem_hull ν posterior hpost hbary (continuousOn_payoff x c))
  have hd := integrable_posterior ν posterior hpost continuous_disc.continuousOn
  have hg := integrable_posterior ν posterior hpost (f := gaussian x)
    (FiniteLabels.continuousOn_entropy x)
  have he : (∫ w, payoff x c (posterior w).prob ∂ν) =
      (c-1) * (∫ w, disc (posterior w).prob ∂ν) -
        c * (∫ w, gaussian x (posterior w).prob ∂ν) := by
    unfold payoff
    rw [integral_sub (hd.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul]
  rw [he] at h
  rw [s.objective, show payoff x c p.prob = (c-1) * disc p.prob - c * gaussian x p.prob from rfl]
  linarith

end Six.Label
