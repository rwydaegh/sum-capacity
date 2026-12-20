import Letters.LogisticCost
import Letters.ConditionalCost
import Letters.MarkMoment

/-! Conditional entropy of the vector of marks. We observe a noisy copy
of the source vector. A predictor that applies the same logistic law to
the observation gives a bound without differentiating a smoothed density. -/
noncomputable section

namespace Letters.MarkPrediction
open MeasureTheory ProbabilityTheory Real Finset Marks MarkMoment
open scoped InnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev observed (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ρ c : ℝ) :=
  MeasurableSpace.comap (noisy (E := E) ρ c) (inferInstance : MeasurableSpace E)

/-- Difference between the entropy of the pattern given the observation
and its entropy given the private vector itself. -/
def loss [DecidableEq ι] (x b : ℝ) (e : ι → E) (ρ c : ℝ) :=
  let p := fun d (ω : E × E) => likelihood x b e d ω.1
  let r := fun d => (pair E)[p d | observed E ρ c]
  (∫ ω, ∑ d, p d ω * log (p d ω) ∂pair E) -
    (∫ ω, ∑ d, r d ω * log (r d ω) ∂pair E)

variable {x b ρ c : ℝ}

def term (x b ρ c : ℝ) (d : E) (ω : E × E) :=
  2*x*mark x b ⟪d,ω.1⟫_ℝ * (⟪d,ω.1⟫_ℝ - ⟪d,noisy ρ c ω⟫_ℝ) +
    logPartition x b ⟪d,noisy ρ c ω⟫_ℝ - logPartition x b ⟪d,ω.1⟫_ℝ

theorem single {d : E} (hd : ‖d‖ = 1) (hb : 1 ≤ b) (hx : b ≤ 2*x)
    (hr : ρ ≤ 1) (hs : ρ^2 + c^2 = 1) :
    Integrable (term x b ρ c d) (pair E) ∧
    (∫ ω, term x b ρ c d ω ∂pair E) ≤
      2*x * ((1-ρ) * ((b+1) * exp (-(b^2)/2))) := by
  have hu := Projection.fixed hd (fst_law (E := E))
  have hv := noise_law hd hs
  have hi : Integrable (fun ω : E × E => ⟪d,ω.1⟫_ℝ) (pair E) := hu.integrable_comp normal_integrable
  have hj : Integrable (fun ω : E × E => ⟪d,noisy ρ c ω⟫_ℝ) (pair E) := hv.integrable_comp normal_integrable
  have ht := (mark_mul hu (hi.sub' hj) x b).const_mul (2*x)
  have hy := integrable_logPartition x b hj
  have hz := integrable_logPartition x b hi
  have hp := integrable_logPartition x b normal_integrable
  unfold term
  simp only [mul_assoc (2*x)]
  refine ⟨(ht.add hy).sub hz, ?_⟩
  have hsum : Integrable (fun ω : E × E =>
      2*x * (mark x b ⟪d,ω.1⟫_ℝ * (⟪d,ω.1⟫_ℝ - ⟪d,noisy ρ c ω⟫_ℝ)) +
        logPartition x b ⟪d,noisy ρ c ω⟫_ℝ) (pair E) := ht.add hy
  have hv' := hv.integral_comp hp.aestronglyMeasurable
  have hu' := hu.integral_comp hp.aestronglyMeasurable
  simp only [Function.comp_def] at hv' hu'
  rw [integral_sub hsum hz, integral_add ht hy, integral_const_mul, hv', hu',
    add_sub_cancel_right]
  exact mul_le_mul_of_nonneg_left (projection hd hb hx hr c) (by linarith)

theorem bound [DecidableEq ι] (e : ι → E) (he : ∀ i, ‖e i‖ = 1)
    (hb : 1 ≤ b) (hx : b ≤ 2*x) (hr : ρ ≤ 1) (hs : ρ^2 + c^2 = 1) :
    0 ≤ loss x b e ρ c ∧ loss x b e ρ c ≤
      Fintype.card ι * (2*x * ((1-ρ) * ((b+1) * exp (-(b^2)/2)))) := by
  let p := fun d (ω : E × E) => likelihood x b e d ω.1
  let q := fun d (ω : E × E) => likelihood x b e d (noisy ρ c ω)
  have hm : observed E ρ c ≤ (inferInstance : MeasurableSpace (E × E)) :=
    (show Measurable (noisy (E := E) ρ c) by unfold noisy; fun_prop).comap_le
  have hobs : Measurable[observed E ρ c] (noisy (E := E) ρ c) := Measurable.of_comap_le le_rfl
  have hp (d : ι → Bool) : Measurable (p d) :=
    measurable_likelihood_of_projections x b e d (Z := Prod.fst)
      (fun _ => measurable_const.inner measurable_fst)
  have hq (d : ι → Bool) : Measurable[observed E ρ c] (q d) :=
    measurable_likelihood_of_projections (mΩ := observed E ρ c) x b e d (Z := noisy ρ c)
      (fun i => hobs.const_inner (c := e i))
  have ht (d : ι → Bool) : Integrable (fun ω => log (q d ω)) (pair E) :=
    integrable_log_likelihood x b e d (Z := noisy ρ c)
      (fun i => (noise_law (he i) hs).integrable_comp normal_integrable)
  obtain ⟨hl,hu⟩ := ConditionalCost.sandwich (m := observed E ρ c) (μ := pair E) hm p q
    (fun _ _ => likelihood_pos _ _ _ _ _) (fun _ => likelihood_sum _ _ _ _) hp
    (fun _ _ => likelihood_pos _ _ _ _ _) (fun _ => likelihood_sum _ _ _ _) hq ht
  refine ⟨hl,hu.trans ?_⟩
  simp only [p,q,likelihood_cost]
  change (∫ ω, ∑ i, term x b ρ c (e i) ω ∂pair E) ≤ _
  rw [integral_finsetSum univ (fun i _ => (single (he i) hb hx hr hs).1)]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => (single (he i) hb hx hr hs).2)

end Letters.MarkPrediction
