import Six.FineProfile
import Six.PathCoupling
import Six.EulerEndpoint
import Letters.LabelBalance

noncomputable section

namespace Six.FineInformation

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
open scoped ENNReal ProbabilityTheory

variable {α ι : Type} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
  {n : ℕ} {t : ℝ} {Y : Type} [MeasurableSpace Y]

def family (P : α → Measure Y) : Kernel α Y where
  toFun := P
  measurable' := measurable_of_finite _

instance family_markov (P : α → Measure Y) [∀ a, IsProbabilityMeasure (P a)] :
    IsMarkovKernel (family P) where
  isProbabilityMeasure a := inferInstanceAs (IsProbabilityMeasure (P a))

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {p : Law ι} (s : Split p α)

def sample := s.weight.dist ⊗ₘ family (fun a => (s.post a).dist)

instance sample_prob : IsProbabilityMeasure (sample s) := by unfold sample; infer_instance

omit [MeasurableSingletonClass ι] in
theorem sample_fst : (sample s).map Prod.fst = s.weight.dist := by
  rw [← Measure.fst, sample, Measure.fst_compProd]

private theorem atom (q : Law ι) (i : ι) : q.dist {i} = ENNReal.ofReal (q.prob i) := by
  classical
  simp [Law.dist, Set.indicator, Set.mem_singleton_iff]

theorem sample_snd : (sample s).map Prod.snd = p.dist := by
  apply Measure.ext_of_singleton
  intro i
  rw [Measure.map_apply measurable_snd (measurableSet_singleton i), sample,
    Measure.compProd_apply ((measurableSet_singleton i).preimage measurable_snd), atom]
  change (∫⁻ a, (s.post a).dist {i} ∂s.weight.dist) = _
  simp_rw [atom, ← s.mix i]
  rw [lintegral_fintype]
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (s.weight.nonneg a)
      ((s.post a).nonneg i))]
  refine sum_congr rfl fun a _ => ?_
  rw [atom, ENNReal.ofReal_mul (s.weight.nonneg _), mul_comm]

private theorem finite_law {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ι} {q : Law ι}
    (hy : μ.map Y = q.dist) : Smoothed.law μ Y = q := by
  have he : (Smoothed.law μ Y).prob = q.prob := by
    funext i
    change (μ.map Y).real {i} = q.prob i
    rw [measureReal_def, hy, atom, ENNReal.toReal_ofReal (q.nonneg _)]
  cases q
  cases h : Smoothed.law μ Y
  rw [h] at he
  rw [Law.mk.injEq]
  exact he

theorem sample_entropy (z : ι → Space n) :
    Smoothed.entropy (sample s) (z ∘ Prod.snd) = Entropy.entropy p z := by
  rw [Smoothed.finite_entropy measurable_snd z, finite_law (sample_snd s)]

theorem sample_given (z : ι → Space n) :
    Smoothed.entropyGiven (sample s) Prod.fst (z ∘ Prod.snd) =
      ∑ a, s.weight.prob a * Entropy.entropy (s.post a) z := by
  have : Nonempty ι := Nonempty.map Prod.snd (nonempty_of_isProbabilityMeasure (sample s))
  have he : condDistrib Prod.snd Prod.fst (sample s) =ᵐ[(sample s).map Prod.fst]
      family (fun a => (s.post a).dist) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_fst measurable_snd ?_
    rw [sample_fst]
    exact Measure.map_id
  rw [Smoothed.entropyGiven_comp measurable_fst measurable_snd (measurable_of_finite z),
    Smoothed.conditional, sample_fst]
  rw [sample_fst] at he
  rw [← show (∫ a, Entropy.entropy (s.post a) z ∂s.weight.dist) =
      ∑ a, s.weight.prob a * Entropy.entropy (s.post a) z from Law.integral_dist _ _]
  refine integral_congr_ae ?_
  filter_upwards [he] with a ha
  rw [ha]
  change Smoothed.entropy (s.post a).dist (z ∘ id) = _
  rw [Smoothed.finite_entropy measurable_id z, finite_law (Measure.map_id (μ := (s.post a).dist))]

end Six.FineInformation
