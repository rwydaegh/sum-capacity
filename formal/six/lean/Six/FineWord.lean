import Six.FineObserved
import Six.FineCompetitor

/-! Transport on the conditional centered laws gives both continuations
needed for the fine information estimate on an actual finite word. -/

noncomputable section

namespace Six.FineInformation

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
open scoped ENNReal ProbabilityTheory

variable {α Ω : Type} {n : ℕ} {t q h w r δ ξ : ℝ}

private theorem continuation_on [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : Ω → Space n} {L : Ω → α} {k C U V : ℝ}
    {ρ : Measure α} {J K : Measure (Space n × α)}
    (hX : Measurable X) (hY : Measurable Y) (hL : Measurable L) (hk : h ≤ k)
    (hi : Integrable (fun z => ‖Y z - X z‖ ^ 2) μ ∧ (∫ z, ‖Y z - X z‖^2 ∂μ) ≤ C)
    (hl : μ.map L = ρ) (hj : joint μ X L = J) (hk' : extend (joint μ Y L) k = K)
    (hu : ListIndex.info J ρ ≠ ∞ ∧ 2 * (ListIndex.info J ρ).toReal = U)
    (hv : ListIndex.info K ρ ≠ ∞ ∧ 2 * (ListIndex.info K ρ).toReal = V) :
    Continuation U V h C := by
  rw [extend_joint μ hY hL] at hk'
  have hf : ListIndex.info (joint μ X L) (μ.map L) ≠ ∞ := by rw [hl, hj]; exact hu.1
  have hc := Continuation.coupled μ hX hY hL hk hi.1 hi.2 hf
  rw [hl, hj, hk', hu.2, hv.2] at hc
  exact hc

variable [Fintype α] (x : Word n) (s : Split x.p α)

theorem continuation_forward (ht : 0 < t) (hq : 0 ≤ q) (hh : 0 < h) (hw : t+q+h ≤ w) :
    Continuation (s.outputInfo (units (√t) x.X)) ((x.meanWord s).H w - n*log w) h
      ((q+t)*x.condD s t q) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have : Nonempty α := nonempty_of_isProbabilityMeasure s.weight.dist
  have ha := add_pos_of_pos_of_nonneg ht hq
  let c : Coupled x s t (t+q) := fun a => Classical.choice (PathFlow.coupling (x.fiber s a) ht ha)
  have hlo : (draw x s c).map Prod.fst = s.weight.dist := by
    rw [← Measure.fst, draw, Measure.fst_compProd]
  have hi := draw_cost x s c ha
  simp_rw [norm_sub_rev (actual x s _) (ideal x s _)] at hi
  rw [add_comm q t]
  refine continuation_on (draw x s c) (actual_meas x s) (ideal_meas x s) measurable_fst
    (show h ≤ w-(t+q) by linarith) hi hlo (actual_law x s c) ?_ (sample_info x s ht)
    (word_info (x.meanWord s) (show 0 < w by linarith))
  rw [ideal_law x s c, extend_added _ (measurable_of_finite _) measurable_id ha.le
    (show 0 ≤ w-(t+q) by linarith), show t+q+(w-(t+q))=w by ring]
  rfl

theorem continuation_backward (hr : 0 < r) (hq : 0 ≤ q) :
    Continuation ((x.meanWord s).H (q+r) - n*log (q+r))
      (s.outputInfo (units (√(2*r)) x.X)) r ((q+r) * x.condD s r q) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have : Nonempty α := nonempty_of_isProbabilityMeasure s.weight.dist
  have ha := add_pos_of_pos_of_nonneg hr hq
  let c : Coupled x s r (r+q) := fun a => Classical.choice (PathFlow.coupling (x.fiber s a) hr ha)
  have hlo : (draw x s c).map Prod.fst = s.weight.dist := by
    rw [← Measure.fst, draw, Measure.fst_compProd]
  rw [add_comm q r]
  refine continuation_on (draw x s c) (ideal_meas x s) (actual_meas x s) measurable_fst
    (le_refl r) (draw_cost x s c ha) hlo (ideal_law x s c) ?_ (word_info (x.meanWord s) ha)
    (sample_info x s (show 0 < 2*r by positivity))
  rw [actual_law x s c, extend_added _ (measurable_of_finite _) measurable_fst hr.le hr.le,
    ← two_mul]

/-- Fine information loss for a maximizing split of a finite word. -/
theorem word_loss (ho : s.Optimal (units (√r) x.X) (1+δ))
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 0 < r) (hr' : r < 1/8) (hd : 0 < δ)
    (hξ : 0 < ξ) (hξ' : ξ < 1) :
    s.inputInfo - s.outputInfo (units (√1) x.X) ≤ lossK r δ ξ *
      (s.outputInfo (units (√1) x.X) - s.outputInfo (units (√(1+ξ)) x.X) + x.condD s r q) :=
  loss (profile x s hq hq')
    (competition_of_continuation x s ho hq hr hr' hd (continuation_backward x s hr hq))
    hr hr' hd hξ hξ' hq'

/-- The later reading of the class mean is priced using the divergence
at the early variance r. -/
theorem word_later (hq : 0 ≤ q) (hq' : q ≤ ξ) (hr : 0 < r) (hr' : r < 1/8)
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hw : 1+3*ξ ≤ w) :
    (x.meanWord s).H w - n*log w ≤ s.outputInfo (units (√(1+ξ)) x.X) +
      4/ξ * x.condD s r q :=
  later (profile x s hq (hq'.trans hξ'.le))
    (continuation_forward x s (by positivity) hq hξ (by linarith)) hr hr' hξ hξ' hq'

end Six.FineInformation
