import Six.FineBlockProfile
import Six.FineBlockTrial

/-! The fine information estimate on a finite word, for any diagonal
reference between zero and the identity. -/

noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
  FineInformation
open scoped ENNReal ProbabilityTheory

variable {α κ : Type} [Fintype κ] [Fintype α] {n : ℕ} (e : OrthonormalBasis κ ℝ (Space n))
    (x : Word n) (s : Split x.p α) (Q : κ → ℝ) {r q ξ δ : ℝ}

theorem continuation_backward (hr : 0 < r) (hq : 0 ≤ q)
    (hQ : ∀ i, 0 ≤ Q i) (hQ' : ∀ i, Q i ≤ q) :
    Continuation ((whiten e (x.meanWord s) (fun k => Q k + r)).H 1)
      (s.outputInfo (units (√(2*r)) x.X)) r ((q+r) * condD e x s Q r) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have : Nonempty α := nonempty_of_isProbabilityMeasure s.weight.dist
  let c : Plans e x s Q r q := fun a =>
    Classical.choice (coupling e (x.fiber s a) Q hr hq hQ hQ')
  have hlo : (experiment e x s Q c).map Prod.fst = s.weight.dist := by
    rw [← Measure.fst, experiment, Measure.fst_compProd]
  have hi := experiment_cost e x s Q c
  have hu := block_info e (x.meanWord s) (fun k => Q k + r)
    (fun k => add_pos_of_nonneg_of_pos (hQ k) hr)
  have hv := sample_info x s (show 0 < 2*r by positivity)
  have hf : ListIndex.info (joint (experiment e x s Q c) (ideal x s) Prod.fst)
      ((experiment e x s Q c).map Prod.fst) ≠ ∞ := by
    rw [hlo, reference_law]
    exact hu.1
  have hc := Continuation.coupled (experiment e x s Q c) (ideal_meas x s) (actual_meas x s)
    measurable_fst (le_refl r) hi.1 hi.2 hf
  rw [hlo, reference_law, ← extend_joint _ (actual_meas x s) measurable_fst,
    true_law, extend_added _ (measurable_of_finite _) measurable_fst hr.le hr.le,
    ← two_mul, hv.2] at hc
  rw [← hu.2]
  exact hc

theorem competition (ho : s.Optimal (units (√r) x.X) (1+δ))
    (hq : 0 ≤ q) (hQ : ∀ i, 0 ≤ Q i) (hQ' : ∀ i, Q i ≤ q)
    (hr : 0 < r) (hr' : r < 1 / 8) (hd : 0 < δ) :
    Competition (fun t => s.outputInfo (units (√t) x.X)) (condD e x s Q)
      (mmse x s) s.inputInfo q r δ := by
  let T := fun k => Q k + r
  let I := (whiten e (x.meanWord s) T).H 1
  refine ⟨I, I, I - mmse x s 1/r, ?_, ?_, ?_, continuation_backward e x s Q hr hq hQ hQ'⟩
  · exact (sub_self I).le.trans (div_nonneg (mmse_nonneg x s 1) hr.le)
  · exact (sub_sub_cancel I _).le
  · have hh := competitor_bound e x s T ho hr (by linarith)
      (fun k => le_add_of_nonneg_left (hQ k)) hd.le
    unfold I
    linarith only [hh]

theorem word_loss (ho : s.Optimal (units (√r) x.X) (1+δ))
    (hQ : ∀ i, 0 ≤ Q i) (hQ' : ∀ i, Q i ≤ 1) (hr : 0 < r) (hr' : r < 1/8)
    (hd : 0 < δ) (hξ : 0 < ξ) (hξ' : ξ < 1) :
    s.inputInfo - s.outputInfo (units (√1) x.X) ≤ lossK r δ ξ *
      (s.outputInfo (units (√1) x.X) - s.outputInfo (units (√(1+ξ)) x.X) + condD e x s Q r) :=
  loss (profile e x s Q hQ hQ')
    (competition e x s Q ho zero_le_one hQ hQ' hr hr' hd) hr hr' hd hξ hξ' le_rfl

end Six.FineBlock
