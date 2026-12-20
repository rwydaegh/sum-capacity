import Six.FineBlock
import Six.FineBlockCoupling
import Six.FineObserved

/-! Restore the class means after transporting each conditional law to
the diagonal Gaussian reference. -/

noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
  FineInformation
open scoped ENNReal ProbabilityTheory

variable {α κ Ω : Type} [Fintype κ] {n : ℕ} {t q : ℝ} (e : OrthonormalBasis κ ℝ (Space n))

def block [MeasurableSpace Ω] [MeasurableSpace α] (μ : Measure Ω)
    (X : Ω → Space n) (L : Ω → α) (T : κ → ℝ) :=
  (μ.prod (HeatBlocks.gaussian e T)).map (fun z => (X z.1 + z.2, L z.1))

variable [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  (x : Word n) (s : Split x.p α) (Q : κ → ℝ)

abbrev Plans (t q : ℝ) := ∀ a, Coupling e (x.fiber s a) Q t q

def experiment (c : Plans e x s Q t q) := s.weight.dist ⊗ₘ family (fun a => (c a).μ)

instance experiment_prob (c : Plans e x s Q t q) : IsProbabilityMeasure (experiment e x s Q c) := by
  unfold experiment
  infer_instance

theorem true_law (c : Plans e x s Q t q) :
    joint (experiment e x s Q c) (actual x s) Prod.fst =
      added (sample s) (x.X ∘ Prod.snd) Prod.fst t := by
  rw [experiment, joint_conditional _ _ (actual_meas x s), sample,
    added_conditional _ _ ((measurable_of_finite x.X).comp measurable_snd)]
  have he (a : α) : (c a).μ.map (fun v => actual x s (a,v)) =
      ((s.post a).dist.prod (normal n t)).map (fun z => x.X z.1 + z.2) := by
    let shift : Space n → Space n := fun y => x.μ s a + y
    have hm : Measurable shift := measurable_const.add measurable_id
    have hr := congrArg (Measure.map shift) (c a).first.map_eq
    have hl := Noisy.law_index (x.fiber s a) t
    rw [Measure.map_map hm measurable_fst, ← hl.map_eq, Measure.map_map hm hl.measurable] at hr
    refine hr.trans ?_
    change ((s.post a).dist.prod (normal n t)).map
      (fun z => x.μ s a + (x.X z.1 - x.μ s a + z.2)) = _
    simp only [← add_assoc, add_sub_cancel]
  simp only [he, Function.comp_apply]

private theorem ideal_kernel (w : Law α) (m : α → Space n) (T : κ → ℝ) :
    block e w.dist m id T =
      (w.dist ⊗ₘ family (fun a => (HeatBlocks.gaussian e T).map (fun z => m a + z))).map Prod.swap := by
  ext S hS
  have hm : Measurable (fun z : α × Space n => (m z.1 + z.2,id z.1)) :=
    (((measurable_of_finite m).comp measurable_fst).add measurable_snd).prodMk measurable_fst
  rw [block, Measure.map_apply hm hS, Measure.prod_apply (hS.preimage hm),
    Measure.map_apply measurable_swap hS, Measure.compProd_apply (hS.preimage measurable_swap)]
  refine lintegral_congr fun a => ?_
  have hf : Measurable (fun z : Space n => m a + z) := measurable_const.add measurable_id
  exact (Measure.map_apply (μ := HeatBlocks.gaussian e T) hf
    ((hS.preimage measurable_swap).preimage
      (show Measurable (Prod.mk a : Space n → α × Space n) from measurable_prodMk_left))).symm

theorem reference_law (c : Plans e x s Q t q) :
    joint (experiment e x s Q c) (ideal x s) Prod.fst =
      block e s.weight.dist (x.μ s) id (fun k => Q k + t) := by
  rw [experiment, joint_conditional _ _ (ideal_meas x s), ideal_kernel]
  have he (a : α) : (c a).μ.map (fun v => ideal x s (a,v)) =
      (HeatBlocks.gaussian e (fun k => Q k + t)).map (fun z => x.μ s a + z) := by
    rw [← (c a).second.map_eq,
      Measure.map_map (show Measurable (fun z : Space n => x.μ s a + z) from
        measurable_const.add measurable_id) measurable_snd]
    rfl
  simp only [he]

theorem experiment_cost (c : Plans e x s Q t q) :
    Integrable (fun z => ‖actual x s z - ideal x s z‖^2) (experiment e x s Q c) ∧
    (∫ z, ‖actual x s z - ideal x s z‖^2 ∂experiment e x s Q c) ≤ (q+t) * condD e x s Q t := by
  simp only [actual, ideal, add_sub_add_left_eq_sub, experiment]
  have hh : Integrable (fun z : ActualSample α n => ‖z.2.1-z.2.2‖^2)
      (s.weight.dist ⊗ₘ family (fun a => (c a).μ)) := by
    rw [Measure.integrable_compProd_iff (by fun_prop)]
    exact ⟨ae_of_all _ fun a => (c a).integrable, Integrable.of_finite⟩
  refine ⟨hh, ?_⟩
  rw [Measure.integral_compProd hh, Law.integral_dist, condD, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_left_comm (q+t)]
  exact mul_le_mul_of_nonneg_left (c a).cost (s.weight.nonneg a)

end Six.FineBlock
