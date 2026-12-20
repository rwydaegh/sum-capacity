import Six.FineTagged

/-! Restore the class means after coupling each centered residual to
its Gaussian reference. -/
noncomputable section

namespace Six.FineInformation

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
open scoped ENNReal ProbabilityTheory

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {n : ℕ} {t A : ℝ} (x : Word n) (s : Split x.p α)

abbrev Coupled (x : Word n) (s : Split x.p α) (t A : ℝ) :=
  ∀ a, PathFlow.Coupling (x.fiber s a) t A

def draw (c : Coupled x s t A) := s.weight.dist ⊗ₘ family (fun a => (c a).μ)

instance draw_prob (c : Coupled x s t A) : IsProbabilityMeasure (draw x s c) := by
  unfold draw
  infer_instance

abbrev ActualSample (α : Type) (n : ℕ) := α × PathFlow.Pair n

def actual (w : ActualSample α n) := x.μ s w.1 + w.2.1
def ideal (w : ActualSample α n) := x.μ s w.1 + w.2.2

theorem actual_meas : Measurable (actual x s) :=
  ((measurable_of_finite (x.μ s)).comp measurable_fst).add measurable_snd.fst

theorem ideal_meas : Measurable (ideal x s) :=
  ((measurable_of_finite (x.μ s)).comp measurable_fst).add measurable_snd.snd

theorem actual_law (c : Coupled x s t A) :
    joint (draw x s c) (actual x s) Prod.fst =
      added (sample s) (x.X ∘ Prod.snd) Prod.fst t := by
  rw [draw, joint_conditional _ _ (actual_meas x s), sample,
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

private theorem ideal_kernel (w : Law α) (m : α → Space n) (T : ℝ) :
    added w.dist m id T =
      (w.dist ⊗ₘ family (fun a => (normal n T).map (fun z => m a + z))).map Prod.swap := by
  ext S hS
  have hm : Measurable (fun z : α × Space n => (m z.1 + z.2,id z.1)) :=
    (((measurable_of_finite m).comp measurable_fst).add measurable_snd).prodMk measurable_fst
  rw [added, Measure.map_apply hm hS, Measure.prod_apply (hS.preimage hm),
    Measure.map_apply measurable_swap hS, Measure.compProd_apply (hS.preimage measurable_swap)]
  refine lintegral_congr fun a => ?_
  have hf : Measurable (fun z : Space n => m a + z) := measurable_const.add measurable_id
  exact (Measure.map_apply (μ := normal n T) hf
    ((hS.preimage measurable_swap).preimage
      (show Measurable (Prod.mk a : Space n → α × Space n) from measurable_prodMk_left))).symm

theorem ideal_law (c : Coupled x s t A) :
    joint (draw x s c) (ideal x s) Prod.fst =
      added s.weight.dist (x.μ s) id A := by
  rw [draw, joint_conditional _ _ (ideal_meas x s), ideal_kernel]
  have he (a : α) : (c a).μ.map (fun v => ideal x s (a,v)) =
      (normal n A).map (fun z => x.μ s a + z) := by
    rw [← (c a).second.map_eq,
      Measure.map_map (show Measurable (fun z : Space n => x.μ s a + z) from
        measurable_const.add measurable_id) measurable_snd]
    rfl
  simp only [he]

theorem draw_cost {q : ℝ} (c : Coupled x s t (t+q)) (ha : 0 < t+q) :
    Integrable (fun z => ‖actual x s z - ideal x s z‖^2) (draw x s c) ∧
    (∫ z, ‖actual x s z - ideal x s z‖^2 ∂draw x s c) ≤ (t+q)* x.condD s t q := by
  simp only [actual, ideal, add_sub_add_left_eq_sub, draw]
  have hh : Integrable (fun z : ActualSample α n => ‖z.2.1-z.2.2‖^2)
      (s.weight.dist ⊗ₘ family (fun a => (c a).μ)) := by
    rw [Measure.integrable_compProd_iff (by fun_prop)]
    exact ⟨ae_of_all _ fun a => (c a).delta_lp.norm.integrable_sq, Integrable.of_finite⟩
  refine ⟨hh, ?_⟩
  rw [Measure.integral_compProd hh, Law.integral_dist, Word.condD, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_left_comm (t+q)]
  exact mul_le_mul_of_nonneg_left (((div_le_iff₀ ha).mp (c a).cost).trans_eq
    (mul_comm _ _)) (s.weight.nonneg a)

end Six.FineInformation
