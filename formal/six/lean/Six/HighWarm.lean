import Six.HotPartner
import Six.HotPilot
import Six.HighExtras

/-! The divergence of the full residual at the first positive heat.
The original finite symbol is retained on the probability space. -/

noncomputable section
namespace Six.PilotCharge

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel Letters.Entropy
  GaussianInputs Real Label Comparison FineBlock
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j)

def warm := (hotJoint x k d s h).prod (normal d.dimV h.r)

instance warm_prob : IsProbabilityMeasure (warm x k d s h) := by
  unfold warm
  infer_instance

abbrev warmResidual := FineBlock.residual d.symbol (tagMean x k d s)

def warmRef (r : ℝ) := HeatBlocks.gaussian d.basis (fun j => d.Q j + r)

instance warmRef_prob (r : ℝ) : IsProbabilityMeasure (warmRef x d r) := by
  unfold warmRef
  infer_instance

theorem warm_loss :
    2 * HighExtras.loss (warm x k d s h) (warmRef x d h.r) (fun z => z.1.1)
      (fun z => (warmResidual x k d s z).2) ≤
      ENNReal.ofReal (h.W * Comparison.residual v i j) := by
  let K := Kernel.const Unit (hotJoint x k d s h)
  let : IsMarkovKernel K := by unfold K; infer_instance
  have hm := tagMean_meas x k d s h
  have he := divergence_eq d.basis d.Q d.symbol K hm h.r_pos (variance_nonneg x k d s h) ()
    (hotTags x k d s h) (postKernel x k d s h) (fun a => (s a.1).post a.2) rfl
    (postKernel_eq x k d s h)
  rw [heated_eq] at he
  refine le_trans (b := ENNReal.ofReal (∫ y, deviation x k d s h.r y ∂law x k d)) ?_
    (ENNReal.ofReal_le_ofReal h.warm)
  rw [← averagedLoss_eq x k d s h 0 h.r_pos, averagedLoss_tags x k d s h 0 h.r_pos,
    HighExtras.loss_eq _ _ (by fun_prop) (residual_meas d.symbol hm).snd]
  exact he.le

end Six.PilotCharge
