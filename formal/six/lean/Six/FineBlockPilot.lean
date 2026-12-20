import Six.PilotCharge
import Six.FineBlockDisintegrate

/-! Adding a degraded pilot to the conditioning does not change the
average divergence once the original pilot and label are retained. -/
noncomputable section

namespace Six.PilotCharge

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel Letters.Entropy
  GaussianInputs Real Finset Six.Label Six.Comparison FineBlock
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
  {v : Reference} {i j : Row} (h : Record x k d s v i j) (T : ℝ) {t : ℝ}

def tagCost (t : ℝ) (a : Tag x d) :=
  HeatBlocks.D d.basis ((s a.1).post a.2) (fun l => d.symbol l - tagMean x k d s a)
    d.Q (fun _ => t)

include h in
theorem tagCost_meas (ht : 0 < t) :
    Measurable (fun a => ENNReal.ofReal (tagCost x k d s t a)) := by
  let P := classLaw d.symbol (tagMean x k d s) (postKernel x k d s h) t
  let G := HeatBlocks.gaussian d.basis (fun j => d.Q j + t)
  have he (a : Tag x d) : ENNReal.ofReal (tagCost x k d s t a) = 2 * klDiv (P a) G :=
    (class_cost d.basis d.Q d.symbol (tagMean_meas x k d s h) ht
      (variance_nonneg x k d s h) (postKernel x k d s h) (fun a => (s a.1).post a.2)
      (postKernel_eq x k d s h) a).symm
  simp_rw [he]
  have hp : IsMarkovKernel P :=
    Kernel.IsMarkovKernel.map _ (classRead_meas d.symbol (tagMean_meas x k d s h))
  have hg : IsProbabilityMeasure G := by unfold G; infer_instance
  exact measurable_const.mul (measurable_kl P (Kernel.const (Tag x d) G))

theorem averagedLoss_tags (ht : 0 < t) :
    averagedLoss x k d s h T t =
      ∫⁻ a, ENNReal.ofReal (tagCost x k d s t a) ∂((law x k d) ⊗ₘ weights x k d s h) := by
  have hm := tagCost_meas x k d s h ht
  erw [← terminal_tag_law x k d s h T, ← Measure.snd_compProd, Measure.snd,
    lintegral_map hm measurable_snd, Measure.lintegral_compProd (hm.comp measurable_snd)]
  refine lintegral_congr_ae ?_
  filter_upwards [terminal_factor x k d s h T] with y hy
  rw [Kernel.map_apply _ measurable_fst]
  exact divergence_eq d.basis d.Q d.symbol (terminalPrior x k d s h T)
    (tagMean_meas x k d s h) ht (variance_nonneg x k d s h) y
    (terminalPrior x k d s h T y).fst (postKernel x k d s h)
    (fun a => (s a.1).post a.2) hy (postKernel_eq x k d s h)

theorem tagCost_eq (t : ℝ) (y : Space d.dimK) (a : LabelIndex x d) :
    let w := conditional x k d y
    HeatBlocks.D d.basis (w.fiber (s y) a).p (w.fiber (s y) a).X d.Q (fun _ => t) =
      tagCost x k d s t (y,a) := by
  intro w
  have he : (w.fiber (s y) a).X = fun i => d.symbol i - tagMean x k d s (y,a) := by
    funext l
    simp only [w,conditional,Word.fiber,Word.μ,ShiftLaw.center,smul_sub,sum_sub_distrib,
      ← sum_smul,((s y).post a).total,one_smul,tagMean]
    abel
  rw [he]
  rfl

theorem averagedLoss_eq (ht : 0 < t) :
    averagedLoss x k d s h T t =
      ENNReal.ofReal (∫ y, deviation x k d s t y ∂law x k d) := by
  have hm := tagCost_meas x k d s h ht
  have hd (y) : 0 ≤ deviation x k d s t y :=
    condD_nonneg d.basis (conditional x k d y) (s y) d.Q ht (variance_nonneg x k d s h)
  rw [averagedLoss_tags x k d s h T ht, Measure.lintegral_compProd hm,
    ofReal_integral_eq_lintegral_ofReal (integrable_deviation x k d s h t) (ae_of_all _ hd)]
  refine lintegral_congr fun y => ?_
  have hnn (a : LabelIndex x d) : 0 ≤ tagCost x k d s t (y,a) :=
    HeatBlocks.D_nonneg d.basis _ _ d.Q (fun _ => t) (fun _ => ht)
      (fun i => add_pos_of_nonneg_of_pos (variance_nonneg x k d s h i) ht)
  rw [weights_eq]
  have he : deviation x k d s t y = ∑ a, (s y).weight.prob a * tagCost x k d s t (y,a) := by
    unfold deviation condD
    exact sum_congr rfl fun a _ => congrArg ((s y).weight.prob a * ·) (tagCost_eq x k d s t y a)
  rw [he, ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg ((s y).weight.nonneg a) (hnn a))]
  simp only [Law.dist, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
    tsum_fintype, smul_eq_mul, ENNReal.ofReal_mul ((s y).weight.nonneg _)]

end Six.PilotCharge
