import Six.MeanDegradeScale

/-! The terminal information is the information in a fresh noisy
reading of the scaled label mean, averaged over the terminal pilot.
The symbol law need not be supported on distinct label means. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs Real FineInformation FineBlock HeatBlocks PilotCharge Comparison
open scoped ENNReal

variable {α β κ : Type} [Fintype κ] [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [Nonempty α]
    {n : ℕ} (e : OrthonormalBasis κ ℝ (Space n)) (r : κ → ℝ)
    (ν : Measure β) [IsProbabilityMeasure ν] (K : Kernel β (α × Space n)) [IsMarkovKernel K]
    {m : α → Space n} {C t w : ℝ}

/-- The whole profile is integrable, even for continuously many labels. -/
theorem profile (hm : Measurable m) (hb : ∀ z, ‖m z‖ ≤ C) (ht : 0 < t) :
    Integrable (fun y => meanRead e (fun _ => t) (K y) m) ν := by
  refine (integrable_const (2 * (C^2 / (2*t)))).mono'
    (measurable_meanRead e (fun _ => t) K hm).aestronglyMeasurable ?_
  refine ae_of_all _ fun y => ?_
  have hi := info_bounded (K y).fst hm hb ht
  rw [meanRead, block_const, Real.norm_of_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans_eq
    (ENNReal.toReal_ofReal (by positivity))) zero_le_two

theorem compare (hm : Measurable m) (hb : ∀ z, ‖m z‖ ≤ C)
    (hr : ∀ i, 0 < r i) (ht : 0 < t) (hw : ∀ i, t ≤ w * r i) :
    (∫ y, meanRead e (fun _ => w) (K y) (inverseRoot e r ∘ m) ∂ν) ≤
      ∫ y, meanRead e (fun _ => t) (K y) m ∂ν := by
  refine integral_mono_of_nonneg (ae_of_all _ fun _ =>
    mul_nonneg zero_le_two ENNReal.toReal_nonneg) (profile e ν K hm hb ht) ?_
  refine ae_of_all _ fun y => ?_
  have hf : ListIndex.info (block e (K y).fst m id (fun _ => t)) (K y).fst ≠ ∞ := by
    rw [block_const]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (info_bounded _ hm hb ht)
  change meanRead e (fun _ => w) (K y) (inverseRoot e r ∘ m) ≤ meanRead e (fun _ => t) (K y) m
  rw [meanRead, block_const, unscale_info e r hr _ hm, meanRead]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf
    (block_info_anti e (K y).fst hm measurable_id _ _ _ (fun _ => ht.le) hw)) zero_le_two

variable (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j)
    (T : ℝ) (b : Heats) (a : Fin d.dimV → ℝ)

def terminalInfo :=
  ∫ y, meanRead d.basis (fun _ => 1+b.ξend)
    (heatedTrial x k d s h T (1+b.ξ) y) (inverseRoot d.basis a ∘ tagMean x k d s)
    ∂terminalLaw x k d s h T

theorem terminalInfo_eq :
    terminalInfo x k d s h T b a =
      ∫ y, 2 * (ListIndex.info (added (terminalPrior x k d s h T y).fst
        (inverseRoot d.basis a ∘ tagMean x k d s) id (1+b.ξend))
        (terminalPrior x k d s h T y).fst).toReal ∂terminalLaw x k d s h T := by
  simp only [terminalInfo, meanRead, heatedTrial, heated_fst, block_const]
  rfl

theorem tagMean_bound (u : Tag x d) : ‖tagMean x k d s u‖ ≤ ‖d.symbol‖ := by
  let p := (s u.1).post u.2
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, p.prob j * ‖d.symbol‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (p.nonneg j)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm d.symbol j) (p.nonneg j)
    _ = _ := by rw [← Finset.sum_mul, p.total, one_mul]

theorem terminal_degrade (ha : ∀ l, 0 < a l)
    (hσ : ∀ l, 1+3*b.ξ ≤ (1+b.ξend)*a l) :
    terminalInfo x k d s h T b a ≤ trialMean x k d s h T b :=
  compare d.basis a (terminalLaw x k d s h T) (heatedTrial x k d s h T (1+b.ξ))
    (tagMean_meas x k d s h) (tagMean_bound x k d s) ha
    (by have := b.ξ_pos; positivity) hσ

end Six.MeanDegrade
