import Six.FineBlockPilot

/-! The retained tag consists of the early pilot and its chosen label.
At unit noise the conditional residual has exactly the divergence used
in the clean entropy formula. Its Gaussian partner is independent of
the entire tag. -/

noncomputable section
namespace Six.PilotCharge

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  GaussianInputs Real Label Comparison FineBlock
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j)

def hotTags := law x k d ⊗ₘ weights x k d s h

instance hotTags_prob : IsProbabilityMeasure (hotTags x k d s h) := by
  unfold hotTags
  infer_instance

def hotLaw := hotTags x k d s h ⊗ₘ classLaw d.symbol (tagMean x k d s) (postKernel x k d s h) 1

private theorem hot_markov :
    IsMarkovKernel (classLaw d.symbol (tagMean x k d s) (postKernel x k d s h) 1) :=
  Kernel.IsMarkovKernel.map _ (classRead_meas d.symbol (tagMean_meas x k d s h))

instance hotLaw_prob : IsProbabilityMeasure (hotLaw x k d s h) := by
  have := hot_markov x k d s h
  unfold hotLaw
  infer_instance

theorem hot_fst : (hotLaw x k d s h).fst = hotTags x k d s h := by
  have := hot_markov x k d s h
  unfold hotLaw hotTags
  rw [Measure.fst_compProd]

private def hotKernel := Kernel.const Unit (hotTags x k d s h ⊗ₘ postKernel x k d s h)

private instance hotKernel_markov : IsMarkovKernel (hotKernel x k d s h) := by
  unfold hotKernel
  infer_instance

private theorem hot_heated :
    hotLaw x k d s h =
      heated d.symbol (hotKernel x k d s h) (tagMean_meas x k d s h) 1 () :=
  (heated_split d.symbol (hotKernel x k d s h) (tagMean_meas x k d s h) 1 ()
    (hotTags x k d s h) (postKernel x k d s h) rfl).symm

/-- After restoring the mean the actual side is the symbol drawn from
the posterior, plus fresh unit noise, with the full tag retained. -/
theorem hot_restore :
    restore (hotLaw x k d s h) (tagMean x k d s) =
      FineInformation.added (hotTags x k d s h ⊗ₘ postKernel x k d s h)
        (d.symbol ∘ Prod.snd) Prod.fst 1 := by
  rw [hot_heated]
  exact heated_restore d.symbol (hotKernel x k d s h) (tagMean_meas x k d s h) 1 ()

theorem hot_divergence :
    divergence d.basis (fun l => d.Q l+1) (hotLaw x k d s h) =
      ENNReal.ofReal (∫ y, deviation x k d s 1 y ∂law x k d) := by
  rw [hot_heated, ← averagedLoss_eq x k d s h 0 one_pos,
    averagedLoss_tags x k d s h 0 one_pos]
  exact divergence_eq d.basis d.Q d.symbol (hotKernel x k d s h)
    (tagMean_meas x k d s h) one_pos (variance_nonneg x k d s h) ()
    (hotTags x k d s h) (postKernel x k d s h) (fun a => (s a.1).post a.2) rfl
    (postKernel_eq x k d s h)

/-- The reference variances are at most 1 + x. Thus the loss in
coupling the unit residual is at most (1 + x) times its divergence. -/
theorem hot_partner :
    ∃ K : Kernel (Tag x d × Space d.dimV) (Space d.dimV), IsMarkovKernel K ∧
      (hotLaw x k d s h ⊗ₘ K).map (fun z => (z.1.1,z.2)) =
        (hotLaw x k d s h).fst.prod (HeatBlocks.gaussian d.basis (fun l => d.Q l+1)) ∧
      Integrable (fun z => ‖z.1.2 - z.2‖^2) (hotLaw x k d s h ⊗ₘ K) ∧
      (∫ z, ‖z.1.2 - z.2‖^2 ∂hotLaw x k d s h ⊗ₘ K) ≤
        (1+v.g*v.r) * (∫ y, deviation x k d s 1 y ∂law x k d) := by
  refine FineBlock.partner d.basis (fun l => d.Q l+1) (hotLaw x k d s h)
    (fun l => add_pos_of_nonneg_of_pos (variance_nonneg x k d s h l) one_pos)
    (fun l => (add_le_add_left (variance_upper x k d s h l) 1).trans_eq (add_comm _ _))
    (add_nonneg zero_le_one h.private_nonnegative) (hot_divergence x k d s h).le ?_
  exact integral_nonneg fun y =>
    condD_nonneg d.basis (conditional x k d y) (s y) d.Q one_pos (variance_nonneg x k d s h)

end Six.PilotCharge
