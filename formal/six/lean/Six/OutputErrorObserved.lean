import Six.OutputErrorIntegrable
import Six.OutputErrorRefinement
import Six.MeanDegradeInfo

/-! # The private observation in the clean posterior experiment

First sample the terminal pilot and its posterior signal and tag.
Then add the independent unit noise of the private reading. This
gives the joint data used for the entropy charge.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real PilotCharge
  Comparison Six.OutputError.Gaussian
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)

local notation "A" => Space F.dimV
local notation "E" => Space F.dimK
local notation "C" => Tag x F × Fin F.count
local notation "γ" => stdGaussian A
local notation "K" => terminalPrior x k F s h (1-k.θ)
local notation "ν" => terminalLaw x k F s h (1-k.θ)
local notation "μ" => Measure.prod (trials x k F s h (1-k.θ)) γ

def noisyPrior : Kernel E (C × A) :=
  K ⊗ₖ Kernel.const (E × C) γ

local notation "Q" => noisyPrior x k F s h

instance noisy_prior_markov : IsMarkovKernel Q := by
  unfold noisyPrior
  infer_instance

theorem noisy_prior_apply (y) : Q y = (K y).prod γ := by
  ext s₀ hs
  rw [noisyPrior,Kernel.compProd_apply hs,Measure.prod_apply hs]
  rfl

def splitTrial (z : Trial x F × A) := (terminal x k F z.1,retained x F z.1,z.2)

theorem split_trial_law : MeasurePreserving (splitTrial x k F) μ (ν ⊗ₘ Q) := by
  have hp : MeasurePreserving (fun z => (terminal x k F z,retained x F z))
      (trials x k F s h (1-k.θ)) (ν ⊗ₘ K) :=
    ⟨(terminal_meas x k F).prodMk (retained_meas x F),(terminal_prior_joint x k F s h _).symm⟩
  have hm : MeasurePreserving MeasurableEquiv.prodAssoc ((ν ⊗ₘ K).prod γ) (ν ⊗ₘ Q) := by
    refine ⟨MeasurableEquiv.prodAssoc.measurable,?_⟩
    rw [← Measure.compProd_const,Measure.compProd_assoc']
    rfl
  exact hm.comp (hp.prod (MeasurePreserving.id γ))

def privateReading (z : Trial x F × A) :=
  (terminal x k F z.1,F.symbol (retained x F z.1).2 + z.2)

def scaledTag (w : ℝ) (z : C × A) := (√w)⁻¹ • tagMean x k F s z.1.1

theorem private_meas : Measurable (privateReading x k F) :=
  ((terminal_meas x k F).comp measurable_fst).prodMk
    ((((measurable_of_finite F.symbol).comp (retained_meas x F).snd).comp measurable_fst).add
      measurable_snd)

include h in
theorem scaled_meas (w : ℝ) : Measurable (scaledTag x k F s w) :=
  ((tagMean_meas x k F s h).comp measurable_fst.fst).const_smul (√w)⁻¹

theorem scaled_lp (w : ℝ) : MemLp (scaledTag x k F s w ∘ Prod.snd) 2 (ν ⊗ₘ Q) := by
  have hX : MemLp (fun z : E × C × A => tagMean x k F s z.2.1.1) 2 (ν ⊗ₘ Q) :=
    MemLp.of_bound ((tagMean_meas x k F s h).comp measurable_snd.fst.fst).aestronglyMeasurable
      ‖F.symbol‖ (ae_of_all _ fun z => MeanDegrade.tagMean_bound x k F s z.2.1.1)
  exact hX.const_smul (√w)⁻¹

def trialMean (w : ℝ) (z : Trial x F × A) :=
  (√w)⁻¹ • tagMean x k F s (retained x F z.1).1

theorem split_entropy (w : ℝ) :
    entropyGiven μ (privateReading x k F) (trialMean x k F s w) =
    entropyGiven (ν ⊗ₘ Q) (fun z => (z.1,OutputError.clean F.symbol z.2))
      (scaledTag x k F s w ∘ Prod.snd) :=
  by
    let a (z : E × C × A) := (z.1,OutputError.clean F.symbol z.2)
    let b := scaledTag x k F s w ∘ (@Prod.snd E (C × A))
    have ha : Measurable a := measurable_fst.prodMk ((clean_meas F.symbol).comp measurable_snd)
    have hb : Measurable b := (scaled_meas x k F s h w).comp measurable_snd
    have hu : privateReading x k F = a ∘ splitTrial x k F := rfl
    have hv : trialMean x k F s w = b ∘ splitTrial x k F := rfl
    rw [hu,hv,given_pull (split_trial_law x k F s h) ha hb]

end Six.OutputError.Pilot

