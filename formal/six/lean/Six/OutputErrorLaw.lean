import Six.OutputErrorPressure
import Six.OutputErrorRaw
import Six.OutputErrorSamples

/-! # Conditional heat losses on the original probability space

The reference terms depend only on the unconditional second moment.
The posterior kernel used for the score is the regular conditional
law of the latent state given the retained label.
-/

noncomputable section
namespace Six.OutputError.Gaussian

open Letters MeasureTheory ProbabilityTheory Smoothed Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace B] (e : OrthonormalBasis ι ℝ E)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L : Ω → B} {X : Ω → E}
    {p t : ℝ} (hL : Measurable L) (hx : Measurable X) (hi : MemLp X 2 μ)

local notation "γ" => stdGaussian E
local notation "ν" => μ.map L
local notation "K" => condDistrib id L μ
local notation "P" => experiment ν K E

def loss (L : Ω → B) (X : Ω → E) (p t : ℝ) :=
  referenceTerms p (∫ z, ‖z‖^2 ∂γ) (∫ z, ‖X z‖^2 ∂μ) t -
    2 * entropyGiven μ L (fun z => inverseDev t • X z)

def field (L : Ω → B) (X : Ω → E) (t : ℝ) (z : Ω × E) :=
  mixed (condDistrib id L μ) (fun x => inverseDev t • X x)
    (L z.1,inverseDev t • X z.1 + z.2)

def score (L : Ω → B) (X : Ω → E) (p t : ℝ) :=
  ∫ z, ‖inverseDev t • field μ L X t z - (1/(p+t)) • (X z.1 + √t • z.2)‖^2 ∂μ.prod γ

theorem field_lp (hL : Measurable L) (hx : Measurable X) (t : ℝ) :
    MemLp (field μ L X t) 2 (μ.prod γ) := by
  have := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  let W (x) := inverseDev t • X x
  have he : field μ L X t = (mixed K W ∘ view W) ∘ sampleMap L := by
    funext z
    rfl
  rw [he]
  exact (mixed_lp ν K W (hx.const_smul (inverseDev t))).comp_measurePreserving
    (sample_preserves μ hL)

set_option maxHeartbeats 600000 in
include hL hx hi in
theorem loss_eq (p t : ℝ) :
    letI := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr
      (inferInstance : IsProbabilityMeasure μ)
    loss μ L X p t = pilotLoss e ν K (latent_state μ hL hi) p t := by
  have := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have hs := sample_preserves (E := E) μ hL
  have hz : ‖coord e (noise_lp ν K)‖^2 = ∫ z, ‖z‖^2 ∂γ := by
    rw [coord_energy]
    refine Eq.trans (hs.hasLaw.integral_comp (noise_lp ν K).norm.integrable_sq.aestronglyMeasurable).symm ?_
    change (∫ z, ‖z.2‖^2 ∂μ.prod γ) = _
    rw [integral_fun_snd (fun z => ‖z‖^2),probReal_univ,one_smul]
  have hu : ‖coord e (latent_lp ν K (latent_state μ hL hi))‖^2 = ∫ z, ‖X z‖^2 ∂μ := by
    rw [coord_energy]
    refine Eq.trans (hs.hasLaw.integral_comp
      (latent_lp ν K (latent_state μ hL hi)).norm.integrable_sq.aestronglyMeasurable).symm ?_
    change (∫ z, ‖X z.1‖^2 ∂μ.prod γ) = _
    rw [integral_fun_fst (fun z => ‖X z‖^2),probReal_univ,one_smul]
  have he := entropyGiven_comp (μ := μ) hL measurable_id (hx.const_smul (inverseDev t))
  rw [loss,pilotLoss,hz,hu,amplitudeEntropy]
  exact congrArg (fun y => referenceTerms p (∫ z, ‖z‖^2 ∂γ) (∫ z, ‖X z‖^2 ∂μ) t - 2*y) he

set_option maxHeartbeats 600000 in
include hL hx hi in
theorem score_eq (hp : 0 ≤ p) (ht : 0 < t) :
    letI := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr
      (inferInstance : IsProbabilityMeasure μ)
    score μ L X p t = pilotFisher e ν K hx (latent_state μ hL hi) p t := by
  have := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have hs := sample_preserves (E := E) μ hL
  have hj := latent_state μ hL hi
  have hb := add_pos_of_nonneg_of_pos hp ht
  apply mul_left_cancel₀ (sq_pos_of_pos hb).ne'
  have hu : (∫ z, ‖raw K X p t z‖^2 ∂P) = (p+t)^2 * pilotFisher e ν K hx hj p t :=
    raw_energy e ν K hx hj hp ht
  rw [← hu,score,← integral_const_mul]
  refine Eq.trans ?_ (hs.hasLaw.integral_comp (raw_lp ν K hx hj p t).norm.integrable_sq.aestronglyMeasurable)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have he : raw K X p t (sampleMap L z) = (p+t) •
      (inverseDev t • field μ L X t z - (1/(p+t)) • (X z.1+√t • z.2)) := by
    change ((p+t)*inverseDev t) • field μ L X t z - √t • (inverseDev t • X z.1+z.2) = _
    rw [smul_add,smul_smul,show √t*inverseDev t = 1 from mul_inv_cancel₀ (sqrt_pos.mpr ht).ne',
      one_smul,smul_sub,smul_smul,smul_smul,show (p+t)*(1/(p+t)) = 1 by field_simp,one_smul]
  change _ = ‖raw K X p t (sampleMap L z)‖^2
  rw [he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

end Six.OutputError.Gaussian
