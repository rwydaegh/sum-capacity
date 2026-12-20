import Six.OutputErrorEstimator
import Six.OutputErrorTurn

/-! # Prediction from a disclosed reading of the actual tag

First draw an arbitrary state with a side observation and tag.
Append one independent standard Gaussian. This gives the same
prediction error as conditioning on the side observation and then
sampling the tag and the fresh Gaussian from their product law.
-/

noncomputable section
namespace Six.OutputError

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {α β κ Ω E : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L : Ω → β} {T : Ω → α}

def tagged (L : Ω → β) (T : Ω → α) (z : Ω × E) := (L z.1,T z.1,z.2)

local notation "K" => condDistrib T L μ
local notation "ν" => μ.map L

theorem tagged_preserves (hL : Measurable L) (hT : Measurable T) :
    MeasurePreserving (tagged L T) (μ.prod (stdGaussian E)) (experiment ν K E) := by
  have := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have he : MeasurePreserving (fun z => (L z,T z)) μ (ν ⊗ₘ K) :=
    ⟨hL.prodMk hT,(compProd_map_condDistrib hL.aemeasurable hT.aemeasurable).symm⟩
  exact (experiment_assoc _ _).comp (he.prod (MeasurePreserving.id _))

variable [Fintype κ] {n : ℕ} (e : OrthonormalBasis κ ℝ (Space n)) {X : α → Space n}

local notation "γ" => stdGaussian (Space n)

def disclosed (X : α → Space n) (L : Ω → β) (T : Ω → α) (s : ℝ) (z : Ω × Space n) :=
  (L z.1,s • X (T z.1) + z.2)

def disclosureInfo (L : Ω → β) (T : Ω → α) (X : α → Space n) (w : ℝ) :=
  ∫ b, reading e (condDistrib T L μ b) X w ∂μ.map L

set_option maxHeartbeats 500000 in
theorem disclosed_lp {M : ℝ} (hL : Measurable L) (hT : Measurable T)
    (hX : Measurable X) (hM : ∀ a, ‖X a‖ ≤ M) (s : ℝ) :
    MemLp (estimate K X s ∘ disclosed X L T s) 2 (μ.prod γ) := by
  have := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have hi : MemLp X 2 (K ∘ₘ ν) :=
    MemLp.of_bound hX.aestronglyMeasurable M (ae_of_all _ hM)
  have he : estimate K X s ∘ disclosed X L T s = trial K X s ∘ tagged L T := by
    funext z
    rfl
  rw [he]
  exact (trial_lp ν K hX hi s).comp_measurePreserving (tagged_preserves μ hL hT)

theorem disclosed_gap {M ξ : ℝ} (hL : Measurable L) (hT : Measurable T)
    (hX : Measurable X) (hM : ∀ a, ‖X a‖ ≤ M) (hξ : 0 < ξ) :
    let s := (√(1+ξ/4))⁻¹
    gap ξ * (∫ z, ‖X (T z.1) - estimate K X s (disclosed X L T s z)‖^2 ∂μ.prod γ) ≤
      disclosureInfo μ e L T X (1+ξ/4) - disclosureInfo μ e L T X (1+3*ξ/4) := by
  intro s
  have := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have hi : MemLp X 2 (K ∘ₘ ν) :=
    MemLp.of_bound hX.aestronglyMeasurable M (ae_of_all _ hM)
  have hp := tagged_preserves (E := Space n) μ hL hT
  have hj : Integrable (fun z => ‖trial K X s z-X z.2.1‖^2) (experiment ν K (Space n)) :=
    ((trial_lp ν K hX hi s).sub (latent_lp ν K hi)).norm.integrable_sq
  have he : (∫ z, ‖X (T z.1) - estimate K X s (disclosed X L T s z)‖^2 ∂μ.prod γ) =
      ∫ z, ‖trial K X s z-X z.2.1‖^2 ∂experiment ν K (Space n) := by
    refine Eq.trans ?_ (hp.hasLaw.integral_comp hj.aestronglyMeasurable)
    exact integral_congr_ae (ae_of_all _ fun z => congrArg (fun r : ℝ => r^2)
      (norm_sub_rev (X (T z.1)) (estimate K X s (disclosed X L T s z))))
  rw [he]
  exact estimator_gap e ν K hX hM hξ

end Six.OutputError
