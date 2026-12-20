import Six.OutputErrorObserve
import Six.OutputErrorLinear
import Six.OutputErrorPosterior

/-! # The score projection for the perturbed reading

A common sample space realizes two conditional laws. The finer
observation supplies the pilot score and a fresh Gaussian noise.
The retained observation is a measurable function of this pair.
Its remaining Gaussian noise is the orthogonal innovation.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B Ξ ι α β : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace Ξ]
    [MeasurableSpace α] [MeasurableSpace β]
    (e : OrthonormalBasis ι ℝ E) (c : ι → ℝ)
    (ν : Measure B) [IsProbabilityMeasure ν] (K : Kernel B Ω) [IsMarkovKernel K]
    (η : Measure β) [IsProbabilityMeasure η] (J : Kernel β α) [IsMarkovKernel J]
    {μ : Measure Ξ} {T : Ξ → B × Ω × E} {W : Ξ → (β × α × E) × E}
    {X : Ω → E} {Y : α → E} {U H : Ξ → E} {τ d : ℝ}

local notation "A" => Block ι (Lp ℝ 2 μ)
local notation "P" => experiment ν K E
local notation "Q" => experiment η J E
local notation "γ" => stdGaussian E

def pilotField (J : Kernel β α) (Y : α → E) (W : Ξ → (β × α × E) × E) (z : Ξ) :=
  mixed J Y (view Y (W z).1)

theorem pilotField_lp (hy : Measurable Y) (hw : MeasurePreserving W μ ((Q).prod γ)) :
    MemLp (pilotField J Y W) 2 μ :=
  ((mixed_lp η J Y hy).comp_fst γ).comp_measurePreserving hw

set_option maxHeartbeats 600000 in
theorem pilot_projection (ht : 0 < τ) (hd : 0 < d)
    (hX : Measurable X) (hY : Measurable Y)
    (hT : MeasurePreserving T μ P) (hW : MeasurePreserving W μ ((Q).prod γ))
    (hU : MemLp U 2 μ) (hH : MemLp H 2 μ)
    (hnoise : ∀ᵐ z ∂μ, (T z).2.2 = (noises τ d ((W z).1.2.2,(W z).2)).2)
    (hhigh : ∀ᵐ z ∂μ, H z = U z + √d • (W z).2)
    {G : (β × E) × E → B × E} (hG : Measurable G)
    (he : view X ∘ T = fun z => G (view Y (W z).1,(W z).2))
    (L : A) (hL : Observable e μ (view X ∘ T) L) :
    ∃ V : Submodule ℝ A, ∃ _hV : V.HasOrthogonalProjection,
      L ∈ V ∧ V.starProjection (fullScore c (1/d)
        ((√τ)⁻¹ • coord e (pilotField_lp η J hY hW)) (coord e hU) (coord e hH)) =
        scale (whitening c (postDev τ d))
          (coord e ((mixed_lp ν K X hX).comp_measurePreserving hT)) := by
  have hn : MemLp (fun z => (W z).1.2.2) 2 μ :=
    ((noise_lp η J).comp_fst γ).comp_measurePreserving hW
  have hz : MemLp (fun z => (T z).2.2) 2 μ := (noise_lp ν K).comp_measurePreserving hT
  have hcor := combine_noise e c (√τ) (postDev τ d) (1/d) hn hz hU hH (by
    filter_upwards [hnoise,hhigh] with z h₁ h₂
    rw [h₁,h₂]
    have hh := (after_extra ht hd (0 : E) ((W z).1.2.2,(W z).2)).2.2
    have hu (x y : E) : x - (x+y) = -y := by abel
    simpa only [hu] using hh)
  rw [split_score]
  exact score_projection e (pulled_tests ν K hX hT)
    (fresh_tests η J hY hW hG he)
    ((mixed_lp ν K X hX).comp_measurePreserving hT) hz (pilotField_lp η J hY hW) hn
    _ _ _ _ hcor (pulled_observable e ν K hX hT) hL

end Six.OutputError
