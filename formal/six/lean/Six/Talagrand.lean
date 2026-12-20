import Six.TalagrandJacobian
import Six.Stein
import Six.Quantile

/-! # Gaussian quadratic transport on the real line

The same increasing map works for every probability law. Finite relative
entropy implies the moment bound needed for Gaussian integration by parts.
The inequality for extended nonnegative integrals includes singular laws.
-/

noncomputable section
namespace Six.Talagrand
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

local notation "γ" => gaussianReal 0 1

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Every increasing realization of a law on the standard Gaussian has
quadratic cost at most twice its relative entropy. -/
theorem monotone_cost {f : ℝ → ℝ} (hf : Monotone f) (hp : MeasurePreserving f γ μ)
    (hk : klDiv μ γ ≠ ∞) :
    (∫ x, (f x - x)^2 ∂γ) ≤ 2 * (klDiv μ γ).toReal := by
  have hi : Integrable (fun x => (f x)^2) γ :=
    hp.integrable_comp_of_integrable (KLMoment.integrable_sq hk)
  obtain ⟨hd, hs⟩ := Stein.bound hf hi
  exact (integral_cost_le hf hp hk hd).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))

/-- The increasing coupling used for the one-dimensional Gaussian
transport inequality. Its dependence on a probability kernel is
measurable by `measurable_T`. -/
theorem cost (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫⁻ z, ENNReal.ofReal ((T μ z - z)^2) ∂gaussianReal 0 1) ≤
      2 * klDiv μ (gaussianReal 0 1) := by
  by_cases hk : klDiv μ γ = ∞
  · simp [hk]
  rw [← ofReal_integral_eq_lintegral_ofReal (cost_integrable (mp μ) hk)
    (ae_of_all _ fun _ => sq_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal (monotone_cost (monotone_T μ) (mp μ) hk)).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_toReal hk]
  norm_num

end Six.Talagrand
