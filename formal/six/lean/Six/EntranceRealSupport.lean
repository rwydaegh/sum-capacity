import Six.EntranceRealMixture
import Six.EntranceRealCross

/-! Tangent estimate for a Gaussian replacement with side information.
The side coordinate is identical in the two experiments. The active
coordinates are expressed in units of their own standard deviations. -/

noncomputable section
namespace Six.EntranceReal.Mixture

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

variable {E Ω A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace A]

/-- At fixed side value 's' the replacement is a mixture of translates
of the identity-covariance Gaussian. The scalar c accounts for all
normalizations in the joint density. -/
structure Observation (μ : Measure Ω) (D : Ω → E) (A : Type) [MeasurableSpace A] where
  ν : Measure (A × E)
  P : A → Measure E
  prob : ∀ s, IsProbabilityMeasure (P s)
  side : Ω → A
  trial : Ω → E
  f : A × E → ℝ
  g : A × E → ℝ
  c : A → ℝ
  c_pos : ∀ s, 0 < c s
  mixture : ∀ s y, g (s,y) = c s * density (P s) y
  fm : Measurable f
  fp : ∀ z, 0 < f z
  gm : Measurable g
  observed : HasLaw (fun w => (side w,trial w + D w))
    (ν.withDensity (fun z => ENNReal.ofReal (f z))) μ
  replaced : HasLaw (fun w => (side w,trial w))
    (ν.withDensity (fun z => ENNReal.ofReal (g z))) μ
  self_int : Integrable (fun w => -log (f (side w,trial w + D w))) μ
  trial_int : Integrable (fun w => -log (g (side w,trial w))) μ
  pairing_int : Integrable (fun w => ⟪score (P (side w)) (trial w), D w⟫) μ

attribute [instance] Observation.prob

namespace Observation

variable {μ : Measure Ω} {D : Ω → E} (o : Observation μ D A)

def actualEntropy := 2 * ∫ w, -log (o.f (o.side w,o.trial w + D w)) ∂μ
def trialEntropy := 2 * ∫ w, -log (o.g (o.side w,o.trial w)) ∂μ
def pairing := ∫ w, ⟪score (o.P (o.side w)) (o.trial w),D w⟫ ∂μ

theorem support [IsProbabilityMeasure μ] (hd : Integrable (fun w => ‖D w‖^2) μ) :
    o.actualEntropy ≤ o.trialEntropy + 2 * o.pairing + ∫ w, ‖D w‖^2 ∂μ := by
  have hp (z : A × E) : 0 < o.g z := by
    obtain ⟨s,y⟩ := z
    rw [o.mixture]
    exact mul_pos (o.c_pos s) (positive _ _)
  have hc := entropy_compare o.fm o.fp o.observed o.gm hp o.replaced o.self_int o.trial_int
    (o.pairing_int.fun_add (hd.div_const 2))
  have he : (∫ w, -log (o.f (o.side w,o.trial w+D w)) ∂μ) ≤
      (∫ w, -log (o.g (o.side w,o.trial w)) ∂μ) +
        ∫ w, ⟪score (o.P (o.side w)) (o.trial w),D w⟫ + ‖D w‖^2/2 ∂μ := by
    apply hc
    refine ae_of_all _ fun w => ?_
    rw [o.mixture,o.mixture,log_mul (o.c_pos _).ne' (positive _ _).ne',
      log_mul (o.c_pos _).ne' (positive _ _).ne']
    linarith only [tangent (o.P (o.side w)) (o.trial w) (D w)]
  rw [integral_add o.pairing_int (hd.div_const 2),integral_div] at he
  unfold actualEntropy trialEntropy pairing
  linarith only [he]

end Observation
end Six.EntranceReal.Mixture
