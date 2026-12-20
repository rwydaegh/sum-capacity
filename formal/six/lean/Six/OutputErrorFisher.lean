import Six.OutputErrorKernelDrop
import Six.OutputErrorLaw

/-! # The finite-word conditional Fisher comparison

The relative loss drop between two heats lies between the length
of the interval times the final and initial relative Fisher energies.
No differentiability of a conditional distribution is required.
-/

noncomputable section
namespace Six.OutputError.Gaussian

open Letters MeasureTheory ProbabilityTheory Smoothed Real Set
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B] (e : OrthonormalBasis ι ℝ E)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → B} {X : Ω → E}
    {p a b : ℝ} (ν : Measure B) [IsProbabilityMeasure ν] (K : Kernel B Ω) [IsMarkovKernel K]

variable [StandardBorelSpace Ω] [Nonempty Ω]

include e in
theorem interval_drop (hl : Measurable L) (hx : Measurable X) (hi : MemLp X 2 μ)
    (hp : 0 ≤ p) (ha : 0 < a) (hab : a ≤ b) :
    (b-a)*score μ L X p b ≤ loss μ L X p a-loss μ L X p b ∧
    loss μ L X p a-loss μ L X p b ≤ (b-a)*score μ L X p a := by
  have := (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have h := kernel_drop e (μ.map L) (condDistrib id L μ) hx (latent_state μ hl hi) hp ha hab
  rw [loss_eq e μ hl hx hi,loss_eq e μ hl hx hi p b,score_eq e μ hl hx hi hp ha,
    score_eq e μ hl hx hi hp (ha.trans_le hab)]
  exact h

end Six.OutputError.Gaussian
