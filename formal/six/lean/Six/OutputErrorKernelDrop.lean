import Six.OutputErrorWeighted
import Six.OutputErrorPressure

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

theorem fisher_anti (hx : Measurable X) (hi : MemLp X 2 (K ∘ₘ ν)) (hp : 0 ≤ p) (ha : 0 < a) :
    AntitoneOn (pilotFisher e ν K hx hi p) (Icc a b) := by
  intro s hs t _ hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  have hs' := ha.trans_le hs.1
  have ht := hs'.trans hst
  have hu := relative_energy e ν K p hs' hst hx hi
  rw [raw_energy e ν K hx hi hp ht,raw_energy e ν K hx hi hp hs'] at hu
  have hb := add_pos_of_nonneg_of_pos hp hs'
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le (add_le_add_right hst.le p) 2)
    (sq_nonneg _)).trans hu

theorem kernel_drop (hx : Measurable X) (hi : MemLp X 2 (K ∘ₘ ν))
    (hp : 0 ≤ p) (ha : 0 < a) (hab : a ≤ b) :
    (b-a)*pilotFisher e ν K hx hi p b ≤ pilotLoss e ν K hi p a-pilotLoss e ν K hi p b ∧
    pilotLoss e ν K hi p a-pilotLoss e ν K hi p b ≤ (b-a)*pilotFisher e ν K hx hi p a :=
  loss_drop e ν K hx hi hp ha hab (fisher_anti e ν K hx hi hp ha)

end Six.OutputError.Gaussian
