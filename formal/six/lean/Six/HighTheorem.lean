import Six.HighOutputPair
import Six.HighPaper
import Six.OutputSecondMeasured

/-! # Sum capacity at every power for symmetric Gaussian interference
channels with sufficiently weak interference -/

noncomputable section
namespace Six

open Letters.Operational Set

/-- All four sign pairs and all power budgets use the same five
transitions. The first four have the asymptotics in `Transitions`.
The last is the explicit power `star g`. -/
theorem sum_capacity_at_every_power :
    ∃ T : Transitions, ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → AllPowers T g := by
  apply Joins.Master.all_powers
  apply TerminalRows.master_of_test
  intro n k v t P Q x y d j T U a f i z u hv h
  exact OutputSecond.actual_estimates (j := j) T U a f i z u hv h

/-- The maximum over three Gaussian phases equals the supremum over
all reliable codes. Zero power and phases of zero duration are allowed. -/
theorem three_phases :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ →
      ∀ a b : ℝ, a^2 = g → b^2 = g →
      ∀ P : ℝ, 0 ≤ P → IsGreatest (PaperFourth.sums g P) (sumCapacity a b P P) := by
  obtain ⟨_,g₀,h₀,H⟩ := sum_capacity_at_every_power
  refine ⟨g₀,h₀,?_⟩
  intro g hg hg' a b ha hb P hp
  obtain ⟨_,_,_,_,h⟩ := H g hg hg'
  exact ((h a b ha hb).2.1 P hp).2.2

end Six
