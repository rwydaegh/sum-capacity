import Six

/-! Inspect the operational definition, the Gaussian competitor and the
quantifiers of the two conclusions before the supporting results. -/

#print Letters.Operational.User.energy
#print Letters.Operational.error
#print Letters.Operational.region
#print Letters.Operational.sumCapacity
#print Six.PaperFourth.sums
#check Six.three_phases
#check Six.sum_capacity_at_every_power
#print Six.Transitions
#print Six.Transitions.agree
#print Six.AllPowers
#print Six.PaperFormulas
#print Six.Achieves
#print Six.Budgets.Optimal
#print Six.Separate.rates

-- The two conclusions have no unproved estimates as hypotheses.
example :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ →
      ∀ a b : ℝ, a^2 = g → b^2 = g →
      ∀ P : ℝ, 0 ≤ P → IsGreatest (Six.PaperFourth.sums g P)
        (Letters.Operational.sumCapacity a b P P) :=
  Six.three_phases

example :
    ∃ T : Six.Transitions, ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → Six.AllPowers T g :=
  Six.sum_capacity_at_every_power

#check Six.PaperAttainment.mem
#check Six.PaperFormulas.of_capacity
#check Six.Plan.achieves
#check Six.Separate.strict_loss
#check Six.Separate.arbitrary_mixture
#check Six.Plan.turns_necessary
#check Six.Noisy.capacity
#check Six.Euler.high
#check Six.far_capacity
#check Six.TerminalRows.master_of_test
#check Six.OutputSecond.actual_estimates
#check Six.Joins.Master.uniform
#check Six.Joins.Master.all_powers

#print axioms Six.PaperAttainment.mem
#print axioms Six.PaperFormulas.of_capacity
#print axioms Six.Plan.achieves
#print axioms Six.Separate.strict_loss
#print axioms Six.Separate.arbitrary_mixture
#print axioms Six.Plan.turns_necessary
#print axioms Six.Noisy.capacity
#print axioms Six.Euler.high
#print axioms Six.far_capacity
#print axioms Six.TerminalRows.master_of_test
#print axioms Six.OutputSecond.actual_estimates
#print axioms Six.Joins.Master.uniform
#print axioms Six.Joins.Master.all_powers
#print axioms Six.sum_capacity_at_every_power
#print axioms Six.three_phases
