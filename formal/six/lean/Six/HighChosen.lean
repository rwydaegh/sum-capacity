import Six.WeakPaths

/-! # A single choice of the constants suffices -/

noncomputable section
namespace Six

open Filter Real Set Letters.Operational FrameParameters
open scoped Topology

theorem six_regimes_of_one_choice {p : Data} (hT : 0 ≤ p.T) (a : Choice p)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100)
    (h : ∀ᶠ g in 𝓝[>] (0:ℝ), TerminalRows.ChangesNeeded a hT δ g) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → ∃ D : Plan g,
      (0 < D.mL ∧ D.mL < D.mS ∧ D.mS < D.mMinus ∧ D.mMinus < D.mPlus ∧
        D.mPlus < g^2*star g) ∧
      (∀ P : ℝ, g^2*P ∈ Ioo D.mMinus D.mPlus → sSup (Separate.rates g P) < D.rate (g^2*P)) ∧
      ∀ a b : ℝ, a^2 = g → b^2 = g →
        (∀ P : ℝ, 0 ≤ P → Achieves a b P (D.rate (g^2*P)) ∧
          sumCapacity a b P P = D.rate (g^2*P)) ∧
        (∀ P Q : ℝ, 0 < P → 0 < Q → (Budgets.Optimal a b P Q ↔
          D.mS ≤ g^2*(P+Q)/2 ∧ g^2*(P+Q)/2 ≤ D.mMinus)) := by
  apply six_regimes_of_clean a.k a.b a.m a.angle a.absorb a.terminal hδ hd
  apply FrameParameters.sufficient a
  exact h.mono fun _ hh => FrameResidual.estimates a
    (TerminalRows.estimates a hT (TerminalRows.changes_suffice a hT hh))

end Six
