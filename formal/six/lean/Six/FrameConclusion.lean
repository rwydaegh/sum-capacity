import Six.FrameClean
import Six.Sum

/-!
# Conditional six-regime theorem after the clean entropy calculation

The constants must obey the displayed scale inequalities. For every
sufficiently small gain, `FrameClean.Hypotheses` still calls for local
label and heat scales and estimates on both measured rows. These are
the low and weak transport bounds, the second output bound, the warm
and unit residual estimates, the error estimate, and the two entropy
paths with their synchronization and endpoint data.

The covariance frames, finite optimal label tables, coupled disclosures,
clean entropy identities and full output bounds are supplied by the
reduction.
-/

noncomputable section

namespace Six

open Filter Real Set Letters.Operational
open scoped Topology

theorem six_regimes_of_clean (k : Comparison.Constants)
    (b : Comparison.Heats) (m : Comparison.TwoRows.Smoothing k b)
    (hγ : 2*k.C₁*k.γ ≤ 1/16)
    (hsmall : 2*k.res + 12*k.θ + 2*k.ν < Comparison.η k)
    (hr : 3/b.ξ*k.res ≤ k.ν/3) {δ : ℝ} (hδ : 0 < δ)
    (hd : δ ≤ 1/100) (hin : ∀ᶠ g in 𝓝[>] (0:ℝ), FrameClean.Hypotheses k b m δ g) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → ∃ D : Plan g,
      (0 < D.mL ∧ D.mL < D.mS ∧ D.mS < D.mMinus ∧ D.mMinus < D.mPlus ∧
        D.mPlus < g^2*star g) ∧
      (∀ P : ℝ, g^2*P ∈ Ioo D.mMinus D.mPlus → sSup (Separate.rates g P) < D.rate (g^2*P)) ∧
      ∀ a b : ℝ, a^2 = g → b^2 = g →
        (∀ P : ℝ, 0 ≤ P → Achieves a b P (D.rate (g^2*P)) ∧
          sumCapacity a b P P = D.rate (g^2*P)) ∧
        (∀ P Q : ℝ, 0 < P → 0 < Q → (Budgets.Optimal a b P Q ↔
          D.mS ≤ g^2*(P+Q)/2 ∧ g^2*(P+Q)/2 ≤ D.mMinus)) :=
  six_regimes_of_frames k b m hγ hsmall hr hδ hd
    (hin.mono fun _ h => FrameClean.hypotheses k b m h)

end Six
