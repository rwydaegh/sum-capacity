import Six.FineBlockPilot
import Six.FrameClean

/-!
# Comparing the terminal mean with the noisy word

Use the same label posterior at the two heats. The terminal pilot can
have any extra variance. Its presence does not change the conditional
loss when the original pilot and label are retained.
-/

noncomputable section
namespace Six.PilotCharge

open MeasureTheory Letters.Channel Comparison Comparison.TwoRows FineBlock
open scoped ENNReal

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
  {v : Reference} {i j : Row} (h : Record x k d s v i j) (T : ℝ) (b : Heats)

theorem loss_real {t : ℝ} (ht : 0 < t) :
    (averagedLoss x k d s h T t).toReal = ∫ y, deviation x k d s t y ∂law x k d := by
  rw [averagedLoss_eq x k d s h T ht, ENNReal.toReal_ofReal]
  exact integral_nonneg fun y =>
    condD_nonneg d.basis (conditional x k d y) (s y) d.Q ht (variance_nonneg x k d s h)

/-- The three fields used for passing from the measured conditional
mean to the shifted observation. The final loss is bounded by the
original divergence at unit heat. -/
theorem terminal_cost
    (hi : i.D₁ = ∫ y, deviation x k d s 1 y ∂law x k d) :
    let L := (averagedLoss x k d s h T (1+b.ξ)).toReal
    0 ≤ L ∧ L ≤ i.D₁ ∧
    (v.g*v.r ≤ b.ξ → ∃ U, trialMean x k d s h T b ≤ U ∧
      FineInformation.Continuation (trialInfo x k d s h T (1+b.ξ)) U b.ξ
        ((v.g*v.r+(1+b.ξ))*L)) := by
  have hf : averagedLoss x k d s h T 1 ≠ ∞ := by
    rw [averagedLoss_eq x k d s h T one_pos]
    exact ENNReal.ofReal_ne_top
  have hle := averagedLoss_anti x k d s h T zero_le_one
    (le_add_of_nonneg_right b.ξ_pos.le)
  refine ⟨ENNReal.toReal_nonneg, ?_, fun hx => conditional_means x k d s h T b hx
    (ne_top_of_le_ne_top hf hle)⟩
  rw [hi, ← loss_real x k d s h T one_pos]
  exact ENNReal.toReal_mono hf hle

end Six.PilotCharge

