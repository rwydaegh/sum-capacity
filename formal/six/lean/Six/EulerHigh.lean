import Six.EulerAssembly
import Six.FineCompetitor
import Six.FineWord

/-! The converse at all scaled powers bounded away from e on the
upper side. The two descriptions of the class mean use the same
label and independent Gaussian noise. -/
noncomputable section
namespace Six.Euler
open Letters Letters.ShiftLaw Label FineInformation Real Filter Topology

variable {g P q ξ η r δ ρ : ℝ}

theorem Window.means (w : Window g P q ξ η r δ ρ) :
    MeanComparisons g P q ξ η r δ := by
  intro n u α _ p ho _
  have hξ := w.gap
  have ht : 1+ξ+q+ξ ≤ tau g (B g P q) η := by
    linarith only [w.tau_ge,w.tiny]
  exact ⟨competition_of_continuation u p ho w.pos.le w.hr w.heat_small w.hd
    (continuation_backward u p w.hr w.pos.le),
    continuation_forward u p (by positivity : 0 < 1+ξ) w.pos.le hξ ht⟩

/-- The threshold is uniform in the equal power, the signs of both
cross amplitudes and the code length. -/
theorem high (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ {a b P : ℝ}, a^2 = g → b^2 = g → 0 ≤ P →
      Real.exp 1 + ε ≤ g^2*P → Letters.Operational.sumCapacity a b P P ≤
        if P ≤ star g then fifth g P else sixth g P :=
  high_of ε hε (fun w => w.means)

end Six.Euler
