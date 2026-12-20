import Six.MeanDegradeEntrance
import Six.OutputErrorSide
import Six.WeakJoint

/-! Uniform smallness of both low noise variances as the gain tends
to zero. Only the fixed heat parameters enter the neighborhood. -/

noncomputable section
namespace Six.MeanWindowLow
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Finset
open scoped RealInnerProductSpace

open Comparison MeanDegrade PhasePrice Filter
open scoped Topology

theorem small (k : Constants) (b : Heats) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ {v : Reference} {δ : ℝ}, Valid v δ → v.β ≤ v.α →
      v.g = g → max (κ k v b) (v.g*CL v.p) ≤ ε := by
  have hw : Continuous (fun g : ℝ => g*(b.D+19)) := by fun_prop
  have hl : Continuous (fun g : ℝ => 3*√g) := by fun_prop
  have hw₀ : (0:ℝ)*(b.D+19) < ε := by simpa only [zero_mul] using hε
  have hl₀ : 3*√(0:ℝ) < ε := by simpa only [sqrt_zero,mul_zero] using hε
  have h₁ : ∀ᶠ g : ℝ in 𝓝[>] 0, g*(b.D+19) < ε :=
    (hw.continuousAt.eventually (gt_mem_nhds hw₀)).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ g : ℝ in 𝓝[>] 0, 3*√g < ε :=
    (hl.continuousAt.eventually (gt_mem_nhds hl₀)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h₁,h₂] with g h₁ h₂
  intro v δ hv hβα hg
  subst g
  exact max_le ((mul_le_mul_of_nonneg_left (WeakNoise.uniform k v b hv) hv.hg.le).trans h₁.le)
    ((OutputError.low_scale hv hβα).trans h₂.le)

end Six.MeanWindowLow
