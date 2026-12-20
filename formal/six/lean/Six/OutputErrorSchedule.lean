import Six.OutputErrorHeat
import Six.OutputErrorIntegrable

/-! # A gain-independent constant for the second output

The constant depends only on the two pilot heats, the width of the
information interval and the frame threshold. It is independent of
the residual budget chosen during the comparison.
-/

noncomputable section
namespace Six.OutputError

open Real Comparison FrameParameters FineInformation Set Filter
open scoped Topology

def constant (θ u γ ξ ρ : ℝ) :=
  let K := scoreRate (θ+u) ξ ρ
  rate θ u γ (pilotRate ξ ρ K) (6*((√K+3)+2))

theorem constant_le {θ u γ ξ ρ : ℝ} (hθ : 0 < θ) (hu : θ+u < 1)
    (hξ : 0 < ξ) (hγ : 0 < γ) (_hρ : 0 ≤ ρ) (hr : ρ ≤ 1) :
    constant θ u γ ξ ρ ≤ constant θ u γ ξ 1 := by
  have hp := predictK_pos hξ
  have hj := gap_pos hξ
  have ht := sub_pos.mpr hu
  have hs : scoreRate (θ+u) ξ ρ ≤ scoreRate (θ+u) ξ 1 := by
    unfold scoreRate
    gcongr
  have hm : pilotRate ξ ρ (scoreRate (θ+u) ξ ρ) ≤ pilotRate ξ 1 (scoreRate (θ+u) ξ 1) := by
    unfold pilotRate meanRate
    gcongr
  unfold constant rate directRate ampRate
  dsimp only
  gcongr

/-- This lower bound on the freely chosen error function is simultaneous
in the parameters selected by the comparison. -/
theorem scheduled {p : Data} (a : Choice p)
    (h : ∀ ξ η r θ δ γ, constant θ p.T γ ξ 1 ≤ p.error ξ η r θ δ γ) :
    constant a.k.θ p.T a.k.γ a.b.ξ a.k.res ≤ a.k.fine := by
  have hη : η a.k ≤ 1/100 := min_le_left _ _
  have hr : a.k.res ≤ 1 := by
    linarith only [a.absorb,hη,a.k.θ_nonneg,a.k.ν_nonneg]
  exact (constant_le a.m.pilot_pos (by linarith only [a.pilot] : a.k.θ+p.T<1)
    a.b.ξ_pos a.k.γ_pos a.k.res_nonneg hr).trans
    ((h a.b.ξ a.b.η₀ a.r a.k.θ a.δ a.k.γ).trans a.rates.2.2)

theorem eventually_ready {p : Data} (a : Choice p) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ v : Reference, v.g = g → ∀ δ, Valid v δ →
      6*√v.g ≤ a.k.θ ∧ v.g*v.r ≤ a.b.ξ/8 := by
  filter_upwards [small_gain a.m.pilot_pos,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < a.b.ξ/24 by
      have := a.b.ξ_pos
      positivity))] with g h₁ h₂
  intro v hv δ h
  subst g
  refine ⟨h₁,?_⟩
  have hh : v.g < a.b.ξ/24 := h₂
  linarith only [hh,mul_le_mul_of_nonneg_left h.near.r_hi h.hg.le]

/-- Chain rule and contraction along the additional high-coordinate heat. -/
theorem change_pilot {g J D₀ D₁ Δ : ℝ} (hg : 0 < g) (loss fisher : ℝ → ℝ)
    (hheat : ∀ t ∈ Icc 0 (d g), HasDerivAt loss (-fisher t) t)
    (hmono : AntitoneOn fisher (Icc 0 (d g))) (hkeep : fisher 0 ≤ J)
    (hchain : Δ ≤ D₀-D₁ + (loss 0 - loss (d g))) :
    Δ ≤ D₀-D₁ + d g * J := by
  have hd := (d_pos hg).le
  have hm := segment (D := fun t => -loss t) (k := J) hd fun t ht =>
    ⟨_,(hheat t ht).neg,by rw [neg_neg]; exact
      (hmono (left_mem_Icc.mpr hd) ht ht.1).trans hkeep⟩
  linarith only [hm,hchain]

end Six.OutputError
