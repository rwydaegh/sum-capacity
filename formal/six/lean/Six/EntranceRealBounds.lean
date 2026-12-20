import Six.EntranceRealDecay
import Six.EntranceRealStart
import Six.EntranceRealWeak

/-! Initial and later divergence for the same conditional experiment.
Only data processing for the extra pilot is used at the later time.
The small factor in front of its cost comes from the heat of the
other sender's residual, not from small pilot information. -/

noncomputable section
namespace Six.EntranceReal.Classes

open MeasureTheory Letters.ShiftLaw Comparison Comparison.TwoRows Finset Set Real

variable {ι κ E Ω ι' κ' E' Ω' : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] (a : Classes ι κ E Ω)
    [Fintype ι'] [Fintype κ'] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    [MeasurableSpace Ω'] (d : Classes ι' κ' E' Ω') (Q : κ' → ℝ)
    (k : Constants) (v : Reference) (f : Frame) (i j : Row) (b : Heats)
    (m : Smoothing k b) {δ u : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)
    {r ρ : ℝ}

include hv m in
theorem initial_bound (hs : a.sharedCost v ≤ i.Dstar) (hp : a.privateCost ≤ i.eB)
    (hi : a.divergence k v b 1 - a.coarse k v b 1 ≤ disclosure k f j) :
    a.divergence k v b 1 ≤ initialLoss k v i + disclosure k f j := by
  linarith only [a.initial_le k v b m hv i hs hp,hi]

include hv hg in
theorem later_bound (hr : 0 < r) (hr' : 8*r ≤ b.η₀)
    (hρ : 0 ≤ ρ) (hd : ρ ≤ 1) (hs : 18*v.g ≤ ρ*r)
    (hδ : 96/r*ρ ≤ k.res) (hl : 1 ≤ m.late)
    (hc : ∀ᵐ w ∂a.μ, Heat.Correlation (a.q w) (units (√((1+v.g)*r)) (a.X w)) ρ)
    (hE : a.sharedCost v ≤ i.Dstar) (hB : a.privateCost ≤ i.eB)
    (hQ : ∀ z, 0 ≤ Q z) (hQ' : ∀ z, Q z ≤ r)
    (hw : d.heated Q r ≤ m.warm * residual v i j + disclosure k f j)
    (hu : u ∈ Icc b.ell (1-b.η₀))
    (hi : a.divergence k v b u - a.coarse k v b u ≤
      d.heated Q (variance k v b u true / v.g)) :
    a.divergence k v b u ≤ lateLoss k v f i j b m := by
  have hp := hv.hg
  have he := (TwoRows.initial_bound k v i j b m hp).1
  have h₀ := (a.coarse_decay k v b m hv hg hr hr' hρ hd hs hc hu).trans
    ((mul_le_mul_of_nonneg_left (a.initial_le k v b m hv i hE hB) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ hp.le) he))
  have h₁ := hi.trans ((d.weak_heat Q v b hv hr hr' hQ hQ'
    (late_noise k v b m hv hg hu)).trans (mul_le_mul_of_nonneg_left hw hp.le))
  have h₂ := mul_le_mul_of_nonneg_right hl (mul_nonneg hp.le
    (add_nonneg (mul_nonneg m.warm_nonneg (residual_nonneg v i j hp)) (disclosure_nonneg k f j)))
  unfold lateLoss
  linarith only [h₀,h₁,h₂]

end Six.EntranceReal.Classes
