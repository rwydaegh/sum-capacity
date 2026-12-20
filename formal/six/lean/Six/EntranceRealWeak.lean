import Six.EntranceRealRows

/-! The other sender's residual, conditioned on the extra pilot.
After moving the gain across the Gaussian channel, its effective noise
is at least η/(4g). The full pilot cost therefore acquires a factor g. -/

noncomputable section
namespace Six.EntranceReal

open MeasureTheory HeatBlocks FineDiagonal Letters Letters.Entropy
  Comparison Comparison.TwoRows Finset Set Real

variable {ι κ E Ω : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] (a : Classes ι κ E Ω)
    (Q : κ → ℝ) (v : Reference) (b : Heats)
    {δ r t : ℝ} (hv : Valid v δ)

def Classes.heated (t : ℝ) := cost a.e Q a.μ a.p a.X (fun _ => t)

include hv in
theorem Classes.weak_heat (hr : 0 < r) (hr' : 8*r ≤ b.η₀)
    (hQ : ∀ i, 0 ≤ Q i) (hQ' : ∀ i, Q i ≤ r)
    (ht : b.η₀/(4*v.g) ≤ t) :
    a.heated Q t ≤ v.g * a.heated Q r := by
  let := a.prob
  have hi := regular_refined a.e Q a.μ a.p a.q a.x a.hp a.hq
  have hg := hv.hg
  have h₁ := (div_le_iff₀ (by positivity : 0 < 4*v.g)).mp ht
  have h₂ : 2*r ≤ v.g*t := by linarith only [h₁, hr']
  have ht' : 0 < t := (div_pos b.η_pos (by positivity : 0 < 4*v.g)).trans_le ht
  have hrt : r ≤ t := by
    linarith only [mul_le_mul_of_nonneg_right (show v.g ≤ 1 by linarith only [hv.hg']) ht'.le,
      hr,h₂]
  unfold heated cost
  rw [← integral_const_mul]
  refine integral_mono (hi _) ((hi _).const_mul _) fun w => ?_
  have hw := contraction a.e (a.p w) (a.X w) Q (fun _ => r) (c := 2*r)
    (fun _ => hr) (fun i => add_pos_of_nonneg_of_pos (hQ i) hr)
    (fun i => by linarith only [hQ' i]) (sub_nonneg.mpr hrt)
  rw [show (fun _ : κ => r+(t-r)) = fun _ => t by ext; ring] at hw
  have hd := D_nonneg a.e (a.p w) (a.X w) Q (fun _ => t) (fun _ => ht')
    (fun i => add_pos_of_nonneg_of_pos (hQ i) ht')
  apply le_of_mul_le_mul_left _ (show 0 < 2*r by positivity)
  have he : 2*r ≤ v.g*(2*r+(t-r)) := by linarith only [h₂,mul_pos hg hr]
  linarith only [mul_le_mul_of_nonneg_left hw hg.le,mul_le_mul_of_nonneg_right he hd]

end Six.EntranceReal
