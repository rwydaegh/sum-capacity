import Six.SeparateBasic
import Six.SeparateGap

/-! Compare the two-user price with its tangent at phase A. Stationarity
removes all linear terms. When the scaled private powers are small the
positive log gaps of the private signals dominate the noise gaps. -/

noncomputable section
namespace Six.Separate
open Real


variable {g α h z r s t b₁ b₂ v₁ v₂ : ℝ}

private theorem logs {B N C A : ℝ} (hB : 0 < B) (hN : 0 < N)
    (hC : 0 < C) (hA : 0 < A) :
    log (B/N) = log B - log N ∧
    log (C*A/B^2) = log C + log A - 2*log B := by
  refine ⟨log_div hB.ne' hN.ne', ?_⟩
  rw [log_div (mul_pos hC hA).ne' (pow_pos hB _).ne', log_mul hC.ne' hA.ne',
    log_pow, Nat.cast_ofNat]

set_option maxHeartbeats 850000 in
private theorem price_gap (stat : Stationary g α h z r s t) (hg : 0 < g)
    (hz : 0 ≤ z) (hr : 0 ≤ r) (ha : Valid g b₁ b₂ v₁ v₂) :
    WA g α h z r - W g α h b₁ b₂ v₁ v₂ =
      (1-2*g*h) * (gap (g+b₂+g*v₁) (Z g z r) + gap (g+b₁+g*v₂) (Z g z r)) +
      g*h * (gap (g^2+b₁+g*b₂) (K g z) + gap (g^2+b₂+g*b₁) (K g z)) +
      (g*h * (gap (1+v₁+g*v₂) (1+(1+g)*r) + gap (1+v₂+g*v₁) (1+(1+g)*r)) -
      (gap (1+g*v₁) (1+g*r) + gap (1+g*v₂) (1+g*r))) := by
  have hb₁ := ha.b₁_nn
  have hb₂ := ha.b₂_nn
  have hv₁ := ha.v₁_nn
  have hv₂ := ha.v₂_nn
  have h₁ := logs (B := g+b₂+g*v₁) (N := 1+g*v₁) (C := g^2+b₁+g*b₂)
    (A := 1+v₁+g*v₂) (by positivity) (by positivity) (by positivity) (by positivity)
  have h₂ := logs (B := g+b₁+g*v₂) (N := 1+g*v₂) (C := g^2+b₂+g*b₁)
    (A := 1+v₂+g*v₁) (by positivity) (by positivity) (by positivity) (by positivity)
  have h₀ := logs (B := Z g z r) (N := 1+g*r) (C := K g z) (A := 1+(1+g)*r)
    (by unfold Z; positivity) (by positivity) (by unfold K; positivity) (by positivity)
  unfold WA JA W D J d j
  rw [h₁.1, h₁.2, h₂.1, h₂.2, h₀.1, h₀.2]
  have hs := stat.z_eq
  have hv := stat.r_eq
  unfold gap
  unfold Z K at *
  linear_combination (b₁+b₂-2*z)*hs + g*(v₁+v₂-2*r)*hv

/-- For small scaled private powers, the stationary symmetric phase A is
the unique maximizer. No bound on either total power is required. -/
theorem tangent (stat : Stationary g α h z r s t) (hg : 0 < g) (hg' : g ≤ 1/10000)
    (hh : 1/2 ≤ h) (hh' : 2*g*h < 1) (hz : 0 ≤ z) (hr : 0 ≤ r) (hr' : r ≤ 2)
    (ha : Valid g b₁ b₂ v₁ v₂) (hu₁ : g*v₁ ≤ 1/1000) (hu₂ : g*v₂ ≤ 1/1000) :
    W g α h b₁ b₂ v₁ v₂ ≤ WA g α h z r ∧
    (W g α h b₁ b₂ v₁ v₂ = WA g α h z r → b₁ = z ∧ b₂ = z ∧ v₁ = r ∧ v₂ = r) := by
  have hb₁ := ha.b₁_nn
  have hb₂ := ha.b₂_nn
  have hv₁ := ha.v₁_nn
  have hv₂ := ha.v₂_nn
  have hZ : 0 < Z g z r := by unfold Z; positivity
  have hK : 0 < K g z := by unfold K; positivity
  have hz₁ : 0 < g+b₁+g*v₂ := by positivity
  have hz₂ : 0 < g+b₂+g*v₁ := by positivity
  have h₁ := gap_nonneg hz₁ hZ
  have h₂ := gap_nonneg hz₂ hZ
  have hC := sub_pos.mpr hh'
  have hZsum := mul_nonneg hC.le (add_nonneg h₂ h₁)
  have hKsum : 0 ≤ g*h * (gap (g^2+b₁+g*b₂) (K g z) + gap (g^2+b₂+g*b₁) (K g z)) :=
    mul_nonneg (mul_nonneg hg.le (by linarith)) (add_nonneg
      (gap_nonneg (by positivity) hK) (gap_nonneg (by positivity) hK))
  have he := price_gap stat hg hz hr ha
  by_cases hv : v₁ ≠ r ∨ v₂ ≠ r
  · have hs : W g α h b₁ b₂ v₁ v₂ < WA g α h z r := by
      rw [← sub_pos, he]
      exact add_pos_of_nonneg_of_pos (add_nonneg hZsum hKsum)
        (sub_pos.mpr (gap_lt hg hg' hh hr hr' hv₁ hv₂ hu₁ hu₂ hv))
    exact ⟨hs.le, fun eq => (hs.ne eq).elim⟩
  push Not at hv
  obtain ⟨hr₁, hr₂⟩ := hv
  subst v₁ v₂
  rw [show 1+r+g*r = 1+(1+g)*r by ring, gap_self, gap_self,
    zero_add, mul_zero, sub_zero, add_zero] at he
  refine ⟨sub_nonneg.mp (he.symm ▸ add_nonneg hZsum hKsum), fun eq => ?_⟩
  have hsum : gap (g+b₂+g*r) (Z g z r) + gap (g+b₁+g*r) (Z g z r) = 0 := by
    apply (mul_eq_zero.mp (show (1-2*g*h) *
      (gap (g+b₂+g*r) (Z g z r) + gap (g+b₁+g*r) (Z g z r)) = 0 by
        linarith only [he, eq, hZsum, hKsum])).resolve_left hC.ne'
  have he₁ := (gap_eq_zero_iff hz₁ hZ).mp (by linarith only [hsum, h₁, h₂])
  have he₂ := (gap_eq_zero_iff hz₂ hZ).mp (by linarith only [hsum, h₁, h₂])
  unfold Z at he₁ he₂
  exact ⟨by linarith only [he₁], by linarith only [he₂], rfl, rfl⟩

end Six.Separate
