import Six.DirectSimPhysical

/-! # The uniform price of the first change of observation -/

noncomputable section
namespace Six.HighShared

open Comparison CrossWeak

variable (k : Constants) (v : Reference) (f : Frame) (i z : Row) (b : Heats)
  (W : ℝ) {δ r : ℝ}

def price := 3*(W+k.θ⁻¹+2)/(b.d/2)

theorem half_pos : 0 < b.d/2 := div_pos (mul_pos (Real.exp_pos 1) b.η_pos) (by norm_num)

theorem price_nonneg (hw : 1 ≤ W) : 0 ≤ price k b W :=
  div_nonneg (mul_nonneg (by norm_num) (add_nonneg
    (add_nonneg (zero_le_one.trans hw) (inv_nonneg.mpr k.θ_nonneg)) (by norm_num)))
    (half_pos b).le

local notation "Q" => Comparison.residual v i z

theorem price_bound (hv : Valid v δ) (hw : 1 ≤ W) (hr : 0 < r)
    (hs : r < 1/8) (hp : 0 ≤ v.g*v.r) (hg : v.g*v.r ≤ r/2) :
    (dE v b)^2 * ((v.g*v.r+r)*(W*Q + (k.θ⁻¹+2)*i.eB + 2*k.θ*f.B)) ≤
      b.d/2 * price k b W * v.g * (Q + k.θ*f.B) := by
  have he : i.eB ≤ Q := by
    unfold Comparison.residual
    exact (le_add_of_nonneg_right z.heB).trans
      (le_add_of_nonneg_right (mul_nonneg hv.hg.le (add_nonneg i.hDstar z.hDstar)))
  have ht := inv_nonneg.mpr k.θ_nonneg
  have hW := zero_le_one.trans hw
  have hq := residual_nonneg v i z hv.hg
  have hz := mul_nonneg k.θ_nonneg f.hB
  have hA := add_nonneg (mul_nonneg hW hq)
    (mul_nonneg (add_nonneg ht (by norm_num : (0:ℝ) ≤ 2)) i.heB)
  have hc : W*Q + (k.θ⁻¹+2)*i.eB + 2*k.θ*f.B ≤
      (W+k.θ⁻¹+2)*(Q+k.θ*f.B) := by
    linarith only [mul_le_mul_of_nonneg_left he (add_nonneg ht (by norm_num : (0:ℝ) ≤ 2)),
      mul_nonneg (add_nonneg hW ht) hz]
  have hu := mul_le_mul (dE_bound v b hv) (show v.g*v.r+r ≤ 1 by linarith only [hs,hg])
    (add_nonneg hp hr.le) (mul_nonneg (by norm_num) hv.hg.le)
  rw [← mul_assoc,price,mul_div_cancel₀ _ (half_pos b).ne']
  refine (mul_le_mul hu hc (add_nonneg hA (by linarith only [hz]))
    (by linarith only [hv.hg])).trans ?_
  exact le_of_eq (by ring)

end Six.HighShared
