import Six.OutputErrorSide

/-! # The amplitude term at the physical angles

The smallest squared diagonal coefficient is computed from all retained
planes, with value one if there are no pairs. The displacement bound
uses the common loss of the two measured rows.
-/

noncomputable section
namespace Six.OutputError

open Real Comparison PhasePrice Frames

variable {k : Constants} {v : Reference} {f : Frame} {i j : Row} {δ : ℝ}

theorem first_power (hv : Valid v δ) : 1 ≤ P0 v.g v.s := by
  rw [P0, le_div_iff₀ hv.hg]
  linarith only [hv.hg',hv.hδ,(abs_lt.mp hv.near.s_close).1,exp_one_gt_two]

theorem precision_le (hv : Valid v δ) : 1/C v.g v.s ≤ v.g := by
  have hc : 0 < C v.g v.s := by unfold C; linarith only [first_power hv]
  rw [div_le_iff₀ hc,C,P0,mul_add,mul_one,mul_div_cancel₀ _ hv.hg.ne']
  linarith only [hv.hg,hv.hδ,(abs_lt.mp hv.near.s_close).1,exp_one_gt_two]

theorem angle_rates (hv : Valid v δ) {b : ℝ} (hb : k.γ*√v.g ≤ b) :
    √v.g / √b ≤ 1/√k.γ * √(√v.g) ∧
    (1/C v.g v.s + 1/d v.g)/b ≤ 2/k.γ * √(√v.g) := by
  have hg := hv.hg
  have hγ := k.γ_pos
  have hs := sqrt_pos.mpr hg
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  obtain ⟨_,hq,_⟩ := powers hg (gain_le hv)
  constructor
  · have hl := sqrt_le_sqrt hb
    rw [sqrt_mul hγ.le] at hl
    rw [div_le_iff₀ (sqrt_pos.mpr hb')]
    calc
      _ = 1/√k.γ * √(√v.g) * (√k.γ * √(√v.g)) := by
        rw [show ∀ x y : ℝ, 1/x * y * (x * y) = (1/x*x) * y^2 from
          fun x y => by ring, one_div, inv_mul_cancel₀ (sqrt_pos.mpr hγ).ne', one_mul,
          sq_sqrt hs.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  · have he := (d_bounds hg (gain_le hv)).1
    rw [div_le_iff₀ hb']
    calc
      _ ≤ 2*(√v.g * √(√v.g)) := by
        have hsq := mul_le_mul_of_nonneg_left hq hs.le
        rw [← sq, sq_sqrt hg.le] at hsq
        linarith only [he,hsq,precision_le hv]
      _ = 2/k.γ * √(√v.g) * (k.γ * √v.g) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

private theorem pair {x y z : ℝ} (hz : 0 ≤ z) (hx : x ≤ z) (hy : y ≤ z) :
    √x * √y ≤ z :=
  (mul_le_mul (sqrt_le_sqrt hx) (sqrt_le_sqrt hy)
    (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq (mul_self_sqrt hz)

/-- The right hand side of the weighted amplitude estimate before
using either of the two angle bounds. -/
def amplitude (v : Reference) (f : Frame) (i j : Row) (K b t : ℝ) :=
  K*√(v.g*i.eB) * ((√b)⁻¹ * √(M v j i) + t*(√f.B+√j.eB)) + K*t*i.eB

def ampRate (γ K : ℝ) := K * (1/√γ + 6/γ)

theorem amplitude_bound (hv : Valid v δ) {K b t : ℝ}
    (hK : 0 ≤ K) (hb : k.γ*√v.g ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ (1/C v.g v.s + 1/d v.g)/b) :
    amplitude v f i j K b t ≤ ampRate k.γ K * √(√v.g) * budget v f i j := by
  obtain ⟨hc,hd⟩ := angle_rates hv hb
  obtain ⟨hn,hi,hj,hB⟩ := budget_bounds (f := f) (i := i) (j := j) hv.hg
  have he := (M_bounds hv.hg).1.trans hi
  have he' := (M_bounds hv.hg).1.trans hj
  have hw : √(v.g*i.eB) * ((√b)⁻¹ * √(M v j i)) ≤
      1/√k.γ * √(√v.g) * budget v f i j := by
    rw [sqrt_mul hv.hg.le, show ∀ a b c e : ℝ, a*b*(c⁻¹*e) = a/c * (b*e) from
      fun a b c e => by rw [div_eq_mul_inv]; ring]
    exact mul_le_mul hc (pair hn he hj) (by positivity) (by positivity)
  have hB' : √(v.g*i.eB) * √f.B ≤ budget v f i j := by
    rw [sqrt_mul hv.hg.le, mul_right_comm, ← sqrt_mul hv.hg.le]
    exact pair hn hB he
  have he'' := (mul_le_of_le_one_left i.heB (gain_le hv)).trans he
  have hsum : √(v.g*i.eB)*(√f.B+√j.eB)+i.eB ≤ 3 * budget v f i j := by
    rw [mul_add]
    linarith only [hB',pair hn he'' he',he]
  have hw' := (mul_le_mul_of_nonneg_left hsum ht).trans
    (mul_le_mul_of_nonneg_right (ht'.trans hd) (by positivity))
  unfold amplitude ampRate
  linear_combination K*hw + K*hw'

end Six.OutputError
