import Six.Basic

/-! Quadratic bounds for the logarithmic tangent gap. In the high-power
region the private-signal gaps dominate the noise gaps even when the
unscaled private powers have no fixed upper bound. -/

noncomputable section
namespace Six.Separate
open Real

def gap (y x : ℝ) := (y-x)/x - (log y - log x)

theorem gap_self (x : ℝ) : gap x x = 0 := by simp [gap]

variable {y x : ℝ}

theorem gap_lower (hy : 0 < y) (hx : 0 < x) :
    (y-x)^2 / (2*x*(y+x)) ≤ gap y x := by
  let t := y/x
  have ht : 0 < t := div_pos hy hx
  have hl := log_le_sub_one_of_pos (sqrt_pos.mpr ht)
  rw [log_sqrt ht.le] at hl
  have hb : (t-1)^2 ≤ 2*(t+1)*(√t-1)^2 := by
    have hs := sq_sqrt ht.le
    calc
      _ = ((√t)^2-1)^2 := by rw [hs]
      _ ≤ 2*((√t)^2+1)*(√t-1)^2 := by linarith [sq_nonneg ((√t-1)^2)]
      _ = _ := by rw [hs]
  calc
    _ = (t-1)^2 / (2*(t+1)) := by
      unfold t
      field_simp
    _ ≤ (√t-1)^2 := (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm _ (2*(t+1))])
    _ ≤ t-1-log t := by linarith [sq_sqrt ht.le]
    _ = gap y x := by
      unfold gap t
      rw [log_div hy.ne' hx.ne', sub_div, div_self hx.ne']

theorem gap_upper (hy : 0 < y) (hx : 0 < x) :
    gap y x ≤ (y-x)^2 / (x*y) := by
  have hl := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at hl
  calc
    _ ≤ (y-x)/x + (x/y-1) := by unfold gap; linarith
    _ = _ := by field_simp; ring

theorem gap_nonneg (hy : 0 < y) (hx : 0 < x) : 0 ≤ gap y x :=
  le_trans (by positivity) (gap_lower hy hx)

theorem gap_pos (hy : 0 < y) (hx : 0 < x) (hne : y ≠ x) : 0 < gap y x :=
  lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity))
    (gap_lower hy hx)

theorem gap_eq_zero_iff (hy : 0 < y) (hx : 0 < x) : gap y x = 0 ↔ y = x := by
  constructor
  · intro he
    exact by_contra fun hne => (gap_pos hy hx hne).ne' he
  · rintro rfl
    exact gap_self _

variable {g h r u v : ℝ}

private theorem noise_gap (hg : 0 < g) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    gap (1+g*v) (1+g*r) ≤ g^2*(v-r)^2 := by
  apply (gap_upper (by positivity) (by positivity)).trans
  rw [div_le_iff₀ (by positivity)]
  have hw : 1 ≤ (1+g*r)*(1+g*v) := one_le_mul_of_one_le_of_one_le
    (by simpa using mul_nonneg hg.le hr) (by simpa using mul_nonneg hg.le hv)
  linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ g^2*(v-r)^2 by positivity)]

private theorem signal_gap (hg : 0 < g) (hg' : g ≤ 1/10000) (hh : 1/2 ≤ h)
    (hr : 0 ≤ r) (hr' : r ≤ 2) (hv : 0 ≤ v) (hu : 0 ≤ u)
    (hgv : g*v ≤ 1/1000) (hgu : g*u ≤ 1/1000) :
    8*g^2*((v-r)+g*(u-r))^2 ≤ g*h*gap (1+v+g*u) (1+(1+g)*r) := by
  let A := 1+v+g*u
  let C := 1+(1+g)*r
  have hA : 0 < A := by unfold A; positivity
  have hC : 0 < C := by unfold C; positivity
  have hC' : C ≤ 4 := by unfold C; nlinarith
  have hs : g*(A+C) ≤ 1/500 := by
    have hga : g*A ≤ 1/10000 + 1/1000 + g*(1/1000) := by
      unfold A
      linarith [mul_le_mul_of_nonneg_left hgu hg.le]
    linarith [mul_le_mul_of_nonneg_left hC' hg.le]
  have hc : 8*g*(2*C*(A+C)) ≤ h := by
    linarith [mul_le_mul_of_nonneg_right hC' (show 0 ≤ g*(A+C) by positivity)]
  have he : (v-r)+g*(u-r) = A-C := by unfold A C; ring
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gap_lower hA hC)
    (mul_nonneg hg.le (by linarith : 0 ≤ h)))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ g*(A-C)^2 by positivity)]

private theorem pair_lower (hg : 0 < g) (hg' : g ≤ 1/10000) (a b : ℝ) :
    (a^2+b^2)/4 ≤ (a+g*b)^2+(b+g*a)^2 := by
  have hc : 1/4 ≤ (1-g)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hc (add_nonneg (sq_nonneg a) (sq_nonneg b)),
    mul_nonneg hg.le (sq_nonneg (a+b))]

/-- Equality in the comparison between the two weighted signal gaps
and the two noise gaps requires both private powers to equal r. -/
theorem gap_lt {v₁ v₂ : ℝ} (hg : 0 < g) (hg' : g ≤ 1/10000) (hh : 1/2 ≤ h)
    (hr : 0 ≤ r) (hr' : r ≤ 2) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hu₁ : g*v₁ ≤ 1/1000) (hu₂ : g*v₂ ≤ 1/1000) (hne : v₁ ≠ r ∨ v₂ ≠ r) :
    gap (1+g*v₁) (1+g*r) + gap (1+g*v₂) (1+g*r) <
      g*h*(gap (1+v₁+g*v₂) (1+(1+g)*r) + gap (1+v₂+g*v₁) (1+(1+g)*r)) := by
  have hd : 0 < (v₁-r)^2+(v₂-r)^2 := by
    rcases hne with h₁ | h₂
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h₁)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h₂))
  have hs := mul_le_mul_of_nonneg_left (pair_lower hg hg' (v₁-r) (v₂-r)) (sq_nonneg g)
  linarith only [hs, mul_pos (sq_pos_of_pos hg) hd,
    noise_gap hg hr hv₁, noise_gap hg hr hv₂,
    signal_gap hg hg' hh hr hr' hv₁ hv₂ hu₁ hu₂,
    signal_gap hg hg' hh hr hr' hv₂ hv₁ hu₂ hu₁]

end Six.Separate
