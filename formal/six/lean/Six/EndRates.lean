import Six.Gaussian

/-! A single symmetric Gaussian phase for the last two regimes.
The private power grows linearly with the total power up to the join
and stays constant thereafter. -/

noncomputable section
namespace Six.EndRates
open Real Letters.GaussianRows

variable {a b g P v : ℝ}

def privatePower (g P : ℝ) := g^2 * P - 1 + g
def cap (g : ℝ) := (1 - g) / (g * (1 + g))

theorem privatePower_star (hg : 0 < g) : privatePower g (star g) = cap g := by
  unfold privatePower star cap
  field_simp
  ring

theorem privatePower_le_cap_iff (hg : 0 < g) :
    privatePower g P ≤ cap g ↔ P ≤ star g := by
  rw [← privatePower_star hg]
  unfold privatePower
  exact (add_le_add_iff_right g).trans ((sub_le_sub_iff_right 1).trans
    (mul_le_mul_iff_right₀ (sq_pos_of_pos hg)))

theorem cap_le_privatePower_iff (hg : 0 < g) :
    cap g ≤ privatePower g P ↔ star g ≤ P := by
  rw [← privatePower_star hg]
  unfold privatePower
  exact (add_le_add_iff_right g).trans ((sub_le_sub_iff_right 1).trans
    (mul_le_mul_iff_right₀ (sq_pos_of_pos hg)))

theorem cap_pos (hg : 0 < g) (hg' : g < 1) : 0 < cap g :=
  div_pos (sub_pos.mpr hg') (by positivity)

theorem power_bounds (hg : 0 < g) (hg' : g < 1) (hm : 0 ≤ privatePower g P) :
    0 < P ∧ privatePower g P < P := by
  unfold privatePower at *
  have hP : 0 < P := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g) h]
  have hg2 : g ^ 2 ≤ 1 := by nlinarith
  exact ⟨hP, by linarith [mul_le_mul_of_nonneg_right hg2 hP.le]⟩

theorem factor (g P v : ℝ) :
    (1 + v + g*P)^2 - (1 + (1+g)*v) * H g P = (P - v) * (privatePower g P - v) := by
  unfold privatePower H
  ring

theorem phase_J (hg : 0 < g) (hP : 0 < P) (hv : 0 ≤ v) :
    Gaussian.J g P P v v =
      2 * log ((1 + (1+g)*v) * H g P / (1 + v + g*P)^2) := by
  have hH : 0 < H g P := by unfold H; positivity
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) hH.ne', log_pow]
  simp only [Gaussian.J, Letters.Rows.S, Letters.Rows.T, Letters.Rows.D, rows, f,
    show 1+P+g*P = H g P by unfold H; ring,
    show 1+v+g*v = 1+(1+g)*v by ring, Nat.cast_ofNat]
  ring

theorem phase_J_nonpos (hg : 0 < g) (hP : 0 < P) (hv : 0 ≤ v)
    (hvP : v ≤ P) (hvm : v ≤ privatePower g P) :
    Gaussian.J g P P v v ≤ 0 := by
  rw [phase_J hg hP hv]
  have hH : 0 < H g P := by unfold H; positivity
  apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
  apply log_nonpos (by positivity)
  apply (div_le_one (by positivity)).mpr
  rw [← sub_nonneg, factor]
  exact mul_nonneg (sub_nonneg.mpr hvP) (sub_nonneg.mpr hvm)

theorem phase_sum (hg : 0 < g) (hP : 0 < P) (hv : 0 ≤ v) :
    (rows g P P v v).S / 2 =
      log ((1 + (1+g)*v) * H g P / (1 + g*v)^2) / 2 := by
  have hH : 0 < H g P := by unfold H; positivity
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) hH.ne', log_pow]
  simp only [Letters.Rows.S, rows, f, add_zero,
    show 1+P+g*P = H g P by unfold H; ring,
    show 1+v+g*v = 1+(1+g)*v by ring, Nat.cast_ofNat]
  ring

theorem fifth_sum (hg : 0 < g) (hP : 0 < P) (hm : 0 ≤ privatePower g P) :
    (rows g P P (privatePower g P) (privatePower g P)).S / 2 = fifth g P := by
  rw [phase_sum hg hP hm, show 1+(1+g)*privatePower g P = g^2*H g P by
    unfold privatePower H
    ring, show g*privatePower g P = x g P by unfold privatePower x; ring]
  rw [show g^2*H g P*H g P / (1+x g P)^2 = (g*H g P / (1+x g P))^2 by
    rw [div_pow, mul_pow]
    ring, log_pow, fifth]
  push_cast
  ring

theorem sixth_sum (hg : 0 < g) (hg' : g < 1) (hP : 0 < P) :
    (rows g P P (cap g) (cap g)).S / 2 = sixth g P := by
  rw [phase_sum hg hP (cap_pos hg hg').le, sixth]
  congr 2
  rw [show 1+(1+g)*cap g = 1/g by unfold cap; field_simp; ring,
    show 1+g*cap g = 2/(1+g) by unfold cap; field_simp; ring]
  field_simp
  ring

theorem fifth_eq_sixth (hg : 0 < g) (hg' : g < 1) :
    fifth g (star g) = sixth g (star g) := by
  have hm : 0 ≤ privatePower g (star g) := (privatePower_star hg).symm ▸ (cap_pos hg hg').le
  have hP := (power_bounds hg hg' hm).1
  rw [← fifth_sum hg hP hm, ← sixth_sum hg hg' hP, privatePower_star hg]

theorem achieve_phase (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg' : g < 1)
    (hv : 0 ≤ v) (hvm : v ≤ privatePower g P) :
    Achieves a b P ((rows g P P v v).S / 2) := by
  obtain ⟨hP, hlt⟩ := power_bounds hg hg' (hv.trans hvm)
  have hvP := hvm.trans hlt.le
  exact Gaussian.achieve_single ha hb hg'.le hP hv hvP (phase_J_nonpos hg hP hv hvP hvm)

/-- The fifth formula is achievable whenever its private power is nonnegative,
including the boundary with zero private power. -/
theorem achieve_fifth (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg' : g < 1)
    (hm : 1 - g ≤ g^2 * P) : Achieves a b P (fifth g P) := by
  have hv : 0 ≤ privatePower g P := by unfold privatePower; linarith
  rw [← fifth_sum hg (power_bounds hg hg' hv).1 hv]
  exact achieve_phase ha hb hg hg' hv le_rfl

/-- At and above the join, the same private power serves all total powers. -/
theorem achieve_sixth (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg' : g < 1)
    (hP : star g ≤ P) : Achieves a b P (sixth g P) := by
  have hv := (cap_pos hg hg').le
  have hvm := (cap_le_privatePower_iff hg).mpr hP
  rw [← sixth_sum hg hg' (power_bounds hg hg' (hv.trans hvm)).1]
  exact achieve_phase ha hb hg hg' hv hvm

end Six.EndRates
