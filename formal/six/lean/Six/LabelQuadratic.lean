import Six.LabelSDPI
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Quadratic comparison around the original probability law. Two
applications of the mean value theorem give a common intermediate
point in the exact second-order remainder for relative entropy. -/

noncomputable section
namespace Six.Label
open Real Set

theorem kl_quadratic {u ε : ℝ} (hu : |u| ≤ ε) (he : ε < 1) :
    u^2 / (2*(1+ε)) ≤ (1+u)*Real.log (1+u)-u ∧
    (1+u)*Real.log (1+u)-u ≤ u^2 / (2*(1-ε)) := by
  let F := fun t : ℝ => (1+t*u) * log (1+t*u) - t*u
  let D := fun t : ℝ => log (1+t*u) * u
  let G := fun t : ℝ => u^2 / (1+t*u)
  have bound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |t*u| ≤ ε := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hu
  have pos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1+t*u := by
    linarith [(abs_le.mp (bound t ht)).1]
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F (D t) t := by
    have hh := (hasDerivAt_id' t).mul_const u
    have hi := hh.const_add 1
    have hn := (pos t ht).ne'
    convert (hi.mul (hi.log hn)).sub hh using 1
    unfold D
    field_simp
    ring
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt D (G t) t := by
    have hi := ((hasDerivAt_id' t).mul_const u).const_add 1
    convert (hi.log (pos t ht).ne').mul_const u using 1
    unfold G
    ring
  obtain ⟨t, ht, h₁⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F D zero_lt_one
    (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs => hF s (Ioo_subset_Icc_self hs)) (fun s => s^2) (fun s => 2*s)
    (by fun_prop) (fun s _ => by simpa using! ((hasDerivAt_id' s).pow 2))
  have sub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2.le
  obtain ⟨r, hr, h₂⟩ := exists_hasDerivAt_eq_slope D G ht.1
    (fun s hs => (hD s (sub hs)).continuousAt.continuousWithinAt)
    (fun s hs => hD s (sub (Ioo_subset_Icc_self hs)))
  have hb := abs_le.mp (bound r (sub (Ioo_subset_Icc_self hr)))
  have hp := pos r (sub (Ioo_subset_Icc_self hr))
  simp only [one_pow, zero_pow (by decide : 2 ≠ 0), sub_zero, F, D, G, zero_mul,
    one_mul, add_zero, log_one] at h₁ h₂
  have hq : (1+u)*log (1+u)-u = u^2 / (2*(1+r*u)) := by
    rw [eq_div_iff (by positivity)]
    rw [eq_div_iff ht.1.ne'] at h₂
    apply mul_right_cancel₀ ht.1.ne'
    have hh := (div_mul_eq_mul_div _ _ _).symm.trans h₂
    rw [div_eq_iff hp.ne'] at hh
    linear_combination -(1+r*u)*h₁ - hh
  rw [hq]
  constructor
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hb.2])
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith [hb.1])

end Six.Label
