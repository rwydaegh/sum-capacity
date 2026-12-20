import Six.SeparateBasic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Two parts of the phase domain are separated from the mixed price
using only the direct bound. For two small total powers the loss is of
order at least √g. For two large totals, a scaled private power bounded
away from zero costs a fixed amount. -/
noncomputable section

namespace Six.Separate

open Real

variable {g α w b₁ b₂ v₁ v₂ b v : ℝ}

private theorem slope_bounds (hα : |α-(exp 1)⁻¹| ≤ 1/100000) :
    1/4 ≤ α ∧ α ≤ 1/2 ∧ -log α - 1 ≤ 1/25000 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hα
  have he : 1/3 < (exp 1)⁻¹ := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (exp_pos _) exp_one_lt_three
  have he' : (exp 1)⁻¹ < 1/(5/2) := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [exp_one_gt_d9])
  have ha : 1/4 ≤ α := by linarith
  refine ⟨ha,by linarith,?_⟩
  have hp : 0 < α := by linarith
  have hr : (exp 1)⁻¹ / α ≤ 1 + 1/25000 := by
    rw [div_le_iff₀ hp]
    linarith
  have h := log_le_sub_one_of_pos (div_pos (inv_pos.mpr (exp_pos 1)) hp)
  rw [log_div (inv_pos.mpr (exp_pos 1)).ne' hp.ne', log_inv, log_exp] at h
  linarith only [hr,h]

private theorem sqrt_bound (hg' : g ≤ 1/1000000) : √g ≤ 1/1000 :=
  (sqrt_le_iff).mpr ⟨by norm_num, hg'.trans (by norm_num)⟩

private theorem log_small (hg : 0 < g) (hv : 0 ≤ v) (hb : 0 ≤ b) (h : b ≤ 1-g) :
    d g b v ≤ 0 := by
  refine (log_le_sub_one_of_pos (by positivity : 0 < (g+b+g*v)/(1+g*v))).trans ?_
  rw [sub_nonpos, div_le_one (by positivity)]
  linarith

/-- If the sum of the scaled powers is at most √g, even one
direct logarithm supplies the required deficit. -/
private theorem shortfall (hV : Valid g b₁ b₂ v₁ v₂)
    (hg : 0 < g) (hg' : g ≤ 1/1000000) (hq : b₁+b₂ ≤ √g) :
    d g b₂ v₁ ≤ -√g/4 := by
  have hv := hV.v₁_nn
  have hb := hV.b₂_nn
  have hs := sqrt_bound hg'
  have hu : √g * (g*v₁) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hg)
    rw [← mul_assoc, ← sq, sq_sqrt hg.le]
    linarith only [hV.v₁_le,hq,hb]
  refine (log_le_sub_one_of_pos (by positivity : 0 < (g+b₂+g*v₁)/(1+g*v₁))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith only [hu, hs, hq, hg', hV.b₁_nn]

theorem small_lt (hV : Valid g b₁ b₂ v₁ v₂) (hg : 0 < g) (hg' : g ≤ 1/1000000)
    (hα : |α-(exp 1)⁻¹| ≤ 1/100000) (hw : -√g/100000 < w)
    (h₁ : b₁ ≤ 1-g) (h₂ : b₂ ≤ 1-g) : L g α b₁ b₂ v₁ v₂ < w := by
  refine lt_of_le_of_lt (L_le_D ..) (lt_of_le_of_lt ?_ hw)
  unfold D
  have hd := log_small hg hV.v₂_nn hV.b₁_nn h₁
  have hq := add_nonneg hV.b₁_nn hV.b₂_nn
  have ha := mul_le_mul_of_nonneg_right (slope_bounds hα).1 hq
  rcases le_total (b₁+b₂) (√g) with h | h
  · linarith only [shortfall hV hg hg' h, hd, ha, hq, sqrt_nonneg g]
  · linarith only [log_small hg hV.v₁_nn hV.b₂_nn h₂, hd, h, ha, sqrt_nonneg g]


/-- Replace a scaled private power by any smaller nonnegative value
when the other sender's total exceeds the threshold. The logarithm is
then bounded by its tangent at reciprocal slope. -/
theorem direct_tangent {c : ℝ} (ha : 0 < α) (hb : 1-g ≤ b)
    (hc : 0 ≤ c) (hcv : c ≤ g*v) :
    d g b v - α*b ≤ -log α - 1 + α*g + α*c - log (1+c) := by
  have hp : 0 < g+b := by linarith
  have hv := hc.trans hcv
  have hd : d g b v ≤ log ((g+b+c)/(1+c)) := by
    refine log_le_log (div_pos (by positivity) (by positivity)) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hcv)]
  have he := log_le_sub_one_of_pos (mul_pos ha (show 0 < g+b+c by positivity))
  rw [log_mul ha.ne' (by positivity)] at he
  rw [log_div (by positivity) (by positivity)] at hd
  linarith only [hd,he]

private theorem large_first (hV : Valid g b₁ b₂ v₁ v₂)
    (hg : 0 < g) (hg' : g ≤ 1/1000000)
    (hα : |α-(exp 1)⁻¹| ≤ 1/100000) (hw : -√g/100000 < w)
    (h₁ : 1-g ≤ b₁) (h₂ : 1-g ≤ b₂) (hv : 1/1000 ≤ g*v₁) :
    L g α b₁ b₂ v₁ v₂ < w := by
  obtain ⟨hl,hu,he⟩ := slope_bounds hα
  have ha : 0 < α := by linarith
  have hga := mul_le_mul_of_nonneg_right hu hg.le
  have hd := direct_tangent ha h₂ (by norm_num) hv
  have hd' := direct_tangent ha h₁ le_rfl (mul_nonneg hg.le hV.v₂_nn)
  rw [add_zero, log_one] at hd'
  have hc := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1+1/1000)
  refine lt_of_le_of_lt (L_le_D ..) (lt_of_le_of_lt ?_ hw)
  unfold D
  linarith only [hd,hd',hc,he,hga,hg',hu,sqrt_bound hg']

theorem large_lt (hV : Valid g b₁ b₂ v₁ v₂) (hg : 0 < g) (hg' : g ≤ 1/1000000)
    (hα : |α-(exp 1)⁻¹| ≤ 1/100000) (hw : -√g/100000 < w)
    (h₁ : 1-g ≤ b₁) (h₂ : 1-g ≤ b₂) (hv : 1/1000 ≤ g*v₁ ∨ 1/1000 ≤ g*v₂) :
    L g α b₁ b₂ v₁ v₂ < w := by
  rcases hv with hf | hs
  · exact large_first hV hg hg' hα hw h₁ h₂ hf
  · rw [L_swap]
    exact large_first hV.swap hg hg' hα hw h₂ h₁ hs

end Six.Separate
