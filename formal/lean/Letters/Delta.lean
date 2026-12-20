import Letters.MarkPrediction
import Letters.Scaling

/-! Loss of conditional entropy in the marked phase. For noise variance t
after dividing out the gain, the underlying Gaussian has variance w+t.
Its correlation with the private vector is √(w/(w+t)). The change in
entropy of the finite pattern supplies the remaining term. -/
noncomputable section

namespace Letters.Delta
open Real Filter Price Detection Scaling Separation MarkPrediction
open scoped Topology

def corr (w t : ℝ) := √(w / (w+t))
def spread (w t : ℝ) := √(t / (w+t))

variable {w₀ t g x₀ β₀ N : ℝ}

theorem coefficients (hw : 0 < w₀) (ht : 0 < t) :
    corr w₀ t ^ 2 + spread w₀ t ^ 2 = 1 ∧ corr w₀ t ≤ 1 ∧
      1 - corr w₀ t ≤ t / w₀ := by
  have hc : corr w₀ t ^ 2 = w₀ / (w₀ + t) := sq_sqrt (by positivity)
  have hs : spread w₀ t ^ 2 = t / (w₀ + t) := sq_sqrt (by positivity)
  have hh : corr w₀ t ^ 2 + spread w₀ t ^ 2 = 1 := by rw [hc,hs,← add_div,div_self (by positivity)]
  have he : corr w₀ t ≤ 1 := by nlinarith [sq_nonneg (spread w₀ t)]
  have hp : 0 ≤ corr w₀ t := sqrt_nonneg _
  refine ⟨hh,he,?_⟩
  have hz : t / (w₀ + t) ≤ t / w₀ :=
    div_le_div_of_nonneg_left ht.le hw (by linarith)
  nlinarith

theorem rare (h : Large β₀ x₀ N) (hs : 4 * log x₀ ≤ √x₀) :
    exp (β₀*x₀) * exp (-(threshold β₀ x₀ ^ 2)/2) ≤ 1 / x₀^4 := by
  have hx : 0 < x₀ := by linarith [h.size]
  rw [← exp_add, one_div, ← exp_log (pow_pos hx 4), ← exp_neg, log_pow, exp_le_exp]
  norm_num
  linarith [(threshold_bounds h).2.2]

theorem normalized {M c : ℝ} (h : Large β₀ x₀ N) (hs : 4 * log x₀ ≤ √x₀)
    (hn : 0 < N) (hr : M / N = exp (β₀*x₀)) (hw : 0 < w₀) (ht : 0 < t)
    (hc : c ≤ M * (2*x₀ * ((1-corr w₀ t) *
      ((threshold β₀ x₀+1) * exp (-(threshold β₀ x₀ ^ 2)/2))))) :
    2 * c / N ≤ 12 * t / (w₀ * x₀^2) := by
  have hx : 0 < x₀ := by linarith [h.size]
  have hb : 0 ≤ threshold β₀ x₀ := (threshold_bounds h).1
  have hb' : threshold β₀ x₀ + 1 ≤ 3*x₀ := by linarith [h.size,(threshold_bounds h).2.1]
  obtain ⟨_,hu,hv⟩ := coefficients hw ht
  have he := rare h hs
  calc
    _ ≤ 2 * (M * (2*x₀ * ((1-corr w₀ t) *
        ((threshold β₀ x₀+1) * exp (-(threshold β₀ x₀ ^ 2)/2))))) / N := by gcongr
    _ = 4*x₀ * (1-corr w₀ t) * (threshold β₀ x₀+1) *
        (exp (β₀*x₀) * exp (-(threshold β₀ x₀ ^ 2)/2)) := by rw [← hr]; ring
    _ ≤ 4*x₀ * (t/w₀) * (3*x₀) * (1/x₀^4) := by
      have hh := sub_nonneg.mpr hu
      gcongr
    _ = _ := by field_simp; ring

theorem log_cost (hg : 0 < g) (hg1 : g < 1) (hw : g⁻¹ ≤ w₀) :
    A g / (2*w₀) ≤ log ((w₀ + g⁻¹)/(w₀ + 1)) ∧
      log ((w₀ + g⁻¹)/(w₀ + 1)) ≤ A g / w₀ := by
  have hp : 0 < w₀ := lt_of_lt_of_le (by positivity) hw
  have ha := A_pos hg hg1
  have ht : 0 < (w₀ + g⁻¹)/(w₀ + 1) := by positivity
  constructor
  · refine le_trans ?_ (one_sub_inv_le_log_of_pos ht)
    rw [inv_div,show 1 - (w₀ + 1) / (w₀ + g⁻¹) = A g / (w₀ + g⁻¹) by
      unfold A; field_simp; ring]
    exact div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
  · refine (log_le_sub_one_of_pos ht).trans ?_
    rw [show (w₀ + g⁻¹)/(w₀ + 1) - 1 = A g / (w₀ + 1) by unfold A; field_simp; ring]
    exact div_le_div_of_nonneg_left ha.le hp (by linarith)

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def penalty (x b : ℝ) (e : ι → E) (w t : ℝ) :=
  2 * MarkPrediction.loss x b e (corr w t) (spread w t) / Module.finrank ℝ E

def deficit (x b : ℝ) (e : ι → E) (w g : ℝ) :=
  log ((w + g⁻¹)/(w + 1)) + penalty x b e w g⁻¹ - penalty x b e w 1

theorem penalty_bounds (e : ι → E) (he : ∀ i, ‖e i‖ = 1)
    (h : Large β₀ x₀ (Module.finrank ℝ E)) (hs : 4 * log x₀ ≤ √x₀)
    (hr : (Fintype.card ι : ℝ) / Module.finrank ℝ E = exp (β₀*x₀))
    (hw : 0 < w₀) (ht : 0 < t) :
    0 ≤ penalty x₀ (threshold β₀ x₀) e w₀ t ∧
      penalty x₀ (threshold β₀ x₀) e w₀ t ≤ 12 * t / (w₀ * x₀^2) := by
  have hx : 0 < x₀ := by linarith [h.size]
  have hn : (0:ℝ) < Module.finrank ℝ E := (show 0 < x₀^4 by positivity).trans_le h.dim
  have hb : 1 ≤ threshold β₀ x₀ := le_add_of_nonneg_left (sqrt_nonneg _)
  obtain ⟨hc,hu,_⟩ := coefficients hw ht
  obtain ⟨hl,hh⟩ := MarkPrediction.bound e he hb (threshold_bounds h).2.1 hu hc
  exact ⟨div_nonneg (mul_nonneg (by norm_num) hl) hn.le, normalized h hs hn hr hw ht hh⟩

theorem bounds (e : ι → E) (he : ∀ i, ‖e i‖ = 1)
    (hg : 0 < g) (hg1 : g < 1) (hw : g⁻¹ ≤ w₀)
    (h : Large β₀ x₀ (Module.finrank ℝ E)) (hs : 4 * log x₀ ≤ √x₀)
    (hr : (Fintype.card ι : ℝ) / Module.finrank ℝ E = exp (β₀*x₀))
    (hx : 3 * g⁻¹ ≤ x₀ * A g) :
    0 ≤ deficit x₀ (threshold β₀ x₀) e w₀ g ∧
      deficit x₀ (threshold β₀ x₀) e w₀ g ≤ A g * (1 + 4 / x₀) / w₀ := by
  have hp := lt_of_lt_of_le (inv_pos.mpr hg) hw
  have ha := A_pos hg hg1
  have hx' : 0 < x₀ := by linarith [h.size]
  have hh : 12 * g⁻¹ / (w₀ * x₀^2) ≤ A g * (4/x₀) / w₀ := by
    field_simp at hx ⊢
    linarith
  have hf : 12 * 1 / (w₀ * x₀^2) ≤ A g / (2*w₀) := by
    have hv : 3 ≤ x₀ * A g := by linarith [(one_lt_inv₀ hg).mpr hg1]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hv hx'.le,h.size]
  obtain ⟨hl,hu⟩ := log_cost hg hg1 hw
  obtain ⟨hl₁,hu₁⟩ := penalty_bounds e he h hs hr hp one_pos
  obtain ⟨hl₂,hu₂⟩ := penalty_bounds e he h hs hr hp (inv_pos.mpr hg)
  unfold deficit
  rw [show A g * (1 + 4/x₀) / w₀ = A g / w₀ + A g * (4/x₀) / w₀ by ring]
  constructor <;> linarith

end Letters.Delta
