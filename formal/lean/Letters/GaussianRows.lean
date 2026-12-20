import Letters.Construction
import Letters.Comparison
import Letters.Sharp

/-! The eight logarithms for the Gaussian phases. The private powers
are u and v. Conditional information in the marked phase is handled separately. -/
noncomputable section

namespace Letters.GaussianRows
open Real Sharp Price Comparison

def f (g p v : ℝ) := log (1 + p + g*v)
def rows (g p q u v : ℝ) : Rows :=
  ⟨f g u v - f g 0 v, f g p v - f g 0 v, f g u q - f g 0 v, f g p q - f g 0 v,
   f g v u - f g 0 u, f g q u - f g 0 u, f g v p - f g 0 u, f g q p - f g 0 u⟩

def base (g p q : ℝ) := rows g p q p 0
def rev (g p q : ℝ) := rows g p q 0 (g*q)

variable {g p q u v : ℝ}

private theorem one_side (hg : 0 ≤ g) (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : u ≤ p) (hq : v ≤ q) :
    0 ≤ f g u v - f g 0 v ∧ f g u v - f g 0 v ≤ f g u q - f g 0 v ∧
    f g u q - f g 0 v ≤ f g p q - f g 0 v ∧
    (f g u v - f g 0 v) + (f g p q - f g 0 v) - (f g u q - f g 0 v) ≤ f g p v - f g 0 v := by
  have hp0 := hu.trans hp
  have hq0 := hv.trans hq
  unfold f
  refine ⟨sub_nonneg.mpr (log_le_log (by positivity) (by linarith)),
    sub_le_sub (log_le_log (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left hq hg])) le_rfl,
    sub_le_sub (log_le_log (by positivity) (by linarith)) le_rfl, ?_⟩
  have hh : log ((1+u+g*v)*(1+p+g*q)) ≤ log ((1+p+g*v)*(1+u+g*q)) := by
    apply log_le_log (by positivity)
    linarith only [mul_nonneg hg (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq))]
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hh
  linarith

theorem valid (hg : 0 ≤ g) (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : u ≤ p) (hq : v ≤ q) :
    (rows g p q u v).Valid := by
  obtain ⟨ha,hb,hc,hd⟩ := one_side hg hu hv hp hq
  obtain ⟨ha',hb',hc',hd'⟩ := one_side hg hv hu hq hp
  exact ⟨ha,ha',hb,hb',hc,hc',hd,hd'⟩

theorem both_valid (hg : 0 < g) (hg1 : g < 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (base g p q).Valid ∧ (rev g p q).Valid :=
  ⟨valid hg.le hp le_rfl le_rfl hq,
    valid hg.le le_rfl (mul_nonneg hg.le hq) hp (mul_le_of_le_one_left hq hg1.le)⟩

theorem reference_S (g p q : ℝ) : (base g p q).S = log (B₁ g p q) := by
  simp [Rows.S,base,rows,f,B₁]

theorem reference_z (g p q : ℝ) : (base g p q).z = 0 := by
  simp [Rows.z,Rows.D,Rows.S,base,rows]

theorem reference_T (hg : 0 < g) (hp : 0 ≤ p) (q : ℝ) :
    (base g p q).T = log (B₂ g p q) + V g p := by
  simp only [Rows.T,base,rows,f,B₂,V,log_div (by positivity : 1 + p ≠ 0)
    (by positivity : 1 + g*p ≠ 0),add_zero,mul_zero,log_one]
  rw [show 1+q+g*p = 1+g*p+q by ring]
  ring

theorem reference_t (hg : 0 < g) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (base g p q).t = t₀ g p q := by
  rw [Rows.t, reference_T hg hp q, reference_S, t₀, log_div
    (by unfold B₂; positivity) (by unfold B₁; positivity)]
  ring

theorem reference_B (hg : 0 < g) (hp : 0 ≤ p) (q : ℝ) :
    (base g p q).B = 4 * ref g p q - L g + V g p := by
  rw [Rows.B,reference_S,reference_T hg hp q,ref,B₁,B₂]
  ring

theorem reversed_S (hg : 0 < g) (p : ℝ) (hq : 0 ≤ q) :
    (rev g p q).S = log (B₁ g p q) + V g (g*q) := by
  unfold V
  rw [log_div (by positivity) (by positivity)]
  simp only [Rows.S,rev,rows,f,B₁,mul_zero,add_zero,log_one]
  ring

theorem reversed_T (g p q : ℝ) : (rev g p q).T = log (B₂ g p q) := by
  simp [Rows.T,rev,rows,f,B₂, add_right_comm (1:ℝ) q (g*p)]

theorem reversed_t (hg : 0 < g) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (rev g p q).t = tR g p q := by
  rw [Rows.t, reversed_T, reversed_S hg p hq,tR,log_div
    (by unfold B₂; positivity) (by unfold B₁; positivity)]
  ring

theorem reversed_z (hg : 0 < g) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (rev g p q).z = zR g p q := by
  rw [zR, B₁, log_div (by positivity) (by positivity)]
  simp only [Rows.z,Rows.D,Rows.S,rev,rows,f,mul_zero,add_zero,log_one]
  rw [show 1+g*q+g*p = 1+g*p+g*q by ring]
  ring

theorem difference (hg : 0 < g) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (base g p q).B - (rev g p q).B = V g p - V g (g*q) := by
  rw [Rows.B,Rows.B,reference_S,reference_T hg hp q,reversed_S hg p hq,reversed_T]
  ring

end Letters.GaussianRows
