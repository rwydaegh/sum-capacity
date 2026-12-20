import Six.PathCoupling
import Six.ScaledTangent

/-! The tangent at the Gaussian replacement has a term linear in the
displacement. Its part from the Gaussian score pays the entire second
moment correction. For the residual part we keep a quadratic inequality
that can be averaged over the labels before Cauchy--Schwarz. -/

noncomputable section
namespace Six.PathFlow
open Letters Letters.Channel Letters.Channel.GaussianInputs Letters.Entropy
open Letters.ShiftLaw MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {n : ℕ} {ι : Type} [Fintype ι] {t T b : ℝ} {x : Word n}
    (p : Law ι) (v : ι → Space n) (a m : Space n)

/-- Difference of the negative score and the linear reference term.
Here a is the full translation and m its interfering part. -/
def offset (b T : ℝ) (y : Space n) :=
  (√T)⁻¹ • score p (units (√T) v) ((√T)⁻¹ • (a+y)) - b⁻¹ • (m+y)

def rowLoss (T : ℝ) (y : Space n) := -log (scaledPdf (√T) p v (a+y))

theorem measurable_rowLoss (T : ℝ) : Measurable (rowLoss p v a T) := by
  have hc : Continuous (scaledPdf (√T) p v) := by
    unfold scaledPdf Entropy.pdf Score.density Score.component
    fun_prop
  unfold rowLoss
  fun_prop

theorem pointwise (hb : 0 < b) (hT : 0 < T) (z y : Space n) :
    2 * rowLoss p v a T z ≤
      2 * rowLoss p v a T y +
        (‖z‖^2 - ‖y‖^2 + 2 * ⟪m,z-y⟫) / b +
        (2 * ⟪offset p v a m b T y,z-y⟫ + ‖z-y‖^2 / T) := by
  have h := scaled_tangent (√T) (sqrt_pos.mpr hT) p v (a+y) (a+z)
  rw [add_sub_add_left_eq_sub, sq_sqrt hT.le] at h
  have he : 2 * ⟪y,z-y⟫ = ‖z‖^2 - ‖y‖^2 - ‖z-y‖^2 := by
    rw [inner_sub_right, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm y z]
    ring
  have hl : 2 * ⟪m+y,z-y⟫ ≤ ‖z‖^2 - ‖y‖^2 + 2 * ⟪m,z-y⟫ := by
    rw [inner_add_left]
    linarith only [he, sq_nonneg ‖z-y‖]
  have hc := div_le_div_of_nonneg_right hl hb.le
  rw [show ‖z-y‖^2 / (2*T) = (‖z-y‖^2 / T)/2 by ring] at h
  unfold rowLoss offset
  rw [inner_sub_left, real_inner_smul_left (m+y)]
  simp only [div_eq_mul_inv] at h hc ⊢
  linarith only [h, hc]

namespace Coupling

variable (c : Coupling x t T)

theorem offset_lp : MemLp (fun z => offset p v a m b T z.2) 2 c.μ := by
  have ha : MemLp (fun z => (√T)⁻¹ • (a+z.2)) 2 c.μ :=
    ((memLp_const a).add c.snd_lp).const_smul (√T)⁻¹
  have hm : MemLp (fun z => b⁻¹ • (m+z.2)) 2 c.μ :=
    ((memLp_const m).add c.snd_lp).const_smul b⁻¹
  exact ((Heat.score_lp p (units (√T) v) ha).const_smul (√T)⁻¹).sub hm

theorem offset_square (hT : 0 < T) :
    (∫ z, ‖offset p v a m b T z.2‖^2 ∂c.μ) = ∫ w,
      ‖(√T)⁻¹ • score p (units (√T) v) ((√T)⁻¹ • a+w) -
        b⁻¹ • (m+√T • w)‖^2 ∂stdGaussian (Space n) := by
  have hm : Measurable (fun y => ‖offset p v a m b T y‖^2) := by
    have hs := measurable_score p (units (√T) v)
    unfold offset
    fun_prop
  rw [c.snd_test hm]
  simp only [offset, smul_add (√T)⁻¹ a, inv_smul_smul₀ (sqrt_pos.mpr hT).ne']

theorem quadratic {S : Pair n → Space n} (hs : MemLp S 2 c.μ) (r : ℝ) :
    0 ≤ (∫ z, ‖S z‖^2 ∂c.μ) * (r*r) +
      (2 * ∫ z, ⟪S z,z.1-z.2⟫ ∂c.μ) * r + ∫ z, ‖z.1-z.2‖^2 ∂c.μ := by
  have hh : 0 ≤ ∫ z, ‖r • S z + (z.1-z.2)‖^2 ∂c.μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hi := Heat.pair_int hs c.delta_lp
  simp only [norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at hh
  rw [integral_add (((hs.norm.integrable_sq).const_mul _).fun_add
      ((hi.const_mul r).const_mul 2)) c.delta_lp.norm.integrable_sq,
    integral_add (hs.norm.integrable_sq.const_mul _) ((hi.const_mul r).const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul] at hh
  linarith only [hh]

theorem correction (ht : 0 < t) (hT : 0 < T) :
    (∫ z, ‖z.1‖^2 - ‖z.2‖^2 + 2 * ⟪m,z.1-z.2⟫ ∂c.μ) =
      x.energy + n*t - n*T := by
  have hi := Heat.pair_int (memLp_const m) c.delta_lp
  rw [integral_add (c.fst_lp.norm.integrable_sq.sub' c.snd_lp.norm.integrable_sq)
    (hi.const_mul _), integral_sub c.fst_lp.norm.integrable_sq c.snd_lp.norm.integrable_sq,
    c.fst_moment ht.le, c.snd_moment hT.le, integral_const_mul,
    integral_inner (c.delta_lp.integrable (by norm_num)), c.delta_mean, inner_zero_right,
    mul_zero, add_zero]

end Coupling

end Six.PathFlow
