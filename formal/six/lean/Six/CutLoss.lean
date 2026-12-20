import Six.CutoffBasic
import Six.CutMMSE

/-! The entropy change when multiplying a single coordinate by a number
between zero and one. Along the path of scaled centers, the derivative
is the posterior variance in that coordinate divided by the scale. -/

noncomputable section
namespace Six.CutLoss

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
open Real MeasureTheory Set
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {n : ℕ} (p : Law ι) (z : ι → Space n) (v : Space n)
    {t r s : ℝ}

private def curve (s : ℝ) (i : ι) := T v s (z i)
private def velocity (i : ι) := ⟪v, z i⟫ • v

private theorem curve_derivative (s : ℝ) :
    HasDerivAt (curve z v) (velocity z v) s := by
  have hd := (((hasDerivAt_id' s).sub_const 1).smul_const (velocity z v)).const_add z
  rw [one_smul] at hd
  exact hd

omit [Fintype ι] in
private theorem component (hv : ‖v‖ = 1) (hs : 0 < s) (i : ι) (m : Space n) :
    ⟪curve z v s i - m, velocity z v i - (⟪v, m⟫ / s) • v⟫ =
      ⟪v, curve z v s i - m⟫ ^ 2 / s := by
  have he : ⟪v, curve z v s i⟫ = s * ⟪v, z i⟫ := by
    rw [curve, T_apply, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    ring
  rw [velocity, ← sub_smul, real_inner_smul_right, real_inner_comm v,
    inner_sub_right, he]
  field_simp

private def projectedError (w : ι → Space n) (v : Space n) :=
  ∫ y, pdf p w y * ∑ i, post p w y i * ⟪v, w i - mean p w y w⟫ ^ 2

private theorem derivative (hv : ‖v‖ = 1) (hs : 0 < s) :
    HasDerivAt (fun a => entropy p (curve z v a))
      (projectedError p (curve z v s) v / s) s := by
  have hd := (entropy_derivative p (curve_derivative z v s)
    (fun y => (⟪v, mean p (curve z v s) y (curve z v s)⟫ / s) • v)).2
  simp only [component z v hv hs, ← mul_div_assoc, ← Finset.sum_div, integral_div] at hd
  exact hd

private theorem error_nonneg (w : ι → Space n) :
    0 ≤ projectedError p w v :=
  integral_nonneg fun _ => mul_nonneg (pdf_pos _ _ _).le (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (post_nonneg _ _ _ _) (sq_nonneg _))

omit [Fintype ι] in
private theorem curve_one : curve z v 1 = z := by
  funext i
  simp [curve, T_apply]

private theorem entropy_upper (hv : ‖v‖ = 1) (hr : 0 < r) (hr' : r ≤ 1) :
    entropy p (curve z v r) ≤ entropy p z := by
  have hm : MonotoneOn (fun s => entropy p (curve z v s)) (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun s hs => (derivative p z v hv hs).continuousAt.continuousWithinAt
    · exact fun s hs => (derivative p z v hv (interior_subset hs)).differentiableAt.differentiableWithinAt
    intro s hs
    have hs' : 0 < s := interior_subset hs
    rw [(derivative p z v hv hs').deriv]
    exact div_nonneg (error_nonneg p v _) hs'.le
  simpa only [curve_one] using hm (mem_Ioi.mpr hr) (mem_Ioi.mpr one_pos) hr'

private theorem H_apply (x : Word n) (ht : 0 < t) (r : ℝ) :
    (x.apply (T v r)).H t = 2 * entropy x.p (curve (ShiftLaw.units (√t) x.X) v r) +
      n * log t - n * (1 + log (2 * π)) := by
  rw [Word.H_eq _ ht]
  have he : ShiftLaw.units (√t) (x.apply (T v r)).X =
      curve (ShiftLaw.units (√t) x.X) v r := by
    funext i
    exact (map_smul (T v r) (√t)⁻¹ (x.X i)).symm
  rw [he]
  rfl

/-- Decreasing the size of one coordinate cannot increase the output entropy. -/
theorem upper (x : Word n) (v : Space n) (hv : ‖v‖ = 1) (ht : 0 < t)
    (hr : 0 < r) (hr' : r ≤ 1) :
    (x.apply (T v r)).H t ≤ x.H t := by
  rw [H_apply v x ht, x.H_eq ht]
  linarith only [entropy_upper x.p (ShiftLaw.units (√t) x.X) v hv hr hr']

private theorem entropy_lower (hv : ‖v‖ = 1) (hr : 0 < r) (hr' : r ≤ 1) :
    entropy p z + log r ≤ entropy p (curve z v r) := by
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt (fun a => entropy p (curve z v a) - log a)
      (projectedError p (curve z v s) v / s - s⁻¹) s :=
    (derivative p z v hv hs).sub (hasDerivAt_log hs.ne')
  have hm : AntitoneOn (fun s => entropy p (curve z v s) - log s) (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    intro s hs
    have hs' : 0 < s := interior_subset hs
    rw [(hd s hs').deriv, sub_nonpos, ← one_div]
    exact div_le_div_of_nonneg_right (CutMMSE.bound p (curve z v s) v hv) hs'.le
  have h := hm (mem_Ioi.mpr hr) (mem_Ioi.mpr one_pos) hr'
  simp only [curve_one, log_one, sub_zero] at h
  exact le_sub_iff_add_le.mp h

/-- For doubled entropy the loss along a unit direction is at most
minus twice the logarithm of the contraction factor. -/
theorem lower (x : Word n) (v : Space n) (hv : ‖v‖ = 1) (ht : 0 < t)
    (hr : 0 < r) (hr' : r ≤ 1) :
    x.H t + 2 * log r ≤ (x.apply (T v r)).H t := by
  rw [H_apply v x ht, x.H_eq ht]
  linarith only [entropy_lower x.p (ShiftLaw.units (√t) x.X) v hv hr hr']

end Six.CutLoss
