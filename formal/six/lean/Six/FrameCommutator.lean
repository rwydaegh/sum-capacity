import Six.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Cross covariance after a change of frame

The commutator with the new projection contains two adjoint blocks of
equal squared Frobenius norm. In the covariance eigenbasis each matrix
entry of the projection change is multiplied by a difference of eigenvalues.
-/

noncomputable section
namespace Six.FrameCommutator

open Finset
open scoped RealInnerProductSpace

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype κ]

private theorem transpose (b : OrthonormalBasis ι ℝ E) (e : OrthonormalBasis κ ℝ E)
    (f g : E → E) (h : ∀ x y, ⟪x, f y⟫ = ⟪g x, y⟫) :
    (∑ i, ‖f (b i)‖ ^ 2) = ∑ j, ‖g (e j)‖ ^ 2 := by
  calc
    _ = ∑ i, ∑ j, ⟪e j, f (b i)⟫ ^ 2 := by simp only [e.sum_sq_inner_right]
    _ = _ := by
      rw [sum_comm]
      simp only [h, b.sum_sq_inner_left]

variable [FiniteDimensional ℝ E] {S P Q : E →ₗ[ℝ] E} {K : ℝ}

/-- The sum of squared column norms does not depend on the basis. -/
theorem change_basis (D : E →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ E)
    (e : OrthonormalBasis κ ℝ E) :
    (∑ i, ‖D (b i)‖ ^ 2) = ∑ j, ‖D (e j)‖ ^ 2 := by
  have ht (x y : E) : ⟪x, D y⟫ = ⟪LinearMap.adjoint D x, y⟫ :=
    (LinearMap.adjoint_inner_left D y x).symm
  exact (transpose b e D _ ht).trans (transpose e e D _ ht).symm

/-- The factor is the square of the width of the spectral interval. -/
theorem commutator (hS : S.IsSymmetric) (h0 : ∀ z, 0 ≤ ⟪z, S z⟫)
    (hK : ∀ z, ⟪z, S z⟫ ≤ K * ‖z‖ ^ 2) (D : E →ₗ[ℝ] E)
    (b : OrthonormalBasis ι ℝ E) :
    (∑ i, ‖S (D (b i)) - D (S (b i))‖ ^ 2) ≤ K ^ 2 * ∑ i, ‖D (b i)‖ ^ 2 := by
  let e := hS.eigenvectorBasis rfl
  let r := hS.eigenvalues rfl
  have he (i) : S (e i) = r i • e i := hS.apply_eigenvectorBasis rfl i
  have hr (i) : 0 ≤ r i ∧ r i ≤ K := by
    have hu := h0 (e i)
    have hv := hK (e i)
    rw [he, real_inner_smul_right, e.inner_eq_one, mul_one] at hu hv
    rw [e.orthonormal.1, one_pow, mul_one] at hv
    exact ⟨hu,hv⟩
  let A := S ∘ₗ D - D ∘ₗ S
  change (∑ i, ‖A (b i)‖ ^ 2) ≤ _
  rw [change_basis A b e, change_basis D b e, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← e.sum_sq_inner_right, ← e.sum_sq_inner_right, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hd : |r i - r j| ≤ K := abs_le.mpr
    ⟨by linarith only [(hr i).1, (hr j).2], by linarith only [(hr j).1, (hr i).2]⟩
  have ha : ⟪e i, A (e j)⟫ = (r i - r j) * ⟪e i, D (e j)⟫ := by
    change ⟪e i, S (D (e j)) - D (S (e j))⟫ = _
    rw [inner_sub_right, ← hS, he, he, map_smul, real_inner_smul_left,
      real_inner_smul_right, sub_mul]
  rw [ha, mul_pow, ← sq_abs (r i - r j)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hd 2) (sq_nonneg _)

omit [FiniteDimensional ℝ E] in
private theorem twice_block (hS : S.IsSymmetric) (hQ : Q.IsSymmetricProjection)
    (b : OrthonormalBasis ι ℝ E) :
    2 * (∑ i, ‖Q (S (b i - Q (b i)))‖ ^ 2) =
      ∑ i, ‖S (Q (b i)) - Q (S (b i))‖ ^ 2 := by
  let f := fun x => Q (S (x - Q x))
  let g := fun x => S (Q x) - Q (S (Q x))
  have hs := hQ.isSymmetric
  have ht (x y : E) : ⟪x, f y⟫ = ⟪g x, y⟫ := by
    unfold f g
    rw [← hs, ← hS, inner_sub_right, inner_sub_left, hs]
  have hid (z : E) : Q (Q z) = Q z :=
    DFunLike.congr_fun (show Q * Q = Q from hQ.isIdempotentElem) z
  have hz (x : E) : ⟪g x, f x⟫ = 0 := by
    unfold f g
    rw [← hs, map_sub, hid, sub_self, inner_zero_left]
  have he (x : E) : S (Q x) - Q (S x) = g x - f x := by
    unfold f g
    rw [map_sub S, map_sub Q]
    abel
  change 2 * (∑ i, ‖f (b i)‖ ^ 2) = _
  simp_rw [he, norm_sub_sq_real, hz, mul_zero, sub_zero, sum_add_distrib]
  rw [two_mul, ← transpose b b f g ht]

/-- The covariance commutes with the old low projection. The new
low-to-high cross covariance is controlled by the projection change. -/
theorem off_block (hS : S.IsSymmetric) (h0 : ∀ z, 0 ≤ ⟪z, S z⟫)
    (hK : ∀ z, ⟪z, S z⟫ ≤ K * ‖z‖ ^ 2) (hQ : Q.IsSymmetricProjection)
    (hc : ∀ z, S (P z) = P (S z)) (b : OrthonormalBasis ι ℝ E) :
    2 * (∑ i, ‖Q (S (b i - Q (b i)))‖ ^ 2) ≤ K ^ 2 * ∑ i, ‖(Q - P) (b i)‖ ^ 2 := by
  rw [twice_block hS hQ]
  have h := commutator hS h0 hK (Q - P) b
  simp only [LinearMap.sub_apply, map_sub, hc, sub_sub_sub_cancel_right] at h ⊢
  exact h

end Six.FrameCommutator
