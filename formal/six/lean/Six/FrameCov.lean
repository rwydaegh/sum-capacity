import Six.Cutoff
import Six.Frames
import Six.FrameCommutator
import Letters.ScoreAxes

/-!
# Scaled covariances in the changed frame

The original low projection selects eigenvectors of the scaled covariance
below one half. Changing that projection on a few planes affects the
diagonal variances through the operator norm of the change, and the cross
covariance through its squared Frobenius norm.
-/

noncomputable section
namespace Six.FrameCov

open Letters.Channel Letters.ScoreAxes Finset Real
open scoped RealInnerProductSpace

variable {n : ℕ} (x y : Word n) (g : ℝ)

/-- Covariance in scaled power units. -/
def sigma : Space n →ₗ[ℝ] Space n := g • x.cov.toLinearMap

theorem sigma_inner (v w : Space n) :
    ⟪v, sigma x g w⟫ = g * ⟪v, x.cov w⟫ :=
  real_inner_smul_right _ _ _

theorem sigma_symmetric : (sigma x g).IsSymmetric := by
  intro v w
  rw [real_inner_comm w, sigma_inner, sigma_inner, ← x.cov_symmetric.apply_clm, real_inner_comm]

theorem sigma_nonneg (hg : 0 ≤ g) (v : Space n) : 0 ≤ ⟪v, sigma x g v⟫ := by
  rw [sigma_inner]
  exact mul_nonneg hg (x.cov_nonneg v)

theorem sigma_le {κ : ℝ} (hg : 0 ≤ g) (hc : Capped g κ x y) (z : Space n) :
    ⟪z, sigma x g z⟫ ≤ κ * ‖z‖ ^ 2 := by
  rw [sigma_inner]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (y.cov_nonneg z)) hg).trans (hc z)

def basis : OrthonormalBasis (Fin n) ℝ (Space n) :=
  (sigma_symmetric x g).eigenvectorBasis finrank_euclideanSpace_fin

def eigenvalue : Fin n → ℝ :=
  (sigma_symmetric x g).eigenvalues finrank_euclideanSpace_fin

theorem eigen (i : Fin n) :
    sigma x g (basis x g i) = eigenvalue x g i • basis x g i :=
  (sigma_symmetric x g).apply_eigenvectorBasis finrank_euclideanSpace_fin i

def indices : Finset (Fin n) := univ.filter (fun i => eigenvalue x g i < 1 / 2)

/-- The original low projection before any plane is changed. -/
def low : Space n →ₗ[ℝ] Space n := (proj (basis x g) (indices x g)).toLinearMap

theorem low_projection : (low x g).IsSymmetricProjection := by
  constructor
  · apply LinearMap.ext
    exact proj_idem _ _
  · exact proj_symm _ _

theorem inner_low (i : Fin n) (z : Space n) :
    ⟪basis x g i, low x g z⟫ =
      if eigenvalue x g i < 1 / 2 then ⟪basis x g i, z⟫ else 0 := by
  have he := inner_proj (basis x g) (indices x g) i z
  simpa only [indices, mem_filter, mem_univ, true_and] using! he

theorem inner_sigma (i : Fin n) (z : Space n) :
    ⟪basis x g i, sigma x g z⟫ = eigenvalue x g i * ⟪basis x g i, z⟫ := by
  rw [← sigma_symmetric x g, eigen, real_inner_smul_left]

theorem commute (z : Space n) : sigma x g (low x g z) = low x g (sigma x g z) := by
  apply (basis x g).repr.injective
  ext i
  simp only [OrthonormalBasis.repr_apply_apply, inner_sigma, inner_low]
  split <;> simp

theorem exists_decomposition :
    Nonempty (Planes.Decomposition (low x g) (low y g)) :=
  Planes.exists_decomposition (low_projection x g) (low_projection y g)

theorem eigenvalue_eq (i : Fin n) :
    eigenvalue x g i = ⟪basis x g i, sigma x g (basis x g i)⟫ := by
  rw [inner_sigma, (basis x g).inner_eq_one, mul_one]

/-- Every part outside the original low subspace costs at least half
a unit of scaled power per squared unit of length. -/
theorem spectral_floor (hg : 0 ≤ g) (z : Space n) :
    (‖z‖ ^ 2 - ‖low x g z‖ ^ 2) / 2 ≤ ⟪z, sigma x g z⟫ := by
  let e := basis x g
  rw [← e.sum_sq_inner_right z, ← e.sum_sq_inner_right (low x g z),
    ← e.sum_inner_mul_inner z (sigma x g z), ← sum_sub_distrib, Finset.sum_div]
  refine sum_le_sum fun i _ => ?_
  unfold e
  rw [inner_low, inner_sigma, real_inner_comm (basis x g i) z]
  split
  · have h := (sigma_nonneg x g hg _).trans_eq (eigenvalue_eq x g i).symm
    rw [sub_self, zero_div]
    nlinarith only [mul_nonneg h (sq_nonneg ⟪basis x g i, z⟫)]
  · next hi =>
      nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_gt hi)
        (sq_nonneg ⟪basis x g i, z⟫)]

theorem spectral_ceiling {κ : ℝ} (hc : ∀ z, ⟪z, sigma x g z⟫ ≤ κ * ‖z‖ ^ 2)
    (z : Space n) :
    ⟪z, sigma x g z⟫ ≤ ‖z‖ ^ 2 / 2 + κ * ‖z - low x g z‖ ^ 2 := by
  let e := basis x g
  rw [← e.sum_sq_inner_right z, ← e.sum_sq_inner_right (z - low x g z),
    ← e.sum_inner_mul_inner z (sigma x g z), Finset.sum_div, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold e
  rw [inner_sub_right, inner_low, inner_sigma, real_inner_comm (basis x g i) z]
  split
  · next hi =>
      nlinarith only [mul_le_mul_of_nonneg_right hi.le (sq_nonneg ⟪basis x g i, z⟫)]
  · have h := hc (basis x g i)
    rw [← eigenvalue_eq, (basis x g).norm_eq_one, one_pow, mul_one] at h
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ⟪basis x g i, z⟫),
      sq_nonneg ⟪basis x g i, z⟫]

/-- Original high and low directions are uncorrelated. -/
theorem high_low {a b : Space n} (ha : low x g a = 0) (hb : low x g b = b) :
    ⟪a, sigma x g b⟫ = 0 := by
  have he : low x g (sigma x g b) = sigma x g b := by rw [← commute, hb]
  calc
    _ = ⟪a, low x g (sigma x g b)⟫ := by rw [he]
    _ = 0 := by rw [← (low_projection x g).isSymmetric, ha, inner_zero_left]

theorem high (hg : 0 ≤ g) {a : Space n} (ha : low x g a = 0) :
    ‖a‖ ^ 2 / 2 ≤ ⟪a, sigma x g a⟫ := by
  simpa only [ha, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] using spectral_floor x g hg a

variable {κ δ : ℝ}

theorem low_le (hc : ∀ z, ⟪z, sigma x g z⟫ ≤ κ * ‖z‖ ^ 2)
    {b : Space n} (hb : low x g b = b) :
    ⟪b, sigma x g b⟫ ≤ ‖b‖ ^ 2 / 2 := by
  simpa [hb] using spectral_ceiling x g hc b

/-- The diagonal bounds are quadratic form inequalities on the entire
new high and low spaces. -/
structure Bounds (Q : Space n →ₗ[ℝ] Space n) : Prop where
  high : ∀ z, Q z = 0 → ‖z‖ ^ 2 / 4 ≤ ⟪z, sigma x g z⟫
  low : ∀ z, Q z = z → ⟪z, sigma x g z⟫ ≤ 3 / 4 * ‖z‖ ^ 2

theorem bounds_of_close (hg : 0 ≤ g) (hc : ∀ z, ⟪z, sigma x g z⟫ ≤ κ * ‖z‖ ^ 2)
    (hκ : 0 ≤ κ) (hδ : δ ≤ 1 / 2) (hk : κ * δ ≤ 1 / 4)
    {Q : Space n →ₗ[ℝ] Space n}
    (hclose : ∀ z, ‖(Q - low x g) z‖ ^ 2 ≤ δ * ‖z‖ ^ 2) : Bounds x g Q := by
  constructor
  · intro z hz
    have h := hclose z
    rw [LinearMap.sub_apply, hz, zero_sub, norm_neg] at h
    linarith only [spectral_floor x g hg z, h,
      mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖z‖)]
  · intro z hz
    have h := hclose z
    rw [LinearMap.sub_apply, hz] at h
    linarith only [spectral_ceiling x g hc z, mul_le_mul_of_nonneg_left h hκ,
      mul_le_mul_of_nonneg_right hk (sq_nonneg ‖z‖)]

/-- Squared Frobenius norm of the scaled covariance from the high
space into the low space. The basis ranges over the full space. -/
def crossSq (P : Space n →ₗ[ℝ] Space n) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (Space n)) : ℝ :=
  ∑ i, ‖P (sigma x g (e i - P (e i)))‖ ^ 2

theorem crossSq_zero {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (Space n)) :
    crossSq x g (low x g) e = 0 := by
  have hid (z : Space n) : low x g (low x g z) = low x g z :=
    DFunLike.congr_fun (show low x g * low x g = low x g from
      (low_projection x g).isIdempotentElem) z
  simp only [crossSq, ← commute x g, map_sub (low x g), hid, sub_self, map_zero, norm_zero,
    zero_pow (by decide : 2 ≠ 0), sum_const_zero]

theorem sigma_le_right (hg : 0 ≤ g) (hc : Capped g κ x y) (z : Space n) :
    ⟪z, sigma y g z⟫ ≤ κ * ‖z‖ ^ 2 := by
  rw [sigma_inner]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (x.cov_nonneg z)) hg).trans (hc z)

/-- The two inequalities for variances in the new frame and the cross
covariance bound. Only the marked planes enter the latter. The parameter
δ is the plane threshold, equal to γ times the square root of g. -/
theorem geometry_cov (hg : 0 ≤ g) (hc : Capped g κ x y) (hκ : 0 ≤ κ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (hk : κ * δ ≤ 1 / 4)
    (d : Planes.Decomposition (low x g) (low y g)) :
    Bounds x g (Frames.newLow d δ) ∧ Bounds y g (low y g) ∧
    ∀ {ι ι' : Type} [Fintype ι] [Fintype ι']
      (e : OrthonormalBasis ι ℝ (Space n)) (f : OrthonormalBasis ι' ℝ (Space n)),
      crossSq x g (Frames.newLow d δ) e + crossSq y g (low y g) f ≤
        κ ^ 2 * δ * (Frames.u d δ : ℝ) := by
  have hx := sigma_le x y g hg hc
  have hy := sigma_le_right x y g hg hc
  have hp := low_projection x g
  refine ⟨bounds_of_close x g hg hx hκ hδ' hk (Frames.operator_bound d hp hδ),
    bounds_of_close y g hg hy hκ hδ' hk ?_, ?_⟩
  · intro z
    rw [sub_self, LinearMap.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hδ (sq_nonneg _)
  · intro ι ι' _ _ e f
    rw [crossSq_zero, add_zero, crossSq]
    have h := FrameCommutator.off_block (sigma_symmetric x g) (sigma_nonneg x g hg)
      hx (Frames.newLow_projection d δ) (commute x g) e
    have hu := mul_le_mul_of_nonneg_left (Frames.frobenius_bound d hp hδ e) (sq_nonneg κ)
    linarith only [h, hu]

end Six.FrameCov
