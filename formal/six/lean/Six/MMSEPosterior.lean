import Six.FineDiagonal
import Six.Basic
import Letters.InformationDerivative

/-! Joint derivatives of a finite Gaussian posterior in the centers and
the observation. The statistic being estimated is fixed. No division by a
prior weight occurs, so the formulas hold on the simplex boundary. -/

noncomputable section
namespace Six.MMSE

open Letters Letters.Entropy Letters.InformationDerivative Finset
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Law ι) (x : ι → E) (f : ι → ℝ) (y : E)

def estimate (y : E) : ℝ := ∑ j, post p x y j * f j

def cov (g : ι → ℝ) (y : E) := ∑ j, post p x y j * (f j - estimate p x f y) * g j

private def slope (j : ι) : (ι → E) × E →L[ℝ] ℝ :=
  (innerSL ℝ (y - x j)).comp
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) j).comp
      (ContinuousLinearMap.fst ℝ (ι → E) E)) - ContinuousLinearMap.snd ℝ (ι → E) E)

def estDeriv (y : E) : (ι → E) × E →L[ℝ] ℝ :=
  ∑ j, (post p x y j * (f j - estimate p x f y)) • slope x y j

theorem estDeriv_apply (h : ι → E) (v : E) :
    estDeriv p x f y (h,v) =
      ∑ j, post p x y j * (f j - estimate p x f y) * ⟪y - x j,h j - v⟫ := by
  simp only [estDeriv, sum_apply, smul_apply, smul_eq_mul, slope,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rfl

private theorem atom_deriv (j : ι) :
    HasFDerivAt (fun z : (ι → E) × E => atom p z.1 j z.2)
      (atom p x j y • slope x y j) (x,y) := by
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,y))).sub
    ((hasFDerivAt_apply (𝕜 := ℝ) j x).comp (x,y) (hasFDerivAt_fst (p := (x,y))))
  convert! ((hd.norm_sq.const_mul (-(2 * (1 : ℝ))⁻¹)).exp.const_mul (weight p E j)) using 1
  apply ContinuousLinearMap.ext
  intro h
  simp only [slope, atom, Score.component, smul_apply, two_smul, add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, sub_apply,
    Pi.sub_apply, Function.comp_apply, inner_sub_right]
  ring

private def expectedSlope : (ι → E) × E →L[ℝ] ℝ :=
  ∑ j, post p x y j • slope x y j

private theorem log_deriv :
    HasFDerivAt (fun z : (ι → E) × E => Real.log (pdf p z.1 z.2))
      (expectedSlope p x y) (x,y) := by
  have hd : HasFDerivAt (fun z : (ι → E) × E => pdf p z.1 z.2)
      (∑ j, atom p x j y • slope x y j) (x,y) :=
    HasFDerivAt.fun_sum fun j _ => atom_deriv p x y j
  convert! hd.log (pdf_pos _ _ _).ne' using 1
  apply ContinuousLinearMap.ext
  intro h
  simp only [expectedSlope, post, sum_apply, smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem post_deriv (j : ι) :
    HasFDerivAt (fun z : (ι → E) × E => post p z.1 z.2 j)
      (post p x y j • (slope x y j - expectedSlope p x y)) (x,y) := by
  have hd := (atom_deriv p x y j).fun_mul (log_deriv p x y).neg.exp
  have he (u : ι → E) (v : E) : Real.exp (-Real.log (pdf p u v)) = (pdf p u v)⁻¹ :=
    by rw [Real.exp_neg, Real.exp_log (pdf_pos _ _ _)]
  simp only [Pi.neg_apply, he] at hd
  simp only [post, div_eq_mul_inv]
  convert! hd using 1
  apply ContinuousLinearMap.ext
  intro h
  simp only [smul_apply, sub_apply, add_apply, neg_apply, smul_eq_mul]
  ring

theorem estimate_deriv :
    HasFDerivAt (fun z : (ι → E) × E => estimate p z.1 f z.2)
      (estDeriv p x f y) (x,y) := by
  have hd : HasFDerivAt (fun z : (ι → E) × E => estimate p z.1 f z.2)
      (∑ j, f j • (post p x y j • (slope x y j - expectedSlope p x y))) (x,y) :=
    HasFDerivAt.fun_sum fun j _ => (post_deriv p x y j).mul_const (f j)
  convert! hd using 1
  apply ContinuousLinearMap.ext
  intro h
  simp only [estDeriv, sum_apply, smul_apply, sub_apply, smul_eq_mul, mul_sub, sub_mul,
    sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun j _ => by ring
  · calc
      _ = estimate p x f y * expectedSlope p x y h := by
        simp only [expectedSlope, sum_apply, smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by
        unfold estimate
        rw [sum_mul]
        exact sum_congr rfl fun j _ => by ring

theorem estDeriv_zero (v : E) :
    estDeriv p x f y (0,v) = cov p x f (fun j => ⟪x j,v⟫) y := by
  have he : ∑ j, post p x y j * (f j - estimate p x f y) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, post_sum, one_mul, estimate, sub_self]
  rw [estDeriv_apply]
  simp only [Pi.zero_apply, zero_sub, inner_neg_right, inner_sub_left, neg_sub,
    mul_sub _ _ ⟪y,v⟫, sum_sub_distrib, ← sum_mul, he, zero_mul, sub_zero, cov]

theorem cov_smul_right (g : ι → ℝ) (y : E) (a : ℝ) :
    cov p x f (fun j => a * g j) y = a * cov p x f g y := by
  unfold cov
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- Observation-only derivative along an arbitrary differentiable curve.
The covariance uses the normalized centers, with observation noise one. -/
theorem observation_deriv {Y : ℝ → E} {v : E} {t : ℝ} (hd : HasDerivAt Y v t) :
    HasDerivAt (fun u => estimate p x f (Y u))
      (cov p x f (fun j => ⟪x j,v⟫) (Y t)) t := by
  rw [← estDeriv_zero]
  exact (estimate_deriv p x f (Y t)).comp_hasDerivAt t ((hasDerivAt_const t x).prodMk hd)

section Diagonal

open FineRotation FineDiagonal Real

variable {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ E) (S : κ → ℝ)

/-- The observation must be standardized by the same map as the centers. -/
def normalize (u : E) := diag e (fun j => (√(S j))⁻¹) u

/-- Derivative with respect to the kth coordinate of the unscaled noisy
observation. Each factor of 1/√S comes from standardizing one argument
of the inner product in the observation derivative. -/
theorem diagonal_deriv (k : κ) (hS : ∀ j, 0 < S j) :
    HasDerivAt (fun t : ℝ => estimate p (centers e x S) f (normalize e S (y + t • e k)))
      (cov p (centers e x S) f (fun j => ⟪e k,x j⟫) (normalize e S y) / S k) 0 := by
  have hd : HasDerivAt (fun t : ℝ => y + t • e k) (e k) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (e k)).const_add y
  have hn : HasDerivAt (fun t : ℝ => normalize e S (y + t • e k)) (normalize e S (e k)) 0 :=
    (diag e (fun j => (√(S j))⁻¹)).hasFDerivAt.comp_hasDerivAt _ hd
  have he (j : ι) : ⟪centers e x S j,normalize e S (e k)⟫ = (S k)⁻¹ * ⟪e k,x j⟫ := by
    rw [real_inner_comm, normalize, diag_symm, diag_inner, centers, diag_inner,
      ← mul_assoc, ← sq, inv_pow, sq_sqrt (hS k).le]
  have hi := observation_deriv p (centers e x S) f hn
  simp only [zero_smul, add_zero, he, cov_smul_right] at hi
  rwa [div_eq_inv_mul]

theorem diagonal_coordinate_deriv (i k : κ) (hS : ∀ j, 0 < S j) :
    HasDerivAt (fun t : ℝ =>
      estimate p (centers e x S) (fun j => ⟪e i,x j⟫) (normalize e S (y + t • e k)))
      (cov p (centers e x S) (fun j => ⟪e i,x j⟫) (fun j => ⟪e k,x j⟫)
        (normalize e S y) / S k) 0 :=
  diagonal_deriv p x _ y e S k hS

end Diagonal

end Six.MMSE
