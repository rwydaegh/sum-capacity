import Six.SyncGradient
import Six.GradientAverage
import Six.MMSE

/-! First-order terms of the opposite residual in the synchronized
comparison. No independence is assumed among input coordinates. -/
noncomputable section
namespace Six.SyncGradient

open Letters Letters.Entropy Letters.InformationDerivative Letters.ShiftLaw
open Finset MeasureTheory Real ProbabilityTheory FineDiagonal FineRotation HeatBlocks MMSE
open scoped RealInnerProductSpace

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (p : Law ι) (x : ι → E)
    (S : κ → ℝ) (i j : κ)

/-- Second moment of two input coordinates. -/
def C := ∑ a, p.prob a * (⟪e i, x a⟫ * ⟪e j, x a⟫)

theorem C_diag : C e p x i i = energy e p x i := by
  simp only [C, energy, sq]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

def Λ := ∑ a, p.prob a * ∫ z, R e p x S i a z * ⟪e j,z⟫ ∂γ

def η := ∑ a, p.prob a * ∫ z, (R e p x S i a z - ∑ b, p.prob b * R e p x S i b z)^2 ∂γ

omit [Fintype ι] in
private theorem reading_lp (a : ι) :
    MemLp (fun z => ⟪e i, x a + z⟫) 2 γ :=
  ((memLp_const (x a)).add (IsGaussian.memLp_two_id (μ := γ))).continuousLinearMap_comp
    (innerSL ℝ (e i))

private theorem noise_reading (v : E) :
    (∫ z, ⟪e i,z⟫ * ⟪e j,v+z⟫ ∂γ) = ⟪e i,e j⟫ := by
  simp only [inner_add_right, mul_add]
  rw [integral_add (((noise_lp e i).integrable (by simp)).mul_const _)
    (show Integrable (fun z => ⟪e i,z⟫ * ⟪e j,z⟫) γ from (noise_lp e i).integrable_mul (noise_lp e j)), integral_mul_const, noise_mean,
    zero_mul, zero_add, Gradient.lin_lin]

theorem axis_cross :
    (∑ a, p.prob a * ∫ z, axis e p x i a z * ⟪e j, x a + z⟫ ∂γ) = ⟪e i,e j⟫ := by
  let L := InnerProductSpace.rankOne ℝ (e i) (e j)
  have he (v : E) : ⟪e i,L v⟫ = ⟪e j,v⟫ := by
    change ⟪e i, ⟪e j,v⟫ • e i⟫ = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow, mul_one]
  have h := test_axis e p x i L (fun a =>
    ((memLp_const (x a)).add (IsGaussian.memLp_two_id (μ := γ))).continuousLinearMap_comp L)
  simp only [he, noise_reading, ← sum_mul, p.total, one_mul] at h
  exact h

theorem reading_cross :
    (∑ a, p.prob a * ∫ z, ⟪e i, x a + z⟫ * ⟪e j,x a + z⟫ ∂γ) =
      C e p x i j + ⟪e i,e j⟫ := by
  have he (a : ι) : (∫ z, ⟪e i, x a + z⟫ * ⟪e j,x a + z⟫ ∂γ) =
      ⟪e i,x a⟫ * ⟪e j,x a⟫ + ⟪e i,e j⟫ := by
    simp only [inner_add_right (e i), add_mul]
    rw [integral_add (((reading_lp e x j a).integrable (by simp)).const_mul _)
      (show Integrable (fun z => ⟪e i,z⟫ * ⟪e j,x a + z⟫) γ from
        (noise_lp e i).integrable_mul (reading_lp e x j a)), integral_const_mul,
      noise_reading]
    simp only [inner_add_right]
    rw [integral_add (integrable_const _) ((noise_lp e j).integrable (by simp)),
      integral_const, probReal_univ, one_smul, noise_mean, add_zero]
  simp only [he, mul_add, sum_add_distrib, ← sum_mul, p.total, one_mul, C]

theorem R_reading :
    (∑ a, p.prob a * ∫ z, R e p x S i a z * ⟪e j,centers e x S a + z⟫ ∂γ) =
      ⟪e i,e j⟫ - S i * C e p (centers e x S) i j := by
  let v := centers e x S
  have he (a : ι) : (∫ z, R e p x S i a z * ⟪e j,v a + z⟫ ∂γ) =
      (1+S i) * (∫ z, axis e p v i a z * ⟪e j,v a + z⟫ ∂γ) -
      S i * (∫ z, ⟪e i,v a + z⟫ * ⟪e j,v a + z⟫ ∂γ) := by
    have h₁ : Integrable (fun z => axis e p v i a z * ⟪e j,v a + z⟫) γ :=
      (axis_lp e p v i a).integrable_mul (reading_lp e v j a)
    have h₂ : Integrable (fun z => ⟪e i,v a + z⟫ * ⟪e j,v a + z⟫) γ :=
      (reading_lp e v i a).integrable_mul (reading_lp e v j a)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (h₁.const_mul _) (h₂.const_mul _)]
    simp only [R, v, sub_mul, mul_assoc]
  change (∑ a, p.prob a * ∫ z, R e p x S i a z * ⟪e j,v a + z⟫ ∂γ) = _
  simp only [he, mul_sub, sum_sub_distrib, mul_left_comm (p.prob _) (1+S i),
    mul_left_comm (p.prob _) (S i), ← mul_sum, axis_cross, reading_cross]
  unfold v
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem C_centers :
    C e p (centers e x S) i j = ((√(S i))⁻¹ * (√(S j))⁻¹) * C e p x i j := by
  simp only [C, centers, diag_inner, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Pair the residual with the input in the original coordinates. -/
theorem R_pair [DecidableEq κ] (hi : 0 < S i) (hj : 0 < S j) :
    (∑ a, p.prob a * ∫ z, R e p x S i a z * ⟪e j,x a⟫ ∂γ) =
      √(S i) * ((if i=j then 1 else 0) - C e p x i j) - √(S j) * Λ e p x S i j := by
  let v := centers e x S
  have he (a : ι) :
      (∫ z, R e p x S i a z * ⟪e j,x a⟫ ∂γ) + √(S j) *
      (∫ z, R e p x S i a z * ⟪e j,z⟫ ∂γ) =
      √(S j) * ∫ z, R e p x S i a z * ⟪e j, v a + z⟫ ∂γ := by
    have hu := R_lp e p x S i a
    have hv : Integrable (fun z => R e p x S i a z * ⟪e j,z⟫) γ :=
      hu.integrable_mul (noise_lp e j)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((hu.integrable (by simp)).mul_const _) (hv.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [v, centers, inner_add_right, diag_inner]
    have h := sqrt_pos.mpr hj
    field_simp
  rw [eq_sub_iff_add_eq, Λ, mul_sum, ← sum_add_distrib]
  simp only [mul_left_comm (√(S j)) (p.prob _), ← mul_add, he]
  simp only [mul_left_comm (p.prob _) (√(S j)), ← mul_sum]
  unfold v
  rw [R_reading, C_centers, e.inner_eq_ite]
  have h₁ := sqrt_pos.mpr hi
  have h₂ := sqrt_pos.mpr hj
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    field_simp
    rw [sq_sqrt hi.le]
    ring
  · rw [ite_eq_right h]
    field_simp
    rw [sq_sqrt hi.le]
    ring

/-- For a fixed letter first subtract the conditional mean of the
residual. This does not change any first moment against the noise. -/
theorem R_stein (a : ι) :
    (∫ z, R e p x S i a z * ⟪e j,z⟫ ∂γ) = ∫ z, ⟪e j,grad e p x S i a z⟫ ∂γ := by
  let f := R e p x S i a
  let m := ∫ z, f z ∂γ
  let g := fun z => f z - m
  have hf : MemLp f 2 γ := R_lp e p x S i a
  have hg : MemLp g 2 γ := hf.sub (memLp_const m)
  have hz : (∫ z, g z ∂γ) = 0 := by
    unfold g
    rw [integral_sub (hf.integrable (by simp)) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  have hd (z : E) : HasGradientAt g (grad e p x S i a z) z :=
    (R_gradient e p x S i a z).hasFDerivAt.sub_const m
  obtain ⟨K,hK⟩ := grad_bounded e p x S i
  rw [Gradient.stein hg hz hd (grad_measurable e p x S i a) (hK a) (e j),
    ← Gradient.linear_inner hg]
  have hi : Integrable (fun z => f z * ⟪e j,z⟫) γ := hf.integrable_mul (noise_lp e j)
  simp only [g, sub_mul]
  rw [integral_sub hi (((noise_lp e j).integrable (by simp)).const_mul m),
    integral_const_mul, noise_mean, mul_zero, sub_zero]

/-- Entry of the expected posterior covariance in the unscaled basis. -/
def M₀ := ∫ y, pdf p (centers e x S) y *
  cov p (centers e x S) (fun b => ⟪e i,x b⟫) (fun b => ⟪e j,x b⟫) y

theorem Λ_eq [DecidableEq κ] :
    Λ e p x S i j = (if i = j then 1 else 0) -
       (1+S i)/(√(S i)*√(S j)) * M₀ e p x S i j := by
  let f := fun b => ⟪e i,x b⟫
  let g := fun b => ⟪e j,x b⟫
  let v := centers e x S
  let r := (1+S i)/(√(S i)*√(S j))
  have hi (a : ι) : Integrable (fun z => cov p v f g (v a + z)) γ :=
    (cov_lp p v f g a).integrable (by simp)
  have he : M₀ e p x S i j = ∑ a, p.prob a * ∫ z, cov p v f g (v a + z) ∂γ :=
    integral_shifted p _ (continuous_cov _ _ _ _) (cov_bound _ _ _ _)
  rw [he]
  simp only [Λ, R_stein, grad_inner]
  change (∑ a, p.prob a * ∫ z, (if i = j then (1:ℝ) else 0) - r * cov p v f g (v a + z) ∂γ) = _
  simp_rw [integral_sub (integrable_const _) ((hi _).const_mul r)]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul, mul_sub,
    sum_sub_distrib, ← sum_mul, p.total, one_mul, mul_left_comm (p.prob _) r, ← mul_sum]
  rfl

theorem e_sq_linear (hi : 0 < S i) :
    e_sq e p x S i = 1 - C e p x i i + (1 + S i) * (Λ e p x S i i - 1 + C e p x i i) := by
  classical
  rw [e_sq_eq e p x S i hi, Λ_eq, ite_eq_left rfl, mul_self_sqrt hi.le, C_diag,
    show M₀ e p x S i i = M e p x S i from rfl]
  ring

theorem weighted (ν : κ → ℝ) (m : ℝ) (hx : ∑ a, p.prob a • x a = 0)
    (hm : 0 ≤ m) (hν : ∀ j, m ≤ ν j) :
    (∑ j, ν j * Λ e p x S i j ^ 2) +
      2*m*(e_sq e p x S i - η e p x S i - ∑ j, Λ e p x S i j ^ 2) ≤
      ∑ j, ν j * ∑ a, p.prob a * ∫ z, ⟪e j,grad e p x S i a z⟫^2 ∂γ := by
  obtain ⟨K,hK⟩ := grad_bounded e p x S i
  exact Gradient.average e p (R e p x S i) (grad e p x S i) ν m hm hν
    (R_lp e p x S i) (R_centered e p x S i hx) (R_gradient e p x S i)
    (grad_measurable e p x S i) hK

/-- The nonconstant terms of degree at least two count twice in the
Gaussian gradient estimate. The linear part keeps the separate rates. -/
theorem hermite {T : ℝ → κ → ℝ} {ν : κ → ℝ} {u m : ℝ}
    (hx : ∑ a, p.prob a • x a = 0)
    (hd : ∀ j, HasDerivAt (fun v => T v j) (ν j * T u j) u)
    (hs : ∀ j, 0 < T u j) (hm : 0 ≤ m) (hν : ∀ j, m ≤ ν j) :
    deriv (fun v => e_sq e p x (T v) i) u ≤
      -(2*m-ν i) * e_sq e p x (T u) i +
      (∑ j, (2*m-ν j) * Λ e p x (T u) i j ^ 2) + 2*m*η e p x (T u) i := by
  rw [(gradient e p x i hd hs).deriv]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  linarith only [weighted e p x (T u) i ν m hx hm hν]

end Six.SyncGradient
