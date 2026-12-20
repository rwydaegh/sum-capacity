import Letters.OutputCovariance
import Letters.SenderChannel

/-! Energy in any orthogonal split of a centered finite channel input.
An operator norm estimate controls the variance of every coordinate.
For the active sum we average the conditional mixture and use independence
of the two senders to cancel the cross term. -/

noncomputable section

namespace Letters.AxisPower

open MeasureTheory Channel ShiftLaw Entropy Real Finset
open scoped RealInnerProductSpace

variable {n m k : ℕ} {a b g P Q ε : ℝ}

/-- The covariance bound also applies to a direction of norm less than
one, as arises by pulling an axis back through a contraction. -/
theorem directional_bound (x : Input n) (hP : 0 < P)
    (hc : ‖P⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ ε)
    (v : Space n) (hv : ‖v‖ ≤ 1) : ⟪x.covariance v, v⟫ ≤ P * (1 + ε) := by
  let T := P⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)
  have he : ⟪T v, v⟫ ≤ ε :=
    (real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
      ((T.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hc)))
  have hs : ‖v‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [show T v = P⁻¹ • x.covariance v - v from rfl, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, ← div_eq_inv_mul] at he
  rw [mul_comm P, ← div_le_iff₀ hP]
  linarith only [he, hs]

/-- A contraction with k output coordinates collects at most k times
the largest permitted variance. -/
theorem projected_bound (L : Space n →L[ℝ] Space k) (hL : ‖L‖ ≤ 1)
    (x : Input n) (hx : (Set.range x.X).Finite) (hw : (Set.range x.label).Finite)
    (h0 : (∫ w, x.X w ∂x.μ) = 0) (hP : 0 < P)
    (hc : ‖P⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ ε) :
    let u := x.sender hx hw
    (∑ i, u.marginal.prob i * ‖L (u.X i)‖ ^ 2) ≤ k * (P * (1 + ε)) := by
  let u := x.sender hx hw
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  have hd (j : Fin k) : (∑ i, u.marginal.prob i * ⟪e j, L (u.X i)⟫ ^ 2) ≤ P * (1 + ε) := by
    have hv : ‖L.adjoint (e j)‖ ≤ 1 := by
      refine (L.adjoint.le_opNorm _).trans ?_
      rw [ContinuousLinearMap.adjoint.norm_map, e.norm_eq_one, mul_one]
      exact hL
    have h := directional_bound x hP hc _ hv
    rw [x.covariance_sq h0, ← sender_expectation x hx hw (fun z => ⟪L.adjoint (e j), z⟫ ^ 2)] at h
    simpa only [smul_eq_mul, ContinuousLinearMap.adjoint_inner_left] using h
  dsimp only
  simp_rw [← e.sum_sq_inner_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (fun j _ => hd j)).trans_eq (by simp)

theorem projected_scaled (L : Space n →L[ℝ] Space k) (hL : ‖L‖ ≤ 1) (c : ℝ)
    (x : Input n) (hx : (Set.range x.X).Finite) (hw : (Set.range x.label).Finite)
    (h0 : (∫ w, x.X w ∂x.μ) = 0) (hP : 0 < P)
    (hc : ‖P⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ ε) :
    let u := x.sender hx hw
    (∑ i, u.marginal.prob i * ‖L (c • u.X i)‖ ^ 2) ≤ k * c ^ 2 * P * (1 + ε) := by
  dsimp only
  simp_rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    mul_left_comm _ (c ^ 2), ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (projected_bound L hL x hx hw h0 hP hc)
    (sq_nonneg c)).trans_eq (by ring)

variable (U : Space n ≃ₗᵢ[ℝ] WithLp 2 (Space m × Space k))

/-- The shift on the inactive coordinates has energy at most the
dimension times the scaled variance bound. -/
theorem inactive_bound (x : Input n) (hx : (Set.range x.X).Finite)
    (hw : (Set.range x.label).Finite) (h0 : (∫ w, x.X w ∂x.μ) = 0)
    (ha : a ^ 2 = g) (hP : 0 < P)
    (hc : ‖P⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ ε) :
    let u := x.sender hx hw
    (∑ i, u.marginal.prob i * ‖inactive U ((√g * a) • u.X i)‖ ^ 2) ≤
      m * g ^ 2 * P * (1 + ε) := by
  have hL : ‖inactive U‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← U.norm_map z,
      WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hg : 0 ≤ g := ha ▸ sq_nonneg a
  have h := projected_scaled _ hL (√g * a) x hx hw h0 hP hc
  rw [mul_pow, sq_sqrt hg, ha, ← sq] at h
  exact h

private theorem add_sq_mean {ι κ : Type} [Fintype ι] [Fintype κ] (p : Law ι) (q : Law κ)
    (X : ι → Space k) (Y : κ → Space k) (h0 : (∑ i, p.prob i • X i) = 0) :
    (∑ i, p.prob i * ∑ j, q.prob j * ‖X i + Y j‖ ^ 2) =
      (∑ i, p.prob i * ‖X i‖ ^ 2) + ∑ j, q.prob j * ‖Y j‖ ^ 2 := by
  have he (z : Space k) : (∑ i, p.prob i * ‖X i + z‖ ^ 2) =
      (∑ i, p.prob i * ‖X i‖ ^ 2) + ‖z‖ ^ 2 := by
    simp_rw [norm_add_sq_real, mul_add, Finset.sum_add_distrib,
      mul_left_comm (p.prob _) (2 : ℝ), ← Finset.mul_sum, ← Finset.sum_mul,
      ← real_inner_smul_left, ← sum_inner, h0, inner_zero_left, p.total, one_mul, mul_zero,
      add_zero]
  simp_rw [Finset.mul_sum, mul_left_comm (p.prob _) (q.prob _)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, he, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    q.total, one_mul]

/-- First average over the two independent signals at a fixed second
label. The first signal is centered independently of that label. -/
theorem conditional_energy (u v : Sender n) (X : u.I → Space k) (Y : v.I → Space k)
    (h0 : (∑ i, u.marginal.prob i • X i) = 0) :
    (∑ w, v.r.prob w * ∑ i, u.marginal.prob i *
      ∑ j, (v.q w).prob j * ‖X i + Y j‖ ^ 2) =
      (∑ i, u.marginal.prob i * ‖X i‖ ^ 2) + ∑ j, v.marginal.prob j * ‖Y j‖ ^ 2 := by
  simp_rw [add_sq_mean _ _ _ _ h0, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    v.r.total, one_mul]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Sender.marginal, Finset.sum_mul, mul_assoc]

/-- Averaged over the second sender's label, the active sum costs the
two scaled marginal variances. Neither conditional law needs mean zero. -/
theorem active_bound (x y : Input n) (hx : (Set.range x.X).Finite)
    (hy : (Set.range y.X).Finite) (hw : (Set.range x.label).Finite)
    (hv : (Set.range y.label).Finite)
    (hx0 : (∫ w, x.X w ∂x.μ) = 0) (hy0 : (∫ w, y.X w ∂y.μ) = 0)
    (hb : b ^ 2 = g) (hP : 0 < P) (hQ : 0 < Q)
    (hc : ‖P⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)‖ +
      ‖Q⁻¹ • y.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ ε) :
    let u := x.sender hx hw
    let v := y.sender hy hv
    (∑ w, v.r.prob w * ∑ i, u.marginal.prob i * ∑ j, (v.q w).prob j *
      ‖active U ((√g * b) • u.X i + √g • v.X j)‖ ^ 2) ≤
      k * (g ^ 2 * P * (1 + ε) + g * Q * (1 + ε)) := by
  let u := x.sender hx hw
  let v := y.sender hy hv
  have hg : 0 ≤ g := hb ▸ sq_nonneg b
  have hX := projected_scaled (active U) (active_norm_le U) (√g * b) x hx hw hx0 hP
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hc)
  have hY := projected_scaled (active U) (active_norm_le U) (√g) y hy hv hy0 hQ
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hc)
  rw [mul_pow, sq_sqrt hg, hb, ← sq] at hX
  rw [sq_sqrt hg] at hY
  have h0 : (∑ i, u.marginal.prob i • u.X i) = 0 :=
    (sender_expectation x hx hw id).trans hx0
  have h0' : (∑ i, u.marginal.prob i • active U ((√g * b) • u.X i)) = 0 := by
    simp_rw [← map_smul, smul_comm (u.marginal.prob _) (√g * b), ← map_sum,
      ← Finset.smul_sum, h0, smul_zero, map_zero]
  dsimp only
  simp_rw [map_add]
  rw [conditional_energy u v (fun i => active U ((√g * b) • u.X i))
    (fun j => active U (√g • v.X j)) h0']
  exact (add_le_add hX hY).trans_eq (by ring)

end Letters.AxisPower
