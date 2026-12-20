import Six.EntranceRealSquare

/-! Displacement from the Gaussian residual in a fixed coupling.
The excess second moment cancels against the reference correction.
This argument needs orthogonality only within a single block. -/

noncomputable section
namespace Six.EntranceReal.Scores

open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (s : Scores H)
    {B A n T β c eZ eQ : ℝ} (D : H)

theorem pairing_bound (hb : 0 < B) (hc : 0 ≤ c) (ht : 0 < T) (β : ℝ) :
    c * B * ⟪s.difference B β T,D⟫^2 ≤
      s.penalty c B T β * T * (‖D‖^2 / T) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (s.difference B β T) D) 2
  rw [sq_abs,mul_pow] at hh
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hc hb.le)).trans_eq ?_
  unfold penalty
  field_simp

theorem cancellation (m : s.Moments B A n T 0 eQ) (hb : 0 < B) (hβ : 0 < β)
    (ht : 0 < T) (hz : s.F = T⁻¹ • s.Z) (hQ : ⟪s.Q,D⟫ = 0)
    (hZ : ‖s.Z + D‖^2 = eZ + n*T) :
    2*⟪s.S,D⟫ - eZ/(B*β) ≤ 2*⟪s.difference B β T,D⟫ := by
  rw [norm_add_sq_real,m.second] at hZ
  rw [difference,inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    hz,real_inner_smul_left,hQ]
  field_simp
  linarith only [mul_nonneg ht.le (sq_nonneg ‖D‖),congrArg (T * ·) hZ, hZ,sq_nonneg ‖D‖]

end Six.EntranceReal.Scores
