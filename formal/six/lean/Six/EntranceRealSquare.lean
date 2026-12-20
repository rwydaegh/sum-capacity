import Six.EulerPath

/-! The two score identities in one physical block, in the real Hilbert
space of square integrable random vectors. The only regression identity
needed here is the pairing of the output and residual scores. -/

noncomputable section
namespace Six.EntranceReal

open scoped RealInnerProductSpace

structure Scores (H : Type) where
  S : H
  F : H
  Q : H
  Z : H

namespace Scores

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (s : Scores H)
    {B A n T β c J eZ eQ : ℝ}

/-- The noise need not have zero mean given the enlarged label. -/
structure Moments (B A n T eZ eQ : ℝ) : Prop where
  regression : ⟪s.S,s.F⟫ = ‖s.S‖^2
  centered : ⟪s.F,s.Q⟫ = 0
  response : ⟪s.F,s.Z⟫ = n
  second : ‖s.Z‖^2 = eZ + n*T
  power : ‖s.Q‖^2 = eQ + n*(B-A)

def relative (T : ℝ) := s.F - T⁻¹ • s.Z

def difference (B β T : ℝ) := s.S - (T/(B*β)) • s.F - B⁻¹ • s.Q

def slope (c B T β : ℝ) := c * ((2*T/β-B)*‖s.S‖^2 + 2*⟪s.S,s.Q⟫)

def penalty (c B T β : ℝ) := c * B * ‖s.difference B β T‖^2

theorem difference_sq (m : s.Moments B A n T eZ eQ) (β : ℝ) :
    ‖s.difference B β T‖^2 =
      ‖s.S‖^2 - 2*(T/(B*β))*‖s.S‖^2 - 2/B*⟪s.S,s.Q⟫ +
        (T/(B*β))^2*‖s.F‖^2 + ‖s.Q‖^2/B^2 := by
  simp only [difference,norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_sub_left, real_inner_smul_right, real_inner_smul_left, m.regression, m.centered]
  ring

theorem fisher_eq (m : s.Moments B A n T eZ eQ) (ht : 0 < T)
    (hj : ‖s.relative T‖^2 = J) :
    ‖s.F‖^2 = J + n/T - eZ/T^2 := by
  rw [← hj, relative, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, m.response, m.second]
  field_simp
  ring

theorem square (m : s.Moments B A n T eZ eQ) (hb : 0 < B) (hβ : 0 < β)
    (ht : 0 < T) (he : T = B*β-(B-A)*β^2) (hj : ‖s.relative T‖^2 = J) (c : ℝ) :
    s.slope c B T β - c*(n/β-eZ/(B*β^2)+eQ/B) =
      c * (T^2 * J)/(B*β^2) - s.penalty c B T β := by
  have hh := EulerPath.square_eq (S2 := ‖s.S‖^2) (SQ := ⟪s.S,s.Q⟫)
    hb hβ ht (s.fisher_eq m ht hj) m.power he rfl
  unfold slope penalty
  rw [s.difference_sq m]
  linear_combination c * hh

theorem square_gaussian (m : s.Moments B A n T 0 eQ) (hb : 0 < B) (hβ : 0 < β)
    (ht : 0 < T) (he : T = B*β-(B-A)*β^2) (hz : s.F = T⁻¹ • s.Z) (c : ℝ) :
    s.slope c B T β - c*(n/β-0/(B*β^2)+eQ/B) = -s.penalty c B T β := by
  have hj : ‖s.relative T‖^2 = 0 := by simp [relative, hz]
  rw [s.square m hb hβ ht he hj, mul_zero, mul_zero, zero_div, zero_sub]

theorem penalty_nonneg (T β : ℝ) (hc : 0 ≤ c) (hb : 0 < B) :
    0 ≤ s.penalty c B T β := mul_nonneg (mul_nonneg hc hb.le) (sq_nonneg _)

end Scores
end Six.EntranceReal
