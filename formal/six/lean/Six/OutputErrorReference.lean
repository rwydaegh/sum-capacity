import Six.OutputError

/-! # Gaussian relative loss and a supporting derivative

In standard noise coordinates, the reference terms are explicit.
The regression identities replace the derivative of the translated
entropy by the squared distance to the linear Gaussian score.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

def referenceTerms (p n m t : ℝ) :=
  n * (log (p+t)-log t) + (m+n*t)/(p+t)

def inverseDev (t : ℝ) := (√t)⁻¹

variable {p t : ℝ}

theorem dev_deriv (ht : 0 < t) :
    HasDerivAt inverseDev (-(1/(2*t))*inverseDev t) t := by
  have hr := sqrt_pos.mpr ht
  have hu := (hasDerivAt_inv hr.ne').comp t (Real.hasDerivAt_sqrt ht.ne')
  refine hu.congr_deriv ?_
  unfold inverseDev
  field_simp
  rw [sq_sqrt ht.le]

theorem terms_deriv (hp : 0 ≤ p) (ht : 0 < t) (n m : ℝ) :
    HasDerivAt (referenceTerms p n m)
      (2*n/(p+t) - n/t - (m+n*t)/(p+t)^2) t := by
  have hb := add_pos_of_nonneg_of_pos hp ht
  have h₁ := (hasDerivAt_id' t).const_add p
  have h₂ := ((hasDerivAt_id' t).const_mul n).const_add m
  have h₃ := ((h₁.log hb.ne').sub ((hasDerivAt_id' t).log ht.ne')).const_mul n
  exact (h₃.add (h₂.div h₁ hb.ne')).congr_deriv (by field_simp; ring)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def relativeScore (p t : ℝ) (S X Z : E) :=
  inverseDev t • S - (√t/(p+t)) • (inverseDev t • X + Z)

theorem score_expansion (hp : 0 ≤ p) (ht : 0 < t)
    {X Z S : E} (hz : ⟪Z,X⟫ = 0)
    (hy : ⟪S,inverseDev t • X + Z⟫ = ⟪Z,inverseDev t • X + Z⟫)
    (hs : ⟪S,S⟫ = ⟪Z,S⟫) :
    ‖relativeScore p t S X Z‖^2 =
      ‖Z‖^2/t - 2*‖Z‖^2/(p+t) + (‖X‖^2+‖Z‖^2*t)/(p+t)^2 -
        inverseDev t*⟪S,X⟫/t := by
  have hb := add_pos_of_nonneg_of_pos hp ht
  have hr := sqrt_pos.mpr ht
  have hi : ⟪S,inverseDev t • X + Z⟫ = ‖Z‖^2 := by
    rw [hy,inner_add_right,real_inner_smul_right,hz,mul_zero,zero_add,real_inner_self_eq_norm_sq]
  have hj : ‖S‖^2 = ‖Z‖^2 - inverseDev t*⟪S,X⟫ := by
    rw [inner_add_right,real_inner_smul_right,real_inner_comm Z S,← hs,
      real_inner_self_eq_norm_sq] at hi
    linarith only [hi]
  have hk : ‖inverseDev t • X + Z‖^2 = (inverseDev t)^2*‖X‖^2 + ‖Z‖^2 := by
    rw [norm_add_sq_real,real_inner_comm Z _,real_inner_smul_right,hz,norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs,mul_zero,mul_zero,add_zero]
  rw [relativeScore,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,hi,
    norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,hj,hk]
  unfold inverseDev
  rw [inv_pow,sq_sqrt ht.le,div_pow,sq_sqrt ht.le]
  field_simp
  ring

end Six.OutputError
