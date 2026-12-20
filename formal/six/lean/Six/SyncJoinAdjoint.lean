import Six.SyncJoinLift

/-! Average a test over the independent probe noise by the adjoint
of the inclusion. All mixed moments against the original experiment
are preserved. The averaged test costs no more squared error. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Finset
open scoped RealInnerProductSpace InnerProduct

section Abstract
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (L : E →ₗᵢ[ℝ] F)

theorem fold_norm (y : F) : ‖L.toContinuousLinearMap.adjoint y‖ ≤ ‖y‖ := by
  let A := L.toContinuousLinearMap
  have ha : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact (L.norm_map x).le
  have hh := (A†).le_opNorm y
  rw [LinearIsometryEquiv.norm_map] at hh
  exact hh.trans (mul_le_of_le_one_left (norm_nonneg _) ha)

theorem fold_error (x : E) (y : F) (ho : ⟪L x,y⟫ = ‖y‖^2) :
    ‖x - L.toContinuousLinearMap.adjoint y‖^2 + ‖y‖^2 ≤ ‖x‖^2 := by
  rw [norm_sub_sq_real,ContinuousLinearMap.adjoint_inner_right]
  change ‖x‖^2 - 2*⟪L x,y⟫ + _ + _ ≤ _
  linarith only [ho,pow_le_pow_left₀ (norm_nonneg _) (fold_norm L y) 2]

end Abstract

variable {n : ℕ} (X Z : Word n)

def pull (y : Setup.Augmented X Z) : Field X Z :=
  Block.rows fun i => (includeRow X.I Z.I n).toContinuousLinearMap.adjoint (y i)

theorem pull_inner (x : Field X Z) (y : Setup.Augmented X Z) :
    ⟪x,pull X Z y⟫ = ⟪includeField X Z x,y⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact sum_congr rfl fun i _ =>
    (includeRow X.I Z.I n).toContinuousLinearMap.adjoint_inner_right (x i) (y i)

theorem pull_zero (y : Setup.Augmented X Z) (i : Fin n) (hy : y i = 0) :
    pull X Z y i = 0 := by
  change (includeRow X.I Z.I n).toContinuousLinearMap.adjoint (y i) = 0
  rw [hy,map_zero]

def weighted (r : Fin n → ℝ) (y : Setup.Augmented X Z) :=
  ∑ i, r i * ‖y i‖^2

theorem weighted_nn {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (y : Setup.Augmented X Z) :
    0 ≤ weighted X Z r y :=
  sum_nonneg fun i _ => mul_nonneg (hr i) (sq_nonneg _)

theorem norm_le_weighted {r : Fin n → ℝ} (hr : ∀ i, 1/100 ≤ r i) (y : Setup.Augmented X Z) :
    ‖y‖^2 ≤ 100 * weighted X Z r y := by
  rw [PiLp.norm_sq_eq_of_L2,weighted,mul_sum]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_right (hr i) (sq_nonneg ‖y i‖)]

theorem pull_square (x : Field X Z) (y : Setup.Augmented X Z) {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (ho : ∀ i, ⟪includeRow X.I Z.I n (x i),y i⟫ = ‖y i‖^2) :
    (∑ i, r i * ‖x i - pull X Z y i‖^2) + weighted X Z r y ≤ ∑ i, r i * ‖x i‖^2 := by
  rw [weighted,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (fold_error _ _ _ (ho i)) (hr i)

end Six.SyncJoin
