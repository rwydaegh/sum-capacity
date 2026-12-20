import Six.HeatBlocks
import Six.FineProfile

/-! Conditional divergence and relative score for a Gaussian reference
diagonal in a fixed orthonormal basis. The observation noise is isotropic. -/

noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory Letters Letters.Entropy Letters.Channel
  Letters.ShiftLaw Real Finset Six.Label FineRotation FineDiagonal FineInformation
open scoped RealInnerProductSpace

variable {n : ℕ} {κ α : Type} [Fintype κ] [Fintype α]
  (e : OrthonormalBasis κ ℝ (Space n)) (x : Word n) (s : Split x.p α) (Q : κ → ℝ)
  {t : ℝ}

def condD (t : ℝ) :=
  ∑ a, s.weight.prob a * HeatBlocks.D e (x.fiber s a).p (x.fiber s a).X Q (fun _ => t)

def condJ (t : ℝ) :=
  ∑ a, s.weight.prob a * ∑ k,
    J e (x.fiber s a).p (x.fiber s a).X Q (fun _ => t) k

theorem condJ_nonneg (t : ℝ) : 0 ≤ condJ e x s Q t :=
  sum_nonneg fun a _ => mul_nonneg (s.weight.nonneg a)
    (sum_nonneg fun _ _ => sum_nonneg fun i _ => mul_nonneg ((x.fiber s a).p.nonneg i)
      (integral_nonneg (fun _ => sq_nonneg _)))

def A (t : ℝ) := diag e (fun k => Q k + t)

def invA (t : ℝ) := diag e (fun k => (Q k + t)⁻¹)

theorem left_inv (hQ : ∀ k, 0 ≤ Q k) (ht : 0 < t) (v : Space n) :
    A e Q t (invA e Q t v) = v := by
  apply e.repr.injective
  ext k
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, A, invA,
    diag_inner, diag_inner, mul_inv_cancel_left₀ (add_pos_of_nonneg_of_pos (hQ k) ht).ne']

theorem A_norm (hQ : ∀ k, 0 ≤ Q k) (hQ' : ∀ k, Q k ≤ 1) (ht : 0 < t) (v : Space n) :
    ‖A e Q t v‖^2 ≤ (1+t)^2 * ‖v‖^2 := by
  rw [← e.sum_sq_inner_right, ← e.sum_sq_inner_right, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [A, diag_inner, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg (hQ k) ht.le) (add_le_add_left (hQ' k) t) 2) (sq_nonneg _)

theorem invA_norm (hQ : ∀ k, 0 ≤ Q k) (ht : 0 < t) (v : Space n) :
    t^2 * ‖invA e Q t v‖^2 ≤ ‖v‖^2 := by
  rw [← e.sum_sq_inner_right, ← e.sum_sq_inner_right, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [invA, diag_inner, mul_pow, ← mul_assoc, ← mul_pow]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  rw [← div_eq_mul_inv]
  exact pow_le_one₀ (div_nonneg ht.le (add_nonneg (hQ k) ht.le))
    ((div_le_one (add_pos_of_nonneg_of_pos (hQ k) ht)).mpr (le_add_of_nonneg_left (hQ k)))

end Six.FineBlock
