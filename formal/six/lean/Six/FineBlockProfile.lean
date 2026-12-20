import Six.FineBlockRisk
import Six.HeatBlocksContraction

/-! Prediction of the actual class means with a diagonal reference. -/

noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory Letters Letters.Entropy Letters.Channel
  Letters.ShiftLaw Real Finset Six.Label FineRotation FineDiagonal FineInformation

variable {n : ℕ} {κ α : Type} [Fintype κ] [Fintype α]
  (e : OrthonormalBasis κ ℝ (Space n)) (x : Word n) (s : Split x.p α) (Q : κ → ℝ)
  {t : ℝ}

theorem condD_nonneg (ht : 0 < t) (hQ : ∀ k, 0 ≤ Q k) : 0 ≤ condD e x s Q t :=
  sum_nonneg fun a _ => mul_nonneg (s.weight.nonneg a)
    (HeatBlocks.D_nonneg e (x.fiber s a).p (x.fiber s a).X Q (fun _ => t)
      (fun _ => ht) (fun k => add_pos_of_nonneg_of_pos (hQ k) ht))

theorem condD_deriv (ht : 0 < t) (hQ : ∀ k, 0 ≤ Q k) :
    HasDerivAt (condD e x s Q) (-condJ e x s Q t) t := by
  unfold condD condJ
  rw [← sum_neg_distrib]
  refine HasDerivAt.fun_sum fun a _ => ?_
  rw [← mul_neg]
  exact (HeatBlocks.D_derivative_scalar e (x.fiber s a).p (x.fiber s a).X Q ht
    (fun k => add_pos_of_nonneg_of_pos (hQ k) ht)).const_mul _

theorem step (ht : 0 < t) (hQ : ∀ k, 0 ≤ Q k) (hQ' : ∀ k, Q k ≤ 1) :
    ScoreStep t (B x s t) (condJ e x s Q t) (mmse x s t) := by
  refine ⟨B_nonneg x s ht, condJ_nonneg e x s Q t, ?_, ?_⟩
  · have hh := (step_estimator e x s Q ht hQ hQ' (trial e x Q t)).prediction
    rw [trial_cost e x s Q hQ ht] at hh
    exact (mmse_le x s t _).trans hh
  · have hlow : t^2 * B x s t / 2 - t^2 * condJ e x s Q t ≤ mmse x s t := by
      apply le_ciInf
      intro f
      have hh := (step_estimator e x s Q ht hQ hQ' f).reverse
      have hl := cost_lower x s ht 1 (scaleEstimator e Q t f)
      rw [one_pow, one_mul] at hl
      linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg t), hh]
    linarith only [hlow]

theorem profile (hQ : ∀ k, 0 ≤ Q k) (hQ' : ∀ k, Q k ≤ 1) :
    Profile (fun v => s.outputInfo (units (√v) x.X))
      (condD e x s Q) (mmse x s) where
  D_nonneg _ ht := condD_nonneg e x s Q ht hQ
  m_nonneg t _ := mmse_nonneg x s t
  m_mono := mmse_mono x s
  heat _ ht := ⟨_, _, output_deriv x s ht, condD_deriv e x s Q ht hQ,
    step e x s Q ht hQ hQ'⟩

end Six.FineBlock
