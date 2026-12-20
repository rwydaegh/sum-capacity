import Six.FineBlockScore

/-! Scale a trial estimator by the inverse of the reference covariance
before applying the projection identity. The diagonal bounds are then
the two pointwise norm comparisons in the score estimate. -/

noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory Letters Letters.Entropy Letters.Channel
  Letters.ShiftLaw Real Finset Six.Label FineRotation FineDiagonal FineInformation
open scoped RealInnerProductSpace

variable {n : ℕ} {κ α : Type} [Fintype κ] [Fintype α]
  (e : OrthonormalBasis κ ℝ (Space n)) (x : Word n) (s : Split x.p α) (Q : κ → ℝ)
  {t : ℝ}

local notation "γ" => stdGaussian (Space n)

private theorem step_integral {f g h : Space n → ℝ}
    (hf : Integrable f γ) (hg : Integrable g γ) (hh : Integrable h γ)
    (hs : ∀ w, ScoreStep t (f w) (g w) (h w)) :
    ScoreStep t (∫ w, f w ∂γ) (∫ w, g w ∂γ) (∫ w, h w ∂γ) := by
  refine ⟨integral_nonneg (fun w => (hs w).B_nonneg),
    integral_nonneg (fun w => (hs w).R_nonneg), ?_, ?_⟩
  · rw [← integral_add hf hg, ← integral_const_mul]
    exact integral_mono hh ((hf.fun_add hg).const_mul _) fun w => (hs w).prediction
  · rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hh.const_mul _) (hg.const_mul _)]
    exact integral_mono (hf.const_mul _) ((hh.const_mul _).fun_add (hg.const_mul _))
      fun w => (hs w).reverse

private theorem step_sum {ι : Type} [Fintype ι] (p : Law ι) {f g h : ι → ℝ}
    (hs : ∀ i, ScoreStep t (f i) (g i) (h i)) :
    ScoreStep t (∑ i, p.prob i * f i) (∑ i, p.prob i * g i) (∑ i, p.prob i * h i) := by
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (p.nonneg i) (hs i).B_nonneg),
    sum_nonneg (fun i _ => mul_nonneg (p.nonneg i) (hs i).R_nonneg), ?_, ?_⟩
  · rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add, mul_left_comm (2 * _)]
    exact mul_le_mul_of_nonneg_left (hs i).prediction (p.nonneg i)
  · rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (t^2), mul_left_comm (2:ℝ), mul_left_comm (2 * _), ← mul_add]
    exact mul_le_mul_of_nonneg_left (hs i).reverse (p.nonneg i)

def scaleEstimator (t : ℝ) (f : Estimator n) : Estimator n where
  eval y := √t • y - invA e Q t (√t • y - f.eval y)
  measurable := (measurable_id.const_smul (√t)).sub
    ((invA e Q t).continuous.measurable.comp ((measurable_id.const_smul (√t)).sub f.measurable))
  map_lp h := (h.const_smul (√t)).sub
    (((h.const_smul (√t)).sub (f.map_lp h)).continuousLinearMap_comp _)

def trial (t : ℝ) : Estimator n where
  eval y := √t • y - A e Q t ((√t)⁻¹ • score x.p (units (√t) x.X) y)
  measurable := (measurable_id.const_smul (√t)).sub ((A e Q t).continuous.measurable.comp
    ((measurable_score x.p (units (√t) x.X)).const_smul (√t)⁻¹))
  map_lp h := (h.const_smul (√t)).sub
    (((Heat.score_lp x.p (units (√t) x.X) h).const_smul (√t)⁻¹).continuousLinearMap_comp _)

theorem trial_cost (hQ : ∀ k, 0 ≤ Q k) (ht : 0 < t) :
    cost x s t 1 (scaleEstimator e Q t (trial e x Q t)) = B x s t := by
  have he (v : Space n) : invA e Q t (A e Q t v) = v := by
    apply e.repr.injective
    ext k
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, A, invA,
      diag_inner, diag_inner, inv_mul_cancel_left₀ (add_pos_of_nonneg_of_pos (hQ k) ht).ne']
  rw [cost_split x s ht]
  simp only [one_pow, one_mul, scoreRisk, scaleEstimator, trial, sub_sub_cancel, he, sub_self,
    norm_zero, zero_pow (show 2 ≠ 0 by decide), integral_zero, mul_zero, sum_const_zero, add_zero]

theorem step_estimator (ht : 0 < t) (hQ : ∀ k, 0 ≤ Q k) (hQ' : ∀ k, Q k ≤ 1)
    (f : Estimator n) :
    ScoreStep t (cost x s t 1 (scaleEstimator e Q t f)) (condJ e x s Q t) (risk x s t f) := by
  rw [condJ_eq e x s Q ht]
  simp only [FineInformation.cost, scoreRisk, scaleEstimator, one_mul, sub_sub_cancel, risk]
  apply step_sum
  intro a
  apply step_sum
  intro i
  let z := units (√t) x.X
  let W (w : Space n) := f.eval (z i+w) - x.μ s a
  let X (w : Space n) := (√t)⁻¹ • score (s.post a) z (z i+w) -
    invA e Q t (√t • (z i+w) - f.eval (z i+w))
  have hz : MemLp (fun w => z i+w) 2 γ := (memLp_const (z i)).add IsGaussian.memLp_two_id
  have hw : MemLp W 2 γ := (f.lp (z i)).sub (memLp_const (x.μ s a))
  have hx : MemLp X 2 γ := ((Heat.S_lp (s.post a) z i).const_smul (√t)⁻¹).sub
    (((hz.const_smul (√t)).sub (f.lp (z i))).continuousLinearMap_comp _)
  apply step_integral hx.norm.integrable_sq (rel_lp e x s Q t a i).norm.integrable_sq
    hw.norm.integrable_sq
  intro w
  have hu := A_norm e Q hQ hQ' ht (invA e Q t (W w))
  rw [left_inv e Q hQ ht] at hu
  refine scoreStep (X := X w) (invA_norm e Q hQ ht (W w)) hu ?_
  have he : X w - invA e Q t (W w) = rel e x s Q t a i w := by
    simp only [X, W, rel, z, map_sub]
    abel
  rw [he]

end Six.FineBlock
