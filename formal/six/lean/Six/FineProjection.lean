import Six.FineRisk
import Six.FineInformation

/-! Conditional and unconditional scores for one finite Gaussian experiment.
The projection calculation uses the regression identity against arbitrary
tests. In particular the MMSE is not introduced as an independent profile. -/
noncomputable section

namespace Six.FineInformation
open MeasureTheory ProbabilityTheory Letters Letters.Entropy Letters.Channel
  Letters.ShiftLaw Real Finset Six.Label
open scoped RealInnerProductSpace

variable {n : ℕ} {ι α : Type} [Fintype ι] [Fintype α] {t q A : ℝ}

local notation "γ" => stdGaussian (Space n)

def scoreRisk (p : Law ι) (z : ι → Space n) (k : ℝ) (f : Space n → Space n) :=
  ∑ i, p.prob i * ∫ w, ‖k • score p z (z i+w) - f (z i+w)‖^2 ∂γ

theorem scoreRisk_nonneg (p : Law ι) (z : ι → Space n) (k : ℝ) (f : Space n → Space n) :
    0 ≤ scoreRisk p z k f :=
  sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (integral_nonneg (fun _ => sq_nonneg _))

private theorem scoreRisk_expand (p : Law ι) (z : ι → Space n) (k : ℝ)
    (f : Space n → Space n) (hf : ∀ i, MemLp (fun w => f (z i+w)) 2 γ) :
    scoreRisk p z k f = k^2*fisher p z +
      (∑ i, p.prob i * ∫ w, ‖f (z i+w)‖^2 ∂γ) -
      2*k*(∑ i, p.prob i * ∫ w, ⟪w,f (z i+w)⟫ ∂γ) := by
  rw [← Heat.score_energy p z, ← Heat.test_score p z f hf, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he (v w : Space n) :
      ‖k • v - w‖^2 = k^2 * ‖v‖^2 + ‖w‖^2 - 2*k * ⟪v,w⟫ := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left]
    ring
  have hs := Heat.S_lp p z i
  have h₁ := hs.norm.integrable_sq.const_mul (k^2)
  have h₂ := (hf i).norm.integrable_sq
  have h₃ := (Heat.pair_int hs (hf i)).const_mul (2*k)
  simp_rw [he]
  rw [integral_sub (h₁.fun_add h₂) h₃, integral_add h₁ h₂, integral_const_mul, integral_const_mul]
  ring

theorem scoreRisk_split {p : Law ι} (s : Split p α) (z : ι → Space n) (k : ℝ)
    (f : Space n → Space n) (hf : ∀ i, MemLp (fun w => f (z i+w)) 2 γ) :
    ∑ a, s.weight.prob a * scoreRisk (s.post a) z k f =
      k^2 * ((∑ a, s.weight.prob a * fisher (s.post a) z) - fisher p z) +
        scoreRisk p z k f := by
  simp only [scoreRisk_expand _ z k f hf, mul_add, mul_sub, sum_sub_distrib, sum_add_distrib,
    mul_left_comm _ (k^2), mul_left_comm _ (2*k), ← mul_sum, s.iterated]
  ring

theorem score_translate (p : Law ι) (z : ι → Space n) (v y : Space n) :
    score p (fun i => z i - v) (y - v) = score p z y := by
  simp only [score, Score.negScore, Score.posterior, Score.component, Score.density,
    sub_sub_sub_cancel_right]

variable (x : Word n) (s : Split x.p α)

def B (t : ℝ) : ℝ :=
  (∑ a, s.weight.prob a * scaledFisher (√t) (s.post a) x.X) -
    scaledFisher (√t) x.p x.X

def R (q t : ℝ) : ℝ :=
  ∑ a, s.weight.prob a * Heat.J (s.post a) (x.fiber s a).X t (t+q)

def cost (t A : ℝ) (f : Estimator n) : ℝ :=
  ∑ a, s.weight.prob a * scoreRisk (s.post a) (units (√t) x.X)
    (A*(√t)⁻¹) (fun y => √t • y - f.eval y)

theorem cost_split (ht : 0 < t) (A : ℝ) (f : Estimator n) :
    cost x s t A f = A^2 * B x s t +
      scoreRisk x.p (units (√t) x.X) (A*(√t)⁻¹) (fun y => √t • y - f.eval y) := by
  let z := units (√t) x.X
  have ht' : ∀ i, MemLp (fun w => √t • (z i+w) - f.eval (z i+w)) 2 γ :=
    fun i => (((memLp_const (z i)).add (IsGaussian.memLp_two_id (μ := γ))).const_smul (√t)).sub (f.lp (z i))
  refine (scoreRisk_split s z (A*(√t)⁻¹) (fun y => √t • y - f.eval y) ht').trans ?_
  apply congrArg (· + scoreRisk x.p z (A*(√t)⁻¹) (fun y => √t • y - f.eval y))
  simp only [B, scaledFisher_eq (sqrt_pos.mpr ht), ← mul_div_assoc, ← sum_div, mul_pow, inv_pow, z]
  ring

def predictor (t A : ℝ) : Estimator n where
  eval y := √t • y - (A*(√t)⁻¹) • score x.p (units (√t) x.X) y
  measurable := (measurable_id.const_smul (√t)).sub ((measurable_score x.p (units (√t) x.X)).const_smul (A*(√t)⁻¹))
  map_lp h := (h.const_smul (√t)).sub ((Heat.score_lp x.p (units (√t) x.X) h).const_smul (A*(√t)⁻¹))

theorem predictor_cost (ht : 0 < t) (A : ℝ) :
    cost x s t A (predictor x t A) = A^2 * B x s t := by
  rw [cost_split x s ht]
  simp only [scoreRisk, predictor, sub_sub_cancel, sub_self, norm_zero, zero_pow (show 2 ≠ 0 by decide), integral_zero, mul_zero, sum_const_zero, add_zero]

theorem B_nonneg (ht : 0 < t) : 0 ≤ B x s t := by
  have h : 0 ≤ cost x s t 1 (predictor x t 1) :=
    sum_nonneg fun a _ => mul_nonneg (s.weight.nonneg a) (scoreRisk_nonneg _ _ _ _)
  rwa [predictor_cost x s ht, one_pow, one_mul] at h

theorem cost_lower (ht : 0 < t) (A : ℝ) (f : Estimator n) :
    A^2 * B x s t ≤ cost x s t A f := by
  rw [cost_split x s ht]
  exact le_add_of_nonneg_right (scoreRisk_nonneg _ _ _ _)

end Six.FineInformation
