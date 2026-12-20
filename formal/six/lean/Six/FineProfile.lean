import Six.FineProjection

/-! The prediction bound for an actual finite label. -/
noncomputable section

namespace Six.FineInformation

open MeasureTheory ProbabilityTheory Letters Letters.Entropy Letters.Channel
  Letters.ShiftLaw Real Finset Six.Label
open scoped RealInnerProductSpace Topology

variable {n : ℕ} {ι α : Type} [Fintype ι] [Fintype α] {t q A : ℝ}

local notation "γ" => stdGaussian (Space n)

private theorem triangle {f g : Space n → Space n} (hf : MemLp f 2 γ) (hg : MemLp g 2 γ) :
    (∫ w, ‖f w‖^2 ∂γ) ≤ 2*((∫ w, ‖g w‖^2 ∂γ) + ∫ w, ‖f w - g w‖^2 ∂γ) := by
  have hfg : MemLp (fun w => f w - g w) 2 γ := hf.sub hg
  rw [← integral_add hg.norm.integrable_sq hfg.norm.integrable_sq, ← integral_const_mul]
  refine integral_mono hf.norm.integrable_sq
    ((hg.norm.integrable_sq.fun_add hfg.norm.integrable_sq).const_mul _) ?_
  intro w
  have hh := norm_add_le (g w) (f w - g w)
  rw [add_sub_cancel] at hh
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2, sq_nonneg (‖g w‖ - ‖f w-g w‖)]

variable (x : Word n) (s : Split x.p α)

def relativeRisk (t A : ℝ) : ℝ :=
  ∑ a, s.weight.prob a * scoreRisk (s.post a) (units (√t) x.X)
    (A*(√t)⁻¹) (fun y => √t • y - x.μ s a)

theorem relativeRisk_eq (ht : 0 < t) (hA : 0 < t+q) :
    relativeRisk x s t (t+q) = (t+q)^2 * R x s q t := by
  unfold relativeRisk R
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Word.fiber]
  rw [mul_left_comm ((t+q)^2), ← Heat.J_integral _ _ ht hA]
  refine congrArg (s.weight.prob a * ·) (sum_congr rfl fun i _ =>
    congrArg ((s.post a).prob i * ·) (integral_congr_ae (ae_of_all _ fun w => ?_)))
  let z := units (√t) x.X
  let v := (√t)⁻¹ • x.μ s a
  have hz : units (√t) (fun i => x.X i - x.μ s a) = fun j : x.I => z j - v := by
    funext j
    exact smul_sub _ _ _
  have hx : (√t)⁻¹ • (x.X i - x.μ s a) + w = z i + w - v := by
    rw [smul_sub]
    change z i - v + w = _
    abel
  have hy : (x.X i - x.μ s a) + √t • w = √t • (z i + w) - x.μ s a := by
    simp only [z, units, smul_add, smul_inv_smul₀ (sqrt_pos.mpr ht).ne']
    abel
  dsimp only
  rw [hx, hz, score_translate, hy, smul_smul]

private theorem two_triangles (t A : ℝ) (f : Estimator n) :
    risk x s t f ≤ 2*(cost x s t A f + relativeRisk x s t A) ∧
    cost x s t A f ≤ 2*(risk x s t f + relativeRisk x s t A) := by
  let z := units (√t) x.X
  let F (a : α) (i : x.I) (w : Space n) := f.eval (z i+w) - x.μ s a
  let G (a : α) (i : x.I) (w : Space n) :=
    (A*(√t)⁻¹) • score (s.post a) z (z i+w) - (√t • (z i+w) - f.eval (z i+w))
  let T (a : α) (i : x.I) (w : Space n) :=
    (A*(√t)⁻¹) • score (s.post a) z (z i+w) - (√t • (z i+w) - x.μ s a)
  have hF (a : α) (i : x.I) : MemLp (F a i) 2 γ :=
    (f.lp (z i)).sub (memLp_const (x.μ s a))
  have hG (a : α) (i : x.I) : MemLp (G a i) 2 γ :=
    ((Heat.S_lp (s.post a) z i).const_smul (A*(√t)⁻¹)).sub
      ((((memLp_const (z i)).add (IsGaussian.memLp_two_id (μ := γ))).const_smul (√t)).sub
        (f.lp (z i)))
  have he (a : α) (i : x.I) (w : Space n) : G a i w - F a i w = T a i w := by
    unfold F G T
    abel
  have he' (a : α) (i : x.I) (w : Space n) : ‖F a i w - G a i w‖ = ‖T a i w‖ := by
    rw [norm_sub_rev, he]
  unfold risk cost relativeRisk scoreRisk
  simp only [← sum_add_distrib, mul_sum, ← mul_add, mul_left_comm (2:ℝ)]
  constructor
  · refine sum_le_sum fun a _ => sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ ((s.post a).nonneg i)) (s.weight.nonneg a)
    have h := triangle (hF a i) (hG a i)
    simp_rw [he'] at h
    exact h
  · refine sum_le_sum fun a _ => sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ ((s.post a).nonneg i)) (s.weight.nonneg a)
    have h := triangle (hG a i) (hF a i)
    simp_rw [he] at h
    exact h


theorem output_deriv (ht : 0 < t) :
    HasDerivAt (fun v => s.outputInfo (units (√v) x.X)) (-B x s t) t := by
  let F (p : Law x.I) (v : ℝ) := Heat.H p x.X v
  have he : (fun v => s.outputInfo (units (√v) x.X)) =ᶠ[𝓝 t]
      (fun v => F x.p v - ∑ a, s.weight.prob a * F (s.post a) v) := by
    filter_upwards [lt_mem_nhds ht] with v hv
    simp only [F, Heat.H, scaledEntropy_eq (sqrt_pos.mpr hv), Split.outputInfo, gaussian_eq,
      mul_add, mul_sub, sum_sub_distrib, sum_add_distrib, ← sum_mul, s.weight.total,
      one_mul, mul_left_comm _ (2:ℝ), ← mul_sum]
    ring
  apply HasDerivAt.congr_of_eventuallyEq _ he
  rw [B, neg_sub]
  exact (Heat.H_derivative x.p x.X ht).sub (HasDerivAt.fun_sum fun a _ =>
    (Heat.H_derivative (s.post a) x.X ht).const_mul _)

theorem divergence_deriv (ht : 0 < t) (hq : 0 ≤ q) :
    HasDerivAt (fun v => x.condD s v q) (-R x s q t) t := by
  simp only [Word.condD, Word.D_eq_heat, R, ← sum_neg_distrib, ← mul_neg]
  refine HasDerivAt.fun_sum fun a _ => ?_
  have h := (Heat.D_derivative (x.fiber s a).p (x.fiber s a).X ht
    (add_pos_of_nonneg_of_pos hq ht)).const_mul (s.weight.prob a)
  simpa only [Word.fiber, add_comm q] using h

theorem scoreStep_of_split (ht : 0 < t) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ScoreStep t (B x s t) (R x s q t) (mmse x s t) := by
  have ha := add_pos_of_pos_of_nonneg ht hq
  have hb := B_nonneg x s ht
  have hd : 0 ≤ R x s q t :=
    sum_nonneg fun a _ => mul_nonneg (s.weight.nonneg a)
      (Heat.J_nonneg (s.post a) (fun i => x.X i - x.μ s a) ht ha)
  have he := relativeRisk_eq x s ht ha
  refine ⟨hb, hd, ?_, ?_⟩
  · have hh := (two_triangles x s t (t+q) (predictor x t (t+q))).1
    rw [predictor_cost x s ht, he, ← mul_add, ← mul_assoc] at hh
    refine (mmse_le x s t _).trans (hh.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha.le (by linarith) 2) (by norm_num)) (add_nonneg hb hd)
  · have hlow : (t+q)^2 * B x s t / 2 - (t+q)^2 * R x s q t ≤ mmse x s t := by
      apply le_ciInf
      intro f
      have hh := (cost_lower x s ht (t+q) f).trans (two_triangles x s t (t+q) f).2
      rw [he] at hh
      linarith only [hh]
    have hn := mmse_nonneg x s t
    rcases le_total (B x s t) (2 * R x s q t) with h|h
    · linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t), hn]
    · have hsq := pow_le_pow_left₀ ht.le (le_add_of_nonneg_right hq) 2
      linarith only [hlow, mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr h)]

/-- Both score estimates and the variance monotonicity on the finite word
and its actual posterior classes, with the original input coordinates. -/
theorem profile (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Profile (fun v => s.outputInfo (units (√v) x.X))
      (fun v => x.condD s v q) (mmse x s) where
  D_nonneg _ ht := sum_nonneg fun a _ => mul_nonneg (s.weight.nonneg a)
    ((x.fiber s a).D_nonneg ht (add_pos_of_pos_of_nonneg ht hq))
  m_nonneg t _ := mmse_nonneg x s t
  m_mono := mmse_mono x s
  heat _ ht := ⟨_, _, output_deriv x s ht, divergence_deriv x s ht hq,
    scoreStep_of_split x s ht hq hq'⟩

end Six.FineInformation
