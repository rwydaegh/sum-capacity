import Letters.OutputCovariance
import Letters.PrivateLabels

/-! Uniform first-order expansions of the two row sums at the fixed
budget powers. The state powers enter through the covariance of each
centered input. All row terms are in doubled units per coordinate. -/
noncomputable section

namespace Letters.RowExpansion

open MeasureTheory Real Channel Sharp OutputDivergence Finset
open scoped RealInnerProductSpace

variable {n : ℕ} {a b g P Q β R : ℝ}

/-- The normalized trace error is bounded by the operator norm error.
Any orthonormal basis gives the same state power. -/
theorem power_error (x : Input n) (hn : 0 < n) (hx : (∫ s, x.X s ∂x.μ) = 0) (P : ℝ) :
    |x.power / P - 1| ≤ ‖P⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)‖ := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let T := P⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)
  have he (i : Fin n) : ‖e i‖ = 1 := e.orthonormal.1 i
  have hi : MemLp x.X 2 x.μ :=
    (memLp_two_iff_integrable_sq_norm x.measurable_X.aestronglyMeasurable).mpr x.energy
  have ht : (∑ i, ⟪x.covariance (e i), e i⟫) = ∫ s, ‖x.X s‖ ^ 2 ∂x.μ := by
    simp_rw [x.covariance_sq hx]
    rw [← integral_finsetSum _ (fun i _ => (hi.const_inner (𝕜 := ℝ) (e i)).integrable_sq)]
    simp_rw [e.sum_sq_inner_right]
  have hid : (∑ i, ⟪T (e i), e i⟫) = (n:ℝ) * (x.power / P - 1) := by
    simp only [T,sub_apply,smul_apply,
      ContinuousLinearMap.id_apply,inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,he,one_pow,sum_sub_distrib,← mul_sum,ht,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [Input.power,mul_sub,← mul_div_assoc,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
      div_eq_inv_mul,mul_one]
  have hb (i : Fin n) : |⟪T (e i), e i⟫| ≤ ‖T‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    simpa only [he,mul_one] using T.le_opNorm (e i)
  have h := (abs_sum_le_sum_abs (fun i => ⟪T (e i),e i⟫) univ).trans
    (sum_le_sum (fun i _ => hb i))
  rw [hid,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ))).mp h

private theorem ratio {p q d : ℝ} (hg : 0 ≤ g) (hP : 0 < P) (hQ : 0 < Q)
    (hd : 0 ≤ d) (hp : |p / P - 1| ≤ d) (hq : |q / Q - 1| ≤ d) :
    |(1 + p + g*q) / (1 + P + g*Q) - 1| ≤ d := by
  have hB : 0 < 1 + P + g*Q := by positivity
  rw [div_sub_one hP.ne',abs_div,abs_of_pos hP,div_le_iff₀ hP] at hp
  rw [div_sub_one hQ.ne',abs_div,abs_of_pos hQ,div_le_iff₀ hQ] at hq
  rw [div_sub_one hB.ne',abs_div,abs_of_pos hB,div_le_iff₀ hB,
    show 1+p+g*q-(1+P+g*Q) = p-P+g*(q-Q) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hg]
  linarith only [hp,mul_le_mul_of_nonneg_left hq hg,hd]

private theorem lower_scale {t : ℝ} (hP : 0 < P) (ht : 0 ≤ t) :
    log P + t - t^2 ≤ log (1 + P + P*t) := by
  have hh : t - t^2 ≤ log (1+t) := by
    refine le_trans ?_ (le_log_one_add_of_nonneg ht)
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg t, pow_nonneg ht 3]
  have hu : log (P*(1+t)) ≤ log (1+P+P*t) :=
    log_le_log (by positivity) (by linarith)
  rw [log_mul hP.ne' (by positivity)] at hu
  linarith only [hh,hu]

private theorem budget_logs (hg : 1/4 ≤ g) (hg' : g < 1)
    (hP : 0 < P) (hQ : 0 < Q) (hδ : Q/P ≤ 1) (hsize : 1/Q ≤ (Q/P)^8) :
    log P + g*(Q/P) - (Q/P)^2 ≤ log (B₁ g P Q) ∧
    log (B₁ g P Q) ≤ log P + g*(Q/P) + (Q/P)^2 ∧
    log P - Price.L g + g⁻¹*(Q/P) - 16*(Q/P)^2 ≤ log (B₂ g P Q) := by
  have hg₀ : 0 < g := by linarith
  have hδ₀ := div_pos hQ hP
  have h₁ := lower_scale hP (mul_nonneg hg₀.le hδ₀.le)
  rw [show P * (g * (Q/P)) = g*Q by field_simp] at h₁
  have h₂ := lower_scale (mul_pos hg₀ hP) (mul_nonneg (inv_nonneg.mpr hg₀.le) hδ₀.le)
  rw [show g*P * (g⁻¹ * (Q/P)) = Q by field_simp,log_mul hg₀.ne' hP.ne'] at h₂
  have hsmall : 1/P ≤ (Q/P)^2 := by
    have hQP : Q ≤ P := (div_le_one hP).mp hδ
    exact (one_div_le_one_div_of_le hQ hQP).trans
      (hsize.trans (pow_le_pow_of_le_one hδ₀.le hδ (by norm_num)))
  unfold B₁ B₂ Price.L
  refine ⟨?_,?_,?_⟩
  · have hh := pow_le_pow_left₀ (mul_nonneg hg₀.le hδ₀.le)
      (mul_le_of_le_one_left hδ₀.le hg'.le) 2
    linarith only [hh,h₁]
  · have ht := log_le_sub_one_of_pos (show 0 < (1+P+g*Q)/P by positivity)
    rw [log_div (by positivity) hP.ne',
      show (1+P+g*Q)/P = 1/P+1+g*(Q/P) by field_simp] at ht
    linarith only [ht,hsmall]
  · have hg₄ : g⁻¹ ≤ 4 := by rw [← one_div,div_le_iff₀ hg₀]; linarith
    have hh := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hg₀.le) hδ₀.le)
      (mul_le_mul_of_nonneg_right hg₄ hδ₀.le) 2
    linarith only [hh,h₂]

/-- The order δ² remainder is uniform in the channel powers, dimension
and private allocation. The rank coefficient β need not be rounded. -/
theorem bounds (x y : Input n) (hn : 0 < n)
    (hx : (∫ s, x.X s ∂x.μ) = 0) (hy : (∫ t, y.X t ∂y.μ) = 0)
    (ha : a^2 = g) (hb : b^2 = g) (hg : 1/4 ≤ g) (hg' : g < 1)
    (hP : 0 < P) (hQ : 0 < Q) (hδ : Q/P ≤ 1) (hsize : 1/Q ≤ (Q/P)^8)
    (hR : 0 ≤ R) (hpx : |x.power/P-1| ≤ (Q/P)^8) (hpy : |y.power/Q-1| ≤ (Q/P)^8)
    (hloss : loss a x y (B₁ g P Q) + loss b y x (B₂ g P Q) + gap g a b x y ≤ (Q/P)^8)
    (hu : |privateGain a b x y - (1-β)*Price.L g| ≤ R*gap g a b x y)
    (hv : |privateGain b a y x - β*Price.L g| ≤ R*gap g a b x y) :
    log P + g*(Q/P) + β*Price.L g - (1000+10*R)*(Q/P)^2 ≤ (rows a b x y).S ∧
    (g⁻¹-g)*(Q/P) - 2*Price.L g*β - (1000+10*R)*(Q/P)^2 ≤
      (rows a b x y).T - (rows a b x y).S := by
  have hg₀ : 0 < g := by linarith
  have hd : (Q/P)^8 ≤ (Q/P)^2 := pow_le_pow_of_le_one (by positivity) hδ (by norm_num)
  have he₁ := loss_nonneg a x y (B₁ g P Q)
  have he₂ := loss_nonneg b y x (B₂ g P Q)
  have hgap := PrivateLabels.gap_nonneg x y ha hb hg hg'.le hn
  have hgap' : gap g a b x y ≤ (Q/P)^2 := by linarith only [hloss,hd,he₁,he₂]
  have hr := mul_le_mul_of_nonneg_left hgap' hR
  have hr' := mul_nonneg hR (sq_nonneg (Q/P))
  have h₁ := (output_identity hn a x y hx hy
    (show 0 < B₁ g P Q by unfold B₁; positivity)).2
  have h₂ := (output_identity hn b y x hy hx
    (show 0 < B₂ g P Q by unfold B₂; positivity)).2
  rw [ha] at h₁
  rw [hb] at h₂
  have hp₁ := abs_le.mp ((ratio hg₀.le hP hQ (by positivity) hpx hpy).trans hd)
  have hp₂ := abs_le.mp ((ratio hg₀.le hQ hP (by positivity) hpy hpx).trans hd)
  rw [add_right_comm 1 Q] at hp₂
  obtain ⟨hl,hh,ht⟩ := budget_logs hg hg' hP hQ hδ hsize
  have hu' := abs_le.mp (hu.trans hr)
  have hv' := abs_le.mp (hv.trans hr)
  rw [S_eq,T_eq]
  simp only [B₁,B₂] at h₁ h₂ hloss he₁ he₂ hl hh ht
  constructor
  · linarith only [h₁,hl,hp₁.1,hloss,he₂,hgap,hv'.1,hd,hr',sq_nonneg (Q/P)]
  · linarith only [h₁,h₂,hh,ht,hp₁.2,hp₂.1,hloss,he₁,hgap,hu'.1,hv'.2,hd,hr',
      sq_nonneg (Q/P)]

/-- The covariance control in Localization.covariance_bound suffices
for both power estimates, with no restriction on the channel signs. -/
theorem bounds_cov (x y : Input n) (hn : 0 < n)
    (hx : (∫ s, x.X s ∂x.μ) = 0) (hy : (∫ t, y.X t ∂y.μ) = 0)
    (ha : a^2 = g) (hb : b^2 = g) (hg : 1/4 ≤ g) (hg' : g < 1)
    (hP : 0 < P) (hQ : 0 < Q) (hδ : Q/P ≤ 1) (hsize : 1/Q ≤ (Q/P)^8)
    (hR : 0 ≤ R)
    (hcov : ‖P⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)‖ +
      ‖Q⁻¹ • y.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ (Q/P)^8)
    (hloss : loss a x y (B₁ g P Q) + loss b y x (B₂ g P Q) + gap g a b x y ≤ (Q/P)^8)
    (hu : |privateGain a b x y - (1-β)*Price.L g| ≤ R*gap g a b x y)
    (hv : |privateGain b a y x - β*Price.L g| ≤ R*gap g a b x y) :
    log P + g*(Q/P) + β*Price.L g - (1000+10*R)*(Q/P)^2 ≤ (rows a b x y).S ∧
    (g⁻¹-g)*(Q/P) - 2*Price.L g*β - (1000+10*R)*(Q/P)^2 ≤
      (rows a b x y).T - (rows a b x y).S := by
  exact bounds x y hn hx hy ha hb hg hg' hP hQ hδ hsize hR
    ((power_error x hn hx P).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans hcov))
    ((power_error y hn hy Q).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hcov))
    hloss hu hv

end Letters.RowExpansion
