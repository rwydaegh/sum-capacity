import Six.Basic
import Six.HeatBlocks
import Six.MMSE
import Six.SyncClock

/-!
# The synchronized gradient identity for a finite input

Work in an arbitrary orthonormal basis. The observation shown to the
posterior is the input divided coordinatewise by the standard deviations,
plus one standard Gaussian vector. R is the opposite residual, evaluated
at input a and noise z.
-/

noncomputable section
namespace Six.SyncGradient

open Letters Letters.Entropy Letters.InformationDerivative Letters.ShiftLaw
open Finset MeasureTheory Real ProbabilityTheory FineDiagonal FineRotation HeatBlocks MMSE
open scoped RealInnerProductSpace Topology

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (p : Law ι) (x : ι → E)
    (S : κ → ℝ) (i j : κ)

def R (a : ι) (z : E) :=
  (1 + S i) * axis e p (centers e x S) i a z -
    S i * ⟪e i, centers e x S a + z⟫

theorem R_mean (a : ι) (z : E) :
    R e p x S i a z = ⟪e i, centers e x S a + z⟫ - (1 + S i) *
      ⟪e i, mean p (centers e x S) (centers e x S a + z) (centers e x S)⟫ := by
  rw [R, axis, score_eq, inner_sub_right]
  ring

theorem R_relative (hs : 0 < S i) (a : ι) (z : E) :
    R e p x S i a z =
      (√(S i) * (1+S i)) * relative e p x (fun _ => 1) S i a z := by
  have hr := sqrt_pos.mpr hs
  simp only [R, axis, relative, centers, inner_add_right, diag_inner]
  field_simp
  rw [mul_sub (√(S i)), ← mul_assoc (√(S i)) (√(S i)), ← sq, sq_sqrt hs.le]
  ring

section Energies

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

def e_sq := ∑ a, p.prob a * ∫ z, (R e p x S i a z)^2 ∂γ

theorem R_lp (a : ι) : MemLp (R e p x S i a) 2 γ := by
  have hb : MemLp (fun z => ⟪e i, centers e x S a + z⟫) 2 γ :=
    ((memLp_const (centers e x S a)).add (IsGaussian.memLp_two_id (μ := γ))).continuousLinearMap_comp
      (innerSL ℝ (e i))
  exact ((axis_lp e p (centers e x S) i a).const_smul (1+S i)).sub (hb.const_smul (S i))

omit [BorelSpace E] in
theorem e_sq_fisher (hs : 0 < S i) :
    e_sq e p x S i = S i * (1 + S i)^2 * J e p x (fun _ => 1) S i := by
  simp only [e_sq, R_relative e p x S i hs, mul_pow, sq_sqrt hs.le, J, integral_const_mul,
    mul_left_comm (p.prob _) (S i * (1 + S i)^2), ← mul_sum]

theorem R_centered (hx : ∑ a, p.prob a • x a = 0) :
    (∑ a, p.prob a * ∫ z, R e p x S i a z ∂γ) = 0 := by
  have hc : (∑ a, p.prob a • centers e x S a) = 0 := by
    simp_rw [centers, ← map_smul, ← map_sum, hx, map_zero]
  have hi (a : ι) : Integrable (fun z => score p (centers e x S) (centers e x S a + z)) γ :=
    (Heat.S_lp p _ a).integrable (by simp)
  have he (a : ι) : (∫ z, R e p x S i a z ∂γ) =
      (1 + S i) * ⟪e i, ∫ z, score p (centers e x S) (centers e x S a + z) ∂γ⟫ -
      S i * ⟪e i, centers e x S a⟫ := by
    have hu := (axis_lp e p (centers e x S) i a).integrable (by simp)
    have hz : Integrable (fun z : E => z) γ := IsGaussian.integrable_id
    have hv : Integrable (fun z => ⟪e i, centers e x S a + z⟫) γ :=
      ((integrable_const _).add hz).const_inner (𝕜 := ℝ) _
    unfold R
    rw [integral_sub (hu.const_mul _) (hv.const_mul _), integral_const_mul, integral_const_mul]
    have hsv : Integrable (fun z => centers e x S a + z) γ := (integrable_const _).add hz
    rw [integral_inner hsv, integral_add (integrable_const _) hz, integral_id_stdGaussian,
      integral_const, probReal_univ, one_smul, add_zero]
    simp only [axis, integral_inner (hi a)]
  simp only [he, mul_sub, mul_left_comm (p.prob _) (1+S i), mul_left_comm (p.prob _) (S i),
    sum_sub_distrib, ← mul_sum]
  simp only [← real_inner_smul_right, ← inner_sum, hc, Heat.score_mean,
    inner_zero_right, mul_zero, sub_zero]

end Energies

private def vectorCov (f : ι → ℝ) (y : E) :=
  ∑ b, (post p x y b * (f b - estimate p x f y)) • x b

def grad (a : ι) (z : E) :=
  e i - ((1+S i) / √(S i)) • vectorCov p (centers e x S) (fun b => ⟪e i, x b⟫)
    (centers e x S a + z)

theorem grad_inner [DecidableEq κ] (a : ι) (z : E) :
    ⟪e j, grad e p x S i a z⟫ =
      (if i = j then 1 else 0) - (1+S i) / (√(S i) * √(S j)) *
        cov p (centers e x S) (fun b => ⟪e i, x b⟫) (fun b => ⟪e j, x b⟫)
          (centers e x S a + z) := by
  have he (f : ι → ℝ) (y : E) : ⟪e j, vectorCov p (centers e x S) f y⟫ =
      (√(S j))⁻¹ * cov p (centers e x S) f (fun b => ⟪e j, x b⟫) y := by
    rw [← cov_smul_right]
    simp only [vectorCov, inner_sum, real_inner_smul_right, centers, diag_inner, cov]
  rw [grad, inner_sub_right, real_inner_smul_right, he, real_inner_comm (e i) (e j),
    e.inner_eq_ite]
  simp only [div_eq_mul_inv, mul_inv, mul_assoc]

private theorem vectorCov_bound (f : ι → ℝ) (y : E) :
    ‖vectorCov p x f y‖ ≤ 2 * ‖f‖ * ‖x‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a, post p x y a * (2 * ‖f‖ * ‖x‖) := by
      refine sum_le_sum fun a _ => ?_
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (post_nonneg _ _ _ _), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (error_bound p x f a y) (norm_le_pi_norm x a) (norm_nonneg _) (by positivity))
        (post_nonneg _ _ _ _)
    _ = _ := by rw [← sum_mul, post_sum, one_mul]

theorem grad_bounded : ∃ C : ℝ, ∀ a z, ‖grad e p x S i a z‖ ≤ C := by
  refine ⟨‖e i‖ + ‖(1+S i) / √(S i)‖ * (2 * ‖fun b => ⟪e i, x b⟫‖ * ‖centers e x S‖), ?_⟩
  intro a z
  unfold grad
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (vectorCov_bound _ _ _ _) (norm_nonneg _)

private theorem vectorCov_cont (f : ι → ℝ) : Continuous (vectorCov p x f) := by
  have ha (b : ι) : Continuous (atom p x b) := by unfold atom Score.component; fun_prop
  have hp : Continuous (pdf p x) := continuous_finsetSum _ fun b _ => ha b
  have hq (b : ι) : Continuous (fun y => post p x y b) :=
    (ha b).div hp fun y => (pdf_pos _ _ _).ne'
  exact continuous_finsetSum _ fun b _ =>
    ((hq b).mul (continuous_const.sub (continuous_estimate p x f))).smul continuous_const

theorem grad_measurable [MeasurableSpace E] [BorelSpace E] (a : ι) :
    Measurable (grad e p x S i a) := by
  have hc : Continuous (grad e p x S i a) :=
    continuous_const.sub (continuous_const.smul
      ((vectorCov_cont p (centers e x S) (fun b => ⟪e i, x b⟫)).comp
        (continuous_const.add continuous_id')))
  exact hc.measurable

theorem mean_inner (y : E) :
    ⟪e i, mean p (centers e x S) y (centers e x S)⟫ =
      (√(S i))⁻¹ * estimate p (centers e x S) (fun b => ⟪e i, x b⟫) y := by
  simp only [mean, MMSE.estimate, inner_sum, real_inner_smul_right, centers, diag_inner, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem R_gradient [FiniteDimensional ℝ E] (a : ι) (z : E) :
    HasGradientAt (R e p x S i a) (grad e p x S i a z) z := by
  let c := centers e x S
  let f := fun b => ⟪e i, x b⟫
  have he : R e p x S i a = fun w =>
      ⟪e i, c a + w⟫ - ((1+S i) / √(S i)) * estimate p c f (c a + w) := by
    funext w
    rw [R_mean, mean_inner, div_eq_mul_inv, mul_assoc]
  have hw := (hasFDerivAt_id (𝕜 := ℝ) z).const_add (c a)
  have hd := (estimate_deriv p c f (c a + z)).comp z
    ((hasFDerivAt_const (𝕜 := ℝ) c z).prodMk hw)
  have ht := ((innerSL ℝ (e i)).hasFDerivAt.comp z hw).sub (hd.const_mul ((1+S i)/√(S i)))
  rw [hasGradientAt_iff_hasFDerivAt, he]
  convert! ht using 1
  apply ContinuousLinearMap.ext
  intro v
  change ⟪grad e p x S i a z, v⟫ = ⟪e i,v⟫ - ((1+S i)/√(S i)) * estDeriv p c f (c a + z) (0,v)
  simp only [grad, vectorCov, inner_sub_left, real_inner_smul_left, sum_inner,
    estDeriv_zero, cov, c, f]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

/-- Two forms of the entropy variation in one direction give the
posterior variance and the coordinate Fisher information. -/
theorem M_eq (hs : 0 < S i) :
    M e p x S i = S i - (S i)^2 * F e p x S i := by
  let c := centers e x S
  let h := fun a => proj e i (c a)
  have hd : HasDerivAt (fun v : ℝ => c + v • h) h 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const h).const_add c
  have he := (entropy_derivative p hd (fun _ => 0)).2.unique (Heat.entropy_path p hd)
  simp only [zero_smul, add_zero, sub_zero] at he
  let f := fun a => ⟪e i, x a⟫
  have hL (y : E) :
      pdf p c y * (∑ a, post p c y a * ⟪c a - mean p c y c, h a⟫) =
        (S i)⁻¹ * (pdf p c y * cov p c f f y) := by
    rw [mul_left_comm, cov]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have hc : ⟪e i, c a⟫ = (√(S i))⁻¹ * f a := diag_inner e _ _ _
    have hm : ⟪e i, mean p c y c⟫ = (√(S i))⁻¹ * MMSE.estimate p c f y :=
      mean_inner e p x S i y
    rw [show h a = ⟪e i, c a⟫ • e i from rfl, real_inner_smul_right, real_inner_comm (e i),
      inner_sub_right, hm, hc, ← mul_sub]
    rw [show (S i)⁻¹ = (√(S i))⁻¹ ^ 2 by rw [inv_pow, sq_sqrt hs.le]]
    ring
  have hR (a : ι) (z : E) :
      ⟪score p c (c a + z), h a⟫ = axis e p c i a z * ⟪e i, c a⟫ := by
    rw [show h a = ⟪e i, c a⟫ • e i from rfl, real_inner_smul_right,
      real_inner_comm (e i), mul_comm, axis]
  simp_rw [hL, hR, integral_const_mul, axis_center] at he
  change (S i)⁻¹ * M e p x S i = 1 - ∑ a, p.prob a * ∫ z, axis e p c i a z ^ 2 ∂γ at he
  rw [F_eq e p x S i hs]
  apply mul_left_cancel₀ (inv_ne_zero hs.ne')
  rw [he]
  dsimp only [c]
  field_simp

theorem e_sq_eq (hs : 0 < S i) :
    e_sq e p x S i =
      1 + S i * energy e p x i - (1+S i)^2 / S i * M e p x S i := by
  rw [e_sq_fisher e p x S i hs, J_eq e p x (fun _ => 1) S i hs (by positivity), M_eq e p x S i hs]
  field_simp
  ring

private theorem sq_linear {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : MemLp g 2 μ) (k : ℝ) :
    (∫ z, (1 - k * g z)^2 ∂μ) =
      (1 - 2*k * ∫ z, g z ∂μ) + k^2 * ∫ z, (g z)^2 ∂μ := by
  have he (z : Ω) : (1 - k * g z)^2 = (1 - 2*k * g z) + k^2 * (g z)^2 := by ring
  have h₁ := (hg.integrable (by simp)).const_mul (2*k)
  have h₂ : Integrable (fun z => 1 - 2*k * g z) μ := (integrable_const _).sub h₁
  simp_rw [he]
  rw [integral_add h₂ (hg.integrable_sq.const_mul _), integral_sub (integrable_const _) h₁,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]

theorem grad_sq [DecidableEq κ] (hi : 0 < S i) (hj : 0 < S j) :
    (∑ a, p.prob a * ∫ z, ⟪e j, grad e p x S i a z⟫^2 ∂γ) =
      (if i = j then 1 - 2*((1+S i)/S i) * M e p x S i else 0) +
        ((1+S i)^2 / S i) / S j * K2 e p x S i j := by
  rw [K2_shift, M_shift]
  by_cases he : i = j
  · subst j
    have hg (a : ι) := cov_lp p (centers e x S) (fun b => ⟪e i, x b⟫) (fun b => ⟪e i, x b⟫) a
    simp only [grad_inner, ite_true, mul_self_sqrt hi.le, sq_linear (hg _),
      mul_add, mul_sub, mul_one, mul_left_comm (p.prob _) (2 * ((1+S i)/S i)),
      mul_left_comm (p.prob _) (((1+S i)/S i)^2), sum_add_distrib, sum_sub_distrib,
      ← mul_sum, p.total]
    rw [div_pow, div_div, sq (S i)]
  · simp only [grad_inner, ite_eq_right he, zero_sub, neg_sq, mul_pow, div_pow,
      sq_sqrt hi.le, sq_sqrt hj.le, integral_const_mul,
      mul_left_comm (p.prob _) ((1+S i)^2 / (S i * S j)), ← mul_sum,
      zero_add, div_div]

theorem weighted_grad (ν : κ → ℝ) (hs : ∀ j, 0 < S j) :
    (∑ j, ν j * ∑ a, p.prob a * ∫ z, ⟪e j, grad e p x S i a z⟫^2 ∂γ) =
      ν i * (1 - 2*((1+S i)/S i) * M e p x S i) +
        ((1+S i)^2 / S i) * ∑ j, ν j * S j / (S j)^2 * K2 e p x S i j := by
  classical
  simp only [grad_sq e p x S i _ (hs i) (hs _), mul_add, sum_add_distrib, mul_ite, mul_zero,
    sum_ite_eq, mem_univ, ite_true]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hi := hs i
  have hj := hs j
  field_simp

variable {T : ℝ → κ → ℝ} {ν : κ → ℝ} {u : ℝ}

/-- The exact identity for an individual residual energy. Every partial
derivative is weighted by the log speed of its own noise variance. -/
theorem gradient (hd : ∀ j, HasDerivAt (fun v => T v j) (ν j * T u j) u)
    (hs : ∀ j, 0 < T u j) :
    HasDerivAt (fun v => e_sq e p x (T v) i)
      (ν i * e_sq e p x (T u) i -
        ∑ j, ν j * ∑ a, p.prob a * ∫ z, ⟪e j, grad e p x (T u) i a z⟫^2 ∂γ) u := by
  have hi := hs i
  have hm := M_derivative e p x i hd hs
  have h₁ := ((hd i).mul_const (energy e p x i)).const_add 1
  have h₂ := ((((hd i).const_add 1).pow 2).fun_div (hd i) hi.ne').mul hm
  refine ((h₁.sub h₂).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.pow_apply]
    rw [weighted_grad e p x (T u) i ν hs, e_sq_eq e p x (T u) i hi]
    field_simp
    ring
  · filter_upwards [(hd i).continuousAt.eventually (lt_mem_nhds hi)] with v hv
    exact e_sq_eq e p x (T v) i hv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cov_cont_centers (f g : ι → ℝ) (a : ι) (z : E) :
    Continuous (fun c : ι → E => cov p c f g (c a + z)) := by
  have ha (b : ι) : Continuous (fun c : ι → E => atom p c b (c a + z)) := by
    unfold atom Score.component
    fun_prop
  have hp : Continuous (fun c : ι → E => pdf p c (c a + z)) :=
    continuous_finsetSum _ fun b _ => ha b
  have hq (b : ι) : Continuous (fun c : ι → E => post p c (c a + z) b) :=
    (ha b).div hp fun _ => (pdf_pos _ _ _).ne'
  have he : Continuous (fun c : ι → E => MMSE.estimate p c f (c a + z)) :=
    continuous_finsetSum _ fun b _ => (hq b).mul continuous_const
  exact continuous_finsetSum _ fun b _ =>
    ((hq b).mul (continuous_const.sub he)).mul continuous_const

theorem K2_continuousAt {d : κ → ℝ} (hd : ∀ j, HasDerivAt (fun v => T v j) (d j) u)
    (hs : ∀ j, 0 < T u j) :
    ContinuousAt (fun v => K2 e p x (T v) i j) u := by
  let f := fun b => ⟪e i, x b⟫
  let g := fun b => ⟪e j, x b⟫
  let c := fun v => centers e x (T v)
  have hc : ContinuousAt c u :=
    (centers_derivative e (hasDerivAt_const u x) hd hs).continuousAt
  simp_rw [K2_shift]
  have hI (a : ι) : ContinuousAt (fun v => ∫ z, cov p (c v) f g (c v a + z)^2 ∂γ) u := by
    refine continuousAt_of_dominated
      (F := fun v z => cov p (c v) f g (c v a + z) ^ 2)
      (bound := fun _ => (2 * ‖f‖ * ‖g‖)^2) ?_ ?_ (integrable_const _) ?_
    · exact Filter.Eventually.of_forall fun v => (cov_lp p (c v) f g a).integrable_sq.1
    · refine Filter.Eventually.of_forall fun v => ae_of_all _ fun z => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (cov_bound _ _ _ _ _) _
    · exact ae_of_all _ fun z => ((cov_cont_centers p f g a z).continuousAt.comp hc).pow 2
  exact tendsto_finsetSum univ fun a _ => (hI a).tendsto.const_mul _

section Continuous

variable {V : ℝ → κ → ℝ} {K : Set ℝ}
    (hd : ∀ w ∈ K, ∀ j, HasDerivAt (fun v => T v j) (V w j * T w j) w)
    (hs : ∀ w ∈ K, ∀ j, 0 < T w j)
    (hn : ∀ j, ContinuousOn (fun w => V w j) K)

include hd hs hn in
theorem continuousOn_deriv :
    ContinuousOn (deriv (fun w => e_sq e p x (T w) i)) K := by
  have ht (j : κ) : ContinuousOn (fun w => T w j) K :=
    fun w hw => (hd w hw j).continuousAt.continuousWithinAt
  have hM : ContinuousOn (fun w => M e p x (T w) i) K :=
    fun w hw => (M_derivative e p x i (hd w hw) (hs w hw)).continuousAt.continuousWithinAt
  have he : ContinuousOn (fun w => e_sq e p x (T w) i) K :=
    fun w hw => (gradient e p x i (hd w hw) (hs w hw)).continuousAt.continuousWithinAt
  have hK (j : κ) : ContinuousOn (fun w => K2 e p x (T w) i j) K :=
    fun w hw => (K2_continuousAt e p x i j (hd w hw) (hs w hw)).continuousWithinAt
  have h₁ : ContinuousOn (fun w => ∑ j, V w j * T w j / (T w j)^2 * K2 e p x (T w) i j) K :=
    continuousOn_finsetSum _ fun j _ =>
      (((hn j).mul (ht j)).div ((ht j).pow 2) (fun w hw => pow_ne_zero _ (hs w hw j).ne')).mul
        (hK j)
  have hc := continuousOn_const (s := K) (c := (1 : ℝ))
  have hi := hc.add (ht i)
  have hr := hi.div (ht i) (fun w hw => (hs w hw i).ne')
  have hf := (hi.pow 2).div (ht i) (fun w hw => (hs w hw i).ne')
  have h₂ := (hn i).mul (hc.sub (((continuousOn_const (c := (2 : ℝ))).mul hr).mul hM))
  refine (((hn i).mul he).sub (h₂.add (hf.mul h₁))).congr ?_
  intro w hw
  rw [(gradient e p x i (hd w hw) (hs w hw)).deriv, weighted_grad e p x (T w) i (V w) (hs w hw)]
  rfl

theorem integrableOn_deriv (hK : IsCompact K)
    (hD : ∀ w ∈ K, ∀ j, HasDerivAt (fun v => T v j) (V w j * T w j) w)
    (hS : ∀ w ∈ K, ∀ j, 0 < T w j) (hV : ∀ j, ContinuousOn (fun w => V w j) K) :
    IntegrableOn (deriv (fun w => e_sq e p x (T w) i)) K :=
  (continuousOn_deriv e p x i hD hS hV).integrableOn_compact hK

end Continuous


section Clocks

open Set

variable {A B w : ℝ} (C : κ → Sync.Clock A B)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem s_deriv_clock (c : Sync.Clock A B) (hw : w ∈ Ioo A B) :
    HasDerivAt c.s (c.rate w * (1+c.s w)^2 * c.s w) w := by
  have he := (c.log_s_deriv w hw).exp
  rw [exp_log (c.s_pos w (Ioo_subset_Icc_self hw)), mul_comm] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hw.1 hw.2] with z hz
  exact (exp_log (c.s_pos z (Ioo_subset_Icc_self hz))).symm

theorem gradient_clock (hw : w ∈ Ioo A B) :
    HasDerivAt (fun v => e_sq e p x (fun j => (C j).s v) i)
      ((C i).rate w * (1 + (C i).s w)^2 * e_sq e p x (fun j => (C j).s w) i -
        ∑ j, (C j).rate w * (1 + (C j).s w)^2 *
          ∑ a, p.prob a * ∫ z, ⟪e j, grad e p x (fun k => (C k).s w) i a z⟫^2 ∂γ) w :=
  gradient e p x i (T := fun v j => (C j).s v) (ν := fun j => (C j).rate w * (1 + (C j).s w)^2)
    (fun j => s_deriv_clock (C j) hw) (fun j => (C j).s_pos w (Ioo_subset_Icc_self hw))

theorem integrableOn_deriv_clock {K : Set ℝ} (hK : IsCompact K) (hk : K ⊆ Ioo A B) :
    IntegrableOn (deriv (fun w => e_sq e p x (fun j => (C j).s w) i)) K := by
  have hK' := hk.trans Ioo_subset_Icc_self
  exact integrableOn_deriv e p x i (T := fun v j => (C j).s v)
    (V := fun v j => (C j).rate v * (1 + (C j).s v)^2) hK
    (fun _ hw j => s_deriv_clock (C j) (hk hw))
    (fun v hv j => (C j).s_pos v (hK' hv))
    (fun j => ((C j).rate_cont.mul ((continuousOn_const.add (C j).s_cont).pow 2)).mono hK')

end Clocks

end Six.SyncGradient
