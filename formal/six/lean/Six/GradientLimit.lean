import Six.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue

/-! The first variation of the squared cost under a small Gaussian
rotation. Only differentiability and a uniform bound on the gradient
are used. -/

noncomputable section

namespace Six.GradientLimit

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {G : E → E} {C : ℝ}

private theorem pointwise (hf : ∀ x, HasGradientAt f (G x) x) (x z : E) :
    Tendsto (fun t : ℝ => (f (√(1-t^2) • x + t • z) - f x)^2 / t^2)
      (𝓝[>] 0) (𝓝 (⟪G x, z⟫^2)) := by
  let path := fun t : ℝ => √(1-t^2) • x + t • z
  have he : path 0 = x := by simp [path]
  have hs : HasDerivAt (fun t : ℝ => √(1-t^2)) 0 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).const_sub 1).sqrt (by norm_num)
  have hd : HasDerivAt path z 0 := by
    simpa only [zero_smul, one_smul, zero_add, path] using (hs.smul_const x).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const z)
  have h : HasDerivAt (f ∘ path) ⟪G x, z⟫ 0 := by
    have hg := (hf (path 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
    rw [he] at hg
    exact hg
  have ht := h.tendsto_slope_zero_right.pow 2
  simpa only [Function.comp_apply, zero_add, he, smul_eq_mul, ← div_eq_inv_mul, div_pow]
    using ht

omit [FiniteDimensional ℝ E] in
private theorem path_bound (x z : E) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ‖√(1-t^2) • x + t • z - x‖ ≤ t*(‖x‖+‖z‖) := by
  have he : |√(1-t^2)-1| ≤ t := by
    have hu := sq_sqrt (show 0 ≤ 1-t^2 by nlinarith)
    have hl := sqrt_nonneg (1-t^2)
    rw [abs_le]
    constructor <;> nlinarith
  rw [show √(1-t^2) • x + t • z - x = (√(1-t^2)-1) • x + t • z by
    rw [sub_smul, one_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right he (norm_nonneg _)) le_rfl

private theorem lip (hf : ∀ x, HasGradientAt f (G x) x) (hb : ∀ x, ‖G x‖ ≤ C)
    (x y : E) : ‖f y - f x‖ ≤ C * ‖y-x‖ := by
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => (hf z).hasFDerivAt.differentiableAt) ?_ (Set.mem_univ _) (Set.mem_univ _)
  intro z _
  rw [(hf z).hasFDerivAt.fderiv]
  simpa using hb z

private theorem dominate (hf : ∀ x, HasGradientAt f (G x) x) (hb : ∀ x, ‖G x‖ ≤ C)
    (x z : E) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ‖(f (√(1-t^2) • x + t • z) - f x)^2 / t^2‖ ≤ C^2 * (‖x‖+‖z‖)^2 := by
  have hc := (norm_nonneg _).trans (hb x)
  have he := (lip hf hb x _).trans (mul_le_mul_of_nonneg_left (path_bound x z ht ht') hc)
  have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [Real.norm_eq_abs, sq_abs] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  exact hs.trans_eq (by ring)

variable [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "γ₂" => Measure.prod (stdGaussian E) (stdGaussian E)

private theorem majorant (C : ℝ) :
    Integrable (fun p : E × E => C^2 * (‖p.1‖+‖p.2‖)^2) (γ₂) := by
  have hi : MemLp (fun z : E => z) 2 γ := IsGaussian.memLp_two_id
  have h₁ : MemLp (fun p : E × E => ‖p.1‖) 2 (γ₂) :=
    hi.norm.comp_measurePreserving measurePreserving_fst
  have h₂ : MemLp (fun p : E × E => ‖p.2‖) 2 (γ₂) :=
    hi.norm.comp_measurePreserving measurePreserving_snd
  exact (h₁.add h₂).integrable_sq.const_mul _

private theorem noise_sq (v : E) : (∫ z, ⟪v, z⟫^2 ∂γ) = ‖v‖^2 := by
  have h := variance_dual_stdGaussian (innerSL ℝ v)
  rw [variance_eq_integral (innerSL ℝ v).continuous.aemeasurable,
    integral_strongDual_stdGaussian, innerSL_apply_norm] at h
  simpa only [sub_zero, innerSL_apply_apply] using h

private theorem energy (hG : Measurable G) (hb : ∀ x, ‖G x‖ ≤ C) :
    (∫ p : E × E, ⟪G p.1, p.2⟫^2 ∂γ₂) = ∫ x, ‖G x‖^2 ∂γ := by
  have hi : Integrable (fun p : E × E => ⟪G p.1, p.2⟫^2) (γ₂) := by
    refine (majorant C).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
    have hc := (norm_nonneg _).trans (hb p.1)
    have h := (abs_real_inner_le_norm (G p.1) p.2).trans
      (mul_le_mul (hb _) (le_add_of_nonneg_left (norm_nonneg p.1)) (norm_nonneg _) hc)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun x => noise_sq (G x))

/-- The rotation with fresh noise amplitude t has squared displacement
cost t² times the mean squared gradient to first order in t². -/
theorem cost (hf : ∀ x, HasGradientAt f (G x) x) (hG : Measurable G) (hb : ∀ x, ‖G x‖ ≤ C) :
    Tendsto (fun t : ℝ => (∫ p : E × E,
      (f (√(1-t^2) • p.1 + t • p.2) - f p.1)^2 ∂γ₂) / t^2)
      (𝓝[>] 0) (𝓝 (∫ x, ‖G x‖^2 ∂γ)) := by
  let F := fun (t : ℝ) (p : E × E) =>
    (f (√(1-t^2) • p.1 + t • p.2) - f p.1)^2 / t^2
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (hf x).hasFDerivAt.continuousAt
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, AEStronglyMeasurable (F t) γ₂ :=
    Eventually.of_forall fun t => (show Measurable (F t) by unfold F; fun_prop).aestronglyMeasurable
  have hd : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ p ∂γ₂, ‖F t p‖ ≤ C^2 * (‖p.1‖+‖p.2‖)^2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact ae_of_all _ fun p => dominate hf hb p.1 p.2 ht.1 ht.2
  have h := tendsto_integral_filter_of_dominated_convergence
    (f := fun p : E × E => ⟪G p.1, p.2⟫^2) _ hm hd (majorant C)
    (ae_of_all _ fun p => pointwise hf p.1 p.2)
  rw [energy hG hb] at h
  simpa only [F, integral_div] using h

end Six.GradientLimit
