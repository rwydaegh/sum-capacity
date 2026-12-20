import Six.Basic
import Letters.MehlerResidual

/-!
# A finite difference estimate for the Gaussian gradient

Remove the linear projection before applying the quadratic correlation
bound. The linear part has correlation r, and the remaining part has
correlation at most r squared.
-/

noncomputable section
namespace Six.Gradient

open Letters MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f g : E → ℝ} {r : ℝ}

local notation "γ" => stdGaussian E
local notation "γ₂" => Measure.prod (stdGaussian E) (stdGaussian E)

/-- The vector of first Gaussian moments. -/
def linear (f : E → ℝ) := ∫ x, f x • x ∂γ

private theorem lin_mem (a : E) : MemLp (fun x => ⟪a,x⟫) 2 γ :=
  IsGaussian.memLp_two_id.const_inner a

private theorem lin_mean (a : E) : (∫ x, ⟪a,x⟫ ∂γ) = 0 := by
  have hi : Integrable (fun x : E => x) γ := IsGaussian.integrable_id
  rw [integral_inner hi, integral_id_stdGaussian, inner_zero_right]

theorem linear_inner (hf : MemLp f 2 γ) (a : E) :
    (∫ x, f x * ⟪a,x⟫ ∂γ) = ⟪a,linear f⟫ := by
  have hi : Integrable (fun x => f x • x) γ :=
    memLp_one_iff_integrable.mp (hf.smul IsGaussian.memLp_two_id)
  rw [linear, ← integral_inner hi]
  simp only [real_inner_smul_right]

theorem lin_lin (a b : E) :
    (∫ x, ⟪a,x⟫ * ⟪b,x⟫ ∂γ) = ⟪a,b⟫ := by
  have h := congrArg (fun M : E →L[ℝ] E →L[ℝ] ℝ => M a b)
    (covarianceBilin_stdGaussian (E := E))
  change covarianceBilin γ a b = innerSL ℝ a b at h
  rw [covarianceBilin_apply IsGaussian.memLp_two_id, innerSL_apply_apply] at h
  simpa only [id_eq, integral_id_stdGaussian, sub_zero] using h

private theorem square_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ x, (X x - Y x) ^ 2 ∂μ) =
      (∫ x, X x ^ 2 ∂μ) - 2 * (∫ x, X x * Y x ∂μ) + (∫ x, Y x ^ 2 ∂μ) := by
  have hm : Integrable (fun x => 2 * (X x * Y x)) μ := (hX.integrable_mul hY).const_mul 2
  have hs : Integrable (fun x => X x ^ 2 - 2 * (X x * Y x)) μ := hX.integrable_sq.sub hm
  simp_rw [sub_sq, mul_assoc]
  rw [integral_add hs hY.integrable_sq, integral_sub hX.integrable_sq hm, integral_const_mul]

private def corr (r : ℝ) (f g : E → ℝ) :=
  ∫ p : E × E, f p.1 * g (r • p.1 + √(1 - r ^ 2) • p.2) ∂γ₂

private theorem corr_swap (hf : MemLp f 2 γ) (hg : MemLp g 2 γ)
    (hr : 0 < r) (hr' : r < 1) : corr r f g = corr r g f := by
  have hp {a b : E → ℝ} (ha : MemLp a 2 γ) (hb : MemLp b 2 γ) :
      AEStronglyMeasurable (fun p : E × E => a p.1 * b p.2) γ₂ :=
    (ha.comp_fst γ).aestronglyMeasurable.mul (hb.comp_snd γ).aestronglyMeasurable
  rw [corr, corr, Mehler.integral_eq_ae hr hr' (hp hf hg),
    Mehler.integral_eq_ae hr hr' (hp hg hf), ← integral_prod_swap]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Mehler.K_symm, mul_comm (g p.1)]

private theorem corr_sub (hf : MemLp f 2 γ) (hg : MemLp g 2 γ) (a : E)
    (hr : 0 < r) (hr' : r < 1) :
    corr r f (fun x => g x - ⟪a,x⟫) =
      corr r f g - r * ∫ x, f x * ⟪a,x⟫ ∂γ := by
  have hi {k : E → ℝ} (hk : MemLp k 2 γ) :
      Integrable (fun p : E × E => f p.1 * k (r • p.1 + √(1-r^2) • p.2)) γ₂ :=
    (hf.comp_fst γ).integrable_mul (hk.comp_measurePreserving (Chaos.mix_stdGaussian hr hr'))
  unfold corr
  simp_rw [mul_sub]
  rw [integral_sub (hi hg) (hi (lin_mem a)), integral_prod _ (hi (lin_mem a)),
    ← integral_const_mul r]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hj := (lin_mem a).integrable (by simp)
  simp only [inner_add_right, real_inner_smul_right, integral_const_mul]
  rw [integral_add (integrable_const _) (hj.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, lin_mean]
  ring

/-- Linear and higher degree contributions to the finite correlation. -/
theorem corr_upper (hf : MemLp f 2 γ) (h0 : (∫ x, f x ∂γ) = 0)
    (hr : 0 < r) (hr' : r < 1) :
    (∫ p : E × E, f p.1 * f (r • p.1 + √(1-r^2) • p.2) ∂γ₂) ≤
      r * ‖linear f‖ ^ 2 + r ^ 2 * ((∫ x, f x ^ 2 ∂γ) - ‖linear f‖ ^ 2) := by
  let a := linear f
  let g := fun x => f x - ⟪a,x⟫
  have hg : MemLp g 2 γ := hf.sub (lin_mem a)
  have hz : (∫ x, g x ∂γ) = 0 := by
    unfold g
    rw [integral_sub (hf.integrable (by simp))
      ((lin_mem a).integrable (by simp)), h0, lin_mean, sub_zero]
  have ho (y : E) : (∫ x, g x * ⟪y,x⟫ ∂γ) = 0 := by
    unfold g
    simp_rw [sub_mul]
    erw [integral_sub (hf.integrable_mul (lin_mem y)) ((lin_mem a).integrable_mul (lin_mem y)),
      linear_inner hf, lin_lin, real_inner_comm]
    exact sub_self _
  have he : (∫ x, g x ^ 2 ∂γ) = (∫ x, f x ^ 2 ∂γ) - ‖a‖ ^ 2 := by
    unfold g
    rw [square_sub hf (lin_mem a), linear_inner hf, show linear f = a from rfl,
      real_inner_self_eq_norm_sq]
    have ha := lin_lin a a
    rw [real_inner_self_eq_norm_sq] at ha
    simp_rw [← sq] at ha
    rw [ha]
    ring
  have hc : corr r g g = corr r f f - r * ‖a‖ ^ 2 := by
    rw [corr_sub hg hf a hr hr', ho, mul_zero, sub_zero, corr_swap hg hf hr hr',
      corr_sub hf hf a hr hr', linear_inner hf, show linear f = a from rfl,
      real_inner_self_eq_norm_sq]
  have horth (y : E) : (∫ x, g x * ⟪x,y⟫ ∂γ) = 0 := by
    simp_rw [real_inner_comm y]
    exact ho y
  have h := (le_abs_self (corr r g g)).trans (Mehler.contraction hg hg hz horth hr hr')
  rw [hc, mul_assoc, ← sq, sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)), he] at h
  change corr r f f ≤ r * ‖a‖ ^ 2 + r ^ 2 * ((∫ x, f x ^ 2 ∂γ) - ‖a‖ ^ 2)
  linarith only [h]

/-- The lower bound already holds at every nonzero step shorter than one.
The coefficient of the linear energy follows from (1-r)² being nonnegative. -/
theorem step (hf : MemLp f 2 γ) (h0 : (∫ x, f x ∂γ) = 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    2 * (∫ x, f x ^ 2 ∂γ) - ‖linear f‖ ^ 2 ≤
      (∫ p : E × E, (f (√(1-t^2) • p.1 + t • p.2) - f p.1) ^ 2 ∂γ₂) / t ^ 2 := by
  let r := √(1-t^2)
  have ha : 0 < 1 - t ^ 2 := by nlinarith
  have hr : 0 < r := sqrt_pos.mpr ha
  have hr2 : r ^ 2 = 1 - t ^ 2 := sq_sqrt ha.le
  have hr' : r < 1 := by nlinarith
  have ht2 : t ^ 2 = 1 - r ^ 2 := by linarith
  let Y := fun p : E × E => r • p.1 + t • p.2
  have hy : MeasurePreserving Y γ₂ γ := Chaos.mix r t (by linarith)
  have hb : (∫ p : E × E, f (Y p) ^ 2 ∂γ₂) = ∫ x, f x ^ 2 ∂γ :=
    hy.hasLaw.integral_comp hf.integrable_sq.aestronglyMeasurable
  have hx : (∫ p : E × E, f p.1 ^ 2 ∂γ₂) = ∫ x, f x ^ 2 ∂γ :=
    measurePreserving_fst.hasLaw.integral_comp hf.integrable_sq.aestronglyMeasurable
  have hc := corr_upper hf h0 hr hr'
  rw [← ht2, sqrt_sq ht.le] at hc
  change (∫ p : E × E, f p.1 * f (Y p) ∂γ₂) ≤ _ at hc
  have hy' : MemLp (fun p => f (Y p)) 2 γ₂ := hf.comp_measurePreserving hy
  have hx' : MemLp (fun p : E × E => f p.1) 2 γ₂ := hf.comp_fst γ
  apply (le_div_iff₀ (by positivity : 0 < t ^ 2)).mpr
  change _ ≤ ∫ p : E × E, (f (Y p) - f p.1) ^ 2 ∂γ₂
  simp_rw [sub_sq_comm (f (Y _)) _]
  rw [square_sub hx' hy', hx, hb, ht2]
  linarith only [hc, mul_nonneg (sq_nonneg (1-r)) (sq_nonneg ‖linear f‖)]

end Six.Gradient
