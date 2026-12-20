import Six.OutputErrorDirect
import Mathlib.Probability.Independence.Integration

/-! The prediction error can correlate with the original interfering
noise. Only the independent innovation may be discarded in the cross
term. This gives the two different moment bounds for the A block. -/

noncomputable section
namespace Six.OutputSecond

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X R Z G : Ω → Space n} {a g : ℝ}

def receivedA (X R Z : Ω → Space n) (a : ℝ) (ω : Ω) :=
  X ω + a • (R ω + Z ω)

def risk (μ : Measure Ω) (R Z G : Ω → Space n) :=
  (∫ ω, ‖R ω‖^2 ∂μ) + (∫ ω, ‖Z ω - G ω‖^2 ∂μ)

private theorem add_noise (x r z u : Space n) (a : ℝ) :
    ‖x + a • (r+z)‖^2 ≤
      ‖x‖^2 + 2*a*⟪x,r+z⟫ +
        a^2*(2*‖r‖^2 + ‖z‖^2 + 2*‖z-u‖^2 + 2*⟪r,u⟫) := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    ← mul_assoc]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have h := sq_nonneg ‖r - (z-u)‖
  rw [norm_sub_sq_real,inner_sub_right] at h
  rw [norm_add_sq_real]
  linarith only [h,sq_nonneg ‖z-u‖]

private theorem diff_noise (x r z u : Space n) (a : ℝ) :
    ‖(x + a • u) - (x + a • (r + z))‖^2 ≤ a^2*(2*‖r‖^2 + 2*‖z-u‖^2) := by
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_sub_rev, add_sub_assoc]
  have h := sq_nonneg ‖r - (z-u)‖
  rw [norm_sub_sq_real] at h
  rw [norm_add_sq_real]
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) (sq_nonneg _)

theorem direct_moments (ha : a^2 = g)
    (hx : MemLp X 2 μ) (hr : MemLp R 2 μ)
    (hz : MeasurePreserving Z μ (stdGaussian (Space n)))
    (hu : MeasurePreserving G μ (stdGaussian (Space n)))
    (h₀ : (∫ ω, X ω ∂μ) = 0)
    (hi : IndepFun X (fun ω => R ω + Z ω) μ)
    (hj : IndepFun R G μ) :
    (∫ ω, ‖receivedA X R Z a ω‖^2 ∂μ) ≤
      (∫ ω, ‖X ω‖^2 ∂μ) + n*g + 2*g*risk μ R Z G ∧
    Integrable (fun ω => ‖X ω + a • G ω - receivedA X R Z a ω‖^2) μ ∧
    (∫ ω, ‖X ω + a • G ω - receivedA X R Z a ω‖^2 ∂μ) ≤ 2*g*risk μ R Z G := by
  have hn : MemLp id 2 (stdGaussian (Space n)) := IsGaussian.memLp_two_id
  have hz' : MemLp Z 2 μ := hn.comp_measurePreserving hz
  have hu' : MemLp G 2 μ := hn.comp_measurePreserving hu
  have hZ : (∫ ω, ‖Z ω‖^2 ∂μ) = n := by
    have h := hz.hasLaw.integral_comp (f := fun z => ‖z‖^2) (by fun_prop)
    rw [MarkFisher.second] at h
    simpa only [Space,finrank_euclideanSpace_fin,Function.comp_apply] using h
  have hG : (∫ ω, G ω ∂μ) = 0 := by
    simpa only [Function.comp_apply,id_eq,integral_id_stdGaussian] using hu.hasLaw.integral_comp
      (f := id) (by fun_prop)
  have hc := hi.integrable_bilin (hx.integrable (by norm_num))
    ((hr.add hz').integrable (by norm_num)) (innerSL ℝ)
  have hc' := hj.integrable_bilin (hr.integrable (by norm_num))
    (hu'.integrable (by norm_num)) (innerSL ℝ)
  have hxc : (∫ ω, innerSL ℝ (X ω) (R ω + Z ω) ∂μ) = 0 := by
    have h := hi.integral_bilin (hx.integrable (by norm_num))
      ((hr.add hz').integrable (by norm_num)) (innerSL ℝ)
    simpa only [h₀,map_zero,zero_apply] using h
  have hrc : (∫ ω, innerSL ℝ (R ω) (G ω) ∂μ) = 0 := by
    have h := hj.integral_bilin (hr.integrable (by norm_num))
      (hu'.integrable (by norm_num)) (innerSL ℝ)
    simpa only [hG,map_zero] using h
  have ha' : MemLp (receivedA X R Z a) 2 μ := hx.add ((hr.add hz').const_smul a)
  have hd : Integrable (fun ω => ‖X ω + a • G ω - receivedA X R Z a ω‖^2) μ :=
    ((hx.add (hu'.const_smul a)).sub ha').norm.integrable_sq
  have he : Integrable (fun ω => ‖Z ω-G ω‖^2) μ := (hz'.sub hu').norm.integrable_sq
  have hm := (hx.norm.integrable_sq).fun_add (hc.const_mul (2*a))
  have hb := (hr.norm.integrable_sq.const_mul 2).fun_add hz'.norm.integrable_sq
  have hs := (hb.fun_add (he.const_mul 2)).fun_add (hc'.const_mul 2)
  refine ⟨?_,hd,?_⟩
  · refine (integral_mono ha'.norm.integrable_sq (hm.fun_add (hs.const_mul (a^2)))
      (fun ω => add_noise (X ω) (R ω) (Z ω) (G ω) a)).trans_eq ?_
    rw [integral_add hm (hs.const_mul _),integral_add hx.norm.integrable_sq (hc.const_mul _),
      integral_const_mul, integral_const_mul, integral_add (hb.fun_add (he.const_mul 2)) (hc'.const_mul _),
      integral_add hb (he.const_mul _), integral_add (hr.norm.integrable_sq.const_mul _) hz'.norm.integrable_sq,
      integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [hxc,hrc,hZ,risk,ha]
    ring
  · refine (integral_mono hd (((hr.norm.integrable_sq.const_mul 2).fun_add
      (he.const_mul 2)).const_mul (a^2)) (fun ω => diff_noise (X ω) (R ω) (Z ω) (G ω) a)).trans_eq ?_
    rw [integral_const_mul,integral_add (hr.norm.integrable_sq.const_mul _) (he.const_mul _),
      integral_const_mul,integral_const_mul,ha,risk]
    ring

end Six.OutputSecond
