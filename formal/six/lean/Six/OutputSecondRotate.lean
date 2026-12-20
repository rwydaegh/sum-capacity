import Six.OutputSecondMoment
import Six.OutputErrorBlock

/-! Prediction at the zero-amplitude endpoint. The two independent
noise terms contribute their exact second moments, including the
trace correction on the paired axes. -/

noncomputable section
namespace Six.OutputSecond
open Letters Letters.Channel MeasureTheory ProbabilityTheory InformationTheory Real
  FineRotation Frames OutputError
open scoped ENNReal RealInnerProductSpace

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {X Y R : Ω → Space m}

private theorem add_energy (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (hi : IndepFun X Y μ) (hm : (∫ z, X z ∂μ) = 0) :
    (∫ z, ‖X z + Y z‖^2 ∂μ) = (∫ z, ‖X z‖^2 ∂μ) + (∫ z, ‖Y z‖^2 ∂μ) := by
  have hc := hi.integrable_bilin (hx.integrable (by norm_num))
    (hy.integrable (by norm_num)) (innerSL ℝ)
  have he : (∫ z, innerSL ℝ (X z) (Y z) ∂μ) = 0 := by
    have h := hi.integral_bilin (hx.integrable (by norm_num))
      (hy.integrable (by norm_num)) (innerSL ℝ)
    simpa only [hm,map_zero,zero_apply] using h
  simp_rw [norm_add_sq_real]
  erw [integral_add (hx.norm.integrable_sq.fun_add (hc.const_mul 2)) hy.norm.integrable_sq,
    integral_add hx.norm.integrable_sq (hc.const_mul 2),integral_const_mul,he]
  ring

variable {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ (Space m))

omit [IsProbabilityMeasure μ] in
private theorem diag_moment (a : ι → ℝ)
    (hx : MeasurePreserving X μ (stdGaussian (Space m))) :
    (∫ z, ‖diag e a (X z)‖^2 ∂μ) = ∑ i, (a i)^2 := by
  have he := hx.hasLaw.integral_comp (f := fun z => ‖diag e a z‖^2) (by fun_prop)
  refine he.trans ?_
  simp_rw [← e.sum_sq_inner_right,diag_inner,mul_pow]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [integral_const_mul,HeatBlocks.noise_second e i,mul_one]
  · exact fun i _ => (HeatBlocks.noise_lp e i).integrable_sq.const_mul _

omit [IsProbabilityMeasure μ] in
private theorem diag_zero (a : ι → ℝ)
    (hx : MeasurePreserving X μ (stdGaussian (Space m))) :
    (∫ z, diag e a (X z) ∂μ) = 0 := by
  have he := hx.hasLaw.integral_comp (f := diag e a) (by fun_prop)
  refine he.trans ?_
  have hi : Integrable (fun z : Space m => z) (stdGaussian (Space m)) := IsGaussian.integrable_id
  rw [(diag e a).integral_comp_comm hi, integral_id_stdGaussian,map_zero]

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (f : OrthonormalBasis (active d w j) ℝ (Space m))

local notation "c" => cosine d w j
local notation "s" => sine d w j

include f in
private theorem trig :
    ∑ i, (c i)^2 = (m : ℝ) - B d w := by
  have hs : (Fintype.card (active d w j) : ℝ) = m := by
    have he := Module.finrank_eq_card_basis f.toBasis
    simp only [Space,finrank_euclideanSpace_fin] at he
    exact_mod_cast he.symm
  rw [← sine_sum d w j,← hs,eq_sub_iff_add_eq,← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : active d w j, (1:ℝ) :=
      Finset.sum_congr rfl fun i _ =>
        (add_comm _ _).trans (show (s i)^2 + (c i)^2 = 1 from (s_c _).2.2)
    _ = _ := by simp

omit [IsProbabilityMeasure μ] in
private theorem diag_contract (hr : MemLp R 2 μ) :
    (∫ z, ‖diag f s (R z)‖^2 ∂μ) ≤ ∫ z, ‖R z‖^2 ∂μ := by
  apply integral_mono (hr.continuousLinearMap_comp (diag f s)).norm.integrable_sq
    hr.norm.integrable_sq
  intro z
  simp only [← f.sum_sq_inner_right,diag_inner,mul_pow]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_of_le_one_left (sq_nonneg _)
  have h : (s i)^2 + (c i)^2 = 1 := (s_c _).2.2
  linarith only [h,sq_nonneg (c i)]

theorem rotated_given {t ε : ℝ} (ht : 0 ≤ t)
    (hx : MeasurePreserving X μ (stdGaussian (Space m)))
    (hy' : MemLp Y 2 μ) (hr : MemLp R 2 μ)
    (hy₀ : (∫ z, diag f s (Y z) ∂μ) = 0)
    (hy₁ : (∫ z, ‖diag f s (Y z)‖^2 ∂μ) ≤ B d w)
    (hi : IndepFun X (fun z => R z + Y z) μ) (hj : IndepFun Y R μ)
    (he : (∫ z, ‖R z‖^2 ∂μ) ≤ ε) :
    (∫ z, ‖diag f c (√t • X z) + diag f s (R z + Y z)‖^2 ∂μ) ≤
      m*t + (1-t)*B d w + ε := by
  have hx' : MemLp X 2 μ := IsGaussian.memLp_two_id.comp_measurePreserving hx
  have ha := hx'.continuousLinearMap_comp (diag f c)
  have hb := (hr.add hy').continuousLinearMap_comp (diag f s)
  have hu := hy'.continuousLinearMap_comp (diag f s)
  have hv := hr.continuousLinearMap_comp (diag f s)
  have hz : (∫ z, √t • diag f c (X z) ∂μ) = 0 := by
    rw [integral_smul,diag_zero f _ hx,smul_zero]
  have h₁ := add_energy (ha.const_smul (√t)) hb
    (hi.comp ((diag f c).measurable.const_smul (√t)) (diag f s).measurable) hz
  have h₂ := add_energy hu hv (hj.comp (diag f s).measurable (diag f s).measurable)
    hy₀
  have h₃ : (∫ z, ‖diag f s (R z + Y z)‖^2 ∂μ) ≤ B d w + ε := by
    change (∫ z, ‖diag f s (Y z) + diag f s (R z)‖^2 ∂μ) =
      (∫ z, ‖diag f s (Y z)‖^2 ∂μ) + (∫ z, ‖diag f s (R z)‖^2 ∂μ) at h₂
    simp_rw [map_add,add_comm (diag f s (R _))]
    rw [h₂]
    exact add_le_add hy₁ ((diag_contract d w j f hr).trans he)
  change (∫ z, ‖√t • diag f c (X z) + diag f s (R z + Y z)‖^2 ∂μ) =
    (∫ z, ‖√t • diag f c (X z)‖^2 ∂μ) + (∫ z, ‖diag f s (R z + Y z)‖^2 ∂μ) at h₁
  simp_rw [map_smul]
  rw [h₁]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt ht,integral_const_mul]
  rw [diag_moment f _ hx,trig d w j f]
  linarith only [h₃]

theorem rotated_moment {t ε : ℝ} (ht : 0 ≤ t)
    (hx : MeasurePreserving X μ (stdGaussian (Space m)))
    (hy : MeasurePreserving Y μ (stdGaussian (Space m))) (hr : MemLp R 2 μ)
    (hi : IndepFun X (fun z => R z + Y z) μ) (hj : IndepFun Y R μ)
    (he : (∫ z, ‖R z‖^2 ∂μ) ≤ ε) :
    (∫ z, ‖diag f c (√t • X z) + diag f s (R z + Y z)‖^2 ∂μ) ≤
      m*t + (1-t)*B d w + ε := by
  exact rotated_given d w j f ht hx (IsGaussian.memLp_two_id.comp_measurePreserving hy) hr
    (diag_zero f _ hy) (by rw [diag_moment f _ hy,sine_sum]) hi hj he

end Six.OutputSecond
