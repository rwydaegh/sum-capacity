import Six.EntranceRealMixture
import Six.HeatScore

/-! The density and negative score of a Gaussian mixture with an arbitrary
measurable index. We retain that index in the joint density calculation. -/

noncomputable section
namespace Six.EntranceReal.Mixture

open Letters MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

theorem density_measurable (P : Measure E) [SFinite P] : Measurable (density P) := by
  have hh : Measurable (fun z : E × E => kernel z.1 z.2) := by unfold kernel; fun_prop
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem score_measurable (P : Measure E) [SFinite P] : Measurable (score P) := by
  have hh : Measurable (fun z : E × E => first z.1 z.2) := by unfold first kernel; fun_prop
  exact (density_measurable P).inv.smul
    (hh.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → E) (hX : Measurable X)

local notation "γ" => stdGaussian E
local notation "C" => (GaussianList.mass E 1)⁻¹

def joint (z : Ω × E) := GaussianList.pdf 1 (z.2 - X z.1)

include hX in
theorem joint_measurable : Measurable (joint X) :=
  (GaussianList.continuous_pdf 1).measurable.comp
    (measurable_snd.sub (hX.comp measurable_fst))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] in
theorem joint_pos (z : Ω × E) : 0 < joint X z := GaussianList.pdf_pos one_pos _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] in
theorem joint_eq (w : Ω) (y : E) : joint X (w,y) = C * kernel y (X w) := by
  simp only [joint,GaussianList.pdf,kernel,mul_one,div_eq_inv_mul]

omit [MeasurableSpace Ω] in
private theorem translated (w : Ω) (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (X w+z) ∂γ) = ∫⁻ y, ENNReal.ofReal (joint X (w,y)) * f y := by
  have hw : Measurable (fun z => f (X w+z)) := hf.comp (measurable_const.add measurable_id)
  rw [← GaussianList.gaussian_one,GaussianList.gaussian,Empirical.output,
    lintegral_withDensity_eq_lintegral_mul _ (GaussianList.continuous_pdf 1).measurable.ennreal_ofReal hw,
    ← lintegral_add_left_eq_self (fun y => ENNReal.ofReal (joint X (w,y)) * f y) (X w)]
  simp only [Pi.mul_apply,joint,add_sub_cancel_left]

omit [IsProbabilityMeasure μ] in
set_option maxHeartbeats 550000 in
include hX in
theorem joint_law :
    HasLaw (fun w : Ω × E => (w.1,X w.1+w.2))
      ((μ.prod volume).withDensity (fun z => ENNReal.ofReal (joint X z))) (μ.prod γ) := by
  have hm : Measurable (fun w : Ω × E => (w.1,X w.1+w.2)) :=
    measurable_fst.prodMk ((hX.comp measurable_fst).add measurable_snd)
  refine ⟨hm.aemeasurable, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have ht : Measurable (fun z : Ω × E => f (z.1,X z.1+z.2)) := hf.comp hm
  have hj : Measurable (fun z => ENNReal.ofReal (joint X z) * f z) :=
    (joint_measurable X hX).ennreal_ofReal.mul hf
  rw [lintegral_map hf hm,lintegral_withDensity_eq_lintegral_mul _
    (joint_measurable X hX).ennreal_ofReal hf,lintegral_prod _ ht.aemeasurable]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ hj.aemeasurable]
  exact lintegral_congr fun w => translated X w (fun z => f (w,z)) (hf.comp measurable_prodMk_left)

include hX in
theorem joint_int (y : E) : Integrable (fun w => joint X (w,y)) μ := by
  let := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
  simp_rw [joint_eq]
  exact ((kernel_int (μ.map X) y).comp_measurable hX).const_mul _

omit [IsProbabilityMeasure μ] in
include hX in
theorem marginal (y : E) : (∫ w, joint X (w,y) ∂μ) = C * density (μ.map X) y := by
  simp_rw [joint_eq]
  rw [integral_const_mul,density,integral_map hX.aemeasurable (by unfold kernel; fun_prop)]

include hX in
theorem mixture_law :
    HasLaw (fun w : Ω × E => X w.1 + w.2)
      (volume.withDensity (fun y => ENNReal.ofReal (C * density (μ.map X) y))) (μ.prod γ) := by
  let := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
  have hj := (joint_measurable X hX).ennreal_ofReal
  have hd := (measurable_const.mul (density_measurable (μ.map X)) :
    Measurable (fun y => C * density (μ.map X) y)).ennreal_ofReal
  refine ⟨((hX.comp measurable_fst).add measurable_snd).aemeasurable, ?_⟩
  change Measure.map (Prod.snd ∘ (fun w : Ω × E => (w.1,X w.1+w.2))) _ = _
  erw [← Measure.map_map measurable_snd (measurable_fst.prodMk ((hX.comp measurable_fst).add measurable_snd)),
    (joint_law μ X hX).map_eq]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  erw [lintegral_map hf measurable_snd,lintegral_withDensity_eq_lintegral_mul _ hj
    (hf.comp measurable_snd),lintegral_prod_symm _ (hj.mul (hf.comp measurable_snd)).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hd hf]
  simp only [Function.comp_apply, Pi.mul_apply]
  refine lintegral_congr fun y => ?_
  erw [← marginal μ X hX y,ofReal_integral_eq_lintegral_ofReal (joint_int μ X hX y)
    (ae_of_all _ fun w => (joint_pos X (w,y)).le),lintegral_mul_const _
      (hj.comp measurable_prodMk_right)]
  rfl

end Six.EntranceReal.Mixture

/-! Regression for an arbitrary measurable mixture of translated
Gaussians. The score is a conditional mean of the standard noise,
so its second moment is finite even if the input has no moments. -/

noncomputable section
namespace Six.EntranceReal.Mixture

open Letters MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → E) (hX : Measurable X)

local notation "γ" => stdGaussian E
local notation "C" => (GaussianList.mass E 1)⁻¹
local notation "P" => μ.map X

omit [IsProbabilityMeasure μ] [BorelSpace E] in
private theorem observe {W : Type} [MeasurableSpace W] {Y : Ω × E → W}
    {ν : Measure W} {f : W → ℝ} (hf : Measurable f) (hn : ∀ y, 0 < f y)
    (h : HasLaw Y (ν.withDensity (fun y => ENNReal.ofReal (f y))) (μ.prod γ))
    (g : W → ℝ) (hg : Measurable g) :
    (Integrable (fun w => g (Y w)) (μ.prod γ) ↔ Integrable (fun y => f y * g y) ν) ∧
    (∫ w, g (Y w) ∂μ.prod γ) = ∫ y, f y * g y ∂ν := by
  have ha : Integrable (fun w => g (Y w)) (μ.prod γ) ↔
      Integrable g (ν.withDensity (fun y => ENNReal.ofReal (f y))) := by
    rw [← h.map_eq, integrable_map_measure hg.aestronglyMeasurable h.aemeasurable]
    rfl
  have hb : (∫ w, g (Y w) ∂μ.prod γ) =
      ∫ y, g y ∂ν.withDensity (fun y => ENNReal.ofReal (f y)) :=
    h.integral_comp hg.aestronglyMeasurable
  have ht : ∀ᵐ y ∂ν, ENNReal.ofReal (f y) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [ha,hb,integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal ht,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal ht]
  simp only [ENNReal.toReal_ofReal (hn _).le,smul_eq_mul,iff_self,and_self]

include hX in
private theorem average (y v : E) :
    Integrable (fun w => joint X (w,y) * ⟪y-X w,v⟫) μ ∧
    (∫ w, joint X (w,y)*⟪y-X w,v⟫ ∂μ) = C * density P y * ⟪score P y,v⟫ := by
  let := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
  have he (w : Ω) : joint X (w,y) * ⟪y-X w,v⟫ = C * ⟪v,first y (X w)⟫ := by
    rw [joint_eq,first,real_inner_smul_right,real_inner_comm v (y-X w),mul_assoc]
  simp_rw [he]
  have hi : Integrable (fun w => ⟪v,first y (X w)⟫) μ :=
    ((first_int P y).comp_measurable hX).const_inner v
  refine ⟨hi.const_mul _,?_⟩
  have hm : Measurable (first y) := by unfold first kernel; fun_prop
  have hfirst : Integrable (fun w => first y (X w)) μ := (first_int P y).comp_measurable hX
  rw [integral_const_mul,integral_inner hfirst v,
    score,real_inner_smul_left,real_inner_comm v _,integral_map hX.aemeasurable hm.aestronglyMeasurable]
  have hp := positive P y
  field_simp

include hX in
private theorem output (g : E → ℝ) (hg : Measurable g) :
    (Integrable (fun w : Ω × E => g (X w.1+w.2)) (μ.prod γ) ↔
      Integrable (fun y => C * density P y * g y)) ∧
    (∫ w : Ω × E, g (X w.1+w.2) ∂μ.prod γ) = ∫ y, C * density P y * g y := by
  let := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
  exact observe μ (measurable_const.mul (density_measurable P))
    (fun y => mul_pos (by unfold GaussianList.mass; positivity) (positive P y))
    (mixture_law μ X hX) g hg

include hX in
theorem score_lp : MemLp (fun w : Ω × E => score P (X w.1+w.2)) 2 (μ.prod γ) := by
  let := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
  have hm := score_measurable P
  have hh := observe μ (joint_measurable X hX) (joint_pos X) (joint_law μ X hX)
    (fun z => ‖z.2-X z.1‖^2) (by fun_prop)
  have hi : Integrable (fun z => joint X z * ‖z.2-X z.1‖^2) (μ.prod volume) := by
    apply hh.1.mp
    simp only [add_sub_cancel_left]
    exact ((IsGaussian.memLp_two_id (μ := γ)).comp_snd μ).norm.integrable_sq
  have hobs : Measurable (fun w : Ω × E => score P (X w.1+w.2)) :=
    hm.comp ((hX.comp measurable_fst).add measurable_snd)
  rw [memLp_two_iff_integrable_sq_norm hobs.aestronglyMeasurable,
    (output μ X hX (fun y => ‖score P y‖^2) (hm.norm.pow_const _)).1]
  refine hi.integral_prod_right.mono' ?_ ?_
  · exact ((measurable_const.mul (density_measurable P)).mul
      (hm.norm.pow_const _)).aestronglyMeasurable
  filter_upwards [hi.prod_left_ae] with y hy
  let s := score P y
  have ha := average μ X hX y s
  have hb := (joint_int μ X hX y).mul_const (‖s‖^2)
  have h₀ : (∫ w, 2 * (joint X (w,y) * ⟪y-X w,s⟫) - joint X (w,y)*‖s‖^2 ∂μ) ≤
      ∫ w, joint X (w,y)*‖y-X w‖^2 ∂μ := by
    refine integral_mono ((ha.1.const_mul 2).sub' hb) hy fun w => ?_
    have he := mul_nonneg (joint_pos X (w,y)).le (sq_nonneg ‖(y-X w)-s‖)
    rw [norm_sub_sq_real] at he
    linarith only [he]
  rw [integral_sub (ha.1.const_mul 2) hb, integral_const_mul, integral_mul_const,ha.2,
    marginal μ X hX y,show score P y = s from rfl,real_inner_self_eq_norm_sq] at h₀
  have hp := positive P y
  have hc : 0 < C := by unfold GaussianList.mass; positivity
  rw [Real.norm_of_nonneg (mul_nonneg (mul_pos hc hp).le (sq_nonneg _))]
  unfold s at h₀
  linarith only [h₀]

include hX in
theorem regression (F : E → E) (hF : Measurable F)
    (hi : MemLp (fun w : Ω × E => F (X w.1+w.2)) 2 (μ.prod γ)) :
    (∫ w, ⟪score P (X w.1+w.2),F (X w.1+w.2)⟫ ∂μ.prod γ) =
      ∫ w, ⟪w.2,F (X w.1+w.2)⟫ ∂μ.prod γ := by
  let := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
  have hh := observe μ (joint_measurable X hX) (joint_pos X) (joint_law μ X hX)
    (fun z => ⟪z.2-X z.1,F z.2⟫) (by fun_prop)
  simp only [add_sub_cancel_left] at hh
  have ht := hh.1.mp (Heat.pair_int ((IsGaussian.memLp_two_id (μ := γ)).comp_snd μ) hi)
  rw [(output μ X hX (fun y => ⟪score P y,F y⟫) ((score_measurable P).inner hF)).2,hh.2,
    integral_prod_symm _ ht]
  exact integral_congr_ae (ae_of_all _ fun y => (average μ X hX y (F y)).2.symm)

end Six.EntranceReal.Mixture
