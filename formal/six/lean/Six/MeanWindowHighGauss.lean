import Six.DirectSimMean

/-! Second moments of scalar projections and the contribution of fresh
centered noise, including when that noise is a coordinate of a larger
independent draw. -/

noncomputable section
namespace Six.MeanWindowHigh

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs DirectSim Real
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem std_moment (u : Space n) :
    (∫ x, ⟪u,x⟫^2 ∂stdGaussian (Space n)) = ‖u‖^2 := by
  have h := congrArg (fun F : Space n →L[ℝ] Space n →L[ℝ] ℝ => F u u)
    (covarianceBilin_stdGaussian (E := Space n))
  change covarianceBilin (stdGaussian (Space n)) u u = innerSL ℝ u u at h
  rw [covarianceBilin_apply IsGaussian.memLp_two_id, innerSL_apply_apply,
    real_inner_self_eq_norm_sq] at h
  simpa only [id_eq,integral_id_stdGaussian,sub_zero,sq] using h

theorem normal_moment (u : Space n) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, ⟪u,x⟫^2 ∂normal n t) = t * ‖u‖^2 := by
  rw [normal,integral_map (by fun_prop) (by fun_prop)]
  simp only [real_inner_smul_right,mul_pow,Real.sq_sqrt ht,integral_const_mul,std_moment]

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

theorem fresh_scalar {X : Ω → ℝ} {Y : Ξ → ℝ} (hx : MemLp X 2 μ) (hy : Center ν Y) :
    (∫ z, (X z.1 + Y z.2)^2 ∂μ.prod ν) =
      (∫ x, X x^2 ∂μ) + (∫ y, Y y^2 ∂ν) := by
  have h₁ : MemLp (fun z : Ω × Ξ => X z.1) 2 (μ.prod ν) := hx.comp_fst ν
  have h₂ : MemLp (fun z : Ω × Ξ => Y z.2) 2 (μ.prod ν) := hy.1.comp_snd μ
  have h₃ : Integrable (fun z => 2 * (X z.1 * Y z.2)) (μ.prod ν) :=
    (h₁.integrable_mul h₂).const_mul 2
  simp_rw [add_sq, mul_assoc (2:ℝ)]
  rw [integral_add (h₁.integrable_sq.fun_add h₃) h₂.integrable_sq,
    integral_add h₁.integrable_sq h₃,integral_const_mul,integral_prod_mul X Y,hy.2,
    integral_fun_fst (fun x => X x^2),integral_fun_snd (fun y => Y y^2)]
  simp

theorem fresh_moment {X : Ω → Space n} {Y : Ξ → Space n} {t : ℝ}
    (hx : MemLp X 2 μ) (hy : MeasurePreserving Y ν (normal n t))
    (ht : 0 ≤ t) (u : Space n) :
    (∫ z, ⟪u,X z.1 + Y z.2⟫^2 ∂μ.prod ν) = (∫ x, ⟪u,X x⟫^2 ∂μ) + t * ‖u‖^2 := by
  have hc : Center ν Y := (normal_center n t).pull hy
  have hd : Center ν (fun z => ⟪u,Y z⟫) := hc.linear (innerSL ℝ u)
  have he : MemLp (fun z => ⟪u,X z⟫) 2 μ := hx.const_inner u
  simp_rw [inner_add_right]
  rw [fresh_scalar he hd]
  exact congrArg ((∫ x, ⟪u,X x⟫^2 ∂μ) + ·) ((hy.hasLaw.integral_comp
    (f := fun y => ⟪u,y⟫^2) (by fun_prop)).trans (normal_moment u ht))

end Six.MeanWindowHigh
