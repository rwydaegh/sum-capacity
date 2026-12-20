import Six.HighJoint
import Six.MeanCovBasic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! A mixed moment with the residual vanishes for every known scalar.
For an arbitrary scalar its row of mixed moments is bounded by the
second moment if the residual covariance is bounded by the identity. -/

noncomputable section
namespace Six.MeanCov

open MeasureTheory ProbabilityTheory Letters.Channel Finset
open scoped RealInnerProductSpace InnerProduct

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {l m p : ℕ} {S : MeasurableSpace Ω} {Y : Ω → Space m} {f : Ω → ℝ}

theorem orthogonal [IsProbabilityMeasure μ] (hs : S ≤ mΩ)
    (hy : MemLp Y 2 μ) (hf : MemLp f 2 μ) (hm : Measurable[S] f)
    (B : Space m →L[ℝ] ℝ) :
    (∫ ω, f ω * B (Y ω - μ[Y | S] ω) ∂μ) = 0 := by
  have hb := hy.continuousLinearMap_comp B
  have hc := (hy.condExp (m := S) (by norm_num)).continuousLinearMap_comp B
  have he := condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable
    (hf.integrable_mul hb) (hb.integrable (by norm_num))
  simp only [map_sub,mul_sub]
  have hi : Integrable (fun ω => f ω * B (Y ω)) μ := hf.integrable_mul hb
  have hj : Integrable (fun ω => f ω * B (μ[Y | S] ω)) μ := hf.integrable_mul hc
  rw [integral_sub hi hj,sub_eq_zero,← integral_condExp hs (f := fun ω => f ω * B (Y ω))]
  refine integral_congr_ae ?_
  filter_upwards [he,B.comp_condExp_comm (m := S) (hy.integrable (by norm_num))] with ω hw hk
  exact hw.trans (congrArg (f ω * ·) hk.symm)

theorem contract_direction (A : Space m →L[ℝ] Space p)
    (ha : ∀ z, ‖A z‖^2 ≤ ‖z‖^2)
    (hb : ∀ u, (∫ ω, ⟪u,Y ω⟫^2 ∂μ) ≤ ‖u‖^2) (u : Space p) :
    (∫ ω, ⟪u,A (Y ω)⟫^2 ∂μ) ≤ ‖u‖^2 := by
  simp_rw [← A.adjoint_inner_left]
  refine (hb _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  have he : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]
    exact le_of_sq_le_sq (ha z) (norm_nonneg _)
  have hh := (A†).le_opNorm u
  rw [LinearIsometryEquiv.norm_map] at hh
  exact hh.trans (mul_le_of_le_one_left (norm_nonneg _) he)

theorem row_bound (hy : MemLp Y 2 μ) (hf : MemLp f 2 μ)
    (hb : ∀ u, (∫ ω, ⟪u,Y ω⟫^2 ∂μ) ≤ ‖u‖^2) :
    (∑ i, (∫ ω, f ω * Y ω i ∂μ)^2) ≤ ∫ ω, (f ω)^2 ∂μ := by
  let u : Space m := WithLp.toLp 2 (fun i => ∫ ω, f ω * Y ω i ∂μ)
  let g (ω : Ω) := ⟪u,Y ω⟫
  have hg : MemLp g 2 μ := hy.continuousLinearMap_comp (innerSL ℝ u)
  have hfg : Integrable (fun ω => f ω * g ω) μ := hf.integrable_mul hg
  have he : (∫ ω, f ω * g ω ∂μ) = ‖u‖^2 := by
    have hh (ω : Ω) : f ω * g ω = ∑ i, (f ω * Y ω i) * u i := by
      simp only [g,PiLp.inner_apply,Real.inner_apply,mul_sum,mul_assoc]
      exact sum_congr rfl fun i _ => by rw [mul_comm (u i)]
    simp_rw [hh]
    have hi (i : Fin m) : Integrable (fun ω => (f ω * Y ω i) * u i) μ :=
      (show Integrable (fun ω => f ω * Y ω i) μ from
        hf.integrable_mul (coord hy i)).mul_const _
    rw [integral_finsetSum _ (fun i _ => hi i),EuclideanSpace.real_norm_sq_eq]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_mul_const,sq]
  have h : (∫ ω, 2 * (f ω * g ω) ∂μ) ≤ ∫ ω, (f ω)^2 + (g ω)^2 ∂μ :=
    integral_mono (hfg.const_mul 2) (hf.integrable_sq.fun_add hg.integrable_sq)
      (fun ω => by nlinarith only [sq_nonneg (f ω - g ω)])
  rw [integral_const_mul,he,integral_add hf.integrable_sq hg.integrable_sq] at h
  change _ ≤ _ + (∫ ω, ⟪u,Y ω⟫^2 ∂μ) at h
  have hu : (∑ i, (∫ ω, f ω * Y ω i ∂μ)^2) = ‖u‖^2 :=
    (EuclideanSpace.real_norm_sq_eq u).symm
  rw [hu]
  linarith only [h,hb u]

end Six.MeanCov
