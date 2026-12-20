import Six.OutputErrorSupport
import Six.EntranceRealDensity

/-! # The score of a conditionally Gaussian translation

A common kernel selects the conditional input law. The negative
score is square integrable jointly with the side observation and
tests against every observable square-integrable vector field.
-/

noncomputable section
namespace Six.OutputError

open MeasureTheory ProbabilityTheory Real EntranceReal
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B]
    (ν : Measure B) [IsProbabilityMeasure ν] (K : Kernel B Ω) [IsMarkovKernel K]
    (X : Ω → E)

local notation "γ" => stdGaussian E

def mixed (K : Kernel B Ω) (X : Ω → E) (z : B × E) :=
  Mixture.score ((K z.1).map X) z.2

theorem mixed_meas (hX : Measurable X) : Measurable (mixed K X) := by
  let L : Kernel (B × E) E := (K.map X).comap (@Prod.fst B E) measurable_fst
  have hm : IsMarkovKernel (K.map X) := Kernel.IsMarkovKernel.map _ hX
  have hd : Measurable (fun z : (B × E) × E => Mixture.kernel z.1.2 z.2) := by
    unfold Mixture.kernel
    fun_prop
  have hn : Measurable (fun z : (B × E) × E => Mixture.first z.1.2 z.2) :=
    hd.smul (measurable_fst.snd.sub measurable_snd)
  have he (z : B × E) : L z = (K z.1).map X := Kernel.map_apply _ hX _
  have hh := (hd.stronglyMeasurable.integral_kernel_prod_right' (κ := L)).measurable.inv.smul
    (hn.stronglyMeasurable.integral_kernel_prod_right' (κ := L)).measurable
  simp only [he] at hh
  exact hh

def experiment (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  ν ⊗ₘ K.prod (Kernel.const B (stdGaussian E))

instance experiment_prob : IsProbabilityMeasure (experiment ν K E) := by
  unfold experiment
  infer_instance

def view (X : Ω → E) (z : B × Ω × E) := (z.1,X z.2.1 + z.2.2)

theorem view_meas (hX : Measurable X) : Measurable (view (B := B) X) :=
  measurable_fst.prodMk ((hX.comp measurable_snd.fst).add measurable_snd.snd)

private theorem score_charge (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X) :
    (∫ z, ‖Mixture.score (μ.map X) (X z.1+z.2)‖^2 ∂μ.prod γ) ≤ ∫ z, ‖z‖^2 ∂γ := by
  let S := fun z : Ω × E => Mixture.score (μ.map X) (X z.1+z.2)
  have hz : MemLp (fun z : Ω × E => z.2) 2 (μ.prod γ) := IsGaussian.memLp_two_id.comp_snd μ
  have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
  have hl := Mixture.score_lp μ X hX
  have hh := Mixture.regression μ X hX _ (Mixture.score_measurable _) hl
  simp only [real_inner_self_eq_norm_sq] at hh
  have hn : 0 ≤ ∫ z, ‖z.2-S z‖^2 ∂μ.prod γ := integral_nonneg (fun _ => sq_nonneg _)
  have hi := Heat.pair_int hz hl
  simp only [norm_sub_sq_real,S] at hn
  rw [integral_add (hz.norm.integrable_sq.sub' (hi.const_mul 2)) hl.norm.integrable_sq,
    integral_sub hz.norm.integrable_sq (hi.const_mul 2),integral_const_mul,
    integral_fun_snd (fun z => ‖z‖^2),probReal_univ,one_smul] at hn
  linarith only [hh,hn]

theorem mixed_lp (hX : Measurable X) :
    MemLp (mixed K X ∘ view X) 2 (experiment ν K E) := by
  have hm := ((mixed_meas K X hX).comp (view_meas (B := B) X hX)).aestronglyMeasurable
    (μ := experiment ν K E)
  rw [memLp_two_iff_integrable_sq_norm hm]
  let u := fun z : B × Ω × E => ‖mixed K X (view X z)‖^2
  have hu : Measurable u := ((mixed_meas K X hX).comp (view_meas (B := B) X hX)).norm.pow_const 2
  change Integrable u (ν ⊗ₘ K.prod (Kernel.const B γ))
  rw [Measure.integrable_compProd_iff (μ := ν) (κ := K.prod (Kernel.const B γ)) hu.aestronglyMeasurable]
  simp only [Kernel.prod_apply,Kernel.const_apply]
  refine ⟨ae_of_all _ fun b => (Mixture.score_lp (K b) X hX).norm.integrable_sq,?_⟩
  have hh := (hu.stronglyMeasurable.integral_kernel_prod_right'
    (κ := K.prod (Kernel.const B γ))).aestronglyMeasurable (μ := ν)
  simp only [Kernel.prod_apply,Kernel.const_apply,u] at hh
  simp only [u,Real.norm_of_nonneg (sq_nonneg _)]
  refine (integrable_const (∫ z, ‖z‖^2 ∂γ)).mono' hh (ae_of_all _ fun b => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact score_charge X _ hX

end Six.OutputError
