import Six.OutputErrorMMSE
import Six.EntranceRealDensity

/-! # The least squared risk in a Gaussian reading

The posterior predictor subtracts the regressed noise from the
observation. Its risk and the risk of every other estimator differ
by the mean square distance between the estimators.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real EntranceReal
open scoped ENNReal RealInnerProductSpace

variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → E} {s : ℝ}

local notation "γ" => stdGaussian E

def best (X : Ω → E) (s : ℝ) (y : E) :=
  s⁻¹ • (y - Mixture.score (μ.map (fun x => s • X x)) y)

theorem best_meas (hX : Measurable X) (s : ℝ) : Measurable (best μ X s) := by
  have := (Measure.isProbabilityMeasure_map_iff (hX.const_smul s).aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  exact (measurable_id.sub (Mixture.score_measurable _)).const_smul _

theorem best_lp (hX : Measurable X) (hi : MemLp X 2 μ) (s : ℝ) :
    MemLp (best μ X s ∘ signal X s) 2 (μ.prod γ) := by
  have hz : MemLp (fun z : Ω × E => z.2) 2 (μ.prod γ) := IsGaussian.memLp_two_id.comp_snd μ
  have hy : MemLp (signal X s) 2 (μ.prod γ) := ((hi.comp_fst γ).const_smul s).add hz
  exact (hy.sub (Mixture.score_lp μ _ (hX.const_smul s))).const_smul _

def least (X : Ω → E) (s : ℝ) := ∫ z, riskAt X s (best μ X s) z ∂μ.prod γ

theorem least_floor (hX : Measurable X) (hi : MemLp X 2 μ) (hs : 0 < s) :
    RiskFloor μ X s (least μ X s) := by
  intro f hf hir
  let Y := signal X s
  let g := best μ X s
  let D (y) := f y - g y
  let R (z : Ω × E) := g (Y z) - X z.1
  let S := Mixture.score (μ.map (fun x => s • X x))
  have hm : Measurable Y := ((hX.comp measurable_fst).const_smul s).add measurable_snd
  have hD : Measurable D := hf.sub (best_meas μ hX s)
  have hR : MemLp R 2 (μ.prod γ) := (best_lp μ hX hi s).sub (hi.comp_fst γ)
  have hu : MemLp (fun z => f (Y z) - X z.1) 2 (μ.prod γ) :=
    (memLp_two_iff_integrable_sq_norm
      ((hf.comp hm).sub (hX.comp measurable_fst)).aestronglyMeasurable).mpr hir
  have hd : MemLp (fun z => D (Y z)) 2 (μ.prod γ) := by
    have hh : (fun z => D (Y z)) = (fun z => f (Y z) - X z.1) - R := by
      ext z
      simp only [D,R,Pi.sub_apply,sub_sub_sub_cancel_right]
    rw [hh]
    exact hu.sub hR
  have he (z : Ω × E) : s • R z = z.2-S (Y z) := by
    unfold R g best
    rw [smul_sub,smul_inv_smul₀ hs.ne']
    unfold S Y signal
    abel
  have hz : MemLp (fun z : Ω × E => z.2) 2 (μ.prod γ) := IsGaussian.memLp_two_id.comp_snd μ
  have hp : (∫ z, ⟪R z,D (Y z)⟫ ∂μ.prod γ) = 0 := by
    apply mul_left_cancel₀ hs.ne'
    rw [mul_zero,← integral_const_mul]
    simp_rw [← real_inner_smul_left,he,inner_sub_left]
    have hl : MemLp (fun z => S (Y z)) 2 (μ.prod γ) :=
      Mixture.score_lp μ _ (hX.const_smul s)
    rw [integral_sub (Heat.pair_int hz hd) (Heat.pair_int hl hd)]
    exact sub_eq_zero.mpr (Mixture.regression μ _ (hX.const_smul s) D hD hd).symm
  have hq (z) : riskAt X s f z = ‖R z‖^2 + 2*⟪R z,D (Y z)⟫ + ‖D (Y z)‖^2 := by
    rw [← norm_add_sq_real]
    unfold riskAt R D Y
    congr 2
    abel
  have hh := (Heat.pair_int hR hd).const_mul 2
  simp_rw [hq]
  rw [integral_add (hR.norm.integrable_sq.fun_add hh) hd.norm.integrable_sq,
    integral_add hR.norm.integrable_sq hh,integral_const_mul,hp,mul_zero,add_zero]
  exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))

end Six.OutputError
