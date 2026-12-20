import Six.HeatBlocksLaw
import Six.Basic

/-! Independent diagonal Gaussian increments. Individual coordinate
variances, including their sums, may be zero. -/
noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory Letters Letters.Channel HeatBlocks FineRotation Real

variable {n : ℕ} {κ : Type} [Fintype κ]
    (e : OrthonormalBasis κ ℝ (Space n)) (S T : κ → ℝ)

theorem gaussian_const (t : ℝ) :
    HeatBlocks.gaussian e (fun _ => t) = GaussianInputs.normal n t := by
  rw [HeatBlocks.gaussian, GaussianInputs.normal]
  congr 1
  funext x
  exact diag_const e (√t) x

theorem charFun_gaussian (y : Space n) :
    charFun (HeatBlocks.gaussian e S) y =
      Complex.exp (-‖rootMap e S y‖^2 / 2) := by
  rw [← charFun_stdGaussian, HeatBlocks.gaussian, charFun_apply, charFun_apply,
    integral_map (rootMap e S).continuous.aemeasurable (by fun_prop)]
  simp only [rootMap, diag_symm]

theorem root_sq_add (hS : ∀ i, 0 ≤ S i) (hT : ∀ i, 0 ≤ T i) (y : Space n) :
    ‖rootMap e S y‖^2 + ‖rootMap e T y‖^2 = ‖rootMap e (fun k => S k + T k) y‖^2 := by
  simp only [← e.sum_sq_inner_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rootMap, diag_inner, mul_pow, sq_sqrt (hS i), sq_sqrt (hT i),
    sq_sqrt (add_nonneg (hS i) (hT i)), add_mul]

theorem gaussian_add (hS : ∀ i, 0 ≤ S i) (hT : ∀ i, 0 ≤ T i) :
    MeasurePreserving (fun z : Space n × Space n => z.1 + z.2)
      ((HeatBlocks.gaussian e S).prod (HeatBlocks.gaussian e T))
      (HeatBlocks.gaussian e (fun k => S k + T k)) := by
  let μ := (HeatBlocks.gaussian e S).prod (HeatBlocks.gaussian e T)
  have hi : IndepFun Prod.fst Prod.snd μ := indepFun_prod measurable_id measurable_id
  have hm : Measurable (fun z : Space n × Space n => z.1 + z.2) := measurable_fst.add measurable_snd
  let : IsProbabilityMeasure (μ.map (fun z => z.1 + z.2)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hm, Measure.ext_of_charFun ?_⟩
  funext y
  rw [hi.charFun_map_fun_add_eq_mul measurable_fst.aemeasurable measurable_snd.aemeasurable]
  simp only [μ, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul,
    Pi.mul_apply, charFun_gaussian, ← Complex.exp_add]
  have he := congrArg (fun r : ℝ => (r : ℂ)) (root_sq_add e S T hS hT y)
  push_cast at he
  congr 1
  linear_combination -he / 2

end Six.FineBlock
