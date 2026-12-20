import Six.OutputErrorMatch

/-! # Prediction risk is a quadratic function of the posterior

The finite reduction can use one and the same split for every trial
estimator. Its sufficient statistics are the products of two posterior
probabilities.
-/

noncomputable section
namespace Six.OutputError

open Letters Letters.Entropy Letters.Channel MeasureTheory ProbabilityTheory Label
  FineInformation Finset Real
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {n : ℕ} (X : ι → Space n) (f : Estimator n)
local notation "γ" => stdGaussian (Space n)

def center (p : ι → ℝ) := ∑ i, p i • X i

def trialRisk (p : ι → ℝ) :=
  ∑ i, p i * ∫ z, ‖f.eval (X i + z) - center X p‖^2 ∂γ

def coefficient (i j : ι) :=
  (∫ z, ‖f.eval (X i + z)‖^2 ∂γ) -
    2 * ⟪∫ z, f.eval (X i + z) ∂γ,X j⟫ + ⟪X i,X j⟫

omit [Fintype ι] in
private theorem risk_row (i : ι) (m : Space n) :
    (∫ z, ‖f.eval (X i + z)-m‖^2 ∂γ) =
      (∫ z, ‖f.eval (X i + z)‖^2 ∂γ) - 2*⟪∫ z, f.eval (X i + z) ∂γ,m⟫ + ‖m‖^2 := by
  have hf := f.lp (X i)
  have hc := Heat.pair_int hf (memLp_const m)
  simp only [norm_sub_sq_real]
  have hi : Integrable (fun z => ‖f.eval (X i + z)‖^2 - 2*⟪f.eval (X i + z),m⟫) γ :=
    hf.norm.integrable_sq.sub (hc.const_mul 2)
  rw [integral_add hi (integrable_const _),
    integral_sub hf.norm.integrable_sq (hc.const_mul 2),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  simp only [real_inner_comm m _,integral_inner (hf.integrable (by norm_num))]

theorem quadratic (p : Law ι) :
    trialRisk X f p.prob = ∑ i, ∑ j, (p.prob i*p.prob j) * coefficient X f i j := by
  let m := center X p.prob
  have he (i) : ∑ j, (p.prob i*p.prob j) * coefficient X f i j =
      p.prob i * ((∫ z, ‖f.eval (X i + z)‖^2 ∂γ) -
        2*⟪∫ z, f.eval (X i + z) ∂γ,m⟫ + ⟪X i,m⟫) := by
    simp only [coefficient,mul_assoc,← mul_sum,mul_add,mul_sub,sum_add_distrib,
      sum_sub_distrib,mul_left_comm (p.prob _) 2,← sum_mul,p.total,one_mul,
      m,center,inner_sum,real_inner_smul_right]
  have hc : ∑ i, p.prob i * ⟪X i,m⟫ = ‖m‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (show ⟪center X p.prob,m⟫ = _ by
      rw [center,sum_inner]; simp only [real_inner_smul_left]).symm
  simp_rw [he,trialRisk,risk_row]
  simp only [mul_add,sum_add_distrib,← sum_mul,p.total,one_mul,hc,m]

variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (P : Ω → Law ι) {p : Law ι} (s : Split p α)

theorem risk_match (hP : Measurable (fun ω => (P ω).prob))
    (hmatch : ∀ i j, s.avg (fun q => q i*q j) = ∫ w, (P w).prob i*(P w).prob j ∂ν) :
    s.avg (trialRisk X f) = ∫ w, trialRisk X f (P w).prob ∂ν := by
  have hi (i j) : Integrable
      (fun w => ((P w).prob i*(P w).prob j) * coefficient X f i j) ν :=
    (integrable_posterior ν P hP
      ((continuous_apply i).mul (continuous_apply j)).continuousOn).mul_const _
  unfold Split.avg
  simp_rw [quadratic]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_mul_const,← hmatch]
  simp only [Split.avg,sum_mul,mul_assoc]

end Six.OutputError
