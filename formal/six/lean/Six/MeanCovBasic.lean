import Six.MeanDegradeVector
import Mathlib.Probability.Independence.Integration

/-! Squared Frobenius norm of the matrix of mixed second moments. -/
noncomputable section
namespace Six.MeanCov

open MeasureTheory ProbabilityTheory Letters.Channel Real SyncJoin MeanDegrade Finset

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Z : Ω → Space n} {Y W : Ω → Space m}

def cross (μ : Measure Ω) (X : Ω → Space n) (Y : Ω → Space m) :=
  ∑ i, ∑ j, (∫ ω, X ω i * Y ω j ∂μ)^2

theorem coord (hx : MemLp X 2 μ) (i : Fin n) : MemLp (fun z => X z i) 2 μ :=
  hx.continuousLinearMap_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)

theorem product (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (i : Fin n) (j : Fin m) :
    Integrable (fun z => X z i * Y z j) μ :=
  (coord hx i).integrable_mul (coord hy j)

theorem indep_zero (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (hi : IndepFun X Y μ) (hz : ∫ ω, X ω ∂μ = 0) (i : Fin n) (j : Fin m)
    [IsProbabilityMeasure μ] : (∫ ω, X ω i * Y ω j ∂μ) = 0 := by
  have he : IndepFun (fun ω => X ω i) (fun ω => Y ω j) μ :=
    hi.comp (EuclideanSpace.proj i).continuous.measurable
      (EuclideanSpace.proj j).continuous.measurable
  have h : (∫ ω, X ω i ∂μ) = 0 :=
    ((EuclideanSpace.proj i).integral_comp_comm (hx.integrable (by norm_num))).trans
      ((congrArg (EuclideanSpace.proj i) hz).trans (map_zero _))
  rw [he.integral_fun_mul_eq_mul_integral (coord hx i).aestronglyMeasurable
    (coord hy j).aestronglyMeasurable,h,zero_mul]

theorem remove (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hz : MemLp Z 2 μ)
    (h : ∀ i j, (∫ ω, Z ω i * Y ω j ∂μ) = 0) :
    cross μ (fun z => X z - Z z) Y = cross μ X Y := by
  unfold cross
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [PiLp.sub_apply,sub_mul]
  rw [integral_sub (product hx hy i j) (product hz hy i j),h,sub_zero]

theorem scaled_right (μ : Measure Ω) (X : Ω → Space n) (Y : Ω → Space m) (r : ℝ) :
    cross μ X (fun z => r • Y z) = r^2 * cross μ X Y := by
  simp only [cross,PiLp.smul_apply,smul_eq_mul,mul_left_comm (X _ _) r,integral_const_mul,
    mul_pow,mul_sum]

theorem scaled_left (μ : Measure Ω) (X : Ω → Space n) (Y : Ω → Space m) (r : ℝ) :
    cross μ (fun z => r • X z) Y = r^2 * cross μ X Y := by
  simp only [cross,PiLp.smul_apply,smul_eq_mul,mul_assoc r,integral_const_mul,mul_pow,mul_sum]

theorem split_bound (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hw : MemLp W 2 μ) :
    cross μ X (fun z => Y z - W z) ≤ 2 * cross μ X Y + 2 * cross μ X W := by
  unfold cross
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [PiLp.sub_apply,mul_sub]
  rw [integral_sub (product hx hy i j) (product hx hw i j)]
  exact (show ∀ a b : ℝ, (a-b)^2 ≤ 2*a^2 + 2*b^2 from fun a b => by nlinarith [sq_nonneg (a+b)]) _ _

theorem pull {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} {f : Ξ → Ω}
    (hf : MeasurePreserving f ν μ) (hx : Measurable X) (hy : Measurable Y) :
    cross ν (X ∘ f) (Y ∘ f) = cross μ X Y := by
  unfold cross
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (· ^ 2) ?_
  exact hf.hasLaw.integral_comp (f := fun z => X z i * Y z j) (by fun_prop)

theorem encoded (μ : Measure Ω) (X : Ω → Space n) (Y : Ω → Space m) (s : Setup n m) :
    s.cov μ (fun z => encode s (X z) (Y z)) = (√s.q)⁻¹^2 * cross μ X Y := by
  have hu (z : Ω) : s.offset (encode s (X z) (Y z)) = stack (X z) (0 : Space m) := by
    rw [Setup.offset_stack]
    exact congrArg (fun u => stack u (0 : Space m)) (displaced s _ _)
  rw [← scaled_right,Setup.cov,Fin.sum_univ_add]
  simp only [hu,stack_left,stack_right,PiLp.zero_apply,zero_mul,integral_zero,
    zero_pow (by decide : 2 ≠ 0),sum_const_zero,add_zero]
  unfold encode cross
  simp only [stack_right]

end Six.MeanCov
