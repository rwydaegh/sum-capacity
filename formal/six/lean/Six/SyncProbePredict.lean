import Six.SyncProbePosterior

/-! The squared posterior mean is bounded by the conditional
divergence from a standard Gaussian after an independent reading. -/

noncomputable section
namespace Six.SyncProbe

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
  MeasureTheory ProbabilityTheory Label Real Finset
open scoped RealInnerProductSpace Classical

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {n m : ℕ}

variable (p : Law ι) (x : ι → Space n) (y : ι → Space m)

def center := ∑ i, p.prob i • x i

theorem centered :
    avg p (fun i => ‖x i - center p x‖^2) = energy p x - ‖center p x‖^2 := by
  have he : (∑ i, p.prob i * ⟪x i,center p x⟫) = ‖center p x‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => lhs; unfold center
    rw [sum_inner]
    simp only [real_inner_smul_left]
  simp only [energy,avg,norm_sub_sq_real,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    mul_left_comm (p.prob _) (2:ℝ),← mul_sum,← sum_mul,p.total,one_mul,he]
  ring

theorem mean_cost :
    ‖center p x‖^2 ≤ energy p x + 2 * (floorH n - gaussian x p.prob) := by
  have h := upper p x (center p x)
  rw [centered] at h
  linarith only [h]

def prediction :=
  ∑ i : Fin n, ∫ z, pdf p y z * (MMSE.estimate p y (fun j => x j i) z)^2

theorem estimate_int (i : Fin n) :
    Integrable (fun z => (MMSE.estimate p y (fun j => x j i) z)^2) (output p y) :=
  post_int p y (f := fun b => (∑ j, b j * x j i)^2) (by fun_prop)

theorem prediction_eq :
    prediction p x y = ∫ z, ‖center (posterior p y z) x‖^2 ∂output p y := by
  have he (z : Space m) (i : Fin n) :
      center (posterior p y z) x i = MMSE.estimate p y (fun j => x j i) z := by
    let F := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i
    change F (∑ j, (posterior p y z).prob j • x j) = _
    rw [map_sum]
    exact sum_congr rfl fun j _ => show F ((posterior p y z).prob j • x j) =
      post p y z j * x j i from (map_smul F ((posterior p y z).prob j) (x j))
  simp_rw [EuclideanSpace.real_norm_sq_eq,he]
  rw [integral_finsetSum _ (fun i _ => estimate_int p x y i)]
  exact sum_congr rfl fun i _ => (integral_output p y _).symm

theorem predict :
    prediction p x y ≤ energy p x + 2 * (floorH n - given p y x) := by
  let : IsProbabilityMeasure (output p y) := output_probability p y
  have hi := avg_int p y (fun i => ‖x i‖^2)
  have he : Integrable (fun z => floorH n - gaussian x (posterior p y z).prob) (output p y) :=
    (integrable_const (floorH n)).sub (given_int p y x)
  have h := integral_mono_of_nonneg (ae_of_all (output p y)
    (fun z => sq_nonneg ‖center (posterior p y z) x‖)) (hi.fun_add (he.const_mul 2))
    (ae_of_all _ fun z => mean_cost (posterior p y z) x)
  rw [integral_add hi (he.const_mul _),integral_const_mul,
    integral_sub (integrable_const _) (given_int p y x),
    avg_bary,integral_const,probReal_univ,one_smul,← prediction_eq] at h
  exact h

theorem scaled_prediction (a : ℝ) :
    prediction p (fun i => a • x i) y = a^2 * prediction p x y := by
  have he (i : Fin n) (z : Space m) :
      MMSE.estimate p y (fun j => (a • x j) i) z =
        a * MMSE.estimate p y (fun j => x j i) z := by
    simp only [MMSE.estimate,PiLp.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [prediction,he,mul_pow,mul_left_comm (pdf p y _) (a^2),integral_const_mul,mul_sum]

end Six.SyncProbe
