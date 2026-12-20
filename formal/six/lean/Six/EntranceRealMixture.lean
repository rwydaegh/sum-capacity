import Six.HeatBlocksLaw

/-! Quadratic support of the negative log density for arbitrary
mixtures of translates of a Gaussian. In the entrance experiment
the translating vector contains the continuous pilots. There is no
moment hypothesis on the conditional distribution of that vector. -/

noncomputable section
namespace Six.EntranceReal.Mixture

open MeasureTheory Real
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure E) [IsProbabilityMeasure P]

def kernel (y x : E) := exp (-‖y-x‖^2 / 2)
def first (y x : E) := kernel y x • (y-x)
def density (y : E) := ∫ x, kernel y x ∂P
def score (y : E) := (density P y)⁻¹ • ∫ x, first y x ∂P

theorem kernel_int (y : E) : Integrable (kernel y) P := by
  refine (integrable_const (1 : ℝ)).mono' (by unfold kernel; fun_prop) ?_
  refine ae_of_all _ fun x => ?_
  rw [kernel,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (by linarith only [sq_nonneg ‖y-x‖])

theorem first_int (y : E) : Integrable (first y) P := by
  refine (integrable_const (1 : ℝ)).mono' (by unfold first kernel; fun_prop) ?_
  refine ae_of_all _ fun x => ?_
  rw [first,kernel,norm_smul,Real.norm_of_nonneg (exp_pos _).le,neg_div,exp_neg]
  exact (inv_mul_le_iff₀ (exp_pos _)).mpr (by
    linarith only [sq_nonneg (‖y-x‖-1),add_one_le_exp (‖y-x‖^2/2)])

theorem positive (y : E) : 0 < density P y :=
  integral_exp_pos (f := fun x => -‖y-x‖^2 / 2) (kernel_int P y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem component (y d x : E) (t : ℝ) :
    (1+t-‖d‖^2/2) * kernel y x - ⟪d,first y x⟫ ≤ exp t * kernel (y+d) x := by
  have hh := mul_le_mul_of_nonneg_right
    (add_one_le_exp (t-‖d‖^2/2-⟪d,y-x⟫)) (exp_pos (-‖y-x‖^2/2)).le
  rw [← exp_add] at hh
  rw [first,real_inner_smul_right,kernel,kernel,← exp_add,
    show y+d-x = d+(y-x) by abel,norm_add_sq_real]
  convert hh using 1
  · ring
  · congr 1
    ring

/-- The score is evaluated at the Gaussian replacement and the
displacement points from that reading to the true reading. -/
theorem tangent (y d : E) :
    -log (density P (y+d)) ≤ -log (density P y) + ⟪score P y,d⟫ + ‖d‖^2/2 := by
  let t := log (density P y) - log (density P (y+d))
  have hi := (kernel_int P y).const_mul (1+t-‖d‖^2/2)
  have hj : Integrable (fun x => ⟪d,first y x⟫) P := (first_int P y).const_inner d
  have he := integral_mono (hi.sub' hj) ((kernel_int P (y+d)).const_mul (exp t))
    (fun x => component y d x t)
  rw [integral_sub hi hj, integral_const_mul, integral_inner (first_int P y), integral_const_mul] at he
  have hh : exp t * density P (y+d) = density P y := by
    unfold t
    rw [exp_sub, exp_log (positive P y), exp_log (positive P (y+d)),
      div_mul_cancel₀ _ (positive P (y+d)).ne']
  change _ * density P y - _ ≤ exp t * density P (y+d) at he
  rw [hh] at he
  rw [score, real_inner_smul_left, real_inner_comm d _]
  apply le_of_mul_le_mul_left _ (positive P y)
  rw [mul_add,mul_add,← mul_assoc, mul_inv_cancel₀ (positive P y).ne']
  unfold t at he
  linarith only [he]

end Six.EntranceReal.Mixture
