import Six.OutputErrorDirect

/-! # Diagonal operators on square integrable coordinate vectors

The component space can be a real L² space. Taking its Hilbert sum
keeps all coordinates of the random vector in a single norm.
-/

noncomputable section
namespace Six.OutputError

open Real Comparison Frames Letters.Channel
open scoped RealInnerProductSpace

abbrev Block (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] :=
  PiLp 2 (fun _ : ι => E)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def scale (a : ι → ℝ) (X : Block ι E) : Block ι E := WithLp.toLp 2 (fun i => a i • X i)

theorem scale_apply (a : ι → ℝ) (X : Block ι E) (i : ι) :
    scale a X i = a i • X i := rfl

theorem scale_energy (a : ι → ℝ) (X : Block ι E) :
    ‖scale a X‖^2 = ∑ i, (a i)^2*‖X i‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,scale_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem scale_norm {a : ι → ℝ} {K : ℝ} (hK : 0 ≤ K) (ha : ∀ i, |a i| ≤ K)
    (X : Block ι E) : ‖scale a X‖ ≤ K*‖X‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [scale_energy,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha i) 2

section Axes

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (a : Planes.Decomposition P Q)
    (w : ℝ) (r : Bool)
local notation "I" => active a w r

def cosine (i : I) := Frames.c i.val.val

theorem cosine_pos (i : I) : 0 < cosine a w r i := (s_c _).2.1

theorem axis_bounds (i : I) :
    |sine a w r i| ≤ 1 ∧ |cosine a w r i| ≤ 1 := by
  have hh : (sine a w r i)^2 + (cosine a w r i)^2 = 1 := (s_c _).2.2
  constructor <;> apply le_of_sq_le_sq _ zero_le_one <;> rw [sq_abs] <;>
    linarith only [hh,sq_nonneg (sine a w r i),sq_nonneg (cosine a w r i)]

theorem inverse_le (i : I) : |(cosine a w r i)⁻¹| ≤ (√(bSq a w))⁻¹ := by
  rw [abs_of_pos (inv_pos.mpr (cosine_pos a w r i))]
  have hl := sqrt_le_sqrt (bSq_le_c a w r i)
  change √(bSq a w) ≤ √((cosine a w r i)^2) at hl
  rw [sqrt_sq (cosine_pos a w r i).le] at hl
  simpa only [one_div] using one_div_le_one_div_of_le (sqrt_pos.mpr (bSq_pos a w)) hl

theorem squared_le {q : ℝ} (hq : 0 ≤ q) (i : I) :
    |q / (cosine a w r i)^2| ≤ q / bSq a w := by
  rw [abs_of_nonneg (by positivity : 0 ≤ q / (cosine a w r i)^2)]
  exact div_le_div_of_nonneg_left hq (bSq_pos a w) (bSq_le_c a w r i)

/-- The weighted norm of the noise uses just the marginal variances,
including when the retained observations are correlated. -/
theorem noise_energy {N : Block I E} {t : ℝ} (hN : ∀ i, ‖N i‖^2 = t) :
    ‖scale (sine a w r) N‖^2 = t * B a w := by
  rw [scale_energy,← sine_sum a w r,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hN,mul_comm]

end Axes

end Six.OutputError
