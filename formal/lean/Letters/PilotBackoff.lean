import Letters.PilotPhysical
import Letters.PilotBasic

/-! Scale a smoothed input back to the original power budget.
The part of the output variance contributed by the signal scales too. -/
noncomputable section
namespace Letters.Pilot
open MeasureTheory Channel FourProfiles Real
variable {n : ℕ}

def reduce (t x : ℝ) := (√(1+4*t))⁻¹ * x

theorem shrink (x y : Parts n) (u v : Bool) (z : Coeff) {t : ℝ} (ht : 0 ≤ t) :
    physical (profile t x y) (idx u v) (fun i => reduce t (z i)) =
    H (x.μ.prod y.μ) (labels x y u v) (signal x y z) (1+t*energy z + 4*t)
      - log (1+4*t) := by
  let a := 1+4*t
  have ha : 0 < a := by unfold a; positivity
  have he : energy (fun i => reduce t (z i)) = a⁻¹ * energy z := by
    change (∑ i, ((√a)⁻¹ * z i)^2) = a⁻¹ * ∑ i, z i ^ 2
    simp only [mul_pow, inv_pow, sq_sqrt ha.le, Finset.mul_sum]
  have hp := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg ht (energy_nonneg (fun i => reduce t (z i))))
  have hs : signal x y (fun i => reduce t (z i)) =
      (fun w => (√a)⁻¹ • signal x y z w) := funext (signal_mul x y z (√a)⁻¹)
  have he' : a * (1+t*energy (fun i => reduce t (z i))) = 1+t*energy z+4*t := by
    rw [he, mul_add, mul_one, mul_left_comm a t, ← mul_assoc a, mul_inv_cancel₀ ha.ne']
    unfold a
    ring
  rw [physical_eq x y ht, hs, eq_sub_iff_add_eq, add_comm _ (log _),
    H_scale _ _ _ ha hp, he']

theorem coeff_reduce (c d l m t : ℝ) (u v : Bool) :
    coeff (reduce t c) (reduce t d) l m u v =
      (fun i => reduce t (coeff c d l m u v i)) := by
  funext i
  fin_cases i <;> simp [coeff, reduce, mul_ite, mul_assoc]

theorem sub_energy (d l : ℝ) :
    energy (coeff 0 d l d false true) ≤ 1 := by
  have h : 0 < 1+d^2 := by positivity
  simp [energy, Fin.sum_univ_four, coeff, τ, mul_pow, inv_pow, sq_sqrt h.le]
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ h).mpr (by linarith)

end Letters.Pilot
