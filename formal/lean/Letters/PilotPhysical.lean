import Letters.Pilot

/-! Recover an entropy in physical units from its value on the hemisphere. -/
noncomputable section
namespace Letters.Pilot
open MeasureTheory Channel FourProfiles Real
variable {n : ℕ}

theorem signal_mul (x y : Parts n) (z : Coeff) (r : ℝ) (w : x.Ω × y.Ω) :
    signal x y (fun i => r * z i) w = r • signal x y z w := by
  simp only [signal, Parts.combo, smul_add, mul_smul]

theorem H_scale {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → W) (X : Ω → Space n)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    log r + H μ L (fun z => (√r)⁻¹ • X z) s = H μ L X (r*s) := by
  have he : (fun z => (√s)⁻¹ • (√r)⁻¹ • X z) = (fun z => (√(r*s))⁻¹ • X z) := by
    funext z
    rw [smul_smul, sqrt_mul hr.le, mul_inv_rev]
  rw [H,H,he,log_mul hr.ne' hs.ne',add_assoc]

theorem physical_eq (x y : Parts n) {t : ℝ} (ht : 0 ≤ t) (u v : Bool) (z : Coeff) :
    physical (profile t x y) (idx u v) z =
    H (x.μ.prod y.μ) (labels x y u v) (signal x y z) (1+t*energy z) := by
  have hu : leftFlag (idx u v) = u := by cases u <;> cases v <;> rfl
  have hv : rightFlag (idx u v) = v := by cases u <;> cases v <;> rfl
  have hsig : signal x y (normalize z).val.1 =
      (fun w => (√(1+energy z))⁻¹ • signal x y z w) := by
    funext w
    rw [← signal_mul]
    congr 2
    funext i
    exact div_eq_inv_mul _ _
  have hv' : 0 < variance t (normalize z) := by
    apply pos_of_mul_pos_right _ (scale_pos z).le
    rw [variance_normalize]
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht (energy_nonneg _))
  rw [physical, profile, hu, hv, hsig, H_scale _ _ _ (scale_pos z) hv', variance_normalize]

end Letters.Pilot
