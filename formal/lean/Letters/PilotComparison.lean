import Letters.PilotBackoff

/-! The two errors on either side of the finite approximation.
The energy of the negative coefficient vector is at most one before
the approximation, even at unbounded interference power. -/
noncomputable section
namespace Letters.Pilot
open MeasureTheory Channel FourProfiles Real
variable {n : ℕ} (x y : Parts n) {t : ℝ}

def inUnits (x y : Parts n) (u v : Bool) (z : Coeff) (r : ℝ) :=
  H (x.μ.prod y.μ) (labels x y u v) (signal x y z) r

def Controlled (x y : Parts n) : Prop :=
  ∀ (u v : Bool) (z : Coeff) {r s : ℝ}, 0 < r → r ≤ s →
    inUnits x y u v z r ≤ inUnits x y u v z s ∧
    inUnits x y u v z s ≤ inUnits x y u v z r + log (s/r)

theorem physical_reduction (h : Controlled x y) (ht : 0 ≤ t) (u v : Bool) (z : Coeff) :
    let a := physical (profile t x y) (idx u v) z
    let b := physical (profile t x y) (idx u v) (fun i => reduce t (z i))
    b ≤ a ∧ a ≤ b + log (1+4*t) := by
  let r := 1+t*energy z
  have hr : 1 ≤ r := le_add_of_nonneg_right (mul_nonneg ht (energy_nonneg _))
  have hr' := zero_lt_one.trans_le hr
  have hlog : log ((r+4*t)/r) ≤ log (1+4*t) := by
    apply log_le_log (by positivity)
    rw [div_le_iff₀ hr']
    nlinarith
  obtain ⟨hl,hu⟩ := h u v z hr' (le_add_of_nonneg_right (by positivity : 0 ≤ 4*t))
  dsimp only
  rw [shrink x y u v z ht, physical_eq x y ht]
  unfold inUnits at hl hu
  constructor
  · exact sub_le_iff_le_add.mpr (hu.trans (add_le_add_right hlog _))
  · simpa only [sub_add_cancel] using hl.trans_eq
      (sub_add_cancel _ (log (1+4*t))).symm

theorem reduced_test (h : Controlled x y) (ht : 0 ≤ t) (c d l m : ℝ) (u v : Bool) :
    (test c d l m u v).eval (profile t x y) ≤
      (test (reduce t c) (reduce t d) l m u v).eval (profile t x y) + log (1+4*t) := by
  have hu := (physical_reduction x y h ht u v (coeff c d l m u v)).2
  have hv := (physical_reduction x y h ht false true (coeff 0 d l m false true)).1
  have hz : reduce t 0 = 0 := mul_zero _
  rw [← coeff_reduce] at hu
  rw [← coeff_reduce, hz] at hv
  simp only [test, Uniform.Test.eval, FourProfiles.row]
  linarith only [hu,hv]

theorem reduced_tests (h : Controlled x y) (ht : 0 ≤ t) (c d l m : ℝ) :
    ((tests c d l m).eval (profile t x y)).Erodes
      ((tests (reduce t c) (reduce t d) l m).eval (profile t x y)) (log (1+4*t)) :=
  ⟨reduced_test x y h ht c d l m true true, reduced_test x y h ht c d l m false true,
    reduced_test x y h ht c d l m true false, reduced_test x y h ht c d l m false false⟩

theorem initial_test (h : Controlled x y) (ht : 0 ≤ t) (c d l : ℝ) (u v : Bool) :
    inUnits x y u v (coeff c d l d u v) 1 -
      inUnits x y false true (coeff 0 d l d false true) 1 ≤
    (test c d l d u v).eval (profile t x y) + log (1+t) := by
  have inc (i j : Bool) (z : Coeff) := h i j z one_pos
    (le_add_of_nonneg_right (mul_nonneg ht (energy_nonneg z)))
  have hu := (inc u v (coeff c d l d u v)).1
  have hv := (inc false true (coeff 0 d l d false true)).2
  rw [div_one] at hv
  have hp := mul_le_mul_of_nonneg_left (sub_energy d l) ht
  rw [mul_one] at hp
  have he := log_le_log (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg ht (energy_nonneg _))) (add_le_add_right hp 1)
  simp only [test, Uniform.Test.eval, FourProfiles.row, physical_eq x y ht]
  unfold inUnits at *
  linarith only [hu, hv, he]

end Letters.Pilot
