import Letters.Sender
import Letters.PrivateComparison

/-! Disclosing an independent interfering word upper bounds the private
advantage at each pair of labels. We then average over the two senders. -/

noncomputable section

namespace Letters

open MeasureTheory Entropy InformationDerivative Real

/-- Doubled private advantage per coordinate, averaged over both labels. -/
def Sender.gain {n : ℕ} (u v : Sender n) (a b : ℝ) :=
  ∑ w, u.r.prob w * ∑ l, v.r.prob l * PrivateComparison.gain (u.q w) (v.q l) u.X v.X a b

namespace PrivateComparison

open GaussianBlock TwoObservations

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    (p : Law ι) (q : Law κ) (X : ι → V n) (Y : κ → V n)

/-- At correlation one, the signals share a single observation. Decreasing
the correlation to zero separates them into two orthogonal channels.
The information of the interfering word then cancels on the two sides. -/
theorem disclose :
    entropy (ShiftLaw.mix p q) (fun ij => X ij.1 + Y ij.2) - entropy q Y ≤
      information p X 1 := by
  have h₁ := appended p q X Y (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  have h₂ := path_antitone (joint_immse p q (fun i => ⇑(X i)) (fun j => ⇑(Y j)))
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩) zero_le_one
  have h₃ := TargetUpper.upper p q X Y
    (show (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 from ⟨le_rfl, zero_lt_one⟩)
  have h := h₁.trans (h₂.trans h₃)
  simp only [one_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, log_one, mul_zero] at h
  have hy : information q Y 1 = entropy q Y - entropy q (0 : κ → V n) := by
    rw [information, sqrt_one, one_smul]
  rw [hy] at h
  exact le_of_add_le_add_right h

/-- The advantage of the desired sender is largest when the receiver
knows the other word. Its cross gain may have either sign. -/
theorem gain_le (a : ℝ) {b g : ℝ} (hn : 0 < n) (hb : b^2 = g) :
    gain p q X Y a b ≤ 2 / (n:ℝ) * (information p X 1 - information p X g) := by
  have hg : 0 ≤ g := hb ▸ sq_nonneg b
  have he := scalar_entropy p X (hb.trans (sq_sqrt hg).symm)
  unfold gain
  rw [he]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (disclose p q X (a • Y)) le_rfl)
    (div_pos (by norm_num) (Nat.cast_pos.mpr hn)).le

end PrivateComparison

namespace Sender

variable {n : ℕ} (u v : Sender n) {g : ℝ}

theorem info_mul (c : ℝ) (hc : 0 ≤ c) (s : ℝ) :
    (u.mul c).info s = u.info (s * c^2) := by
  unfold info mul
  simp only [information, sqrt_mul' s (sq_nonneg c), sqrt_sq hc, smul_smul]

theorem gain_le (a : ℝ) {b : ℝ} (hn : 0 < n) (hb : b^2 = g) (hg : 0 < g) :
    u.gain v a b ≤ 2 / (n:ℝ) * ((u.mul (√g)).info g⁻¹ - (u.mul (√g)).info 1) := by
  rw [info_mul _ _ (sqrt_nonneg _), info_mul _ _ (sqrt_nonneg _), sq_sqrt hg.le,
    inv_mul_cancel₀ hg.ne', one_mul]
  unfold gain info
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← mul_sub, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (u.r.nonneg w)
  calc
    _ ≤ ∑ l, v.r.prob l * (2 / (n:ℝ) *
        (information (u.q w) u.X 1 - information (u.q w) u.X g)) :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (PrivateComparison.gain_le _ _ _ _ a hn hb) (v.r.nonneg l)
    _ = _ := by rw [← Finset.sum_mul, v.r.total, one_mul]

end Sender

end Letters
