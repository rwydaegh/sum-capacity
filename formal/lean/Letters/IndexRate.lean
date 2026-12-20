import Letters.Readout
import Letters.Scaling

/-! The information term in the marked phase. The input index is uniform
and independent of the public variables, so its mutual information with
the complete observation equals its conditional information in the signal. -/
noncomputable section

namespace Letters.IndexRate
open Filter Real Detection Comparison Separation Scaling Readout
open scoped Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Index (k n : ℕ) := Fin (n ^ (k - 1))

def axis (n : ℕ) : Space n :=
  if hn : 0 < n then EuclideanSpace.single ⟨0, hn⟩ 1 else 0

def amount (g : ℝ) (k n : ℕ) :=
  info (Index k n) (axis n) (x k n) (threshold (β k) (x k n)) (s k n) (1 / √(w g k n))

def rate (g : ℝ) (k n : ℕ) := 2 * amount g k n / n

variable {g : ℝ} {k : ℕ}

theorem axis_unit {n : ℕ} (hn : 0 < n) : ‖axis n‖ = 1 := by
  rw [axis, dite_eq_left hn]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 _

theorem bounds (hk : 3 ≤ k) (hg : 0 < g) :
    ∀ᶠ n in atTop, x k n * (1 - 5 / x k n ^ 2) - 1 ≤ amount g k n ∧
      amount g k n ≤ x k n := by
  filter_upwards [large hk, private_noise hk hg, eventually_gt_atTop 0] with n hl hw hn
  have : Nonempty (Index k n) := ⟨⟨0, pow_pos hn _⟩⟩
  have hM : (Fintype.card (Index k n) : ℝ) = exp (x k n) := by
    rw [x, exp_log (by unfold Q; positivity)]
    simp [Index,Q]
  have he : (1 / √(w g k n))^2 = 1 / w g k n := by rw [div_pow, one_pow, sq_sqrt hw.1.le]
  exact information_bounds (axis_unit hn) (β := β k) (by simpa [Space] using hl)
    hM (by simp [s, Space]) (he.trans_le hw.2.2.1) (he.trans_le hw.2.2.2)

theorem normalized_bounds (hk : 3 ≤ k) (hg : 0 < g) :
    ∀ᶠ n in atTop, 1 - 2 / x k n ≤ rate g k n / r k n ∧ rate g k n / r k n ≤ 1 := by
  filter_upwards [bounds hk hg, (x_top hk).eventually (eventually_ge_atTop 5),
    eventually_gt_atTop 0] with n h hx hn
  have hp : 0 < x k n := by linarith
  rw [rate,r,div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0),
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · have hh : x k n * (5 / x k n ^ 2) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith [h.1]
  · simpa using h.2

theorem limit (hk : 3 ≤ k) (hg : 0 < g) :
    Tendsto (fun n => rate g k n / r k n) atTop (𝓝 1) := by
  have h := normalized_bounds hk hg
  have hl : Tendsto (fun n => 1 - 2 / x k n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (x_top hk))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (h.mono fun _ hh => hh.1) (h.mono fun _ hh => hh.2)

end Letters.IndexRate
