import Letters.Scaling
import Letters.Sharp

/-! Exact limits for the two Gaussian phases of Proposition 3.
All logarithms in this file are evaluated at the actual powers n^k and n^(k-1). -/
noncomputable section

namespace Letters.PhaseLimits
open Filter Real Price Comparison Scaling Sharp
open scoped Topology

variable {g : ℝ} {k : ℕ}

theorem scaled_log {p u : ℕ → ℝ} {a : ℝ} (hp : Tendsto p atTop atTop)
    (hu : Tendsto (fun n => p n * u n) atTop (𝓝 a)) :
    Tendsto (fun n => p n * log (1 + u n)) atTop (𝓝 a) := by
  have ht : Tendsto u atTop (𝓝 0) := by
    refine (hu.div_atTop hp).congr' ?_
    filter_upwards [hp.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_div_cancel_left₀ _ hn.ne'
  have hv : Tendsto (fun n => 1 + u n) atTop (𝓝 1) := by
    simpa using ht.const_add 1
  have hb : Tendsto (fun n => p n * u n / (1 + u n)) atTop (𝓝 a) := by
    simpa only [Pi.div_def, div_one] using hu.div hv one_ne_zero
  have hl := hp.eventually (eventually_gt_atTop 0)
  have he := hv.eventually (lt_mem_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hu ?_ ?_
  · filter_upwards [hl,he] with n hn hh
    rw [mul_div_assoc, show u n / (1+u n) = 1 - (1+u n)⁻¹ by field_simp; ring]
    exact mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hh) hn.le
  · filter_upwards [hl,he] with n hn hh
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hh]) hn.le

theorem p_top (hk : 3 ≤ k) : Tendsto (P k) atTop atTop :=
  (tendsto_pow_atTop (by omega : k ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem V_limit (hg : 0 < g) {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) :
    Tendsto (fun n => p n * (L g - V g (p n))) atTop (𝓝 (A g)) := by
  have ht : Tendsto (fun n => 1 / p n + 1) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hp).add_const 1
  have hh : Tendsto (fun n => p n * (A g / (1 + p n))) atTop (𝓝 (A g)) := by
    have hu := (tendsto_const_nhds (x := A g)).div ht one_ne_zero
    rw [div_one] at hu
    refine hu.congr' ?_
    filter_upwards [hp.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Pi.div_apply]
    field_simp
  refine (scaled_log hp hh).congr' ?_
  filter_upwards [hp.eventually (eventually_gt_atTop 0)] with n hn
  rw [V_loss_eq hg hn.le]

theorem V_tendsto (hg : 0 < g) {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) :
    Tendsto (fun n => V g (p n)) atTop (𝓝 (L g)) := by
  have hh := ((V_limit hg hp).div_atTop hp).const_sub (L g)
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hp.eventually (eventually_gt_atTop 0)] with n hn
  rw [mul_div_cancel_left₀ _ hn.ne', sub_sub_cancel]

theorem reversed_cost (hg : 0 < g) (hk : 3 ≤ k) :
    Tendsto (fun n => Q k n * (V g (P k n) - V g (g * Q k n))) atTop (𝓝 (m₀ g)) := by
  have hu := (V_limit hg ((q_top hk).const_mul_atTop hg)).div_const g
  have hv := (V_limit hg (p_top hk)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := hu.sub hv
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [pq hk]
  field_simp
  ring

theorem excess (hk : 3 ≤ k) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => (n:ℝ) * log (1 + c * Q k n / (1 + d * P k n)))
      atTop (𝓝 (c / d)) := by
  apply scaled_log (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (fun n => 1 / P k n + d) atTop (𝓝 d) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (p_top hk)).add_const d
  refine ((tendsto_const_nhds (x := c)).div ht hd.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hq : 0 < Q k n := by unfold Q; positivity
  simp only [Pi.div_apply]
  rw [pq hk]
  field_simp

theorem reference_t (hg : 0 < g) (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ => (n:ℝ) * t₀ g (P k n) (Q k n)) atTop (𝓝 (g⁻¹ - g)) := by
  have hh := (excess hk 1 hg).sub (excess hk g one_pos)
  rw [one_div, div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < P k n := by unfold P; positivity
  have hq : 0 < Q k n := by unfold Q; positivity
  rw [one_mul, one_mul, ← mul_sub]
  congr 1
  unfold t₀ V B₁ B₂
  rw [← log_mul (by positivity) (by positivity), ← log_div (by positivity) (by positivity)]
  congr 1
  field_simp

theorem reversed_t (hg : 0 < g) (hk : 3 ≤ k) :
    Tendsto (fun n => tR g (P k n) (Q k n)) atTop (𝓝 (-2 * L g)) := by
  have hh := (((reference_t hg hk).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).sub
    (V_tendsto hg (p_top hk))).sub (V_tendsto hg ((q_top hk).const_mul_atTop hg))
  rw [show 0 - L g - L g = -2 * L g by ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0), t₀, add_sub_cancel_right]
  rfl

theorem reversed_z (hg : 0 < g) (hk : 3 ≤ k) :
    Tendsto (fun n => zR g (P k n) (Q k n)) atTop (𝓝 (-L g)) := by
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (p_top hk)).add
    ((tendsto_const_nhds (x := g)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [zero_add] at hh
  have hu := (hh.add_const g).div (hh.add_const 1) (by norm_num)
  rw [zero_add, zero_add, div_one] at hu
  rw [L, neg_neg]
  refine (hu.log hg.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hq : 0 < Q k n := by unfold Q; positivity
  simp only [Pi.div_apply]
  rw [zR, B₁, pq hk]
  congr 1
  field_simp
  ring

end Letters.PhaseLimits
