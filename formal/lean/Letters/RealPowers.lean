import Letters.Comparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Passing from the integer powers Nᵏ to all sufficiently large real
budgets. The ratio between consecutive powers tends to one at fixed k. -/

noncomputable section

namespace Letters.Comparison

open Filter Real
open scoped Topology

variable {k : ℕ} {α : ℝ}

/-- The factor needed to fill an interval between consecutive budgets
is eventually less than any prescribed factor greater than one. -/
theorem tendsto_next_ratio (k : ℕ) :
    Tendsto (fun N => P k (N + 1) / P k N) atTop (𝓝 1) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl : Tendsto (fun N : ℕ => (1 + 1 / (N : ℝ)) ^ k) atTop (𝓝 1) := by
    simpa only [add_zero, one_pow] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hn)).pow k
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [P, P, Nat.cast_add, Nat.cast_one, ← div_pow, add_div, div_self (by positivity)]

/-- Use the integer part of the positive kth root. The same choice works
for every prescribed lower bound M on the block length. -/
theorem eventually_real_powers (hk : 0 < k) (hα : 0 < α) (M : ℕ) :
    ∀ᶠ p : ℝ in atTop, ∃ N : ℕ, M ≤ N ∧ ∃ l : ℝ, 1 ≤ l ∧ l ≤ 1 + α ∧ p = l * P k N := by
  have ht : Tendsto (fun p : ℝ => ⌊p ^ (k : ℝ)⁻¹⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by positivity : 0 < (k : ℝ)⁻¹))
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop M),
    ht.eventually (eventually_gt_atTop 0), ht.eventually ((tendsto_next_ratio k).eventually
      (gt_mem_nhds (by linarith : 1 < 1 + α)))] with p hp hm hn hr
  let N := ⌊p ^ (k : ℝ)⁻¹⌋₊
  have hn' : 0 < N := hn
  have hP : 0 < P k N := by unfold P; positivity
  have hl : P k N ≤ p := by
    have hu : (N : ℝ) ≤ p ^ (k : ℝ)⁻¹ := Nat.floor_le (by positivity)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hu k).trans_eq
      (rpow_inv_natCast_pow hp.le hk.ne')
  have hu : p ≤ P k (N + 1) := by
    have hl' : p ^ (k : ℝ)⁻¹ ≤ ((N + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    exact (rpow_inv_natCast_pow hp.le hk.ne').symm.trans_le
      (pow_le_pow_left₀ (by positivity) hl' k)
  exact ⟨N, hm, p / P k N, (one_le_div hP).mpr hl,
    (div_le_div_of_nonneg_right hu hP.le).trans (le_of_lt hr), (div_mul_cancel₀ _ hP.ne').symm⟩

/-- A bound uniform over each short interval therefore holds on an
entire real half-line. -/
theorem eventually_real_of_scaled (hk : 0 < k) (hα : 0 < α) {f : ℝ → Prop}
    (h : ∀ᶠ N in atTop, ∀ l : ℝ, 1 ≤ l → l ≤ 1 + α → f (l * P k N)) :
    ∀ᶠ p : ℝ in atTop, f p := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  filter_upwards [eventually_real_powers hk hα M] with p hp
  obtain ⟨N, hn, l, hl, hu, rfl⟩ := hp
  exact hM N hn l hl hu

end Letters.Comparison
