import Letters.GaussianList
import Letters.Scaling

/-! Disclosure of the public list at the two receivers. The likelihood
ratio here is evaluated at the two rescaled gains of Proposition 3. -/
noncomputable section

namespace Letters.ListLoss
open Filter Real Comparison Scaling GaussianList
open scoped ENNReal Topology

variable {g : ℝ} {k : ℕ}

def cost (k n : ℕ) (l : ℝ) : ℝ :=
  if hn : 0 < n then
    2 * (iid (EuclideanSpace ℝ (Fin n)) l (⟨0,pow_pos hn (k-1)⟩ : Fin (n^(k-1)))).information.toReal / n
  else 0

def first (g : ℝ) (k n : ℕ) := √(g * Q k n / (1 + P k n))
def second (g : ℝ) (k n : ℕ) := √(Q k n / (1 + g * P k n))

theorem cost_nonneg (k n : ℕ) (l : ℝ) : 0 ≤ cost k n l := by
  unfold cost
  split <;> positivity

theorem cost_le (hk : 3 ≤ k) {n : ℕ} (hn : 0 < n) {l C : ℝ}
    (hc : 0 ≤ C) (hl : (n:ℝ) * l^2 ≤ C) :
    cost k n l ≤ 2 * (exp C - 1) / P k n := by
  let i : Fin (n^(k-1)) := ⟨0,pow_pos hn _⟩
  have hh : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) * Fintype.card (Fin (n^(k-1))) = n^k := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have he := iid_uniform_bound (E := EuclideanSpace ℝ (Fin n)) l i hh
    (C := C) (by simpa using hl)
  have ht : 2 * ENNReal.ofReal (exp C - 1) / (↑(n^k) : ℝ≥0∞) ≠ ∞ := by
    exact ENNReal.div_ne_top (by finiteness) (by positivity)
  have hp := ENNReal.toReal_mono ht he
  rw [cost, dite_eq_left hn]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (sub_nonneg.mpr (one_le_exp hc)), ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    finrank_euclideanSpace_fin, i] at hp
  simpa only [Nat.cast_pow, P] using hp

theorem small (hk : 3 ≤ k) {C : ℝ} (hc : 0 ≤ C) {l : ℕ → ℝ}
    (hl : ∀ n : ℕ, 0 < n → (n:ℝ) * l n ^ 2 ≤ C) :
    Tendsto (fun n => Q k n * cost k n (l n) / r k n) atTop (𝓝 0) := by
  have hlim := (tendsto_const_nhds (x := 2 * (exp C - 1))).div_atTop (nr_top hk)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, (x_top hk).eventually (eventually_gt_atTop 0)]
      with n hn hx
    have hh := cost_nonneg k n (l n)
    unfold Q r
    positivity
  · filter_upwards [eventually_gt_atTop 0, (x_top hk).eventually (eventually_gt_atTop 0)]
      with n hn hx
    have hq : 0 < Q k n := by unfold Q; positivity
    have hr : 0 < r k n := by unfold r; positivity
    have ht := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cost_le hk hn hc (hl n hn)) hq.le) hr.le
    refine ht.trans_eq ?_
    rw [pq hk]
    field_simp

theorem small_first (hk : 3 ≤ k) (hg : 0 < g) :
    Tendsto (fun n => Q k n * cost k n (first g k n) / r k n) atTop (𝓝 0) := by
  refine small hk hg.le ?_
  intro n hn
  have hp : 0 < P k n := by unfold P; positivity
  have hq : 0 < Q k n := by unfold Q; positivity
  rw [first, sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity), pq hk]
  linarith

theorem small_second (hk : 3 ≤ k) (hg : 0 < g) :
    Tendsto (fun n => Q k n * cost k n (second g k n) / r k n) atTop (𝓝 0) := by
  refine small hk (inv_pos.mpr hg).le ?_
  intro n hn
  have hp : 0 < P k n := by unfold P; positivity
  have hq : 0 < Q k n := by unfold Q; positivity
  rw [second, sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity), pq hk]
  field_simp
  linarith

end Letters.ListLoss
