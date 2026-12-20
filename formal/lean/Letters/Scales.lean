import Letters.Localization
import Letters.Scaling

/-! Uniform scale estimates for the short letters. At a fixed exponent
the power ratio is exactly 1/N. The heating variance is N⁶. -/

noncomputable section

namespace Letters.Channel

open Comparison Separation Letters.Localization Filter Real

/-- All estimates refer to the same block length and are independent of
the state, the input alphabet and the projections. -/
structure Scales (g : ℝ) (k : ℕ) (E : ℝ) (N : ℕ) : Prop where
  hP : 0 < P k N
  hQ : 0 < Q k N
  hδ : 0 < Q k N / P k N
  δ_le_one : Q k N / P k N ≤ 1
  ht : 2 ≤ (N : ℝ) ^ 6
  tδ : (N : ℝ) ^ 6 * (Q k N / P k N) ^ 8 = (Q k N / P k N) ^ 2
  invQ : 1 / Q k N ≤ (Q k N / P k N) ^ 8
  power9 : (P k N) ^ (-9 / 20 : ℝ) ≤ (Q k N / P k N) ^ 8
  power15 : (P k N) ^ (-0.15 : ℝ) ≤ (Q k N / P k N) ^ 2
  lossQ : lossCoeff g (η k) * log (P k N) / Q k N ≤ (Q k N / P k N) ^ 8
  lossT : lossCoeff g (η k) * log (P k N) / √((N : ℝ) ^ 6) ≤
    (|lossCoeff g (η k)| * k) * (Q k N / P k N) ^ 2
  logBound : (Q k N / P k N) ^ 8 + Q k N * (1 + (Q k N / P k N) ^ 8) / (g * P k N) +
      (N : ℝ) ^ 6 / (g ^ 2 * P k N) ≤ log (1 + η k)
  small : Q k N / P k N ≤ E

variable {g E : ℝ} {k N : ℕ}

private theorem short_powers (hk : 60 ≤ k) (hN : (1 : ℝ) ≤ N) :
    (P k N) ^ (-9 / 20 : ℝ) ≤ ((N : ℝ)⁻¹) ^ 8 ∧
    (P k N) ^ (-0.15 : ℝ) ≤ ((N : ℝ)⁻¹) ^ 2 := by
  have hn := zero_lt_one.trans_le hN
  have hc : (60 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · rw [P, ← rpow_natCast_mul hn.le, inv_pow, ← rpow_natCast, ← rpow_neg hn.le]
    apply rpow_le_rpow_of_exponent_le hN
    push_cast
    linarith
  · rw [P, ← rpow_natCast_mul hn.le, inv_pow, ← rpow_natCast, ← rpow_neg hn.le]
    apply rpow_le_rpow_of_exponent_le hN
    push_cast
    linarith

private theorem log_over_heat (c : ℝ) (k : ℕ) (hN : (1 : ℝ) ≤ N) :
    c * log (P k N) / √((N : ℝ) ^ 6) ≤ (|c| * k) * ((N : ℝ)⁻¹) ^ 2 := by
  have hn := zero_lt_one.trans_le hN
  have hs : √((N : ℝ) ^ 6) = (N : ℝ) ^ 3 := by
    rw [show 6 = 3 * 2 by decide, pow_mul, sqrt_sq (by positivity)]
  have hl : log (P k N) ≤ k * (N : ℝ) := by
    rw [P, log_pow]
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hn]) (Nat.cast_nonneg _)
  have hp : 1 ≤ P k N := one_le_pow₀ hN
  rw [hs]
  calc
    _ ≤ |c| * (k * (N : ℝ)) / (N : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul (le_abs_self _) hl (log_nonneg hp)
        (abs_nonneg _)) (by positivity)
    _ = _ := by field_simp

private theorem log_reserve {p q t : ℝ} (hg : 0 < g) (hp : 0 < p) (hq : 0 < q)
    (hd : q / p ≤ 1) (ht : t ≤ q) :
    (q / p) ^ 8 + q * (1 + (q / p) ^ 8) / (g * p) + t / (g ^ 2 * p) ≤
      (1 + 2 / g + 1 / g ^ 2) * (q / p) := by
  have h8 : (q / p) ^ 8 ≤ q / p := pow_le_of_le_one (div_nonneg hq.le hp.le) hd (by decide)
  calc
    _ ≤ q / p + q * 2 / (g * p) + q / (g ^ 2 * p) := by
      refine add_le_add (add_le_add h8 ?_) (div_le_div_of_nonneg_right ht (by positivity))
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [h8, hd]) hq.le) (by positivity)
    _ = _ := by ring

/-- Once the exponent and tolerance are chosen, all bounds hold
simultaneously for every sufficiently large block length. -/
theorem eventually_scales (hg : 1 / 4 ≤ g) (hg1 : g < 1) (hk : 4194304 ≤ k) (hE : 0 < E) :
    ∀ᶠ N in atTop, Scales g k E N := by
  have hg0 : 0 < g := by linarith
  have hk60 : 60 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have he : 0 < η k := by unfold η; positivity
  have hl : 0 < log (1 + η k) := log_pos (by linarith)
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_regime (g := g) (η k) hk60,
    hn.eventually (eventually_ge_atTop 2), hn.eventually (eventually_ge_atTop (1 / E)),
    hn.eventually (eventually_ge_atTop ((1 + 2 / g + 1 / g ^ 2) / log (1 + η k)))]
    with N h hN hsmall hlog
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 := zero_lt_one.trans_le hN1
  have hp := h.qpos.trans_le h.ordered
  have hd := (div_le_one hp).mpr h.ordered
  have hr : Q k N / P k N = (N : ℝ)⁻¹ := by
    rw [Scaling.pq (by omega : 3 ≤ k)]
    have hq := h.qpos
    field_simp
  have ht : (N : ℝ) ^ 6 ≤ Q k N := pow_le_pow_right₀ hN1 (by omega : 6 ≤ k - 1)
  have hb := short_powers hk60 hN1
  rw [← hr] at hb
  refine ⟨hp, h.qpos, div_pos h.qpos hp, hd, hN.trans (le_self_pow₀ hN1 (by decide)),
    ?_, ?_, hb.1, hb.2, ?_, ?_, ?_, ?_⟩
  · rw [hr]
    field_simp
  · rw [hr, inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hN1 (by omega : 8 ≤ k - 1))
  · have hc := lossCoeff_pos hg0 hg1 he.le
    have hlP := log_nonneg h.pone
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    refine le_trans (le_mul_of_one_le_left
      (div_nonneg (mul_nonneg hc.le hlP) h.qpos.le) hk1) ?_
    exact h.divergence.trans
      ((rpow_le_rpow_of_exponent_le h.pone (by norm_num : -(1 : ℝ) / 2 ≤ -9 / 20)).trans hb.1)
  · rw [hr]
    exact log_over_heat _ _ hN1
  · refine (log_reserve hg0 hp h.qpos hd ht).trans ?_
    rw [hr, ← div_eq_mul_inv]
    exact (div_le_iff₀ hN0).mpr (by simpa only [mul_comm] using (div_le_iff₀ hl).mp hlog)
  · rw [hr, ← one_div]
    exact (div_le_iff₀ hN0).mpr (by simpa only [mul_comm] using (div_le_iff₀ hE).mp hsmall)

end Letters.Channel
