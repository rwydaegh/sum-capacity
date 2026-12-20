import Letters.Scales

/-! Scale both budgets by the same real factor between one and two.
The ratio and the heating variance are unchanged. All thresholds below
are independent of the factor. -/

noncomputable section

namespace Letters.Channel

open Comparison Separation Letters.Localization Filter Real

/-- All estimates refer to the same block length and are independent of
the state, the input alphabet and the projections. -/
structure ScaledScales (g : ℝ) (k : ℕ) (E : ℝ) (N : ℕ) (l : ℝ) : Prop where
  hPbase : 0 < P k N
  hP : 0 < (l * P k N)
  hQ : 0 < (l * Q k N)
  hδ : 0 < (l * Q k N) / (l * P k N)
  δ_le_one : (l * Q k N) / (l * P k N) ≤ 1
  ht : 2 ≤ (N : ℝ) ^ 6
  tδ : (N : ℝ) ^ 6 * ((l * Q k N) / (l * P k N)) ^ 8 = ((l * Q k N) / (l * P k N)) ^ 2
  invQ : 1 / (l * Q k N) ≤ ((l * Q k N) / (l * P k N)) ^ 8
  power9 : (l * P k N) ^ (-9 / 20 : ℝ) ≤ ((l * Q k N) / (l * P k N)) ^ 8
  power15 : (P k N) ^ (-0.15 : ℝ) ≤ ((l * Q k N) / (l * P k N)) ^ 2
  lossQ : lossCoeff g (η k) * log (l * P k N) / (l * Q k N) ≤ ((l * Q k N) / (l * P k N)) ^ 8
  lossT : lossCoeff g (η k) * log (l * P k N) / √((N : ℝ) ^ 6) ≤
    (|lossCoeff g (η k)| * k) * ((l * Q k N) / (l * P k N)) ^ 2
  logBound : ((l * Q k N) / (l * P k N)) ^ 8 + (l * Q k N) * (1 + ((l * Q k N) / (l * P k N)) ^ 8) / (g * (l * P k N)) +
      (N : ℝ) ^ 6 / (g ^ 2 * (l * P k N)) ≤ log (1 + η k)
  small : (l * Q k N) / (l * P k N) ≤ E

end Letters.Channel

namespace Letters.Localization

open Comparison Filter Price Real
open scoped Topology

variable {g : ℝ} {K N : ℕ}

private theorem scaled_budget (K : ℕ) (c : ℝ) :
    ∀ᶠ N in atTop, ∀ l : ℝ, 1 ≤ l → l ≤ 2 → c * log (l * P K N) ≤ N := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have he := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn).const_mul
    (2 * |c| * K)
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),
    hn.eventually (eventually_ge_atTop (2 * |c|)), hn.eventually (eventually_ge_atTop 1)]
    with N hb hc hN
  intro l hl hl'
  have hn' := zero_lt_one.trans_le hN
  have hl0 := zero_lt_one.trans_le hl
  have hp : 1 ≤ P K N := one_le_pow₀ hN
  have hp0 := zero_lt_one.trans_le hp
  change 2 * |c| * K * (log (N : ℝ) / N) < 1 at hb
  rw [← mul_div_assoc, div_lt_one hn'] at hb
  have ha : log l ≤ 1 := by linarith [log_le_sub_one_of_pos hl0]
  have hnon := log_nonneg (one_le_mul_of_one_le_of_one_le hl hp)
  refine (mul_le_mul_of_nonneg_right (le_abs_self c) hnon).trans ?_
  rw [log_mul hl0.ne' hp0.ne', P, log_pow, mul_add]
  linarith only [hb, hc, mul_le_mul_of_nonneg_left ha (abs_nonneg c)]

/-- The extra factor 1/l in the envelope bound suffices for both
the divergence and its square root in the covariance estimate. -/
private theorem scaled_powers (hK : 60 ≤ K) (hN : (1 : ℝ) ≤ N) {l : ℝ} (hl : 1 ≤ l) :
    (N : ℝ) / (l * Q K N) ≤ (l * P K N) ^ (-(1 : ℝ) / 2) ∧
    (N : ℝ) * N * √((N : ℝ) / (l * Q K N)) ≤ (l * P K N) ^ (-(9 : ℝ) / 20) := by
  have hn := zero_lt_one.trans_le hN
  have hk : (60 : ℝ) ≤ K := by exact_mod_cast hK
  have hl0 := zero_lt_one.trans_le hl
  have he : (N : ℝ) / (l * Q K N) = l⁻¹ * (N : ℝ) ^ (2 - (K : ℝ)) := by
    rw [show 2 - (K : ℝ) = 1 - ((K - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; ring,
      rpow_sub_natCast hn.ne', rpow_one, Q]
    ring
  have hp : 0 ≤ P K N := by unfold P; positivity
  rw [he, Real.mul_rpow hl0.le hp, Real.mul_rpow hl0.le hp, P,
    ← rpow_natCast_mul hn.le, ← rpow_natCast_mul hn.le]
  constructor
  · rw [← rpow_neg_one]
    exact mul_le_mul (rpow_le_rpow_of_exponent_le hl (by norm_num))
      (rpow_le_rpow_of_exponent_le hN (by linarith only [hk])) (by positivity) (by positivity)
  · rw [sqrt_mul (by positivity), mul_left_comm, sqrt_inv, sqrt_eq_rpow, ← rpow_neg hl0.le,
      sqrt_eq_rpow, ← rpow_mul hn.le, mul_comm ((N : ℝ) * N), ← mul_assoc _ (N : ℝ),
      ← rpow_add_one hn.ne', ← rpow_add_one hn.ne']
    exact mul_le_mul (rpow_le_rpow_of_exponent_le hl (by norm_num))
      (rpow_le_rpow_of_exponent_le hN (by linarith only [hk])) (by positivity) (by positivity)

/-- The localization hypotheses hold uniformly for the whole interval
of real powers between the base budget and twice that budget. -/
theorem eventually_scaled_regime (η : ℝ) (hK : 60 ≤ K) :
    ∀ᶠ N in atTop, ∀ l : ℝ, 1 ≤ l → l ≤ 2 → Regime g η K (l * P K N) (l * Q K N) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_regime (g := g) η hK, hn.eventually (eventually_ge_atTop 1),
    hn.eventually (eventually_ge_atTop (18 / (1 - g))),
    scaled_budget K (R g η), scaled_budget K (K * lossCoeff g η)] with N h hN hC hr he
  intro l hl hl'
  have hl0 := zero_lt_one.trans_le hl
  have hp0 := h.qpos.trans_le h.ordered
  have hpl := le_mul_of_one_le_left hp0.le hl
  have hq : (N : ℝ) ≤ l * Q K N :=
    (le_self_pow₀ hN (show K - 1 ≠ 0 by omega)).trans (le_mul_of_one_le_left h.qpos.le hl)
  have hq0 := mul_pos hl0 h.qpos
  have hE : envelope g η K (l * P K N) (l * Q K N) ≤ (N : ℝ) / (l * Q K N) := by
    rw [envelope, ← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (he l hl hl') hq0.le
  obtain ⟨hd, hv⟩ := scaled_powers hK hN hl
  refine ⟨⟨hq0, mul_le_mul_of_nonneg_left h.ordered hl0.le, h.pone.trans hpl,
    h.logP.trans (log_le_log hp0 hpl), h.cutoff.trans hpl, (hr l hl hl').trans hq⟩,
    hE.trans ((div_le_one hq0).mpr hq), hE.trans hd, ?_⟩
  have hratio : l * P K N / (l * Q K N) = (N : ℝ) := by
    rw [mul_div_mul_left _ _ hl0.ne', Scaling.pq (by omega : 3 ≤ K),
      mul_div_cancel_right₀ _ h.qpos.ne']
  rw [hratio]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))
    (sqrt_le_sqrt hE) (sqrt_nonneg _) (by positivity)).trans hv

end Letters.Localization

namespace Letters.Channel

open Comparison Separation Letters.Localization Filter Real

variable {g E : ℝ} {k N : ℕ}

private theorem scaled_heat (c : ℝ) (hk : 1 ≤ k) (hN : (1 : ℝ) ≤ N)
    {l : ℝ} (hl : 1 ≤ l) (hl' : l ≤ 2) :
    c * log (l * P k N) / √((N : ℝ) ^ 6) ≤ (|c| * k) * ((N : ℝ)⁻¹) ^ 2 := by
  have hn := zero_lt_one.trans_le hN
  have hl0 := zero_lt_one.trans_le hl
  have hp : 1 ≤ P k N := one_le_pow₀ hN
  have hs : √((N : ℝ) ^ 6) = (N : ℝ) ^ 3 := by
    rw [show 6 = 3 * 2 by decide, pow_mul, sqrt_sq (by positivity)]
  have ha : log l ≤ (k : ℝ) := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [log_le_sub_one_of_pos hl0]
  have hb : log (l * P k N) ≤ k * (N : ℝ) := by
    rw [log_mul hl0.ne' (zero_lt_one.trans_le hp).ne', P, log_pow]
    linarith only [ha, mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hn) (Nat.cast_nonneg k)]
  rw [hs]
  calc
    _ ≤ |c| * (k * (N : ℝ)) / (N : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul (le_abs_self _) hb
        (log_nonneg (one_le_mul_of_one_le_of_one_le hl hp)) (abs_nonneg _)) (by positivity)
    _ = _ := by field_simp

/-- All short-letter bounds with a common real scale factor. The shift
tail still uses the original power P, as required after rescaling. -/
theorem eventually_scaled_scales (hg : 1 / 4 ≤ g) (hg1 : g < 1)
    (hk : 4194304 ≤ k) (hE : 0 < E) :
    ∀ᶠ N in atTop, ∀ l : ℝ, 1 ≤ l → l ≤ 2 → ScaledScales g k E N l := by
  have hg0 : 0 < g := by linarith
  have hc := lossCoeff_pos hg0 hg1 (by unfold η; positivity : 0 ≤ η k)
  filter_upwards [eventually_scales hg hg1 hk hE,
    eventually_scaled_regime (g := g) (η k) (by omega : 60 ≤ k),
    eventually_ge_atTop 1] with N h hr hN
  intro l hl hl'
  have hl0 := zero_lt_one.trans_le hl
  have hreg := hr l hl hl'
  have hp := mul_pos hl0 h.hP
  have hq := mul_pos hl0 h.hQ
  have hp' := le_mul_of_one_le_left h.hP.le hl
  have hq' := le_mul_of_one_le_left h.hQ.le hl
  have he : l * Q k N / (l * P k N) = Q k N / P k N := mul_div_mul_left _ _ hl0.ne'
  have h9 := (rpow_le_rpow_iff_of_neg hp h.hP (by norm_num : (-9 / 20 : ℝ) < 0)).mpr hp'
  refine ⟨h.hP, hp, hq, ?_, ?_, h.ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [he]
  · exact h.hδ
  · exact h.δ_le_one
  · exact h.tδ
  · exact (one_div_le_one_div_of_le h.hQ hq').trans h.invQ
  · exact h9.trans h.power9
  · exact h.power15
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    refine le_trans (le_mul_of_one_le_left
      (div_nonneg (mul_nonneg hc.le (log_nonneg hreg.pone)) hq.le) hk1) ?_
    exact hreg.divergence.trans
      ((rpow_le_rpow_of_exponent_le hreg.pone (by norm_num : -(1 : ℝ) / 2 ≤ -9 / 20)).trans
        (h9.trans h.power9))
  · have hh : Q k N / P k N = (N : ℝ)⁻¹ := by
      rw [Scaling.pq (by omega : 3 ≤ k)]
      have hq0 := h.hQ
      field_simp
    rw [hh]
    exact scaled_heat _ (by omega) (by exact_mod_cast hN) hl hl'
  · have hh : l * Q k N * (1 + (Q k N / P k N) ^ 8) / (g * (l * P k N)) =
        Q k N * (1 + (Q k N / P k N) ^ 8) / (g * P k N) := by
      rw [mul_assoc, mul_left_comm g, mul_div_mul_left _ _ hl0.ne']
    rw [hh]
    exact (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity)
      (mul_pos (sq_pos_of_pos hg0) h.hP) (mul_le_mul_of_nonneg_left hp' (sq_nonneg _)))).trans
        h.logBound
  · exact h.small

end Letters.Channel
