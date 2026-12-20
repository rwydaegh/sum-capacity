import Letters.Scales

/-! Scale comparisons at the smoothing variance P^0.04. A fixed
localization constant M can be chosen independently of the constant
obtained by the price argument. The threshold is uniform over states. -/

noncomputable section

namespace Letters.Channel.Printed

open Filter Real Comparison Separation Letters.Localization
open scoped Topology

variable {g M : ℝ} {k N : ℕ}

def heat (k N : ℕ) := P k N ^ (0.04 : ℝ)

def ratio (k N : ℕ) := Q k N / P k N

/-- The extra small-power conditions specific to the smoothing time.
The old scale estimates provide only auxiliary comparisons of powers. -/
structure Bounds (g M : ℝ) (k N : ℕ) : Prop where
  large : Large g (η k) (P k N) (Q k N)
  δpos : 0 < ratio k N
  δle : ratio k N ≤ 1
  invQ : 1 / Q k N ≤ ratio k N ^ 8
  power9 : P k N ^ (-(9 : ℝ) / 20) ≤ ratio k N ^ 8
  power15 : P k N ^ (-0.15 : ℝ) ≤ ratio k N ^ 2
  ht : 2 ≤ heat k N
  localization : (k : ℝ) * (M * log (P k N) / Q k N) ≤ N / Q k N
  divergence : (N : ℝ) / Q k N ≤ P k N ^ (-(1 : ℝ) / 2)
  covariance : 18 / (1 - g) * (P k N / Q k N) * √((N : ℝ) / Q k N) ≤
    P k N ^ (-(9 : ℝ) / 20)
  noise : heat k N / Q k N ≤ ratio k N ^ 2
  logBound : ratio k N ^ 8 + Q k N * (1 + ratio k N ^ 8) / (g * P k N) +
      heat k N / (g ^ 2 * P k N) ≤ log (1 + η k)
  warm : M * log (P k N) / √(heat k N) ≤ ratio k N ^ 2

private theorem log_budget (k : ℕ) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, M * log (P k N) ≤ N := by
  have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (M * k)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with N h hN
  change M * k * (log (N : ℝ) / N) < 1 at h
  rw [← mul_div_assoc, div_lt_one (by positivity)] at h
  rw [P, log_pow, ← mul_assoc]
  exact h.le

private theorem exponents (hk : 4194304 ≤ k) (hN : (1 : ℝ) ≤ N) :
    (N : ℝ) / Q k N ≤ P k N ^ (-(1 : ℝ) / 2) ∧
    (N : ℝ) * N * √((N : ℝ) / Q k N) ≤ P k N ^ (-(9 : ℝ) / 20) ∧
    (N : ℝ) ^ 6 ≤ heat k N := by
  have hn := zero_lt_one.trans_le hN
  have hc : (150 : ℝ) ≤ k := by exact_mod_cast (show 150 ≤ k by omega)
  have he : (N : ℝ) / Q k N = (N : ℝ) ^ (2 - (k : ℝ)) := by
    rw [show 2 - (k : ℝ) = 1 - ((k - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring,
      rpow_sub_natCast hn.ne', rpow_one]
    rfl
  unfold heat
  rw [he, P, ← rpow_natCast_mul hn.le, ← rpow_natCast_mul hn.le,
    ← rpow_natCast_mul hn.le, sqrt_eq_rpow, ← rpow_mul hn.le,
    mul_comm ((N : ℝ) * N), ← mul_assoc, ← rpow_add_one hn.ne', ← rpow_add_one hn.ne',
    ← rpow_natCast (N : ℝ) 6]
  refine ⟨?_, ?_, ?_⟩ <;> apply rpow_le_rpow_of_exponent_le hN <;> push_cast <;> linarith only [hc]

theorem heat_small {p : ℝ} (hp : 1 ≤ p) :
    p ^ (0.04 : ℝ) * p ^ (-(1 : ℝ) / 2) ≤ p ^ (-0.15 : ℝ) := by
  rw [← rpow_add (zero_lt_one.trans_le hp)]
  exact rpow_le_rpow_of_exponent_le hp (by norm_num)

private theorem reserve {p q t : ℝ} (hg : 0 < g) (hp : 0 < p) (hq : 0 < q)
    (hd : q / p ≤ 1) (ht : t / q ≤ (q / p) ^ 2) :
    (q / p) ^ 8 + q * (1 + (q / p) ^ 8) / (g * p) + t / (g ^ 2 * p) ≤
      (1 + 2 / g + 1 / g ^ 2) * (q / p) := by
  have h8 : (q / p) ^ 8 ≤ q / p := pow_le_of_le_one (div_nonneg hq.le hp.le) hd (by decide)
  have hq' := (div_le_one hq).mp (ht.trans (pow_le_one₀ (div_nonneg hq.le hp.le) hd))
  calc
    _ ≤ q / p + q * 2 / (g * p) + q / (g ^ 2 * p) := by
      refine add_le_add (add_le_add h8 ?_) (div_le_div_of_nonneg_right hq' (by positivity))
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [h8, hd]) hq.le) (by positivity)
    _ = _ := by ring

/-- For fixed k and M a single threshold in N enforces all the scales.
In particular, the localization error stays small after multiplication
by P^0.04, even before any smoothing estimates are applied. -/
theorem eventually_bounds (hg : 1 / 4 ≤ g) (hg1 : g < 1)
    (hk : 4194304 ≤ k) (M : ℝ) : ∀ᶠ N in atTop, Bounds g M k N := by
  have hg0 : 0 < g := by linarith
  have hk0 : 0 < k := by omega
  have he : 0 < η k := by unfold η; positivity
  have hl : 0 < log (1 + η k) := log_pos (by linarith only [he])
  have hc : 0 < 1 + 2 / g + 1 / g ^ 2 := by positivity
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_scales hg hg1 hk (div_pos hl hc),
    eventually_regime (g := g) (η k) (show 60 ≤ k by omega), hn.eventually (eventually_ge_atTop 1),
    hn.eventually (eventually_ge_atTop (18 / (1 - g))),
    log_budget k M, log_budget k (k * M)] with N h hreg hN hC hm hm'
  have hn0 := zero_lt_one.trans_le hN
  have hP := h.hP
  have hQ := h.hQ
  have hr : Q k N / P k N = (N : ℝ)⁻¹ := by
    rw [Scaling.pq (by omega : 3 ≤ k)]
    field_simp
  have hratio : P k N / Q k N = N := by
    rw [Scaling.pq (by omega : 3 ≤ k), mul_div_cancel_right₀ _ hQ.ne']
  obtain ⟨hd, hv, ht⟩ := exponents hk hN
  have htime := h.ht.trans ht
  have htime' : 0 ≤ heat k N := by linarith
  have hnoise : heat k N / Q k N ≤ (Q k N / P k N)^2 := by
    have hu := (div_le_div_of_nonneg_right hN hQ.le).trans hd
    rw [← mul_one_div (heat k N)]
    exact (mul_le_mul_of_nonneg_left hu htime').trans ((heat_small hreg.pone).trans h.power15)
  refine ⟨hreg.toLarge, h.hδ, h.δ_le_one, h.invQ, h.power9, h.power15, htime, ?_, hd, ?_,
    hnoise, ?_, ?_⟩
  · rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right hm' hQ.le
  · rw [hratio]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hn0.le)
      (sqrt_nonneg _)).trans hv
  · refine (reserve hg0 hP hQ h.δ_le_one hnoise).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp h.small
  · have hs : (N : ℝ) ^ 3 ≤ √(heat k N) := by
      refine le_sqrt_of_sq_le ?_
      rw [← pow_mul]
      exact ht
    rw [ratio, hr]
    exact (div_le_div_of_nonneg_right hm (sqrt_nonneg _)).trans
      ((div_le_div_of_nonneg_left hn0.le (by positivity) hs).trans_eq (by field_simp))

namespace Bounds

variable (h : Bounds g M k N)
include h

theorem hP : 0 < P k N := h.large.qpos.trans_le h.large.ordered

theorem localized {e : ℝ} (he : e ≤ M * log (P k N) / Q k N) (he₀ : 0 ≤ e)
    {n : ℕ} (hnk : n ≤ k) :
    (n : ℝ) * e ≤ N / Q k N :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast hnk : (n : ℝ) ≤ k) he₀).trans
    ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans h.localization)

theorem loss_bounds {e : ℝ} (he : e ≤ M * log (P k N) / Q k N) (he₀ : 0 ≤ e)
    (hk : 0 < k) : e ≤ ratio k N ^ 8 ∧ heat k N * e ≤ ratio k N ^ 2 := by
  have hd : e ≤ P k N ^ (-(1 : ℝ) / 2) := by
    simpa only [Nat.cast_one, one_mul] using
      (h.localized he he₀ (show 1 ≤ k from hk)).trans h.divergence
  have ht := h.ht
  exact ⟨hd.trans ((rpow_le_rpow_of_exponent_le h.large.pone
    (by norm_num : -(1 : ℝ) / 2 ≤ -9 / 20)).trans h.power9),
    (mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ heat k N)).trans
      ((heat_small h.large.pone).trans h.power15)⟩

theorem inactive_costs (hg : 1 / 4 ≤ g) :
    ratio k N ^ 8 + 2 * heat k N / (g ^ 2 * Q k N) ≤ 33 * ratio k N ^ 2 ∧
    ratio k N ^ 8 + 2 * heat k N / (g ^ 2 * P k N) ≤ 33 * ratio k N ^ 2 := by
  have hg0 : 0 < g := by linarith
  have hQ := h.large.qpos
  have ht : 0 ≤ heat k N := le_trans (by norm_num) h.ht
  have h8 : ratio k N ^ 8 ≤ ratio k N ^ 2 :=
    pow_le_pow_of_le_one h.δpos.le h.δle (by decide)
  have he : 2 / g^2 ≤ 32 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hh := mul_le_mul he h.noise (div_nonneg ht hQ.le) (by norm_num)
  rw [div_mul_div_comm] at hh
  have hu := add_le_add h8 hh
  have hl : ratio k N ^ 8 + 2 * heat k N / (g ^ 2 * Q k N) ≤ 33 * ratio k N ^ 2 := by
    linarith only [hu]
  exact ⟨hl, le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (mul_le_mul_of_nonneg_left h.large.ordered (sq_nonneg _)))) hl⟩

end Bounds

end Letters.Channel.Printed

