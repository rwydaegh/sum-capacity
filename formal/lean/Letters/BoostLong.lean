import Letters.LongChannel
import Letters.BoostScheme

/-! The long-letter estimate after increasing both powers by a common
factor. The choice of letter and the threshold on its length are uniform
over all factors between one and two. -/

noncomputable section

namespace Letters.BoostLong

open Filter Real Averaging Channel Comparison Price
open scoped Topology

variable {a b g p q r : ℝ} {k : ℕ}

private theorem log_scale {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) :
    log (1 + (1+r)*x + (1+r)*y) ≤ log (1+x+y) + log (1+r) := by
  rw [← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (by linarith only [hr])

/-- The reference increases by at most half the log of the power factor. -/
theorem reference (hg : 0 ≤ g) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    ref g ((1+r)*p) ((1+r)*q) ≤ ref g p q + log (1+r) / 2 := by
  unfold ref
  rw [mul_left_comm g (1+r) q, mul_left_comm g (1+r) p]
  linarith only [log_scale hp (mul_nonneg hg hq) hr, log_scale (mul_nonneg hg hp) hq hr]

/-- At power p, the loss from the noise term in the new common rate
is at most r/g after multiplication by p. -/
theorem common_loss (hg : 0 < g) (hp : 0 < p) (hr : 0 ≤ r) :
    p * (log (1+r) - log (1 + g * (r*p) / (1 + g*p))) ≤ r / g := by
  refine (mul_le_mul_of_nonneg_left (Boost.loss hg hp hr) hp.le).trans_eq ?_
  field_simp

/-- Compare the two losses without changing the normalization p. -/
theorem loss_le (hg : 0 < g) (hp : 0 < p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    {s t : ℝ} (ht : s + log (1 + g * (r*p) / (1 + g*p)) / 2 ≤ t) :
    p * (ref g ((1+r)*p) ((1+r)*q) - t) ≤ p * (ref g p q - s) + r / g := by
  have he := mul_le_mul_of_nonneg_left (sub_le_sub (reference hg.le hp.le hq hr) ht) hp.le
  linarith only [he, common_loss hg hp hr, div_nonneg hr hg.le]

/-- The reference phase carries mass tending to one at each fixed exponent. -/
theorem base_limit (hg : 0 < g) (hg1 : g < 1) (hk : 3 ≤ k) :
    let d := MarkedPhase.data g k (MarkedRows.row g k)
    Tendsto (fun n => 1 - (1 + (d n).v) * (d n).θ) atTop (𝓝 1) := by
  intro d
  have h := LongLetter.inputs hk hg hg1 (MarkedRows.valid hg hg1 hk)
  exact (Phases.weight_limits (fun n => (d n).N) (fun n => (d n).r)
    (fun n => (d n).base.t) (fun n => (d n).rev.t) (fun n => (d n).marked.t)
    (fun n => (d n).rev.z) (fun n => (d n).marked.z)
    h.ha h.hL h.size h.marks h.t₀ h.tR h.zR h.zE h.tE).2.2.2.2.1

open Scaling Separation

private theorem marked (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hk : 3 ≤ k) :
    ∀ᶠ n in atTop, ∃ u ∈ laws a b n, Feasible u (P k n) (Q k n) ∧
      Admission.Covers (average u) (MarkedRows.row g k n) := by
  have hσ : (a / √g)^2 = 1 := by rw [div_pow, ha, sq_sqrt hg.le, div_self hg.ne']
  have hτ : (b / √g)^2 = 1 := by rw [div_pow, hb, sq_sqrt hg.le, div_self hg.ne']
  filter_upwards [large hk, private_noise hk hg, eventually_gt_atTop 0] with n hl hw hn
  have hh := marked_witness hn hg (Detection.signal hl).1 hw.1 hw.2.1 hσ hτ
  rwa [div_mul_cancel₀ _ (sqrt_pos.mpr hg).ne', div_mul_cancel₀ _ (sqrt_pos.mpr hg).ne'] at hh

/-- A single split with an explicit marked law and enough weight on the
reference phase for every subsequent power increase. -/
theorem witness (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg1 : g < 1)
    (hk : 3 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1 ≤ Q k n ∧ Q k n ≤ P k n ∧
      ∃ (θ v : ℝ) (u : Scheme.{0}) (t : Rates), Shares θ v ∧
        1 - g^2 / 8 ≤ 1 - (1+v)*θ ∧ u ∈ laws a b n ∧ Feasible u (P k n) (Q k n) ∧
        Admission.Covers (average u) (MarkedRows.row g k n) ∧
        (Rows.blend θ v (GaussianRows.base g (P k n) (Q k n))
          (GaussianRows.rev g (P k n) (Q k n)) (MarkedRows.row g k n)).Allows t ∧
        P k n * (ref g (P k n) (Q k n) - t.sum) ≤
          C g - gain g / ((k : ℝ)-1) + ε := by
  have hw := (base_limit hg hg1 hk).eventually
    (lt_mem_nhds (show 1 - g^2 / 8 < 1 by exact sub_lt_self _ (by positivity)))
  filter_upwards [hw, eventually_shares hg hg1 hk, marked ha hb hg hk,
    MarkedRows.achievable_rows hg hg1 hk ε hε, (q_top hk).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with n hw' hs hm ht hq hn
  obtain ⟨u, hu, hp, hc⟩ := hm
  obtain ⟨t, ht, he⟩ := ht
  have hqp : Q k n ≤ P k n := by
    rw [pq hk]
    exact le_mul_of_one_le_left (zero_le_one.trans hq) (by exact_mod_cast hn)
  refine ⟨hq, hqp, _, _, u, t, hs, hw'.le, hu, hp, hc, ht, ?_⟩
  have hid : A g/4 + α g*m₀ g*(1+L g*β k) = C g - gain g / ((k : ℝ)-1) := by
    rw [gain_eq hg hg1, C, β]
    ring
  rw [hid] at he
  exact he

/-- The loss at the larger budgets, normalized by the original power. -/
def Estimate (a b g : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    P k n * (ref g ((1+r)*P k n) ((1+r)*Q k n) -
      Operational.sumCapacity a b ((1+r)*P k n) ((1+r)*Q k n)) ≤
        C g - gain g / ((k : ℝ)-1) + ε + r / g

/-- For every fixed exponent at least three, one length threshold
works for all real power factors in the closed interval [1,2]. -/
theorem estimate_of_three (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg1 : g < 1)
    (hk : 3 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      P k n * (ref g ((1+r)*P k n) ((1+r)*Q k n) -
        Operational.sumCapacity a b ((1+r)*P k n) ((1+r)*Q k n)) ≤
          C g - gain g / ((k : ℝ)-1) + ε + r / g := by
  filter_upwards [witness ha hb hg hg1 hk ε hε] with n hn
  obtain ⟨hq, hqp, θ, v, u, t, hs, hw, hu, hp, hc, ht, he⟩ := hn
  have hq' := zero_lt_one.trans_le hq
  intro r hr hr1
  have h := Boost.scheme ha hb hg hg1 hq hqp hr hr1 hs hw hu hp hc ht
  exact (loss_le hg (hq'.trans_le hqp) hq'.le hr h).trans (add_le_add_left he _)

/-- The operational loss estimate is uniform over power factors
between one and two, with the normalization at the original power. -/
theorem estimate (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg1 : g < 1) : Estimate a b g := by
  filter_upwards [eventually_ge_atTop 3] with k hk
  exact estimate_of_three ha hb hg hg1 hk

end Letters.BoostLong

