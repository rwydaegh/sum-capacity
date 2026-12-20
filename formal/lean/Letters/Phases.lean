import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Three-phase balancing in §3.5. The limits below use only the leading terms
of the entropy estimates. The two cancellations hold at finite block length. -/

open Filter
open scoped Topology

namespace Letters.Phases

noncomputable def ratio (zR zE : ℝ) : ℝ := -zR / zE

def denom (t₀ tR tE v : ℝ) : ℝ := t₀ - tR + v * (t₀ - tE)

noncomputable def theta (t₀ tR tE v : ℝ) : ℝ := t₀ / denom t₀ tR tE v

def mix (θ v b₀ bR bE : ℝ) : ℝ :=
  (1 - (1 + v) * θ) * b₀ + θ * bR + v * θ * bE

theorem mass_sum (θ v : ℝ) : (1 - (1 + v) * θ) + θ + v * θ = 1 := by ring

theorem balance_z (θ zR zE : ℝ) (hz : zE ≠ 0) :
    mix θ (ratio zR zE) 0 zR zE = 0 := by
  unfold mix ratio
  field_simp
  ring

theorem balance_t (t₀ tR tE v : ℝ) (hd : denom t₀ tR tE v ≠ 0) :
    mix (theta t₀ tR tE v) v t₀ tR tE = 0 := by
  rw [show mix (theta t₀ tR tE v) v t₀ tR tE =
    t₀ - theta t₀ tR tE v * denom t₀ tR tE v by unfold mix denom; ring]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hd).symm

theorem deficit (θ v b₀ bR bE : ℝ) :
    b₀ - mix θ v b₀ bR bE = θ * ((b₀ - bR) + v * (b₀ - bE)) := by
  unfold mix
  ring

theorem scaled_deficit (N Q U L V θ v b₀ bR bE : ℝ) (hb : b₀ = 4 * U - L + V) :
    N * Q * (U - mix θ v b₀ bR bE / 4) =
      N * Q / 4 * (L - V) + N * θ / 4 * (Q * (b₀ - bR) + v * (Q * (b₀ - bE))) := by
  rw [hb]
  unfold mix
  ring

/-- All three masses are strictly positive and the exact differences cancel. -/
def Balanced (θ v t₀ tR tE zR zE : ℝ) : Prop :=
  0 < θ ∧ 0 < v * θ ∧ 0 < 1 - (1 + v) * θ ∧
  mix θ v t₀ tR tE = 0 ∧ mix θ v 0 zR zE = 0

/-- At fixed block length, tR + v * tE < 0 ensures positive reference mass. -/
theorem balanced_of_signs (t₀ tR tE zR zE : ℝ) (ht : 0 < t₀)
    (hR : zR < 0) (hE : 0 < zE) (hm : tR + ratio zR zE * tE < 0) :
    Balanced (theta t₀ tR tE (ratio zR zE)) (ratio zR zE) t₀ tR tE zR zE := by
  let v := ratio zR zE
  have hv : 0 < v := div_pos (neg_pos.mpr hR) hE
  have hlt : (1 + v) * t₀ < denom t₀ tR tE v := by
    apply sub_pos.mp
    rw [show denom t₀ tR tE v - (1 + v) * t₀ = -(tR + v * tE) by unfold denom; ring]
    exact neg_pos.mpr hm
  have hd := lt_trans (mul_pos (add_pos zero_lt_one hv) ht) hlt
  have hp := div_pos ht hd
  refine ⟨hp, mul_pos hv hp, sub_pos.mpr ?_, balance_t _ _ _ _ hd.ne', balance_z _ _ _ hE.ne'⟩
  rw [theta, ← mul_div_assoc]
  exact (div_lt_one hd).mpr hlt

/-- In the paper, a = 1/g - g and N * r = 2 log M. -/
theorem weight_limits (N r t₀ tR tE zR zE : ℕ → ℝ) {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hN : Tendsto N atTop atTop) (hNr : Tendsto (fun n => N n * r n) atTop atTop)
    (ht : Tendsto (fun n => N n * t₀ n) atTop (𝓝 a))
    (hR : Tendsto tR atTop (𝓝 (-2 * L)))
    (hZ : Tendsto zR atTop (𝓝 (-L)))
    (hE : Tendsto (fun n => zE n / r n) atTop (𝓝 1))
    (hd : Tendsto (fun n => (t₀ n - tE n) / r n) atTop (𝓝 0)) :
    let v := fun n => ratio (zR n) (zE n)
    let θ := fun n => theta (t₀ n) (tR n) (tE n) (v n)
    Tendsto (fun n => v n * r n) atTop (𝓝 L) ∧
    Tendsto (fun n => N n * θ n) atTop (𝓝 (a / (2 * L))) ∧
    Tendsto θ atTop (𝓝 0) ∧
    Tendsto (fun n => v n * θ n) atTop (𝓝 0) ∧
    Tendsto (fun n => 1 - (1 + v n) * θ n) atTop (𝓝 1) ∧
    ∀ᶠ n in atTop, Balanced (θ n) (v n) (t₀ n) (tR n) (tE n) (zR n) (zE n) := by
  intro v θ
  have hn := hN.eventually (eventually_gt_atTop 0)
  have hr : ∀ᶠ n in atTop, 0 < r n := by
    filter_upwards [hn, hNr.eventually (eventually_gt_atTop 0)] with n h hn'
    exact pos_of_mul_pos_right hn' h.le
  have hz : ∀ᶠ n in atTop, 0 < zE n := by
    filter_upwards [hr, hE.eventually (lt_mem_nhds zero_lt_one)] with n h he
    exact (div_pos_iff_of_pos_right h).mp he
  have hvr : Tendsto (fun n => v n * r n) atTop (𝓝 L) := by
    simpa only [Pi.div_def, neg_neg, div_one, div_div_eq_mul_div, v, ratio, div_mul_eq_mul_div]
      using hZ.neg.div hE one_ne_zero
  have ht₀ : Tendsto t₀ atTop (𝓝 0) := by
    refine (ht.div_atTop hN).congr' ?_
    filter_upwards [hn] with n h using mul_div_cancel_left₀ _ h.ne'
  have hc : Tendsto (fun n => v n * (t₀ n - tE n)) atTop (𝓝 0) := by
    rw [← mul_zero L]
    refine (hvr.mul hd).congr' ?_
    filter_upwards [hr] with n h
    rw [mul_assoc, mul_div_cancel₀ _ h.ne']
  have hden : Tendsto (fun n => denom (t₀ n) (tR n) (tE n) (v n)) atTop (𝓝 (2 * L)) := by
    simpa only [denom, zero_sub, neg_mul, neg_neg, add_zero] using (ht₀.sub hR).add hc
  have h2 := mul_pos zero_lt_two hL
  have hNθ : Tendsto (fun n => N n * θ n) atTop (𝓝 (a / (2 * L))) := by
    simpa only [Pi.div_def, θ, theta, mul_div_assoc] using ht.div hden h2.ne'
  have hθ : Tendsto θ atTop (𝓝 0) := by
    refine (hNθ.div_atTop hN).congr' ?_
    filter_upwards [hn] with n h using mul_div_cancel_left₀ _ h.ne'
  have hvθ : Tendsto (fun n => v n * θ n) atTop (𝓝 0) := by
    refine ((hvr.mul hNθ).div_atTop hNr).congr' ?_
    filter_upwards [hn, hr] with n h h'
    field_simp
  have hbase : Tendsto (fun n => 1 - (1 + v n) * θ n) atTop (𝓝 1) := by
    simpa only [add_mul, one_mul, add_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hθ.add hvθ)
  refine ⟨hvr, hNθ, hθ, hvθ, hbase, ?_⟩
  filter_upwards [hn, hr, hz, hden.eventually (lt_mem_nhds h2),
    hNθ.eventually (lt_mem_nhds (div_pos ha h2)), hvr.eventually (lt_mem_nhds hL),
    hbase.eventually (lt_mem_nhds zero_lt_one)] with n hn' hr' hz' hd' hθ' hv' hb
  have hp := pos_of_mul_pos_right hθ' hn'.le
  exact ⟨hp, mul_pos (pos_of_mul_pos_left hv' hr'.le) hp, hb,
    balance_t _ _ _ _ hd'.ne', balance_z _ _ _ hz'.ne'⟩

end Letters.Phases
