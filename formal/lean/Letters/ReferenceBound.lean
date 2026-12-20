import Letters.PrivateLabels
import Letters.CenterChannel
import Letters.LongChannel

/-! The reference bound for every allowed dimension, including mixtures of
states with different powers. The gain parameter is the square of either
cross coefficient. This bound does not yet include the loss at order 1/P. -/
noncomputable section

namespace Letters.Channel

open MeasureTheory Averaging Price Comparison Letters.Localization Sharp Separation
variable {a b g p q : ℝ} {d n : ℕ}

theorem state_reference (ha : a^2 = g) (hb : b^2 = g) (hg : 1/4 ≤ g) (hg1 : g ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : 0 < n) (x y : Input n) :
    (rows a b x y).S + (rows a b x y).T ≤ Λ g p q x.power y.power := by
  have he := OutputDivergence.affine hn x.centered y.centered x.centered_mean
    y.centered_mean ha hb hp hq
  rw [rows_centered] at he
  have hΔ := PrivateLabels.gap_nonneg x.centered y.centered ha hb hg hg1 hn
  have hh := OutputDivergence.loss_nonneg a x.centered y.centered (B₁ g p q)
  have hj := OutputDivergence.loss_nonneg b y.centered x.centered (B₂ g p q)
  refine le_trans (b := Λ g p q x.centered.power y.centered.power)
    (by linarith only [he,hΔ,hh,hj]) ?_
  obtain ⟨hu,hv⟩ := slopes_pos (show 0 < g by linarith) hp hq
  rw [affine_form, affine_form g p q x.power]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub_right x.centered_power_le p) hu.le))
    (mul_le_mul_of_nonneg_left (sub_le_sub_right y.centered_power_le q) hv.le)

theorem scheme_reference (ha : a^2 = g) (hb : b^2 = g) (hg : 1/4 ≤ g) (hg1 : g ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) {s : Scheme.{0}} (hs : s ∈ laws a b d)
    (hf : Feasible s p q) :
    (average s).S + (average s).T ≤ 4 * Comparison.ref g p q := by
  let u := (B₁ g p q)⁻¹ + g / B₂ g p q
  let v := g / B₁ g p q + (B₂ g p q)⁻¹
  obtain ⟨hu,hv⟩ := slopes_pos (show 0 < g by linarith) hp hq
  have hS : Integrable (fun h => (s.x h).S) s.μ := s.int_d₁.add s.int_a₂
  have hT : Integrable (fun h => (s.x h).T) s.μ := s.int_d₂.add s.int_a₁
  have hi := (s.int_p.sub' (integrable_const p)).const_mul u
  have hj := (s.int_q.sub' (integrable_const q)).const_mul v
  have h₀ : Integrable (fun _ => 4 * Comparison.ref g p q) s.μ := integrable_const _
  have h := integral_mono_ae (hS.fun_add hT) ((h₀.fun_add hi).fun_add hj) (by
    filter_upwards [hs] with z hz
    obtain ⟨m,hm,_,x,y,hrow,hx,hy⟩ := hz
    rw [hrow,hx,hy]
    exact (state_reference ha hb hg hg1 hp hq hm x y).trans_eq (affine_form ..))
  rw [integral_add hS hT, integral_add (h₀.fun_add hi) hj, integral_add h₀ hi,
    integral_const_mul u, integral_const_mul v,
    integral_sub s.int_p (integrable_const p), integral_sub s.int_q (integrable_const q)] at h
  simp only [Rows.S, Rows.T, integral_add s.int_d₁ s.int_a₂, integral_add s.int_d₂ s.int_a₁,
    integral_const, probReal_univ, one_smul] at h
  exact h.trans ((add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hv.le
    (sub_nonpos.mpr hf.2))).trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hu.le (sub_nonpos.mpr hf.1))))

theorem reference_bound (ha : a^2 = g) (hb : b^2 = g) (hg : 1/4 ≤ g) (hg1 : g ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 < d) :
    value (laws a b) d p q ≤ Comparison.ref g p q := by
  have hsub : region (laws a b d) p q ⊆
      {z : ℝ × ℝ | z.1 + z.2 ≤ Comparison.ref g p q} := by
    rintro _ ⟨s,hs,hf,r,hr,rfl⟩
    change r.pair.1 + r.pair.2 ≤ _
    rw [Rates.pair_sum]
    linarith only [hr.sum_le_S,hr.sum_le_T,scheme_reference ha hb hg hg1 hp hq hs hf]
  refine csSup_le ((region_nonempty a b hd hp hq).closure.image _) ?_
  rintro _ ⟨z,hz,rfl⟩
  exact closure_minimal hsub (isClosed_le (continuous_fst.add continuous_snd) continuous_const) hz

end Letters.Channel
