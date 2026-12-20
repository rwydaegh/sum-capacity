import Letters.FiniteChannel
import Letters.CenterChannel
import Letters.Localization
import Letters.Admission

/-! From a centered finite-state estimate to a bound on the closed HK region.
The affine function uses the budget powers, even when a public state exceeds
either budget. Quantizing the two inputs preserves the same eight bounds
in the limit. No approximation of the space of public states is needed. -/
noncomputable section

namespace Letters.Channel

open MeasureTheory Filter Averaging Price Comparison Letters.Localization Sharp Separation

variable {a b g e p q cost : ℝ} {d : ℕ}

/-- Only the individual high-price, finite, centered letters need an estimate.
The index n is their actual dimension and d the maximum permitted dimension. -/
def FiniteTest (a b g e p q cost : ℝ) (d : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ d → ∀ x y : Input n,
    (Set.range x.X).Finite → (Set.range y.X).Finite →
    (Set.range x.label).Finite → (Set.range y.label).Finite →
    (∫ ω, x.X ω ∂x.μ) = 0 → (∫ ω, y.X ω ∂y.μ) = 0 →
    let r := rows a b x y
    let l := Λ g p q x.power y.power
    l - 5*C g/p ≤ F g e q r.S r.T r.D →
    F g e q r.S r.T r.D ≤ l - cost

theorem finite_test_bound (hg : 0 < g) (hg1 : g < 1) (he : 0 ≤ e)
    (hp : 0 < p) (hq : |γ g e| + m g e < q) (hd : 0 < d)
    (hc : cost ≤ 5*C g/p) (h : FiniteTest a b g e p q cost d) :
    H (laws a b d) p q ≤ Comparison.ref g p q - cost / 4 := by
  have hq₀ := lt_trans (add_pos_of_nonneg_of_pos (abs_nonneg _) (m_pos hg hg1 he)) hq
  let u := (B₁ g p q)⁻¹ + g / B₂ g p q
  let v := g / B₁ g p q + (B₂ g p q)⁻¹
  let c := 4 * Comparison.ref g p q - u*p - v*q - cost
  obtain ⟨hu,hv⟩ := slopes_pos hg hp.le hq₀.le
  refine H_le hg hg1 he hq hu.le hv.le ?_ (region_nonempty a b hd hp.le hq₀.le)
  intro s hs _
  filter_upwards [hs] with w hw
  obtain ⟨n,hn,hnd,x,y,hr,hx,hy⟩ := hw
  rw [hr,hx,hy]
  have hxy : F g e q (rows a b x y).S (rows a b x y).T (rows a b x y).D ≤
      c + u * x.power + v * y.power := by
    refine affine_of_finite (affine_of_centered_finite hu.le hv.le ?_) x y
    intro X Y hx hy hw hz hX hY
    have h₀ := h n hn hnd X Y hx hy hw hz hX hY
    dsimp only at h₀
    have h₁ : F g e q (rows a b X Y).S (rows a b X Y).T (rows a b X Y).D ≤
        Λ g p q X.power Y.power - cost := by
      exact (le_total _ _).elim (fun hl => hl.trans (sub_le_sub_left hc _)) h₀
    rw [affine_form] at h₁
    exact h₁.trans_eq (by unfold c u v; ring)
  exact hxy.trans_eq (by unfold c u v; ring)

/-- The state estimate may use a threshold depending on the exponent,
the tested length limit and the tolerance, but not on the input law. -/
def ShortTest (a b g : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 0 < d → 128*d ≤ k → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, FiniteTest a b g (Separation.η k) (P k n) (Q k n)
      ((4*C g/(1+Separation.η k) - ε) / P k n) d

theorem short_estimate (hg : 0 < g) (hg1 : g < 1) (hs : ShortTest a b g) :
    ShortEstimate (value (laws a b)) g := by
  filter_upwards [hs, eventually_ge_atTop 2] with k hk hk2
  intro j hj hjk ε hε
  have hq : Tendsto (Q k) atTop atTop :=
    (tendsto_pow_atTop (by omega : k - 1 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : 0 ≤ Separation.η k := by unfold Separation.η; positivity
  filter_upwards [hk j hj hjk (4*ε) (by positivity),
    hq.eventually (eventually_gt_atTop (|γ g (Separation.η k)| + m g (Separation.η k))),
    eventually_gt_atTop 0] with n hn hweights hn0
  have hp : 0 < P k n := by unfold P; positivity
  have hc := C_pos hg hg1
  have hu : 4*C g/(1+Separation.η k) ≤ 4*C g :=
    div_le_self (by positivity) (by linarith)
  have hc' : (4*C g/(1+Separation.η k) - 4*ε)/P k n ≤ 5*C g/P k n :=
    div_le_div_of_nonneg_right (by linarith) hp.le
  have hbound := finite_test_bound hg hg1 he hp hweights hj hc' hn
  change C g/(1 + Separation.η k) - ε ≤ P k n * (Comparison.ref g (P k n) (Q k n) -
    H (laws a b j) (P k n) (Q k n))
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hbound (Comparison.ref g (P k n) (Q k n))) hp.le
  rw [sub_sub_cancel, ← mul_div_assoc, mul_div_cancel₀ _ hp.ne', mul_div_assoc 4 (C g)] at hmul
  linarith only [hmul]

end Letters.Channel
