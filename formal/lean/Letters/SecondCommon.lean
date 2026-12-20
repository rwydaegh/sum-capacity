import Letters.FirstCommon
import Letters.ActiveCap
import Letters.AxisPower

/-! Common information at the second receiver. A Gaussian comparison at
variance g²P bounds the output entropy. The tangent at g²Q(1+η) bounds
the subtracted entropy using the active Fisher trace. The argument
includes an empty active set. -/
noncomputable section

namespace Letters.Channel

open Real MeasureTheory Entropy ShiftLaw Comparison Finset

variable {n K N : ℕ} {a b g t ε : ℝ}

private theorem active_cost {p q η d k I J E : ℝ}
    (hg : 0 < g) (hp : 0 < p) (hq : 0 < q) (hη : 0 < 1 + η) (hd : 0 < d)
    (hE : E ≤ k * (g^2*p*(1+ε) + g*q*(1+ε)))
    (h : 2 * I ≤ k * (log ((g^2*p) / (g^2*q*(1+η))) - 1) + g^2*q*(1+η)*J +
      (E - k * (g^2*p - t)) / (g^2*p)) :
    2 / d * I ≤ k / d * (log (p/q) - log (1+η) - 1 + ε +
      q*(1+ε)/(g*p) + t/(g^2*p)) + g*(1+η)*(g*q*(J/d)) := by
  have he : log ((g^2*p) / (g^2*q*(1+η))) = log (p/q) - log (1+η) := by
    rw [← log_div (by positivity) hη.ne']
    congr 1
    field_simp
  rw [he] at h
  have hu := h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub hE le_rfl) (by positivity)))
  rw [div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right hu hd.le).trans_eq ?_
  field_simp
  ring

/-- The active and inactive bounds use the same split and the same
reference variance. All covariance and noise errors remain explicit. -/
theorem second_common (x y : Input n)
    (hx : (Set.range x.X).Finite) (hy : (Set.range y.X).Finite)
    (hw : (Set.range x.label).Finite) (hv : (Set.range y.label).Finite)
    (hn : 0 < n) (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg' : g ≤ 1)
    (hP : 0 < P K N) (hQ : 0 < Q K N) (ht : 1 ≤ t)
    (hx0 : (∫ w, x.X w ∂x.μ) = 0) (hy0 : (∫ w, y.X w ∂y.μ) = 0)
    (hc : ‖(P K N)⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)‖ +
      ‖(Q K N)⁻¹ • y.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ ε)
    (e : OrthonormalBasis (Fin n) ℝ (Space n)) (s : Finset (Fin n)) :
    let u := x.sender hx hw
    let v := y.sender hy hv
    let β₁ := ((n - s.card : ℕ) : ℝ) / n
    let β₂ := (s.card : ℝ) / n
    let J := fun r => (∑ i ∈ s, (v.mul (√g)).projected r (e i)) / n
    v.commonTerm u b a ≤ Price.L g + β₁ * log (g^2 * P K N) +
      (t - 1) * J 1 + β₁ * (ε + 2*t/(g^2 * P K N)) +
      β₂ * (log (P K N / Q K N) - log (1 + Separation.η K) - 1 + ε +
        Q K N * (1 + ε) / (g * P K N) + t / (g^2 * P K N)) +
      g * (1 + Separation.η K) * (g * Q K N * J t) := by
  intro u v β₁ β₂ J
  have hC := mul_pos (pow_pos hg 2) hP
  have hη : 0 < 1 + Separation.η K := by unfold Separation.η; positivity
  have hB := mul_pos (mul_pos (pow_pos hg 2) hQ) hη
  have ht' := zero_lt_one.trans_le ht
  have hi := AxisPower.inactive_bound (ScoreAxes.coords e s) x hx hw hx0 hb hP
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hc)
  dsimp only at hi
  rw [mul_assoc _ (g^2) (P K N)] at hi
  have hd := commonTerm_split v u hn hg hg' ha ht e s hC hi
  have he := AxisPower.active_bound (ScoreAxes.coords e s) x y hx hy hw hv hx0 hy0 hb hP hQ hc
  have h := observedInfo_average_cap_error (ScoreAxes.coords e s)
    u.marginal ((√g * b) • u.X) v.r v.q (fun _ => √g • v.X) (sqrt_pos.mpr ht') hB hC
  rw [sq_sqrt ht'.le, show Module.finrank ℝ (Space s.card) = s.card by simp [Space]] at h
  have hu := active_cost hg hP hQ hη (Nat.cast_pos.mpr hn) he h
  rw [add_assoc _ (β₂ * _) (g * (1 + Separation.η K) * (g * Q K N * J t))]
  refine hd.trans (add_le_add le_rfl ?_)
  unfold J
  rw [(v.mul (√g)).projected_axes ht' e s]
  exact hu

/-- For sufficiently small covariance and relative noise errors, the
extra logarithmic term pays for all the active-coordinate errors. -/
theorem second_common_small (x y : Input n)
    (hx : (Set.range x.X).Finite) (hy : (Set.range y.X).Finite)
    (hw : (Set.range x.label).Finite) (hv : (Set.range y.label).Finite)
    (hn : 0 < n) (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg' : g ≤ 1)
    (hP : 0 < P K N) (hQ : 0 < Q K N) (ht : 1 ≤ t)
    (hx0 : (∫ w, x.X w ∂x.μ) = 0) (hy0 : (∫ w, y.X w ∂y.μ) = 0)
    (hc : ‖(P K N)⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)‖ +
      ‖(Q K N)⁻¹ • y.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ ε)
    (hsmall : ε + Q K N * (1 + ε) / (g * P K N) + t / (g^2 * P K N) ≤
      log (1 + Separation.η K))
    (e : OrthonormalBasis (Fin n) ℝ (Space n)) (s : Finset (Fin n)) :
    let u := x.sender hx hw
    let v := y.sender hy hv
    let β₁ := ((n - s.card : ℕ) : ℝ) / n
    let β₂ := (s.card : ℝ) / n
    let J := fun r => (∑ i ∈ s, (v.mul (√g)).projected r (e i)) / n
    v.commonTerm u b a ≤ Price.L g + β₁ * log (g^2 * P K N) +
      (t - 1) * J 1 + β₁ * (ε + 2*t/(g^2 * P K N)) +
      β₂ * (log (P K N / Q K N) - 1) +
      g * (1 + Separation.η K) * (g * Q K N * J t) := by
  intro u v β₁ β₂ J
  have hβ : 0 ≤ β₂ := by unfold β₂; positivity
  have h := second_common x y hx hy hw hv hn ha hb hg hg' hP hQ ht hx0 hy0 hc e s
  refine h.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ)) le_rfl)
  linarith only [hsmall]

end Letters.Channel

