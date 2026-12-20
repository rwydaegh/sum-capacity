import Letters.SenderHeat
import Letters.InactiveCap
import Letters.AxisPower
import Letters.ChannelClipping

/-! Common information at the first receiver. The noise variance after
rescaling is t. The coordinate split and the finite common labels in the
private and common bounds are the same. -/
noncomputable section

namespace Letters

open Real MeasureTheory Entropy Channel ShiftLaw Comparison Finset

variable {n K N : ℕ} {a b g t ε : ℝ}

namespace Channel

/-- Apply the uniform shift bound to the second sender's actual marginal.
The label-dependent mixture in this application comes from the first sender. -/
theorem active_shift (u : Sender n) (y : Input n)
    (hy : (Set.range y.X).Finite) (hv : (Set.range y.label).Finite)
    (ha : a^2 = g) (hg : 0 < g) (ht : 1 ≤ t) (hs : ShiftEstimate a K N y hy)
    (e : OrthonormalBasis (Fin n) ℝ (Space n)) (s : Finset (Fin n)) :
    let v := y.sender hy hv
    let J := (∑ i ∈ s, (u.mul (√g)).projected t (e i)) / n
    2 / (n : ℝ) * (∑ w, u.r.prob w * observedInfo (ScoreAxes.coords e s) (√t)
        v.marginal ((√g * a) • v.X) (u.q w) (√g • u.X)) ≤
      g * (1 + Separation.η K) * (g * Q K N * J) + P K N ^ (-0.15 : ℝ) / n := by
  intro v J
  let _ := hy.fintype
  let σ := a / √g
  have hσ : |σ| = 1 := by
    rw [← sqrt_sq_eq_abs, show σ ^ 2 = 1 by
      rw [show σ = a / √g from rfl, div_pow, sq_sqrt hg.le, ha, div_self hg.ne'], sqrt_one]
  have hscale : σ * a^2 = √g * a := by
    unfold σ
    rw [ha, div_mul_eq_mul_div, div_eq_iff (sqrt_pos.mpr hg).ne']
    nlinarith only [congrArg (fun c => a*c) (sq_sqrt hg.le)]
  have hk : s.card < n + 1 := Nat.lt_succ_of_le (by simpa using s.card_le_univ)
  have he : 1 ≤ √t := one_le_sqrt.mpr ht
  have h := hs σ hσ ⟨s.card, hk⟩ (ScoreAxes.coords e s) (√t) he
    u.W u.I u.r u.q (fun _ => √g • u.X)
  dsimp only at h
  rw [hscale, ha, ← sender_marginal y hy hv] at h
  unfold J
  rw [(u.mul (√g)).projected_axes (zero_lt_one.trans_le ht) e s, Separation.η, ← one_div,
    ← mul_div_assoc]
  exact h

private theorem average_difference {W : Type} [Fintype W] (r : Law W) (f h : W → ℝ)
    {d c : ℝ} (hd : 0 ≤ d) (hb : ∀ w, 2 * (f w - h w) ≤ c) :
    2 / d * (∑ w, r.prob w * f w) ≤ c / d + 2 / d * (∑ w, r.prob w * h w) := by
  have hu := sum_le_sum (s := univ) (fun w _ => mul_le_mul_of_nonneg_left (hb w) (r.nonneg w))
  simp only [← sum_mul, r.total, one_mul, mul_left_comm (r.prob _) 2, ← mul_sum,
    mul_sub, sum_sub_distrib] at hu
  have he := div_le_div_of_nonneg_right hu hd
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  rw [sub_div] at he
  exact sub_le_iff_le_add.mp he

private theorem inactive_information {ι κ : Type} [Fintype ι] [Fintype κ] {m k : ℕ}
    (U : Space n ≃ₗᵢ[ℝ] WithLp 2 (Space m × Space k))
    (p : Law ι) (x : ι → Space n) (q : Law κ) (z : κ → Space n)
    {C : ℝ} (ht : 0 < t) (hC : 0 < C)
    (hc : ∑ i, p.prob i * ‖inactive U (x i)‖^2 ≤ (m : ℝ) * C * (1 + ε)) :
    2 * (scaledInfo (√t) p q z x - observedInfo U (√t) p x q z) ≤
      (m : ℝ) * (log C - log t + (ε + 2*t/C)) := by
  have hs := sqrt_pos.mpr ht
  have h := inactive_cap U hs hC p x q z
  have he : clouds z x 1 = fun ij => x ij.1 + z ij.2 := by
    funext ij
    simp only [clouds, one_smul, add_comm]
  rw [scaledInfo_entropy hs, he]
  rw [sq_sqrt ht.le, log_div hC.ne' ht.ne', show Module.finrank ℝ (Space m) = m by
    simp [Space]] at h
  refine h.trans ((add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add hc le_rfl) hC.le)).trans_eq ?_)
  field_simp
  ring

/-- Split the common-message term at a free comparison variance C.
The logarithmic inactive cost cancels the payment for raising the
variance of the desired user's observation. -/
theorem commonTerm_split (u v : Sender n)
    (hn : 0 < n) (hg : 0 < g) (hg' : g ≤ 1) (hb : b^2 = g) (ht : 1 ≤ t)
    (e : OrthonormalBasis (Fin n) ℝ (Space n)) (s : Finset (Fin n))
    {C : ℝ} (hC : 0 < C)
    (hc : ∑ i, v.marginal.prob i * ‖inactive (ScoreAxes.coords e s) ((√g * a) • v.X i)‖^2 ≤
      ((n - s.card : ℕ) : ℝ) * C * (1 + ε)) :
    let β := ((n - s.card : ℕ) : ℝ) / n
    let J := (∑ i ∈ s, (u.mul (√g)).projected 1 (e i)) / n
    u.commonTerm v a b ≤ Price.L g + β * log C + (t - 1) * J + β * (ε + 2*t/C) +
      2 / (n : ℝ) * (∑ w, u.r.prob w * observedInfo (ScoreAxes.coords e s) (√t)
        v.marginal ((√g * a) • v.X) (u.q w) (√g • u.X)) := by
  intro β J
  let f := fun w => scaledInfo (√t) v.marginal (u.q w) (√g • u.X) ((√g * a) • v.X)
  let h := fun w => observedInfo (ScoreAxes.coords e s) (√t)
    v.marginal ((√g * a) • v.X) (u.q w) (√g • u.X)
  have he := average_difference u.r f h (Nat.cast_nonneg n) (fun w =>
    inactive_information (ScoreAxes.coords e s) v.marginal ((√g * a) • v.X)
      (u.q w) (√g • u.X) (zero_lt_one.trans_le ht) hC hc)
  have hu := u.commonTerm_heat_le v (a := a) hn hg hg' hb ht e s
  unfold f h at he
  unfold β J
  refine (hu.trans (add_le_add le_rfl he)).trans_eq ?_
  ring

/-- The first common-message bound for any active set of axes. Centering
and the covariance estimate concern only the weaker input. The output
tests enter through the uniform shift estimate. -/
theorem first_common (x y : Input n)
    (hx : (Set.range x.X).Finite) (hy : (Set.range y.X).Finite)
    (hw : (Set.range x.label).Finite) (hv : (Set.range y.label).Finite)
    (hn : 0 < n) (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg' : g ≤ 1)
    (hQ : 0 < Q K N) (ht : 1 ≤ t) (h0 : (∫ w, y.X w ∂y.μ) = 0)
    (hc : ‖(Q K N)⁻¹ • y.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ ε)
    (hs : ShiftEstimate a K N y hy)
    (e : OrthonormalBasis (Fin n) ℝ (Space n)) (s : Finset (Fin n)) :
    let u := x.sender hx hw
    let v := y.sender hy hv
    let β := ((n - s.card : ℕ) : ℝ) / n
    let J := fun r => (∑ i ∈ s, (u.mul (√g)).projected r (e i)) / n
    u.commonTerm v a b ≤ Price.L g + β * log (g^2 * Q K N) +
      (t - 1) * J 1 + β * (ε + 2*t/(g^2 * Q K N)) +
      g * (1 + Separation.η K) * (g * Q K N * J t) + P K N ^ (-0.15 : ℝ) / n := by
  intro u v β J
  have he := AxisPower.inactive_bound (ScoreAxes.coords e s) y hy hv h0 ha hQ hc
  dsimp only at he
  rw [mul_assoc _ (g^2) (Q K N)] at he
  have hC := mul_pos (pow_pos hg 2) hQ
  have hd := commonTerm_split u v hn hg hg' hb ht e s hC he
  rw [add_assoc _ (g * (1 + Separation.η K) * (g * Q K N * J t))]
  exact hd.trans (add_le_add le_rfl (active_shift u y hy hv ha hg ht hs e s))

end Channel

end Letters
