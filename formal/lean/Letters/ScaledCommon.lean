import Letters.FirstCommon
import Letters.ScaledClipping

/-! A common increase in the two power budgets. Dividing every observation
by the square root of the common factor preserves the shift information.
The projected Fisher trace scales by the power factor itself. -/
noncomputable section

namespace Letters

open Real MeasureTheory Entropy Channel ShiftLaw Comparison Finset

namespace ShiftLaw

variable {ι κ E F H : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : F ≃ₗᵢ[ℝ] WithLp 2 (H × E))

theorem projectActive_smul (c : ℝ) (x : F) :
    projectActive U (c • x) = c • projectActive U x := by
  rw [projectActive, projectActive, map_smul, ← map_smul U.symm, ← WithLp.toLp_smul]
  simp

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {s c : ℝ}

theorem projectedFisher_units (hs : 0 < s) (q : Law κ) (z : κ → F) :
    projectedFisher U s q z =
      (∫ y, Entropy.pdf q (units s z) y * ‖active U (score q (units s z) y)‖^2) / s^2 := by
  let f := fun y => Entropy.pdf q (units s z) y * ‖active U (score q (units s z) y)‖ ^ 2
  have he (y : F) : scaledPdf s q z y *
      ‖active U (gradient (fun x => -log (scaledPdf s q z x)) y)‖^2 =
      f (s⁻¹ • y) / s ^ Module.finrank ℝ F / s^2 := by
    rw [scaled_gradient hs, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    unfold scaledPdf f
    ring
  unfold projectedFisher
  simp_rw [he]
  rw [integral_div, integral_div, Measure.integral_comp_inv_smul_of_nonneg volume f hs.le,
    smul_eq_mul, mul_div_cancel_left₀ _ (pow_pos hs _).ne']

theorem projectedFisher_smul (hs : 0 < s) (hc : 0 < c) (q : Law κ) (z : κ → F) :
    projectedFisher U (c * s) q (c • z) = projectedFisher U s q z / c^2 := by
  have he : units (c * s) (c • z) = units s z := by
    funext i
    simp only [units, Pi.smul_apply, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ hc.ne', mul_one]
  rw [projectedFisher_units U (mul_pos hc hs), projectedFisher_units U hs, he, mul_pow]
  ring

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem observedInfo_smul (hs : 0 < s) (hc : 0 < c)
    (p : Law ι) (x : ι → F) (q : Law κ) (z : κ → F) :
    observedInfo U (c * s) p (c • x) q (c • z) = observedInfo U s p x q z := by
  have he : (fun ij : ι × κ => (c • z) ij.2 + projectActive U ((c • x) ij.1)) =
      c • (fun ij : ι × κ => z ij.2 + projectActive U (x ij.1)) := by
    funext ij
    simp only [Pi.smul_apply, projectActive_smul, smul_add]
  rw [observedInfo_entropy U (mul_pos hc hs), observedInfo_entropy U hs, he,
    scaledEntropy_smul _ _ hs hc, scaledEntropy_smul _ _ hs hc, add_sub_add_right_eq_sub]

end ShiftLaw

namespace Channel

variable {n K N : ℕ} {a b g l t ε : ℝ}

/-- After division by √l the active information is unchanged, and the
factor l from the Fisher trace restores the physical weaker power. -/
theorem scaled_active_shift (u v : Sender n)
    (ha : a^2 = g) (hg : 0 < g) (hl : 1 ≤ l) (ht : l ≤ t)
    (hs : ScaledShiftEstimate a l K N v)
    (e : OrthonormalBasis (Fin n) ℝ (Space n)) (s : Finset (Fin n)) :
    let J := (∑ i ∈ s, (u.mul (√g)).projected t (e i)) / n
    2 / (n : ℝ) * (∑ w, u.r.prob w * observedInfo (ScoreAxes.coords e s) (√t)
        v.marginal ((√g * a) • v.X) (u.q w) (√g • u.X)) ≤
      g * (1 + Separation.η K) * (g * (l * Q K N) * J) + P K N ^ (-0.15 : ℝ) / n := by
  intro J
  let σ := a / √g
  let c := (√l)⁻¹
  have hσ : |σ| = 1 := by
    rw [← sqrt_sq_eq_abs, show σ ^ 2 = 1 by
      unfold σ
      rw [div_pow, sq_sqrt hg.le, ha, div_self hg.ne'], sqrt_one]
  have hscale : σ * a^2 = √g * a := by
    unfold σ
    rw [ha, div_mul_eq_mul_div, div_eq_iff (sqrt_pos.mpr hg).ne']
    nlinarith only [congrArg (fun r => a*r) (sq_sqrt hg.le)]
  have hk : s.card < n + 1 := Nat.lt_succ_of_le (by simpa using s.card_le_univ)
  have hl' := zero_lt_one.trans_le hl
  have ht' := hl'.trans_le ht
  have hc : 0 < c := inv_pos.mpr (sqrt_pos.mpr hl')
  have he : 1 ≤ c * √t := by
    unfold c
    rw [← div_eq_inv_mul]
    exact (one_le_div (sqrt_pos.mpr hl')).mpr (sqrt_le_sqrt ht)
  have hz : (fun i => (σ * a^2) • ((√l)⁻¹ • v.X i)) = c • ((√g * a) • v.X) := by
    funext i
    rw [hscale, Pi.smul_apply, Pi.smul_apply]
    exact smul_comm _ _ _
  let U := ScoreAxes.coords e s
  let z := √g • u.X
  have hf : (∑ w, u.r.prob w * projectedFisher U (c * √t) (u.q w) (c • z)) =
      l * ∑ w, u.r.prob w * projectedFisher U (√t) (u.q w) z := by
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [projectedFisher_smul U (sqrt_pos.mpr ht') hc,
      show c^2 = l⁻¹ by unfold c; rw [inv_pow, sq_sqrt hl'.le], div_inv_eq_mul]
    ring
  have h := hs σ hσ ⟨s.card, hk⟩ U (c * √t) he u.W u.I u.r u.q (fun _ => c • z)
  dsimp only at h
  rw [hz, hf, ha] at h
  simp_rw [observedInfo_smul U (sqrt_pos.mpr ht') hc] at h
  unfold J
  rw [(u.mul (√g)).projected_axes ht' e s, Separation.η, ← one_div]
  refine h.trans_eq ?_
  change g * (1 + 1 / (K:ℝ)^3) * (g * Q K N *
    (l * ∑ w, u.r.prob w * projectedFisher U (√t) (u.q w) z) / n) + _ =
    g * (1 + 1 / (K:ℝ)^3) * (g * (l * Q K N) *
      ((∑ w, u.r.prob w * projectedFisher U (√t) (u.q w) z) / n)) + _
  ring

/-- First common-message bound after scaling both power budgets by l.
The test for the normalized weaker input still incurs the error at the
original larger power P K N. No upper bound on l beyond l ≤ t is needed. -/
theorem scaled_first_common (x y : Input n)
    (hx : (Set.range x.X).Finite) (hy : (Set.range y.X).Finite)
    (hw : (Set.range x.label).Finite) (hv : (Set.range y.label).Finite)
    (hn : 0 < n) (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg' : g ≤ 1)
    (hQ : 0 < l * Q K N) (hl : 1 ≤ l) (ht : l ≤ t)
    (h0 : (∫ w, y.X w ∂y.μ) = 0)
    (hc : ‖(l * Q K N)⁻¹ • y.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ ε)
    (hs : ScaledShiftEstimate a l K N (y.sender hy hv))
    (e : OrthonormalBasis (Fin n) ℝ (Space n)) (s : Finset (Fin n)) :
    let u := x.sender hx hw
    let v := y.sender hy hv
    let β := ((n - s.card : ℕ) : ℝ) / n
    let J := fun r => (∑ i ∈ s, (u.mul (√g)).projected r (e i)) / n
    u.commonTerm v a b ≤ Price.L g + β * log (g^2 * (l * Q K N)) +
      (t - 1) * J 1 + β * (ε + 2*t/(g^2 * (l * Q K N))) +
      g * (1 + Separation.η K) * (g * (l * Q K N) * J t) + P K N ^ (-0.15 : ℝ) / n := by
  intro u v β J
  have he := AxisPower.inactive_bound (ScoreAxes.coords e s) y hy hv h0 ha hQ hc
  dsimp only at he
  rw [mul_assoc _ (g^2) (l * Q K N)] at he
  have hC := mul_pos (pow_pos hg 2) hQ
  have hd := commonTerm_split u v hn hg hg' hb (hl.trans ht) e s hC he
  rw [add_assoc _ (g * (1 + Separation.η K) * (g * (l * Q K N) * J t))]
  exact hd.trans (add_le_add le_rfl (scaled_active_shift u v ha hg hl ht hs e s))

end Channel

end Letters
