import Six.Gaussian

/-! The three Gaussian phases in the fourth regime. A common-message
tie after averaging suffices for achievability. The two stationarity
systems only enter when choosing the particular phase powers. -/

noncomputable section

namespace Six.MiddleRates

open Real Letters.GaussianRows

variable {a b g P θ z r s t : ℝ}

/-- The powers in the scalar stationarity equations are scaled, while
the code uses the original powers in each phase. -/
theorem power (hg : 0 < g) (θ z s t : ℝ) :
    (1 - θ) * (z / g ^ 2) + θ / 2 * (s / g ^ 2 + t / g) =
      middle θ z s g t / g ^ 2 := by
  unfold middle
  field_simp

private theorem log_scaled (hg : 0 < g) {x : ℝ} (hx : 0 < x) :
    log (x / g ^ 2) = log x - 2 * log g := by
  rw [log_div hx.ne' (by positivity), log_pow]
  norm_num

private theorem variance_A (hg : 0 < g) (hz : 0 ≤ z) (hr : 0 ≤ r) :
    f g (z / g ^ 2) (z / g ^ 2) = log (K g z) - 2 * log g ∧
    f g r (z / g ^ 2) = log (Z g z r) - log g ∧
    f g r r = log (1 + (1 + g) * r) ∧ f g 0 r = log (1 + g * r) := by
  unfold f K Z
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← log_scaled hg (by positivity)]
    congr 1
    field_simp
    ring
  · rw [← log_div (by positivity) hg.ne']
    congr 1
    field_simp
    ring
  · congr 1
    ring
  · rw [add_zero]

private theorem variance_S (hg : 0 < g) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    f g (s / g ^ 2) (t / g) = log (Zs g s t) - 2 * log g ∧
    f g (t / g) (s / g ^ 2) = log (s + g + t) - log g ∧
    f g (s / g ^ 2) 0 = log (s + g ^ 2) - 2 * log g ∧
    f g 0 (s / g ^ 2) = log (s + g) - log g ∧ f g 0 0 = 0 := by
  unfold f Zs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← log_scaled hg (by positivity)]
    congr 1
    field_simp
    ring
  · rw [← log_div (by positivity) hg.ne']
    congr 1
    field_simp
    ring
  · rw [← log_scaled hg (by positivity)]
    congr 1
    field_simp
    ring
  · rw [← log_div (by positivity) hg.ne']
    congr 1
    field_simp
    ring
  · simp

/-- Twice the common-plus-private decoding bound in phase A. -/
theorem D_A (hg : 0 < g) (hz : 0 ≤ z) (hr : 0 ≤ r) :
    (rows g (z / g ^ 2) (z / g ^ 2) r r).D =
      2 * (log (Z g z r / (1 + g * r)) - log g) := by
  obtain ⟨-, hB, -, hN⟩ := variance_A hg hz hr
  have hZ : 0 < Z g z r := by unfold Z; positivity
  simp only [Letters.Rows.D, rows, hB, hN, log_div hZ.ne' (by positivity : 1 + g * r ≠ 0)]
  ring

/-- In phase S the second sender has no private signal and the first
has no common signal. The second receiver contributes zero to D. -/
theorem D_S (hg : 0 < g) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (rows g (s / g ^ 2) (t / g) (s / g ^ 2) 0).D = log (Zs g s t) - 2 * log g := by
  obtain ⟨hB, -, -, -, hN⟩ := variance_S hg hs ht
  simp only [Letters.Rows.D, rows, hB, hN, sub_zero, sub_self, add_zero]

theorem average_D (hg : 0 < g) (hz : 0 ≤ z) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ((1 - θ) * (rows g (z / g ^ 2) (z / g ^ 2) r r).D +
      θ * (rows g (s / g ^ 2) (t / g) (s / g ^ 2) 0).D) / 2 =
        mixedRate g θ z r s t := by
  rw [D_A hg hz hr, D_S hg hs ht, mixedRate]
  ring

/-- The private increment per sender in doubled units before the final
conversion to an ordinary private rate. -/
theorem average_private (hg : 0 < g) (hz : 0 ≤ z) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let A := rows g (z / g ^ 2) (z / g ^ 2) r r
    let B := rows g (s / g ^ 2) (t / g) (s / g ^ 2) 0
    (1 - θ) * A.a₁ + θ / 2 * (B.a₁ + B.a₂) =
      (1 - θ) * log ((1 + (1 + g) * r) / (1 + g * r)) +
        θ / 2 * log ((s + g ^ 2) / g ^ 2) := by
  obtain ⟨-, -, hA, hN⟩ := variance_A hg hz hr
  obtain ⟨-, -, hB, -, hZ⟩ := variance_S hg hs ht
  simp only [rows, hA, hN, hB, hZ, sub_self, add_zero, sub_zero]
  rw [log_scaled hg (by positivity), log_div (by positivity) (by positivity)]

theorem J_A (hg : 0 < g) (hz : 0 ≤ z) (hr : 0 ≤ r) :
    Gaussian.J g (z / g ^ 2) (z / g ^ 2) r r = JA g z r := by
  obtain ⟨hH, hB, hA, hN⟩ := variance_A hg hz hr
  have hZ : 0 < Z g z r := by unfold Z; positivity
  have hK : 0 < K g z := by unfold K; positivity
  simp only [Gaussian.J, Letters.Rows.S, Letters.Rows.T, Letters.Rows.D, rows, hH, hB, hA, hN, JA]
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow]
  push_cast
  ring

theorem J_S (hg : 0 < g) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Gaussian.J g (s / g ^ 2) (t / g) (s / g ^ 2) 0 = JS g s t := by
  obtain ⟨hB, hH, hA, hC, hN⟩ := variance_S hg hs ht
  have hZ : 0 < Zs g s t := by unfold Zs; positivity
  simp only [Gaussian.J, Letters.Rows.S, Letters.Rows.T, Letters.Rows.D, rows, hB, hH, hA, hC, hN, JS]
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  ring

theorem average_J (hg : 0 < g) (hz : 0 ≤ z) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (htie : (1 - θ) * JA g z r + θ * JS g s t = 0) :
    (1 - θ) * Gaussian.J g (z / g ^ 2) (z / g ^ 2) r r +
      θ * Gaussian.J g (s / g ^ 2) (t / g) (s / g ^ 2) 0 = 0 := by
  rw [J_A hg hz hr, J_S hg hs ht, htie]

/-- The averaged rows permit exactly the displayed private and common
split for each sender. The four entries use doubled units. -/
theorem split_allows (hg : 0 < g) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr : 0 ≤ r)
    (hA : r ≤ z / g ^ 2) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (htie : (1 - θ) * JA g z r + θ * JS g s t = 0) :
    let x := Gaussian.schedule g θ (z / g ^ 2) r (s / g ^ 2) (t / g) (s / g ^ 2) 0
    let u := (1 - θ) * log ((1 + (1 + g) * r) / (1 + g * r)) +
      θ / 2 * log ((s + g ^ 2) / g ^ 2)
    let v := mixedRate g θ z r s t - u
    x.Allows ⟨u, v, u, v⟩ := by
  intro x u v
  have hz : 0 ≤ z := by simpa using (le_div_iff₀ (pow_pos hg 2)).mp (hr.trans hA)
  have hp : 0 ≤ s / g ^ 2 := by positivity
  have hq : 0 ≤ t / g := by positivity
  have hshare := Gaussian.shares hθ hθ1
  have hvld : x.Valid := Letters.Rows.blend_valid (valid hg.le hr hr hA hA)
    (valid hg.le hp le_rfl le_rfl hq) (valid hg.le le_rfl hp hq le_rfl)
    hshare.rev hshare.marked hshare.base
  obtain ⟨ha, hb, hc, hd⟩ :=
    Gaussian.schedule_symm g θ (z / g ^ 2) r (s / g ^ 2) (t / g) (s / g ^ 2) 0
  have hj : x.S + x.T - 2 * x.D = 0 :=
    (Gaussian.schedule_J ..).trans (average_J hg hz hr hs ht htie)
  have hsplit := Gaussian.split_allows hvld ha hb hc hd hj.le (.inl hj)
  have hu : x.a₁ = u := by
    unfold u
    rw [← average_private hg hz hr hs ht]
    simp only [x, Gaussian.schedule, Letters.Rows.blend, Letters.Phases.mix, rows]
    ring
  have hD : x.D / 2 = mixedRate g θ z r s t := by
    rw [← average_D hg hz hr hs ht, show x.D = _ from Gaussian.schedule_D ..]
  have hv : (x.d₁ - x.a₁) / 2 = v := by
    change x.a₁ = x.a₂ at ha
    change x.d₁ = x.d₂ at hd
    rw [Letters.Rows.S, Letters.Rows.T] at hj
    unfold v
    linarith only [ha, hd, hu, hj, hD]
  rwa [Gaussian.split, hv, hu] at hsplit

theorem JS_pos (hg : 0 < g) (hg1 : g < 1) (hs : 0 ≤ s) (ht : 0 < t) :
    0 < JS g s t := by
  have hZ : 0 < Zs g s t := by unfold Zs; positivity
  apply log_pos
  rw [lt_div_iff₀ (by positivity), one_mul]
  have hK : 0 < K g s := by unfold K; positivity
  have h := mul_pos (mul_pos ht (sub_pos.mpr hg1)) hK
  unfold K at h
  unfold Zs
  linarith only [h]

theorem JA_neg (hg : 0 < g) (hg1 : g < 1) (hs : 0 ≤ s) (ht : 0 < t)
    (hθ : 0 < θ) (hθ1 : θ < 1) (htie : (1 - θ) * JA g z r + θ * JS g s t = 0) :
    JA g z r < 0 := by
  have h := mul_pos hθ (JS_pos hg hg1 hs ht)
  exact neg_of_mul_neg_right (by linarith only [htie, h] : (1 - θ) * JA g z r < 0)
    (sub_nonneg.mpr hθ1.le)

/-- Imposing the three sum bounds separately in each phase loses at least
θ J_S / 4 nats. The rates in this comparison are ordinary sum rates, and
the two orientations of phase S may have different rates. -/
theorem separate_le {R U V : ℝ} (hg : 0 < g) (hz : 0 ≤ z) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (htie : (1 - θ) * JA g z r + θ * JS g s t = 0)
    (hR : 2 * R ≤ (rows g (z / g ^ 2) (z / g ^ 2) r r).S)
    (hU : 2 * U ≤ (rows g (s / g ^ 2) (t / g) (s / g ^ 2) 0).D)
    (hV : 2 * V ≤ (rows g (t / g) (s / g ^ 2) 0 (s / g ^ 2)).D) :
    (1 - θ) * R + θ / 2 * (U + V) ≤ mixedRate g θ z r s t - θ * JS g s t / 4 := by
  have hA := J_A hg hz hr
  have hsym : (rows g (z / g ^ 2) (z / g ^ 2) r r).T =
      (rows g (z / g ^ 2) (z / g ^ 2) r r).S := rfl
  have hflip : (rows g (t / g) (s / g ^ 2) 0 (s / g ^ 2)).D =
      (rows g (s / g ^ 2) (t / g) (s / g ^ 2) 0).D := add_comm _ _
  rw [hflip] at hV
  rw [Gaussian.J, hsym] at hA
  rw [← average_D hg hz hr hs ht]
  linarith only [congrArg (fun x => (1 - θ) * x) hA, htie,
    mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hθ1), mul_le_mul_of_nonneg_left hU hθ,
    mul_le_mul_of_nonneg_left hV hθ]

theorem separate_lt (hg : 0 < g) (hg1 : g < 1) (hz : 0 ≤ z) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (ht : 0 < t) (hθ : 0 < θ) (hθ1 : θ < 1)
    (htie : (1 - θ) * JA g z r + θ * JS g s t = 0)
    {R U V : Letters.Rates}
    (hR : (rows g (z / g ^ 2) (z / g ^ 2) r r).Allows R)
    (hU : (rows g (s / g ^ 2) (t / g) (s / g ^ 2) 0).Allows U)
    (hV : (rows g (t / g) (s / g ^ 2) 0 (s / g ^ 2)).Allows V) :
    (1 - θ) * R.sum + θ / 2 * (U.sum + V.sum) < mixedRate g θ z r s t :=
  (separate_le hg hz hr hs ht.le hθ.le hθ1.le htie hR.sum_le_S hU.sum_le_D
    hV.sum_le_D).trans_lt (sub_lt_self _ (div_pos (mul_pos hθ (JS_pos hg hg1 hs ht))
      (by norm_num)))

private theorem rate_zero (hg : 0 < g) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hr : 0 ≤ r) (hA : r ≤ z / g ^ 2) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hpow : middle θ z s g t = 0) : mixedRate g θ z r s t = 0 := by
  have hz : 0 ≤ z := by simpa using (le_div_iff₀ (pow_pos hg 2)).mp (hr.trans hA)
  have hθ' := sub_nonneg.mpr hθ1
  have h1 := mul_nonneg hθ' hz
  have h2 : 0 ≤ θ / 2 * (s + g * t) := by positivity
  unfold middle at hpow
  have hA0 : (1 - θ) * (rows g (z / g ^ 2) (z / g ^ 2) r r).D = 0 := by
    rcases mul_eq_zero.mp (le_antisymm (by linarith only [hpow, h2]) h1) with hw | hz0
    · rw [hw, zero_mul]
    · rw [hz0, zero_div] at hA
      simp [hz0, le_antisymm hA hr, Letters.Rows.D, rows]
  have hS0 : θ * (rows g (s / g ^ 2) (t / g) (s / g ^ 2) 0).D = 0 := by
    rcases mul_eq_zero.mp (le_antisymm (by linarith only [hpow, h1]) h2) with hw | hst
    · rw [show θ = 0 by linarith only [hw], zero_mul]
    · have hs0 : s = 0 := by linarith only [hs, hst, mul_nonneg hg.le ht]
      have ht0 : t = 0 := (mul_eq_zero.mp (by linarith only [hst, hs0] : g * t = 0)).resolve_left hg.ne'
      simp [hs0, ht0, Letters.Rows.D, rows]
  rw [← average_D hg hz hr hs ht, hA0, hS0, add_zero, zero_div]

/-- The fourth sum rate needs only the physical constraints and the tie
of the averaged common-message bounds. This includes either endpoint
of the phase mixture and the zero-budget case. -/
theorem achieve_le (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 0 < g)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr : 0 ≤ r) (hA : r ≤ z / g ^ 2)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hpow : middle θ z s g t ≤ g ^ 2 * P)
    (htie : (1 - θ) * JA g z r + θ * JS g s t = 0) :
    Achieves a b P (mixedRate g θ z r s t) := by
  have hz : 0 ≤ z := by simpa using (le_div_iff₀ (pow_pos hg 2)).mp (hr.trans hA)
  have hm : 0 ≤ middle θ z s g t := by
    have := sub_nonneg.mpr hθ1
    unfold middle
    positivity
  have hP := nonneg_of_mul_nonneg_right (hm.trans hpow) (pow_pos hg 2)
  rcases hP.eq_or_lt with hP0 | hP'
  · subst P
    rw [mul_zero] at hpow
    rw [rate_zero hg hθ hθ1 hr hA hs ht (le_antisymm hpow hm)]
    simpa only [Achieves, zero_div] using Letters.Operational.zero_mem a b le_rfl le_rfl
  · have hbudget : (1 - θ) * (z / g ^ 2) + θ / 2 * (s / g ^ 2 + t / g) ≤ P := by
      rw [power hg, div_le_iff₀ (pow_pos hg 2), mul_comm P]
      exact hpow
    rw [← average_D hg hz hr hs ht]
    exact Gaussian.achieve_tie ha hb hP' hθ hθ1 hr hA (by positivity) le_rfl le_rfl
      (by positivity) hbudget (average_J hg hz hr hs ht htie)

theorem achieve (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 0 < g)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr : 0 ≤ r) (hA : r ≤ z / g ^ 2)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hpow : middle θ z s g t = g ^ 2 * P)
    (htie : (1 - θ) * JA g z r + θ * JS g s t = 0) :
    Achieves a b P (mixedRate g θ z r s t) :=
  achieve_le ha hb hg hθ hθ1 hr hA hs ht hpow.le htie

theorem achieve_of_tie {α h : ℝ} (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 0 < g)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr : 0 ≤ r) (hA : r ≤ z / g ^ 2)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hpow : middle θ z s g t = g ^ 2 * P)
    (htie : Tie g θ α h z r s t) :
    Achieves a b P (mixedRate g θ z r s t) :=
  achieve ha hb hg hθ hθ1 hr hA hs ht hpow htie.common

end Six.MiddleRates
