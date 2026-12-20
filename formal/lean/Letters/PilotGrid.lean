import Letters.PilotBasic
import Letters.PilotVariance
import Mathlib.Tactic.FinCases

/-!
# Uniform estimates for the four pilot profiles

Only the component powers enter the signal bound. The coupling between
two directions changes the coefficients on these same components. The
noise variance is changed separately, with the signal held fixed.
-/

noncomputable section

namespace Letters.Pilot

open MeasureTheory ProbabilityTheory Channel FourProfiles Real

variable {n : ℕ} {t : ℝ} {x y : Parts n}

/-- A common bound for all powers and all profiles, independent of the
block length, the two probability spaces and the physical coefficients. -/
def gridBound (t : ℝ) :=
  1 + 1 / t + 2 * (2 * √(1 + 1 / t)) + (2 * √(1 + 1 / t)) ^ 2 + |log t|

private theorem component_powers (ht : 0 < t) (hx : x.bounded t) :
    |x.p| ≤ 1 + 1 / t ∧ |x.q| ≤ 1 + 1 / t := by
  have hp : 0 ≤ x.p := div_nonneg (integral_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hq : 0 ≤ x.q := div_nonneg (integral_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg _)
  rw [abs_of_nonneg hp, abs_of_nonneg hq]
  exact ⟨hx.1.trans (le_add_of_nonneg_right (by positivity)), hx.2⟩

theorem power_bound (ht : 0 < t) (hx : x.bounded t) (hy : y.bounded t) (j : Fin 4) :
    |power x y j| ≤ gridBound t := by
  have hb : 1 + 1 / t ≤ gridBound t := by
    unfold gridBound
    exact ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (sq_nonneg _))).trans (le_add_of_nonneg_right (abs_nonneg _))
  apply le_trans _ hb
  fin_cases j
  · exact (component_powers ht hx).1
  · exact (component_powers ht hx).2
  · exact (component_powers ht hy).1
  · exact (component_powers ht hy).2

section Coupling

variable {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W] {μ : Measure Ω}
    {X Y : Ω → Space n} {L : Ω → W} {d r : ℝ}

private theorem sum_square (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ z, ‖X z + Y z‖ ^ 2 ∂μ) ≤
      2 * ((∫ z, ‖X z‖ ^ 2 ∂μ) + ∫ z, ‖Y z‖ ^ 2 ∂μ) := by
  have hi : Integrable (fun z => ‖X z + Y z‖ ^ 2) μ := (hX.add hY).norm.integrable_sq
  have hx : Integrable (fun z => ‖X z‖ ^ 2) μ := hX.norm.integrable_sq
  have hy : Integrable (fun z => ‖Y z‖ ^ 2) μ := hY.norm.integrable_sq
  rw [← integral_add hx hy, ← integral_const_mul]
  exact integral_mono hi ((hx.fun_add hy).const_mul _) fun _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le

private theorem scale_second (a : ℝ) (X : Ω → Space n) :
    (∫ z, ‖a • X z‖ ^ 2 ∂μ) = a ^ 2 * ∫ z, ‖X z‖ ^ 2 ∂μ := by
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]

private theorem combo_bound (hn : 0 < n) (ht : 0 < t) (hx : x.bounded t) (a b : ℝ) :
    (∫ z, ‖x.combo a b z‖ ^ 2 ∂x.μ) ≤
      2 * ((a ^ 2 + b ^ 2) * ((1 + 1 / t) * (n : ℝ))) := by
  have hm : MemLp x.M 2 x.μ :=
    (memLp_two_iff_integrable_sq_norm x.mM.aestronglyMeasurable).mpr x.iM
  have hv := (memLp_two_iff_integrable_sq_norm x.mV.aestronglyMeasurable).mpr x.iV
  have hn' : 0 < (n : ℝ) := by positivity
  have hp : (∫ z, ‖x.M z‖ ^ 2 ∂x.μ) ≤ (1 + 1 / t) * (n : ℝ) :=
    (div_le_iff₀ hn').mp (le_of_abs_le (component_powers ht hx).1)
  have hq : (∫ z, ‖x.V z‖ ^ 2 ∂x.μ) ≤ (1 + 1 / t) * (n : ℝ) :=
    (div_le_iff₀ hn').mp hx.2
  refine (sum_square (X := fun z => a • x.M z) (Y := fun z => b • x.V z)
    (hm.const_smul a) (hv.const_smul b)).trans ?_
  rw [scale_second, scale_second, add_mul (a ^ 2)]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hq (sq_nonneg _))) (by norm_num)

/-- A coefficient vector of Euclidean length δ yields root mean square
displacement at most 2√(1+1/t) δ per coordinate. -/
theorem signal_bound (ht : 0 < t) (hn : 0 < n) (hx : x.bounded t) (hy : y.bounded t)
    (z : Coeff) :
    (∫ w, ‖signal x y z w‖ ^ 2 ∂x.μ.prod y.μ) ≤
      (n : ℝ) * (2 * √(1 + 1 / t) * √(energy z)) ^ 2 := by
  have hf : MemLp (fun w : x.Ω × y.Ω => x.combo (z 0) (z 1) w.1) 2 (x.μ.prod y.μ) :=
    (x.combo_mem _ _).comp_fst y.μ
  have hg : MemLp (fun w : x.Ω × y.Ω => y.combo (z 2) (z 3) w.2) 2 (x.μ.prod y.μ) :=
    (y.combo_mem _ _).comp_snd x.μ
  refine (sum_square hf hg).trans ?_
  rw [integral_fun_fst (fun z' => ‖x.combo (z 0) (z 1) z'‖ ^ 2),
    integral_fun_snd (fun z' => ‖y.combo (z 2) (z 3) z'‖ ^ 2),
    probReal_univ, probReal_univ, one_smul, one_smul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (combo_bound hn ht hx _ _)
    (combo_bound hn ht hy _ _)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  rw [mul_pow, mul_pow, sq_sqrt (energy_nonneg _), sq_sqrt (by positivity)]
  rw [energy, Fin.sum_univ_four]
  ring

private theorem scaled_square (hr : 0 < r)
    (he : (∫ z, ‖X z - Y z‖ ^ 2 ∂μ) ≤ (n : ℝ) * d ^ 2) :
    (∫ z, ‖(√r)⁻¹ • X z - (√r)⁻¹ • Y z‖ ^ 2 ∂μ) ≤ (√n * d / √r) ^ 2 := by
  simp_rw [← smul_sub]
  rw [scale_second, div_pow, mul_pow, sq_sqrt (Nat.cast_nonneg n), inv_pow,
    sq_sqrt hr.le, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right he hr.le

variable [IsProbabilityMeasure μ]

private theorem fixed_variance (hn : 0 < n) (hr : 0 < r) (hd : 0 ≤ d)
    (hL : Measurable L) (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun z => ‖X z‖ ^ 2) μ) (hj : Integrable (fun z => ‖Y z‖ ^ 2) μ)
    (he : (∫ z, ‖X z - Y z‖ ^ 2 ∂μ) ≤ (n : ℝ) * d ^ 2) :
    |H μ L X r - H μ L Y r| ≤ 2 * d / √r + d ^ 2 / r := by
  have hi' : Integrable (fun z => ‖(√r)⁻¹ • X z‖ ^ 2) μ := by
    simp only [norm_smul, mul_pow]
    exact hi.const_mul _
  have hj' : Integrable (fun z => ‖(√r)⁻¹ • Y z‖ ^ 2) μ := by
    simp only [norm_smul, mul_pow]
    exact hj.const_mul _
  have hc := Smoothed.entropyGiven_continuity hL
    (hX.const_smul (√r)⁻¹) (hY.const_smul (√r)⁻¹) hi' hj'
  simp only [Space, finrank_euclideanSpace_fin] at hc
  rw [H, H, add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / (n:ℝ))]
  have he' := scaled_square hr he
  have hs := Real.sqrt_le_sqrt he'
  rw [Real.sqrt_sq (by positivity)] at hs
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 / (n:ℝ))).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg n))
    (div_le_div_of_nonneg_right he' (by norm_num : (0:ℝ) ≤ 2)))
    (by positivity : 0 ≤ 2 / (n:ℝ))).trans_eq ?_
  rw [div_pow, mul_pow, sq_sqrt (Nat.cast_nonneg n), sq_sqrt hr.le,
    ← mul_div_assoc, ← mul_assoc, ← sq, sq_sqrt (Nat.cast_nonneg n)]
  field_simp

end Coupling

private theorem diff_bound (ht : 0 < t) (hn : 0 < n) (hx : x.bounded t) (hy : y.bounded t)
    (p q : Direction) :
    (∫ z, ‖signal x y p.val.1 z - signal x y q.val.1 z‖ ^ 2 ∂x.μ.prod y.μ) ≤
      (n : ℝ) * displacement t p q ^ 2 := by
  have he (z : x.Ω × y.Ω) :
      signal x y p.val.1 z - signal x y q.val.1 z = signal x y (p.val.1 - q.val.1) z := by
    simp only [signal, Parts.combo, Pi.sub_apply, sub_smul]
    abel
  simp_rw [he]
  exact signal_bound ht hn hx hy _

/-- Move the signal at fixed variance, then change the variance at fixed
signal. The logarithmic term is independent of the choice of pilot law. -/
theorem profile_oscillation (ht : 0 < t) (ht' : t ≤ 1) (hn : 0 < n)
    (hx : x.bounded t) (hy : y.bounded t) (i : Fin 4) (p q : Direction) :
    |profile t x y i p - profile t x y i q| ≤ oscillation t p q := by
  have hp := ht.trans_le (variance_bounds ht' p).1
  have hq := ht.trans_le (variance_bounds ht' q).1
  have hl := labels_meas x y (leftFlag i) (rightFlag i)
  have hc := fixed_variance hn hp (show 0 ≤ displacement t p q by unfold displacement; positivity)
    hl (signal_meas x y p.val.1) (signal_meas x y q.val.1)
    (signal_int x y p.val.1) (signal_int x y q.val.1) (diff_bound ht hn hx hy p q)
  have hv := H_variance_abs hn hl (signal_meas x y q.val.1) (signal_int x y q.val.1) hq hp
  exact (abs_sub_le _ _ _).trans (add_le_add hc hv)

private theorem zero_entropy {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → W} (hL : Measurable L) :
    H μ L (fun _ => (0 : Space n)) 1 = 0 := by
  simp only [H, smul_zero, log_one, zero_add, entropyGiven_zero μ hL]
  simp [noise, Smoothed.entropy, Smoothed.density]

/-- At the pole of the hemisphere there is only unit noise, so its
profile vanishes. The common modulus controls every other value. -/
theorem profile_bound (ht : 0 < t) (ht' : t ≤ 1) (hn : 0 < n)
    (hx : x.bounded t) (hy : y.bounded t) (i : Fin 4) (p : Direction) :
    |profile t x y i p| ≤ gridBound t := by
  let o : Direction := ⟨(0,1), by simp [hemisphere, energy]⟩
  have hvar : variance t o = 1 := by simp [FourProfiles.variance, o, energy]
  have hzero : profile t x y i o = 0 := by
    rw [profile, hvar, show signal x y o.val.1 = fun _ => 0 by
      funext z; simp [signal, Parts.combo, o]]
    exact zero_entropy (labels_meas x y _ _)
  have h := profile_oscillation ht ht' hn hx hy i o p
  rw [hzero, zero_sub, abs_neg, FourProfiles.oscillation, hvar, sqrt_one, div_one, div_one,
    log_one, zero_sub, abs_neg] at h
  have hd : displacement t o p ≤ 2 * √(1 + 1 / t) := by
    have hu : energy p.val.1 ≤ 1 := by linarith only [p.property.1, sq_nonneg p.val.2]
    have he : energy (o.val.1 - p.val.1) = energy p.val.1 := by
      simp only [energy, o, zero_sub, Pi.neg_apply, neg_sq]
    rw [displacement, he]
    exact mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr hu)
  have hd0 : 0 ≤ displacement t o p := by unfold displacement; positivity
  have hl : |log (variance t p)| ≤ |log t| := by
    obtain ⟨hlo, hhi⟩ := variance_bounds ht' p
    rw [abs_of_nonpos (Real.log_nonpos (ht.trans_le hlo).le hhi),
      abs_of_nonpos (Real.log_nonpos ht.le ht')]
    exact neg_le_neg (Real.log_le_log ht hlo)
  unfold gridBound
  exact h.trans (add_le_add (add_le_add
    ((mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)).trans
      (le_add_of_nonneg_left (by positivity)))
    (pow_le_pow_left₀ hd0 hd 2)) hl)

end Letters.Pilot
