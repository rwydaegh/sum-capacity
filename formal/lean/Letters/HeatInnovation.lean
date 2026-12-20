import Letters.ScoreUpper
import Letters.ScoreAxes

/-! Conditional means for the two tests after adding Gaussian noise.
Keeping both observations of one sender reveals the added noise exactly.
The resulting innovation test pairs with the original noise estimate,
with a factor given by the Gaussian rotation. -/

noncomputable section

namespace Letters.HeatLaw

open MeasureTheory ProbabilityTheory Channel Real
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (u : Sender n)
    {p : Ω → (u.W × u.I) × Space n} {t a : ℝ}

/-- The regression of the original standard noise at any positive variance,
pulled back from one sender's experiment. -/
theorem noise_mean (hp : MeasurePreserving p μ u.law) (ht : 0 < t) :
    μ[fun w => (p w).2 |
      MeasurableSpace.comap (fun w => u.obs t (p w).1 (p w).2) inferInstance] =ᵐ[μ]
    fun w => √t • u.score t (u.obs t (p w).1 (p w).2) := by
  have hi : Integrable Prod.snd u.law := u.memLp_noise.integrable (by norm_num)
  refine (ScoreTest.pullback_mean hp (u.measurable_obs t) measurable_snd hi).symm.trans ?_
  have h : u.law[Prod.snd | MeasurableSpace.comap (fun z => u.obs t z.1 z.2) inferInstance]
      =ᵐ[u.law] fun z => √t • u.f t z.1 z.2 := by
    filter_upwards [u.f_condExp ht, condExp_smul (√t)⁻¹
      (Prod.snd : (u.W × u.I) × Space n → Space n)
      (MeasurableSpace.comap (fun z : (u.W × u.I) × Space n => u.obs t z.1 z.2) inferInstance)
      (μ := u.law)] with z hz hz'
    change u.f t z.1 z.2 = (u.law[(√t)⁻¹ • Prod.snd |
      MeasurableSpace.comap (fun z => u.obs t z.1 z.2) inferInstance]) z at hz
    rw [hz, hz', Pi.smul_apply, smul_inv_smul₀ (sqrt_pos.mpr ht).ne']
  exact hp.quasiMeasurePreserving.ae h

section Recovery

variable {A : Type} [mA : MeasurableSpace A] {T : Ω → A × Space n} {N : Ω → Space n}
    {C : Ω → A × Space n}

omit [MeasurableSpace Ω] in
/-- With both the original and the heated observation, the nonzero
increment can be divided out. The label is unchanged by heating. -/
theorem recovered_noise {c : ℝ} (hc : 0 < c)
    (hC : ∀ w, C w = ((T w).1, (T w).2 + c • N w)) :
    MeasurableSpace.comap T inferInstance ⊔ MeasurableSpace.comap C inferInstance =
      MeasurableSpace.comap T inferInstance ⊔ MeasurableSpace.comap N inferInstance := by
  have h₁ : MeasurableSpace.comap C inferInstance ≤
      MeasurableSpace.comap (fun w => (T w, N w)) inferInstance := by
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun z : (A × Space n) × Space n => (z.1.1, z.1.2 + c • z.2))
      (by fun_prop) (funext hC)
  have h₂ : MeasurableSpace.comap N inferInstance ≤
      MeasurableSpace.comap (fun w => (T w, C w)) inferInstance := by
    refine MeasurableSpace.comap_le_comap_of_eq_comp
      (fun z : (A × Space n) × (A × Space n) => c⁻¹ • (z.2.2 - z.1.2))
      (by fun_prop) ?_
    funext w
    simp only [Function.comp_apply, hC, add_sub_cancel_left, inv_smul_smul₀ hc.ne']
  exact le_antisymm (sup_le le_sup_left (h₁.trans_eq (MeasurableSpace.comap_prodMk T N)))
    (sup_le le_sup_left (h₂.trans_eq (MeasurableSpace.comap_prodMk T C)))

end Recovery

/-- Innovation given the two labelled observations. The new draw is
independent of the word, the label and the original standard Gaussian. -/
theorem joint_noise_mean {N : Ω → Space n} {C : Ω → u.W × Space n}
    (hp : MeasurePreserving p μ u.law)
    (hN : MeasurePreserving N μ (stdGaussian (Space n))) (hind : IndepFun p N μ)
    (ha : 2 ≤ a)
    (hC : ∀ w, C w = ((p w).1.1, (u.obs 1 (p w).1 (p w).2).2 + √(a - 1) • N w)) :
    μ[fun w => √(1 - 1 / a) • (p w).2 - (√a)⁻¹ • N w |
      MeasurableSpace.comap (fun w => u.obs 1 (p w).1 (p w).2) inferInstance ⊔
      MeasurableSpace.comap C inferInstance] =ᵐ[μ]
    fun w => √(1 - 1 / a) • u.score 1 (u.obs 1 (p w).1 (p w).2) - (√a)⁻¹ • N w := by
  let T := fun w => u.obs 1 (p w).1 (p w).2
  rw [recovered_noise (T := T) (N := N) (C := C) (sqrt_pos.mpr (show 0 < a - 1 by linarith)) hC]
  have hm : MeasurableSpace.comap T inferInstance ≤ MeasurableSpace.comap p inferInstance :=
    MeasurableSpace.comap_le_comap_of_eq_comp _ (u.measurable_obs 1) rfl
  have hJ : StronglyMeasurable[MeasurableSpace.comap p inferInstance] (fun w => (p w).2) :=
    (measurable_snd.comp (comap_measurable p)).stronglyMeasurable
  have hN' : StronglyMeasurable[MeasurableSpace.comap N inferInstance] N :=
    (comap_measurable N).stronglyMeasurable
  have he := Heated.innovation_mean hp.measurable.comap_le hN.measurable.comap_le hm
    hind hJ hN' ((u.memLp_noise.comp_measurePreserving hp).integrable (by norm_num))
    (hN.hasLaw.integrable IsGaussian.integrable_id) (√(1 - 1 / a)) (√a)⁻¹
  refine he.trans ?_
  have h₁ := noise_mean u hp one_pos
  simp only [Real.sqrt_one, one_smul] at h₁
  filter_upwards [h₁] with w hw
  simp only [Pi.sub_apply, Pi.smul_apply, T, hw]


section Tests

variable {F B D N : Ω → Space n} {l r : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem integrable_dot (hF : MemLp F 2 μ) (hB : MemLp B 2 μ) :
    Integrable (fun w => ⟪F w, B w⟫) μ :=
  (hF.norm.integrable_mul hB.norm).mono'
    (hF.aestronglyMeasurable.inner hB.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

/-- The extra noise drops out of the innovation pairing even though it
appears in the conditional expectation. -/
theorem innovation_dot (hF : MemLp F 2 μ) (hB : MemLp B 2 μ)
    (hN : HasLaw N (stdGaussian (Space n)) μ) (hind : IndepFun F N μ)
    (hD : D =ᵐ[μ] fun w => l • B w - r • N w) :
    (∫ w, ⟪F w, D w⟫ ∂μ) = l * ∫ w, ⟪F w, B w⟫ ∂μ := by
  have hn : MemLp N 2 μ := hN.memLp_comp IsGaussian.memLp_two_id
  have hz : (∫ w, ⟪F w, N w⟫ ∂μ) = 0 := by
    have h := hind.integral_bilin (hF.integrable (by norm_num)) (hn.integrable (by norm_num))
      (innerSL ℝ)
    rw [hN.integral_eq, integral_id_stdGaussian, map_zero] at h
    exact h
  calc
    _ = ∫ w, (l * ⟪F w, B w⟫ - r * ⟪F w, N w⟫) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hD] with w hw
      rw [hw, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    _ = _ := by
      rw [integral_sub ((integrable_dot hF hB).const_mul _) ((integrable_dot hF hn).const_mul _),
        integral_const_mul, integral_const_mul, hz, mul_zero, sub_zero]

omit [IsProbabilityMeasure μ] in
/-- Evaluate one test with an arbitrary scalar multiplier. -/
theorem scaled_test {x b : ℝ} (c : ℝ)
    (hF : (∫ w, ‖F w‖ ^ 2 ∂μ) = x) (hB : (∫ w, ⟪F w, B w⟫ ∂μ) = b) :
    (∫ w, ⟪c • F w, B w⟫ ∂μ) - (∫ w, ‖c • F w‖ ^ 2 ∂μ) / 2 =
      c * b - c ^ 2 * x / 2 := by
  simp only [real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    integral_const_mul, hF, hB]

end Tests

private theorem gain {x b w l e : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hl : l ^ 2 ≤ 1)
    (he : 0 ≤ e) (hp : w * x - e ≤ b) :
    w ^ 2 * l ^ 2 * x ≤ 2 * ((w * l) * (l * b) - (w * l) ^ 2 * x / 2) + 2 * e := by
  have hwl : w * l ^ 2 ≤ 1 := (mul_le_of_le_one_left (sq_nonneg _) hw').trans hl
  linarith only [mul_le_mul_of_nonneg_right hwl he,
    mul_le_mul_of_nonneg_left hp (mul_nonneg hw (sq_nonneg l))]

/-- Choose the two test multipliers. The factor 1 - 1/a is the exact
attenuation in the test conditioned on the heated observation. -/
theorem gains {x y b d e : ℝ} {J : ℝ≥0∞}
    (ht : 0 < t) (ht' : t ≤ 1) (ha : 2 ≤ a)
    (he : 0 ≤ e) (hb : √(1 - t) * y - e ≤ b) (hd : √(1 - t) * √t * x - e ≤ d)
    (hJ : J ≠ ∞)
    (htest : ∀ c k : ℝ, ENNReal.ofReal (c * b - c ^ 2 * y / 2) +
      ENNReal.ofReal (k * (√(1 - 1 / a) * d) - k ^ 2 * x / 2) ≤ J) :
    (1 - t) * (y + t * (1 - 1 / a) * x) ≤ 2 * J.toReal + 4 * e := by
  have ha' : 0 < a := by linarith
  have hl : 0 ≤ 1 - 1 / a := sub_nonneg.mpr ((div_le_iff₀ ha').mpr (by linarith))
  have hl' : √(1 - 1 / a) ^ 2 ≤ 1 := by
    rw [sq_sqrt hl]
    exact sub_le_self _ (by positivity)
  have hc : √(1 - t) ≤ 1 := sqrt_le_one.mpr (by linarith)
  have hw : √(1 - t) * √t ≤ 1 :=
    (mul_le_of_le_one_left (sqrt_nonneg _) hc).trans (sqrt_le_one.mpr ht')
  have h₁ := gain (l := 1) (sqrt_nonneg _) hc (by norm_num) he hb
  have h₂ := gain (by positivity) hw hl' he hd
  rw [sq_sqrt (sub_nonneg.mpr ht'), one_pow, mul_one, mul_one, one_mul] at h₁
  rw [mul_pow, sq_sqrt (sub_nonneg.mpr ht'), sq_sqrt ht.le, sq_sqrt hl] at h₂
  have H := (ENNReal.ofReal_le_iff_le_toReal hJ).mp
    (ENNReal.ofReal_add_le.trans (htest (√(1 - t)) (√(1 - t) * √t * √(1 - 1 / a))))
  linarith only [h₁, h₂, H]

end Letters.HeatLaw
