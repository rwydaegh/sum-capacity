import Letters.Sender
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The finite Gaussian score is the regression of the scaled noise on
the actual label and noisy observation. The calculation retains zero
weights and repeated letters. -/

noncomputable section

namespace Letters.Sender

open MeasureTheory ProbabilityTheory Entropy Channel
open scoped ENNReal RealInnerProductSpace MeasureTheory

variable {n : ℕ} (u : Sender n)

theorem measurable_obs (t : ℝ) :
    Measurable (fun p : (u.W × u.I) × Space n => u.obs t p.1 p.2) :=
  (measurable_fst.comp measurable_fst).prodMk
    (((measurable_of_finite u.X).comp (measurable_snd.comp measurable_fst)).add
      (measurable_snd.const_smul (Real.sqrt t)))

theorem measurable_score (t : ℝ) : Measurable (u.score t) := by
  refine measurable_from_prod_countable_right fun w => ?_
  exact ((ShiftLaw.measurable_score (u.q w) (ShiftLaw.units (Real.sqrt t) u.X)).comp
    (measurable_id.const_smul (Real.sqrt t)⁻¹)).const_smul (Real.sqrt t)⁻¹

theorem measurable_f (t : ℝ) :
    Measurable (fun p : (u.W × u.I) × Space n => u.f t p.1 p.2) :=
  (u.measurable_score t).comp (u.measurable_obs t)

theorem memLp_noise : MemLp (fun p => p.2) 2 u.law :=
  (IsGaussian.memLp_two_id (μ := stdGaussian (Space n))).comp_snd u.joint.dist

section Integration

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {ι : Type} [Fintype ι] (q : Law ι) (x : ι → Space n)

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private theorem atom_add (i : ι) (z : Space n) :
    atom q x i (x i + z) = q.prob i * GaussianList.pdf 1 z := by
  unfold atom Score.component GaussianList.pdf GaussianList.mass
  rw [add_sub_cancel_left]
  change q.prob i / (Real.pi / (2 : ℝ)⁻¹) ^ ((Module.finrank ℝ (Space n) : ℝ) / 2) *
    Real.exp (-(2 * 1)⁻¹ * ‖z‖ ^ 2) = _
  rw [show -(2 * (1 : ℝ))⁻¹ * ‖z‖ ^ 2 = -‖z‖ ^ 2 / (2 * 1) by ring,
    show Real.pi / (2 : ℝ)⁻¹ = 2 * Real.pi * 1 by ring]
  ring

omit [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private theorem atom_integral (i : ι) (g : Space n → F) :
    q.prob i • (∫ z, g (x i + z) ∂stdGaussian (Space n)) = ∫ y, atom q x i y • g y := by
  rw [← GaussianList.gaussian_one, GaussianList.gaussian, Empirical.output,
    integral_withDensity_eq_integral_toReal_smul
      (GaussianList.continuous_pdf 1).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_smul, ← integral_add_left_eq_self (fun y => atom q x i y • g y) (x i)]
  simp only [atom_add, ENNReal.toReal_ofReal (GaussianList.pdf_pos one_pos _).le, mul_smul]

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F] in
private theorem atom_integrable (i : ι) (g : Space n → F) (hp : q.prob i ≠ 0)
    (hi : Integrable (fun y => atom q x i y • g y)) :
    Integrable (fun z => g (x i + z)) (stdGaussian (Space n)) := by
  rw [← GaussianList.gaussian_one, GaussianList.gaussian, Empirical.output,
    integrable_withDensity_iff_integrable_smul'
      (GaussianList.continuous_pdf 1).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply (integrable_fun_smul_iff hp _).mp
  simpa only [atom_add, ENNReal.toReal_ofReal (GaussianList.pdf_pos one_pos _).le,
    mul_smul] using hi.comp_add_left (x i)

private theorem ae_positive :
    ∀ᵐ i ∂u.joint.dist, (u.q i.1).prob i.2 ≠ 0 := by
  rw [Law.dist, Measure.ae_sum_iff]
  intro i
  by_cases h : (u.q i.1).prob i.2 = 0
  · simp [joint, h]
  · apply Measure.ae_smul_measure
    simpa using h

/-- Integrate a test which can still depend on the transmitted letter.
The almost-everywhere step handles letters with zero conditional weight. -/
private theorem integrate_components (z : u.I → Space n) (G : u.W → u.I → Space n → F)
    (hm : ∀ w i, Measurable (G w i))
    (hi : ∀ w i, Integrable (fun y => atom (u.q w) z i y • G w i y)) :
    Integrable (fun p => G p.1.1 p.1.2 (z p.1.2 + p.2)) u.law ∧
    (∫ p, G p.1.1 p.1.2 (z p.1.2 + p.2) ∂u.law) =
      ∑ w, u.r.prob w • ∑ i, ∫ y, atom (u.q w) z i y • G w i y := by
  have ha : Measurable (fun p : (u.W × u.I) × Space n => G p.1.1 p.1.2 (z p.1.2 + p.2)) :=
    measurable_from_prod_countable_right fun i =>
      (hm i.1 i.2).comp ((measurable_const (a := z i.2)).add measurable_id)
  have hb : Integrable (fun p => G p.1.1 p.1.2 (z p.1.2 + p.2)) u.law := by
    refine (integrable_prod_iff ha.aestronglyMeasurable).mpr ⟨?_, Integrable.of_finite⟩
    filter_upwards [u.ae_positive] with i hp
    exact atom_integrable (u.q i.1) z i.2 _ hp (hi i.1 i.2)
  refine ⟨hb, ?_⟩
  rw [law, integral_prod _ hb, Law.integral_dist, Fintype.sum_prod_type]
  simp only [joint, mul_smul, atom_integral, Finset.smul_sum]

omit [CompleteSpace F] in
private theorem atom_of_pdf (g : Space n → F) (hm : Measurable g)
    (hi : Integrable (fun y => pdf q x y • g y)) (i : ι) :
    Integrable (fun y => atom q x i y • g y) := by
  refine hi.mono ((integrable_atom q x i).aestronglyMeasurable.smul
    hm.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (atom_nonneg q x i y),
    Real.norm_of_nonneg (pdf_pos q x y).le]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun j => atom q x j y) (fun j _ => atom_nonneg q x j y)
      (Finset.mem_univ i)) (norm_nonneg _)

private theorem integrate_mixture (z : u.I → Space n) (G : u.W → Space n → F)
    (hm : ∀ w, Measurable (G w))
    (hi : ∀ w, Integrable (fun y => pdf (u.q w) z y • G w y)) :
    Integrable (fun p => G p.1.1 (z p.1.2 + p.2)) u.law ∧
    (∫ p, G p.1.1 (z p.1.2 + p.2) ∂u.law) =
      ∑ w, u.r.prob w • ∫ y, pdf (u.q w) z y • G w y := by
  have ha (w : u.W) := atom_of_pdf (u.q w) z (G w) (hm w) (hi w)
  obtain ⟨h, he⟩ := u.integrate_components z (fun w _ => G w) (fun w _ => hm w) ha
  refine ⟨h, he.trans ?_⟩
  refine Finset.sum_congr rfl fun w _ => congrArg (u.r.prob w • ·) ?_
  rw [← integral_finsetSum _ (fun i _ => ha w i)]
  simp_rw [← Finset.sum_smul]
  rfl

end Integration

variable {t : ℝ}

theorem normalized_obs (ht : 0 < t) (i : u.W × u.I) (z : Space n) :
    (Real.sqrt t)⁻¹ • (u.obs t i z).2 = ShiftLaw.units (Real.sqrt t) u.X i.2 + z := by
  simp only [obs, ShiftLaw.units, smul_add, inv_smul_smul₀ (Real.sqrt_pos.mpr ht).ne']

/-- In standard noise units, each label has its own Gaussian mixture density. -/
theorem integral_normalized (ht : 0 < t) (G : u.W → Space n → ℝ)
    (hm : ∀ w, Measurable (G w))
    (hi : ∀ w, Integrable (fun y => pdf (u.q w) (ShiftLaw.units (Real.sqrt t) u.X) y * G w y)) :
    (∫ p, G p.1.1 ((Real.sqrt t)⁻¹ • (u.obs t p.1 p.2).2) ∂u.law) =
      ∑ w, u.r.prob w * ∫ y, pdf (u.q w) (ShiftLaw.units (Real.sqrt t) u.X) y * G w y := by
  simp_rw [u.normalized_obs ht]
  exact (u.integrate_mixture (ShiftLaw.units (Real.sqrt t) u.X) G hm hi).2

theorem memLp_f (ht : 0 < t) : MemLp (fun p => u.f t p.1 p.2) 2 u.law := by
  let z := ShiftLaw.units (Real.sqrt t) u.X
  have h := u.integrate_mixture z (fun w y => ‖ShiftLaw.score (u.q w) z y‖ ^ 2)
    (fun w => (ShiftLaw.measurable_score (u.q w) z).norm.pow_const 2)
    (fun w => ShiftLaw.integrable_fisher (u.q w) z)
  have hm : Measurable (fun p : (u.W × u.I) × Space n =>
      ShiftLaw.score (u.q p.1.1) z (z p.1.2 + p.2)) :=
    measurable_from_prod_countable_right fun i =>
      (ShiftLaw.measurable_score (u.q i.1) z).comp ((measurable_const (a := z i.2)).add measurable_id)
  have hf := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr h.1
  unfold f score
  simp_rw [u.normalized_obs ht]
  exact hf.const_smul (Real.sqrt t)⁻¹

section Regression

variable {ι : Type} [Fintype ι] (q : Law ι) (x : ι → Space n)

private theorem weighted_score (s : Set (Space n)) (y : Space n) :
    pdf q x y • s.indicator (ShiftLaw.score q x) y =
      ∑ i, atom q x i y • s.indicator (fun a => a - x i) y := by
  by_cases h : y ∈ s
  · simp only [Set.indicator_of_mem h, ShiftLaw.score, Score.negScore, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change pdf q x y • ((atom q x i y / pdf q x y) • ((1 : ℝ)⁻¹ • (y - x i))) = _
    rw [inv_one, one_smul, smul_smul, mul_div_cancel₀ _ (pdf_pos q x y).ne']
  · simp only [Set.indicator_of_notMem h, smul_zero, Finset.sum_const_zero]

private theorem integrable_displacement {s : Set (Space n)} (hs : MeasurableSet s) (i : ι) :
    Integrable (fun y => atom q x i y • s.indicator (fun a => a - x i) y) := by
  rw [← Set.indicator_smul]
  apply Integrable.indicator _ hs
  have ha := integrable_atom q x i
  refine (ha.add (integrable_atom_second q x i)).mono'
    (ha.aestronglyMeasurable.smul
      (measurable_id.sub (measurable_const (a := x i))).aestronglyMeasurable) ?_
  filter_upwards with y
  simp only [Pi.add_apply, norm_smul, Real.norm_of_nonneg (atom_nonneg q x i y)]
  rw [← mul_one_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖y - x i‖ - 1)])
    (atom_nonneg q x i y)

private theorem regression_event (z : u.I → Space n) (s : u.W → Set (Space n))
    (hs : ∀ w, MeasurableSet (s w)) :
    (∫ p, (s p.1.1).indicator (ShiftLaw.score (u.q p.1.1) z) (z p.1.2 + p.2) ∂u.law) =
      ∫ p, (s p.1.1).indicator (fun y => y - z p.1.2) (z p.1.2 + p.2) ∂u.law := by
  have hd (w : u.W) := integrable_displacement (u.q w) z (hs w)
  have hi (w : u.W) :
      Integrable (fun y => pdf (u.q w) z y • (s w).indicator (ShiftLaw.score (u.q w) z) y) := by
    simp_rw [weighted_score]
    exact integrable_finsetSum _ fun i _ => hd w i
  rw [(u.integrate_mixture z (fun w => (s w).indicator (ShiftLaw.score (u.q w) z))
      (fun w => (ShiftLaw.measurable_score _ _).indicator (hs w)) hi).2,
    (u.integrate_components z (fun w i => (s w).indicator (fun y => y - z i))
      (fun w i => (measurable_id.sub (measurable_const (a := z i))).indicator (hs w)) hd).2]
  refine Finset.sum_congr rfl fun w _ => congrArg (u.r.prob w • ·) ?_
  simp_rw [weighted_score]
  exact integral_finsetSum _ fun i _ => hd w i

private theorem score_setIntegral (ht : 0 < t) {s : Set (u.W × Space n)} (hs : MeasurableSet s) :
    (∫ p in (fun p => u.obs t p.1 p.2) ⁻¹' s, u.f t p.1 p.2 ∂u.law) =
      ∫ p in (fun p => u.obs t p.1 p.2) ⁻¹' s, (Real.sqrt t)⁻¹ • p.2 ∂u.law := by
  let z := ShiftLaw.units (Real.sqrt t) u.X
  let B := fun w : u.W => (fun y : Space n => (w, Real.sqrt t • y)) ⁻¹' s
  have hb (w : u.W) : MeasurableSet (B w) :=
    hs.preimage ((measurable_const (a := w)).prodMk (measurable_id.const_smul (Real.sqrt t)))
  have he (i : u.W × u.I) (a : Space n) :
      (z i.2 + a ∈ B i.1) ↔ u.obs t i a ∈ s := by
    change (i.1, Real.sqrt t • (z i.2 + a)) ∈ s ↔ _
    rw [← u.normalized_obs ht i a, smul_inv_smul₀ (Real.sqrt_pos.mpr ht).ne']
    rfl
  have h := congrArg ((Real.sqrt t)⁻¹ • ·) (u.regression_event z B hb)
  rw [← integral_smul, ← integral_smul] at h
  rw [← integral_indicator (hs.preimage (u.measurable_obs t)),
      ← integral_indicator (hs.preimage (u.measurable_obs t))]
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ (fun p : (u.W × u.I) × Space n => u.obs t p.1 p.2) ⁻¹' s
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem ((he p.1 p.2).mpr hp)]
      unfold f score
      rw [u.normalized_obs ht]
      rfl
    · rw [Set.indicator_of_notMem hp,
        Set.indicator_of_notMem (mt (he p.1 p.2).mp hp), smul_zero]
  · apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ (fun p : (u.W × u.I) × Space n => u.obs t p.1 p.2) ⁻¹' s
    · rw [Set.indicator_of_mem ((he p.1 p.2).mpr hp), Set.indicator_of_mem hp,
        add_sub_cancel_left]
    · rw [Set.indicator_of_notMem (mt (he p.1 p.2).mp hp),
        Set.indicator_of_notMem hp, smul_zero]

/-- At variance t, the score is the conditional mean of the standard noise
divided by √t. Conditioning includes the sender's label. -/
theorem f_condExp (ht : 0 < t) :
    (fun p => u.f t p.1 p.2) =ᵐ[u.law]
      u.law[fun p => (Real.sqrt t)⁻¹ • p.2 |
        MeasurableSpace.comap (fun p => u.obs t p.1 p.2) inferInstance] := by
  have h := (u.memLp_f ht).integrable (by norm_num)
  refine ae_eq_condExp_of_forall_setIntegral_eq (u.measurable_obs t).comap_le
    ((u.memLp_noise.const_smul (Real.sqrt t)⁻¹).integrable (by norm_num))
    (fun _ _ _ => h.integrableOn) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩ _
    exact u.score_setIntegral ht hs
  · exact ((u.measurable_score t).comp
      (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable

theorem integral_f (ht : 0 < t) : (∫ p, u.f t p.1 p.2 ∂u.law) = 0 := by
  rw [integral_congr_ae (u.f_condExp ht), integral_condExp (u.measurable_obs t).comap_le,
    integral_smul, law, integral_fun_snd (fun z => z), integral_id_stdGaussian,
    smul_zero, smul_zero]

end Regression

/-- A square-integrable test of the observation pairs equally with the
score and with the scaled noise. -/
theorem score_test (ht : 0 < t) {k : u.W × Space n → Space n} (hk : Measurable k)
    (hi : MemLp (fun p => k (u.obs t p.1 p.2)) 2 u.law) :
    (∫ p, ⟪k (u.obs t p.1 p.2), u.f t p.1 p.2⟫ ∂u.law) =
      ∫ p, ⟪k (u.obs t p.1 p.2), (Real.sqrt t)⁻¹ • p.2⟫ ∂u.law := by
  let m := MeasurableSpace.comap (fun p : (u.W × u.I) × Space n => u.obs t p.1 p.2) inferInstance
  have hm : StronglyMeasurable[m] (fun p => k (u.obs t p.1 p.2)) :=
    (hk.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hg : MemLp (fun p => (Real.sqrt t)⁻¹ • p.2) 2 u.law :=
    u.memLp_noise.const_smul (Real.sqrt t)⁻¹
  have hx : Integrable (fun p => ⟪k (u.obs t p.1 p.2), (Real.sqrt t)⁻¹ • p.2⟫) u.law :=
    (hi.norm.integrable_mul hg.norm).mono'
      (hi.aestronglyMeasurable.inner hg.aestronglyMeasurable)
      (ae_of_all _ fun _ => norm_inner_le_norm _ _)
  have he := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hm hx
    (hg.integrable (by norm_num))
  rw [← integral_condExp (u.measurable_obs t).comap_le (f := fun p =>
    ⟪k (u.obs t p.1 p.2), (Real.sqrt t)⁻¹ • p.2⟫)]
  apply integral_congr_ae
  filter_upwards [he, u.f_condExp ht] with p hp hp'
  rw [hp']
  exact hp.symm

/-- The same identity with the score integrated directly against the
pushforward law of the observation and label. -/
theorem score_test_map (ht : 0 < t) {k : u.W × Space n → Space n} (hk : Measurable k)
    (hi : MemLp k 2 (u.law.map (fun p => u.obs t p.1 p.2))) :
    (∫ y, ⟪k y, u.score t y⟫ ∂u.law.map (fun p => u.obs t p.1 p.2)) =
      ∫ p, ⟪k (u.obs t p.1 p.2), (Real.sqrt t)⁻¹ • p.2⟫ ∂u.law := by
  have hm : Measurable (fun y => ⟪k y, u.score t y⟫) :=
    continuous_inner.measurable.comp (hk.prodMk (u.measurable_score t))
  rw [integral_map (u.measurable_obs t).aemeasurable hm.aestronglyMeasurable]
  exact u.score_test ht hk (hi.comp_of_map (u.measurable_obs t).aemeasurable)

theorem projected_test (ht : 0 < t) (v : Space n) {k : u.W × Space n → ℝ}
    (hk : Measurable k) (hi : MemLp (fun p => k (u.obs t p.1 p.2)) 2 u.law) :
    (∫ p, ⟪v, u.f t p.1 p.2⟫ * k (u.obs t p.1 p.2) ∂u.law) =
      ∫ p, ((Real.sqrt t)⁻¹ * ⟪v, p.2⟫) * k (u.obs t p.1 p.2) ∂u.law := by
  have ha : MemLp (fun p => k (u.obs t p.1 p.2) • v) 2 u.law :=
    hi.smul (memLp_const (p := ∞) v)
  have he := u.score_test ht (k := fun y => k y • v) (hk.smul measurable_const) ha
  simpa only [real_inner_smul_left, real_inner_smul_right, mul_comm (k _), mul_assoc] using he

/-- At unit variance the cross moment with the noise is exactly the
score's own second moment, in any two directions. -/
theorem f_inner_noise (v w : Space n) :
    (∫ p, ⟪v, u.f 1 p.1 p.2⟫ * ⟪p.2, w⟫ ∂u.law) =
      ∫ p, ⟪v, u.f 1 p.1 p.2⟫ * ⟪w, u.f 1 p.1 p.2⟫ ∂u.law := by
  have he := u.projected_test one_pos w (k := fun y => ⟪v, u.score 1 y⟫)
    ((innerSL ℝ v).continuous.measurable.comp (u.measurable_score 1)) ((u.memLp_f one_pos).const_inner v)
  simpa only [Real.sqrt_one, inv_one, one_mul, f, real_inner_comm w,
    mul_comm _ (inner ℝ v _)] using he.symm

end Letters.Sender
