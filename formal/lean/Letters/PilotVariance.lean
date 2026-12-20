import Letters.PilotNoise
import Letters.Pilot
import Letters.BoostEntropy
import Letters.Heated
import Letters.ScoreTest

/-! The variance modulus for the pilot profiles. Increasing the noise
variance decreases the information in the signal. In the opposite
direction, adding an independent Gaussian increases output entropy. -/

noncomputable section

namespace Letters.Pilot

open MeasureTheory ProbabilityTheory Smoothed Channel Real
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → W} {X : Ω → Space n}
    {a b r s : ℝ}

private theorem information {Θ : Type} [MeasurableSpace Θ] {ρ : Measure Θ}
    {T : Θ → Ω × Space n} (ht : MeasurePreserving T ρ (μ.prod (stdGaussian (Space n))))
    (hX : Measurable X) (hi : Integrable (fun z => ‖X z‖^2) μ) :
    let I := ScoreTest.info ρ (fun z => (T z).1) (fun z => X (T z).1 + (T z).2)
    I ≠ ∞ ∧ I.toReal = entropy μ X - entropy (Measure.dirac (0 : Space n)) id := by
  have he := entropyGiven_translate (μ := μ) measurable_id
    (measurable_const (a := (0 : Space n))) hX
  simp only [id_eq, zero_add, entropyGiven_zero μ measurable_id] at he
  have h := labelled_klDiv (μ := μ) measurable_id hX hi
  simp only [id_eq, Measure.map_id, he] at h
  have hm : Measurable (fun z : Ω × Space n => X z.1 + z.2) :=
    (hX.comp measurable_fst).add measurable_snd
  have hp (f : Ω × Space n → Space n) (hf : Measurable f) :
      ρ.map (fun z => f (T z)) = (μ.prod (stdGaussian (Space n))).map f := by
    rw [← Function.comp_def, ← Measure.map_map hf ht.measurable, ht.map_eq]
  have hj : ρ.map (fun z => ((T z).1,X (T z).1 + (T z).2)) =
      (μ.prod (stdGaussian (Space n))).map (fun z => (z.1,X z.1 + z.2)) :=
    ((measurable_fst.prodMk hm).measurePreserving _ |>.comp ht).map_eq
  have hx : ρ.map (fun z => (T z).1) = μ := (measurePreserving_fst.comp ht).map_eq
  dsimp only [ScoreTest.info]
  rw [hj, hx, hp _ hm]
  exact h

private theorem scale_entropy (hX : Measurable X) (hi : Integrable (fun z => ‖X z‖^2) μ)
    (ha : a^2 ≤ 1) : entropy μ (fun z => a • X z) ≤ entropy μ X := by
  let N := stdGaussian (Space n)
  let c := √(1-a^2)
  have he : a^2 + c^2 = 1 := by unfold c; rw [sq_sqrt (sub_nonneg.mpr ha)]; ring
  have hm : MeasurePreserving (fun z : Space n × Space n => a • z.1 + c • z.2) (N.prod N) N := by
    have hh := Heated.rotation (μ := N.prod N) measurePreserving_fst.hasLaw
      measurePreserving_snd.hasLaw (indepFun_prod measurable_id measurable_id) he
    exact ⟨(measurable_fst.const_smul a).add (measurable_snd.const_smul c),
      (measurePreserving_fst.hasLaw.fun_comp hh).map_eq⟩
  let P := (μ.prod N).prod N
  have hs : MeasurePreserving (fun z : (Ω × Space n) × Space n => (z.1.1,a • z.1.2 + c • z.2))
      P (μ.prod N) :=
    ((MeasurePreserving.id μ).prod hm).comp (measurePreserving_prodAssoc μ N N)
  have hy : Measurable (fun z : Ω × Space n => X z.1 + z.2) :=
    (hX.comp measurable_fst).add measurable_snd
  have hu : Measurable (fun z : Space n × Space n => a • z.1 + c • z.2) := hm.measurable
  have hi' : Integrable (fun z => ‖a • X z‖^2) μ := by
    simp only [norm_smul, mul_pow]
    exact hi.const_mul _
  have hx' : Measurable (fun z => a • X z) := hX.const_smul a
  have hd := ScoreTest.info_noise (μ := P) measurable_fst.fst (hy.comp measurable_fst)
    measurable_snd (indepFun_prod (measurable_fst.prodMk hy) measurable_id) hu
  have he' : (fun z : (Ω × Space n) × Space n => a • (X z.1.1 + z.1.2) + c • z.2) =
      fun z => a • X z.1.1 + (a • z.1.2 + c • z.2) := by
    funext z
    rw [smul_add, add_assoc]
  have ht : MeasurePreserving Prod.fst P (μ.prod N) := measurePreserving_fst
  have h := information ht hX hi
  have h' := information hs hx' hi'
  dsimp only [Function.comp_apply] at hd
  rw [he'] at hd
  have hk := ENNReal.toReal_mono h.1 hd
  rw [h'.2,h.2] at hk
  linarith only [hk]

/-- Scaling down the signal decreases its information in unit noise,
including when a measurable label is already available. -/
theorem entropyGiven_contraction (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun z => ‖X z‖^2) μ) (ha : a^2 ≤ 1) :
    entropyGiven μ L (fun z => a • X z) ≤ entropyGiven μ L X := by
  let K := condDistrib X L μ
  have : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have hi' : Integrable (fun z : Space n => ‖id z‖ ^ 2) (K ∘ₘ μ.map L) := by
    rw [condDistrib_comp_map hL.aemeasurable hX.aemeasurable]
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mpr hi
  have hj : Integrable (fun z : Space n => ‖a • z‖ ^ 2) (K ∘ₘ μ.map L) := by
    simp only [norm_smul, mul_pow]
    exact hi'.const_mul _
  have hm : Measurable (fun z : Space n => a • z) := measurable_id.const_smul a
  change entropyGiven μ L ((fun z => a • z) ∘ X) ≤ entropyGiven μ L (id ∘ X)
  rw [entropyGiven_comp hL hX hm, entropyGiven_comp hL hX measurable_id]
  refine integral_mono_ae (conditional_integrable hm hj) (conditional_integrable measurable_id hi') ?_
  filter_upwards [Measure.ae_integrable_of_integrable_comp hi'] with w hw
  exact scale_entropy measurable_id hw ha

omit [IsProbabilityMeasure μ] in
private theorem scale_energy (a : ℝ) (hi : Integrable (fun z => ‖X z‖^2) μ) :
    Integrable (fun z => ‖a • X z‖^2) μ := by
  simp only [norm_smul, mul_pow]
  exact hi.const_mul _

theorem H_variance_upper (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun z => ‖X z‖^2) μ) (hr : 0 < r) (hrs : r ≤ s) :
    H μ L X s ≤ H μ L X r + log (s/r) := by
  have hs := hr.trans_le hrs
  have ha : (√r / √s)^2 ≤ 1 := by
    rw [div_pow, sq_sqrt hr.le, sq_sqrt hs.le, div_le_iff₀ hs, one_mul]
    exact hrs
  have hx : Measurable (fun z => (√r)⁻¹ • X z) := hX.const_smul (√r)⁻¹
  have h := entropyGiven_contraction hL hx (scale_energy _ hi) ha
  have he : √r / √s * (√r)⁻¹ = (√s)⁻¹ := by field_simp
  simp only [smul_smul, he] at h
  unfold H
  rw [log_div hs.ne' hr.ne']
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2/(n:ℝ) by positivity)]

private theorem additional_noise (hn : 0 < n) (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun z => ‖X z‖^2) μ) (ha : 0 ≤ a) :
    entropyGiven μ L X ≤ entropyGiven (μ.prod (GaussianInputs.normal n a))
      (fun z => L z.1) (fun z => X z.1 + z.2) := by
  let B := 1 + (∫ z, ‖X z‖^2 ∂μ) / n
  have he : 0 ≤ (∫ z, ‖X z‖^2 ∂μ) := integral_nonneg fun _ => sq_nonneg _
  have hb : 0 < B := by unfold B; positivity
  have ht : (GaussianInputs.normal n a).map id =
      (stdGaussian (Space n)).map (fun z => √a • z) := by rw [Measure.map_id]; rfl
  have h := entropyGiven_boost hn hL hX hi measurable_id ha ht (le_refl B)
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity)
    (log_nonneg (le_add_of_nonneg_right (div_nonneg ha hb.le))))).trans h

private theorem scale_identity (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → W)
    (X : Ω → Space n) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) :
    H μ L X s = log r + 2 / (n:ℝ) * ((n:ℝ)/2 * log (1 + (s/r-1)) +
      entropyGiven μ L (fun z => (√(1 + (s/r-1)))⁻¹ • ((√r)⁻¹ • X z)) - noise n) := by
  have hf : (√(s/r))⁻¹ * (√r)⁻¹ = (√s)⁻¹ := by
    rw [sqrt_div hs.le]
    field_simp
  simp only [H,
    show 1 + (s/r-1) = s/r by ring, smul_smul, hf, log_div hs.ne' hr.ne']
  field_simp
  ring

/-- Raising the noise variance from r to s cannot decrease the conditional
entropy. Its gain is at most that of the noise alone. -/
theorem H_variance (hn : 0 < n) (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun z => ‖X z‖^2) μ) (hr : 0 < r) (hrs : r ≤ s) :
    H μ L X r ≤ H μ L X s ∧ H μ L X s ≤ H μ L X r + log (s/r) := by
  refine ⟨?_, H_variance_upper hL hX hi hr hrs⟩
  let a := s/r-1
  have ha : 0 ≤ a := sub_nonneg.mpr ((one_le_div hr).mpr hrs)
  have hx : Measurable (fun z => (√r)⁻¹ • X z) := hX.const_smul (√r)⁻¹
  have h := additional_noise hn hL hx (scale_energy _ hi) ha
  have he := entropyGiven_noise hL hx (scale_energy _ hi) measurable_id ha
    (Measure.map_id (μ := GaussianInputs.normal n a))
  rw [scale_identity μ L X hn hr (hr.trans_le hrs)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub
    (h.trans_eq he) le_rfl) (by positivity)) _

/-- Symmetric form of the same estimate, as used in the profile modulus. -/
theorem H_variance_abs (hn : 0 < n) (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun z => ‖X z‖^2) μ) (hr : 0 < r) (hs : 0 < s) :
    |H μ L X s - H μ L X r| ≤ |log s - log r| := by
  rcases le_total r s with h | h
  · obtain ⟨hl,hu⟩ := H_variance hn hL hX hi hr h
    rw [log_div hs.ne' hr.ne'] at hu
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact le_trans (by linarith only [hu] : H μ L X s - H μ L X r ≤ log s - log r) (le_abs_self _)
  · obtain ⟨hl,hu⟩ := H_variance hn hL hX hi hs h
    rw [log_div hr.ne' hs.ne'] at hu
    rw [abs_sub_comm, abs_sub_comm (log s), abs_of_nonneg (sub_nonneg.mpr hl)]
    exact le_trans (by linarith only [hu] : H μ L X r - H μ L X s ≤ log r - log s) (le_abs_self _)

end Letters.Pilot
