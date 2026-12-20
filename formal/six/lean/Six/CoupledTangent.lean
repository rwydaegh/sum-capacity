import Six.ScaledTangent
import Six.ScaledEntropy
import Six.HeatScore

/-! # Entropy of coupled observations

Only the observation at which the tangent is taken has to be a finite
Gaussian mixture. The other marginal may have any density with finite
entropy and second moment. There is no independence hypothesis on the
two observations.
-/

noncomputable section
namespace Six.Heat

open Letters Letters.Channel Letters.Channel.GaussianInputs Letters.Entropy
open Letters.ShiftLaw MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]
    {μ : Measure Ω} {Y Y' : Ω → Space n} {s t : ℝ} {p : Law ι} {z : ι → Space n}
    {f : Space n → ℝ}

private theorem observe (hf : Measurable f) (hn : ∀ y, 0 ≤ f y)
    (h : HasLaw Y (Empirical.output volume f) μ) {g : Space n → ℝ} (hg : Measurable g) :
    (Integrable (fun ω => g (Y ω)) μ ↔ Integrable (fun y => f y * g y)) ∧
    (∫ ω, g (Y ω) ∂μ) = ∫ y, f y * g y := by
  have ha : Integrable (fun ω => g (Y ω)) μ ↔ Integrable g (Empirical.output volume f) := by
    rw [← h.map_eq, integrable_map_measure hg.aestronglyMeasurable h.aemeasurable]
    rfl
  have hb : (∫ ω, g (Y ω) ∂μ) = ∫ y, g y ∂Empirical.output volume f :=
    h.integral_comp hg.aestronglyMeasurable
  have ht : ∀ᵐ y ∂(volume : Measure (Space n)), ENNReal.ofReal (f y) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [ha, hb, Empirical.output, integrable_withDensity_iff_integrable_smul'
    hf.ennreal_ofReal ht, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal ht]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, iff_self, and_self]

private theorem density_measurable (s : ℝ) (p : Law ι) (z : ι → Space n) :
    Measurable (scaledPdf s p z) := by
  unfold scaledPdf Entropy.pdf Score.density Score.component
  fun_prop

theorem observation_lp (hs : 0 < s) (h : HasLaw Y (sideLaw s p z) μ) : MemLp Y 2 μ := by
  have hi : MemLp id 2 (normal n (s^2)) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr (normal_energy _ _)
  have hc := scaled_test hs p z (fun y => ‖y‖^2)
    (fun i => ((memLp_const (z i)).add hi).norm.integrable_sq)
  have he := observe (density_measurable s p z) (fun y => (scaledPdf_pos hs p z y).le)
    h (g := fun y => ‖y‖^2) (by fun_prop)
  exact (memLp_two_iff_integrable_sq_norm h.aemeasurable.aestronglyMeasurable).mpr
    (he.1.mpr hc.1)

variable [IsProbabilityMeasure μ]

private theorem arbitrary_cross (hs : 0 < s) (p : Law ι) (z : ι → Space n)
    (hf : Measurable f) (hn : ∀ y, 0 ≤ f y) (hi : Integrable (fun y => f y * -log (f y)))
    (h : HasLaw Y (Empirical.output volume f) μ) (hY : MemLp Y 2 μ) :
    (∫ y, f y * -log (f y)) ≤ ∫ ω, -log (scaledPdf s p z (Y ω)) ∂μ := by
  have hh := observe hf hn h (g := fun _ => (1 : ℝ)) measurable_const
  have hmass : (∫ y, f y) = 1 := by simpa using hh.2.symm
  have hfi := Integrable.of_integral_ne_zero (hmass.trans_ne one_ne_zero)
  have hpi := Integrable.of_integral_ne_zero ((integral_scaledPdf hs p z).trans_ne one_ne_zero)
  have hc := observe hf hn h (g := fun y => -log (scaledPdf s p z y)) (density_measurable s p z).log.neg
  have hci := hc.1.mp (scaled_int hs p z hY)
  refine le_trans ?_ hc.2.symm.le
  calc
    _ ≤ ∫ y, f y * -log (scaledPdf s p z y) + (scaledPdf s p z y - f y) := by
      refine integral_mono hi (hci.add (hpi.sub hfi)) fun y => ?_
      have hy := scaledPdf_pos hs p z y
      rcases (hn y).eq_or_lt with he | hp
      · simp [← he, hy.le]
      have hv := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hp)) hp.le
      rw [mul_sub, log_div hy.ne' hp.ne', mul_div_cancel₀ _ hp.ne'] at hv
      linarith only [hv]
    _ = _ := by
      rw [integral_add hci (hpi.sub' hfi), integral_sub hpi hfi, integral_scaledPdf hs,
        hmass, sub_self, add_zero]

/-- A coupling bound for an arbitrary target density f. The reference
observation Y has Gaussian component variance s². -/
theorem density_tangent (hs : 0 < s) (h : HasLaw Y (sideLaw s p z) μ)
    (hf : Measurable f) (hn : ∀ y, 0 ≤ f y) (hi : Integrable (fun y => f y * -log (f y)))
    (h' : HasLaw Y' (Empirical.output volume f) μ) (hY' : MemLp Y' 2 μ) :
    2 * ((∫ y, f y * -log (f y)) - scaledEntropy s p z) ≤
      2 * (∫ ω, ⟪s⁻¹ • score p (units s z) (s⁻¹ • Y ω), Y' ω - Y ω⟫ ∂μ) +
        (∫ ω, ‖Y' ω - Y ω‖^2 ∂μ) / s^2 := by
  have hY := observation_lp hs h
  have hsco : MemLp (fun ω => s⁻¹ • score p (units s z) (s⁻¹ • Y ω)) 2 μ :=
    (score_lp p (units s z) (hY.const_smul s⁻¹)).const_smul s⁻¹
  have hd : MemLp (fun ω => Y' ω - Y ω) 2 μ := hY'.sub hY
  have hpair := pair_int hsco hd
  have hl := scaled_int hs p z hY
  have hquad := hd.norm.integrable_sq.div_const (2*s^2)
  have he : (∫ ω, -log (scaledPdf s p z (Y ω)) ∂μ) = scaledEntropy s p z :=
    (observe (density_measurable s p z) (fun y => (scaledPdf_pos hs p z y).le)
      h (density_measurable s p z).log.neg).2
  have hu := (arbitrary_cross hs p z hf hn hi h' hY').trans
    (integral_mono (scaled_int hs p z hY') ((hl.fun_add hpair).fun_add hquad)
      (fun ω => scaled_tangent s hs p z (Y ω) (Y' ω)))
  rw [integral_add (hl.fun_add hpair) hquad, integral_add hl hpair, he, integral_div] at hu
  rw [show (∫ ω, ‖Y' ω - Y ω‖^2 ∂μ) / (2*s^2) =
    ((∫ ω, ‖Y' ω - Y ω‖^2 ∂μ) / s^2)/2 by ring] at hu
  linarith only [hu]

/-- The entropy tangent in doubled units for any coupling of two
observations of finite input laws. Both smoothing variances can vary. -/
theorem coupled_tangent {q : Law κ} {v : κ → Space n} (hs : 0 < s) (ht : 0 < t)
    (h : HasLaw Y (sideLaw (√s) p z) μ) (h' : HasLaw Y' (sideLaw (√t) q v) μ) :
    H q v t - H p z s ≤
      2 * (∫ ω, ⟪(√s)⁻¹ • score p (units (√s) z) ((√s)⁻¹ • Y ω), Y' ω - Y ω⟫ ∂μ) +
        (∫ ω, ‖Y' ω - Y ω‖^2 ∂μ) / s := by
  have ht' := sqrt_pos.mpr ht
  have hY' := observation_lp ht' h'
  have hm := density_measurable (√t) q v
  have hn := fun y => (scaledPdf_pos ht' q v y).le
  have hi := (observe hm hn h' hm.log.neg).1.mp (scaled_int ht' q v hY')
  have hu := density_tangent (sqrt_pos.mpr hs) h hm hn hi h' hY'
  rw [sq_sqrt hs.le] at hu
  rw [H, H, sub_sub_sub_cancel_right, ← mul_sub]
  exact hu

end Six.Heat
