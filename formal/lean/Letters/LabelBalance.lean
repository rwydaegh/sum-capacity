import Letters.Smoothed

/-! The information in a label about a noisy vector equals the decrease
in differential entropy on conditioning. The label space is arbitrary.
The output densities are taken against the same Lebesgue measure. -/

noncomputable section

namespace Letters.Smoothed

open MeasureTheory ProbabilityTheory InformationTheory GaussianList
open scoped ENNReal ProbabilityTheory

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → W}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : Ω → E}

theorem measurable_fiber (K : Kernel W E) [IsMarkovKernel K] :
    Measurable (fun p : W × E => density (K p.1) id p.2) := by
  have hm : Measurable (fun p : (W × E) × E => pdf 1 (p.1.2 - p.2)) :=
    (continuous_pdf 1).measurable.comp
      ((measurable_snd.comp measurable_fst).sub measurable_snd)
  exact (hm.stronglyMeasurable.integral_kernel_prod_right'
      (κ := K.comap Prod.fst measurable_fst)).measurable

/-- Smoothing the conditional input distribution produces the joint
density with respect to the label law times volume. -/
theorem labelled_observation_law (hL : Measurable L) (hX : Measurable X) :
    (μ.prod (stdGaussian E)).map (fun p => (L p.1, X p.1 + p.2)) =
      ((μ.map L).prod volume).withDensity
        (fun p : W × E => ENNReal.ofReal (density (condDistrib X L μ p.1) id p.2)) := by
  let K := condDistrib X L μ
  have hm : Measurable (fun p : Ω × E => (L p.1, X p.1 + p.2)) :=
    (hL.comp measurable_fst).prodMk ((hX.comp measurable_fst).add measurable_snd)
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hφ' : Measurable (fun p : (W × E) × E => φ (p.1.1, p.1.2 + p.2)) :=
    hφ.comp (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd))
  have hg : Measurable (fun p : W × E => ∫⁻ z, φ (p.1, p.2 + z) ∂stdGaussian E) :=
    hφ'.lintegral_prod_right'
  erw [lintegral_map hφ hm, lintegral_prod _ (hφ.comp hm).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_fiber K).ennreal_ofReal hφ,
    lintegral_prod _ (((measurable_fiber K).ennreal_ofReal.mul hφ).aemeasurable)]
  calc
    _ = ∫⁻ p, ∫⁻ z, φ (p.1, p.2 + z) ∂stdGaussian E
        ∂((μ.map L) ⊗ₘ K) := by
          erw [compProd_map_condDistrib hL.aemeasurable hX.aemeasurable,
            lintegral_map hg (hL.prodMk hX)]
          rfl
    _ = _ := by
      rw [Measure.lintegral_compProd hg]
      refine lintegral_congr fun w => ?_
      have hw : Measurable (fun y : E => φ (w, y)) := hφ.comp measurable_prodMk_left
      have ha : Measurable (fun p : E × E => id p.1 + p.2) := measurable_fst.add measurable_snd
      have he := lintegral_map (μ := (K w).prod (stdGaussian E)) hw ha
      erw [observation_law measurable_id, lintegral_withDensity_eq_lintegral_mul _
        (measurable_density measurable_id).ennreal_ofReal hw, lintegral_prod _
        (hw.comp ha).aemeasurable] at he
      exact he.symm

theorem kl_of_densities {A : Type*} [MeasurableSpace A] {J R B : Measure A}
    [IsProbabilityMeasure J] [IsProbabilityMeasure R] {f g : A → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf' : ∀ a, 0 < f a) (hg' : ∀ a, 0 < g a)
    (hJ : J = B.withDensity (fun a => ENNReal.ofReal (f a)))
    (hR : R = B.withDensity (fun a => ENNReal.ofReal (g a)))
    (hfi : Integrable (fun a => -Real.log (f a)) J)
    (hgi : Integrable (fun a => -Real.log (g a)) J) :
    klDiv J R ≠ ∞ ∧ (klDiv J R).toReal =
      (∫ a, -Real.log (g a) ∂J) - ∫ a, -Real.log (f a) ∂J := by
  have hratio : Measurable (fun a => f a / g a) := hf.div hg
  have he : J = R.withDensity (fun a => ENNReal.ofReal (f a / g a)) := by
    rw [hR, ← withDensity_mul B hg.ennreal_ofReal hratio.ennreal_ofReal, hJ]
    congr 1
    funext a
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hg' a).le, mul_div_cancel₀ _ (hg' a).ne']
  have hac : J ≪ R := by rw [he]; exact withDensity_absolutelyContinuous _ _
  have hl : llr J R =ᵐ[J] fun a => -Real.log (g a) - -Real.log (f a) := by
    apply hac.ae_le
    filter_upwards [Measure.rnDeriv_withDensity R hratio.ennreal_ofReal] with a ha
    change Real.log ((J.rnDeriv R a).toReal) = _
    rw [he, ha, ENNReal.toReal_ofReal (div_pos (hf' a) (hg' a)).le,
      Real.log_div (hf' a).ne' (hg' a).ne']
    ring
  refine ⟨klDiv_ne_top hac ((hgi.sub hfi).congr hl.symm), ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hl, integral_sub hgi hfi]

/-- The expected absolute log density at the label and observation is
finite under the single unconditional second moment hypothesis. -/
theorem labelled_loss_integrable (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) :
    Integrable (fun p : W × E => -Real.log (density (condDistrib X L μ p.1) id p.2))
      ((μ.prod (stdGaussian E)).map (fun p => (L p.1, X p.1 + p.2))) := by
  let K := condDistrib X L μ
  have hm : Measurable (fun p : Ω × E => (L p.1, X p.1 + p.2)) :=
    (hL.comp measurable_fst).prodMk ((hX.comp measurable_fst).add measurable_snd)
  have he : Integrable (fun x : E => ‖x‖ ^ 2) (K ∘ₘ μ.map L) := by
    rw [condDistrib_comp_map hL.aemeasurable hX.aemeasurable]
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mpr hi
  have ha := Measure.ae_integrable_of_integrable_comp he
  have hb : Integrable (fun w => ∫ x, ‖x‖ ^ 2 ∂K w) (μ.map L) := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
      Measure.integrable_integral_norm_of_integrable_comp he
  have hz : Integrable (fun z : E => ‖z‖ ^ 2) (stdGaussian E) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp IsGaussian.memLp_two_id
  have hu := ((integrable_const |Real.log (1 / mass E 1)|).add
    (((hi.comp_fst (stdGaussian E)).add (hz.comp_snd μ)).const_mul 2)).add
      ((hb.comp_measurable hL).comp_fst (stdGaussian E))
  apply (integrable_map_measure (measurable_fiber K).log.neg.aestronglyMeasurable
    hm.aemeasurable).mpr
  refine hu.mono' (((measurable_fiber K).log.neg.comp hm).aestronglyMeasurable) ?_
  have hlep : ∀ᵐ p ∂μ.prod (stdGaussian E), Integrable (fun x : E => ‖x‖ ^ 2) (K (L p.1)) :=
    measurePreserving_fst.quasiMeasurePreserving.ae (ae_of_ae_map hL.aemeasurable ha)
  filter_upwards [hlep] with p hp
  change ‖-Real.log (density (K (L p.1)) id (X p.1 + p.2))‖ ≤
    |Real.log (1 / mass E 1)| + 2 * (‖X p.1‖ ^ 2 + ‖p.2‖ ^ 2) +
      ∫ x, ‖x‖ ^ 2 ∂K (L p.1)
  rw [norm_neg, Real.norm_eq_abs]
  refine (log_bound measurable_id hp (fun _ => le_rfl) _).trans ?_
  exact add_le_add_left (add_le_add_right
    ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le) _) _

/-- Average conditional differential entropy as a single expectation. -/
theorem entropyGiven_eq_labelled_loss (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) :
    entropyGiven μ L X = ∫ p : W × E, -Real.log (density (condDistrib X L μ p.1) id p.2)
      ∂((μ.prod (stdGaussian E)).map (fun p => (L p.1, X p.1 + p.2))) := by
  have hi' := labelled_loss_integrable hL hX hi
  have hd := (measurable_fiber (condDistrib X L μ)).ennreal_ofReal
  rw [labelled_observation_law hL hX, integrable_withDensity_iff_integrable_smul'
    hd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi'
  rw [labelled_observation_law hL hX, integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), integral_prod _ hi']
  simp only [entropyGiven, conditional, entropy, ENNReal.toReal_ofReal
    (density_pos measurable_id _).le, smul_eq_mul]

/-- Relative entropy of the joint law against the product of the
marginals is finite, and its value is the entropy difference. -/
theorem labelled_klDiv (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) :
    let J := (μ.prod (stdGaussian E)).map (fun p => (L p.1, X p.1 + p.2))
    let R := (μ.map L).prod ((μ.prod (stdGaussian E)).map (fun p => X p.1 + p.2))
    klDiv J R ≠ ∞ ∧ (klDiv J R).toReal = entropy μ X - entropyGiven μ L X := by
  let J := (μ.prod (stdGaussian E)).map (fun p => (L p.1, X p.1 + p.2))
  let Y := (μ.prod (stdGaussian E)).map (fun p => X p.1 + p.2)
  have ho : Measurable (fun p : Ω × E => X p.1 + p.2) :=
    (hX.comp measurable_fst).add measurable_snd
  have hm := (hL.comp (measurable_fst (β := E))).prodMk ho
  have hd := measurable_density (μ := μ) hX
  let : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure Y := (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map L) := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have hY : J.map Prod.snd = Y := Measure.map_map measurable_snd hm
  have hg : Integrable (fun y => -Real.log (density μ X y)) (J.map Prod.snd) := by
    rw [hY, show Y = _ from observation_law (μ := μ) hX,
      integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (density_pos hX _).le]
      using integrable_entropy hX hi
  have hR : (μ.map L).prod Y = ((μ.map L).prod volume).withDensity
      (fun p : W × E => ENNReal.ofReal (density μ X p.2)) := by
    rw [show Y = _ from observation_law (μ := μ) hX, prod_withDensity_right hd.ennreal_ofReal]
  have h := kl_of_densities (measurable_fiber (condDistrib X L μ))
    (hd.comp measurable_snd) (fun _ => density_pos measurable_id _)
    (fun _ => density_pos hX _) (labelled_observation_law hL hX)
    hR (labelled_loss_integrable hL hX hi) (hg.comp_measurable measurable_snd)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [entropyGiven_eq_labelled_loss hL hX hi, entropy_eq hX]
  congr 1
  exact integral_map hm.aemeasurable (hd.comp measurable_snd).log.neg.aestronglyMeasurable

/-- Revealing the label saves exactly its mutual information with the
noisy output, measured in nats. -/
theorem entropy_sub_entropyGiven_eq_klDiv (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) :
    entropy μ X - entropyGiven μ L X =
      (klDiv ((μ.prod (stdGaussian E)).map (fun p => (L p.1, X p.1 + p.2)))
        ((μ.map L).prod ((μ.prod (stdGaussian E)).map (fun p => X p.1 + p.2)))).toReal :=
  (labelled_klDiv hL hX hi).2.symm

theorem entropyGiven_le_entropy (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) :
    entropyGiven μ L X ≤ entropy μ X := by
  rw [← sub_nonneg, entropy_sub_entropyGiven_eq_klDiv hL hX hi]
  exact ENNReal.toReal_nonneg

end Letters.Smoothed
