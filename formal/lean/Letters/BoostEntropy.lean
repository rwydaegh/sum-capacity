import Letters.LabelBalance
import Letters.GaussianInputs
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Adding independent Gaussian power to a channel letter. Keep its label
in both laws. Compare the observation to independent Gaussian noise,
then add the same fresh Gaussian to the two laws. Relative entropy can
only decrease. The second-moment correction has the required sign even
when the power budget is slack. -/

noncomputable section

namespace Letters.Smoothed

open MeasureTheory ProbabilityTheory InformationTheory Channel Real
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {Ω Θ W : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace W] {μ : Measure Ω} {ν : Measure Θ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → Space n} {T : Θ → Space n} {L : Ω → W} {r B : ℝ}

/-- The additional energy is exactly the trace of the added covariance,
even for a signal with nonzero mean and for zero added power. -/
theorem boost_energy (hX : Measurable X) (hi : Integrable (fun ω => ‖X ω‖^2) μ)
    (hT : Measurable T) (hr : 0 ≤ r)
    (ht : ν.map T = (stdGaussian (Space n)).map (fun z => √r • z)) :
    Integrable (fun z => ‖X z.1 + T z.2‖^2) (μ.prod ν) ∧
    (∫ z, ‖X z.1 + T z.2‖^2 ∂μ.prod ν) = (∫ z, ‖X z‖^2 ∂μ) + r*n := by
  have ht' : HasLaw T (GaussianInputs.normal n r) ν := ⟨hT.aemeasurable, ht⟩
  have hj : Integrable (fun z => ‖T z‖^2) ν :=
    ht'.integrable_comp (GaussianInputs.normal_energy n r)
  have hz : Measurable (fun z : Space n => √r • z) := measurable_id.const_smul (√r)
  have hm : (∫ z, T z ∂ν) = 0 := by
    change (∫ z, id (T z) ∂ν) = 0
    rw [← integral_map hT.aemeasurable measurable_id.aestronglyMeasurable, ht,
      integral_map hz.aemeasurable measurable_id.aestronglyMeasurable]
    simp only [id_eq]
    rw [integral_smul (√r) (fun z : Space n => z), integral_id_stdGaussian, smul_zero]
  have hv : (∫ z, ‖T z‖^2 ∂ν) = r*n := by
    have hu : Measurable (fun z : Space n => ‖z‖^2) := by fun_prop
    rw [← integral_map hT.aemeasurable hu.aestronglyMeasurable, ht,
      integral_map hz.aemeasurable hu.aestronglyMeasurable]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq_sqrt hr,
      integral_const_mul, MarkFisher.second, Space, finrank_euclideanSpace_fin]
  have hx := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mpr hi
  have hy := (memLp_two_iff_integrable_sq_norm hT.aestronglyMeasurable).mpr hj
  have ix := hx.integrable (by norm_num)
  have iy := hy.integrable (by norm_num)
  have hc : Integrable (fun z => ⟪X z.1,T z.2⟫) (μ.prod ν) :=
    ix.op_fst_snd (by fun_prop) ⟨1, fun x y => by
      simpa only [one_mul] using norm_inner_le_norm (𝕜 := ℝ) x y⟩ iy
  have he : (∫ z, ⟪X z.1,T z.2⟫ ∂μ.prod ν) = ⟪∫ w, X w ∂μ, ∫ w, T w ∂ν⟫ :=
    integral_prod_bilin (innerSL ℝ) ix iy
  simp_rw [norm_add_sq_real]
  refine ⟨((hi.comp_fst ν).fun_add (hc.const_mul 2)).fun_add (hj.comp_snd μ), ?_⟩
  rw [integral_add ((hi.comp_fst ν).fun_add (hc.const_mul 2)) (hj.comp_snd μ),
    integral_add (hi.comp_fst ν) (hc.const_mul 2), integral_const_mul, he, hm,
    inner_zero_right, mul_zero, add_zero, integral_fun_fst (fun w => ‖X w‖^2),
    integral_fun_snd (fun w => ‖T w‖^2), probReal_univ, probReal_univ, one_smul, one_smul, hv]

private def experiment (μ : Measure Ω) (L : Ω → W) (X : Ω → Space n) :=
  (μ.prod (stdGaussian (Space n))).map (fun z => (L z.1, X z.1 + z.2))

private theorem gaussian_comparison (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun ω => ‖X ω‖^2) μ) (hb : 0 < B) :
    let D := klDiv (experiment μ L X) ((μ.map L).prod (GaussianInputs.normal n B))
    D ≠ ∞ ∧ D.toReal =
      ((∫ w, ‖X w‖^2 ∂μ) + n) / (2*B) + (n:ℝ)/2 * log (2 * Real.pi * B) -
        entropyGiven μ L X := by
  let J := experiment μ L X
  have hm : Measurable (fun z : Ω × Space n => (L z.1, X z.1 + z.2)) :=
    (hL.comp measurable_fst).prodMk ((hX.comp measurable_fst).add measurable_snd)
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  obtain ⟨hj, he⟩ := boost_energy (ν := stdGaussian (Space n)) (T := id) hX hi
    measurable_id zero_le_one (by simp)
  have hY : Integrable (fun y : W × Space n => ‖y.2‖^2) J :=
    (integrable_map_measure (by fun_prop) hm.aemeasurable).mpr hj
  have hy : (∫ y : W × Space n, ‖y.2‖^2 ∂J) = (∫ w, ‖X w‖^2 ∂μ) + n := by
    unfold J experiment
    rw [integral_map hm.aemeasurable (by fun_prop)]
    simpa only [id_eq,one_mul] using he
  let c := (n:ℝ)/2 * log (2 * Real.pi * B)
  have hc (z : W × Space n) :
      -log (GaussianList.pdf B z.2) = ‖z.2‖^2 / (2*B) + c := by
    rw [GaussianList.pdf, log_div (exp_pos _).ne'
      (show GaussianList.mass (Space n) B ≠ 0 by unfold GaussianList.mass; positivity),
      log_exp, GaussianList.mass, log_rpow (by positivity)]
    simp only [Space, finrank_euclideanSpace_fin, c]
    ring
  have hg : Measurable (fun z : W × Space n => GaussianList.pdf B z.2) :=
    (GaussianList.continuous_pdf B).measurable.comp measurable_snd
  have hg' : Integrable (fun z : W × Space n => -log (GaussianList.pdf B z.2)) J := by
    simp_rw [hc]
    exact (hY.div_const (2*B)).fun_add (integrable_const c)
  have hR : (μ.map L).prod (GaussianInputs.normal n B) =
      ((μ.map L).prod volume).withDensity
        (fun z : W × Space n => ENNReal.ofReal (GaussianList.pdf B z.2)) := by
    rw [GaussianInputs.normal, ← GaussianList.gaussian_eq_map _ hb, GaussianList.gaussian,
      Empirical.output, prod_withDensity_right (GaussianList.continuous_pdf B).measurable.ennreal_ofReal]
  have h := kl_of_densities (J := J) (measurable_fiber (condDistrib X L μ)) hg
    (fun _ => density_pos measurable_id _) (fun _ => GaussianList.pdf_pos hb _)
    (labelled_observation_law hL hX) hR (labelled_loss_integrable hL hX hi) hg'
  refine ⟨h.1, h.2.trans ?_⟩
  simp_rw [hc]
  rw [integral_add (hY.div_const _) (integrable_const c), integral_div, hy, integral_const,
    probReal_univ, one_smul, entropyGiven_eq_labelled_loss hL hX hi]
  rfl

private def addBoost (T : Θ → Space n) (z : (W × Space n) × Θ) : W × Space n :=
  (z.1.1,z.1.2 + T z.2)

private theorem measurable_addBoost (hT : Measurable T) :
    Measurable (addBoost (W := W) T) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.add (hT.comp measurable_snd))

private theorem boosted_law (hL : Measurable L) (hX : Measurable X) (hT : Measurable T) :
    ((experiment μ L X).prod ν).map (addBoost T) =
      experiment (μ.prod ν) (fun z => L z.1) (fun z => X z.1 + T z.2) := by
  let N := stdGaussian (Space n)
  have hm : Measurable (fun z : Ω × Space n => (L z.1, X z.1 + z.2)) :=
    (hL.comp measurable_fst).prodMk ((hX.comp measurable_fst).add measurable_snd)
  have hj := (hm.measurePreserving (μ.prod N)).prod (MeasurePreserving.id ν)
  have hs : MeasurePreserving (fun z : (Ω × Space n) × Θ => ((z.1.1,z.2),z.1.2))
      ((μ.prod N).prod ν) ((μ.prod ν).prod N) :=
    ((measurePreserving_prodAssoc μ ν N).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc μ N ν))
  have hg : Measurable (fun z : (Ω × Θ) × Space n => (L z.1.1, X z.1.1 + T z.1.2 + z.2)) :=
    (hL.comp measurable_fst.fst).prodMk
      (((hX.comp measurable_fst.fst).add (hT.comp measurable_fst.snd)).add measurable_snd)
  unfold experiment
  erw [← hj.map_eq, Measure.map_map (measurable_addBoost hT) hj.measurable,
    ← hs.map_eq, Measure.map_map hg hs.measurable]
  congr 1
  funext z
  exact Prod.ext rfl (add_right_comm _ _ _)

private theorem boosted_gaussian (ρ : Measure W) [IsProbabilityMeasure ρ]
    (hT : Measurable T) (hr : 0 ≤ r)
    (ht : ν.map T = (stdGaussian (Space n)).map (fun z => √r • z)) (hb : 0 < B) :
    ((ρ.prod (GaussianInputs.normal n B)).prod ν).map (addBoost T) =
      ρ.prod (GaussianInputs.normal n (B+r)) := by
  have hm : MeasurePreserving T ν (GaussianInputs.normal n r) := ⟨hT, ht⟩
  have h : MeasurePreserving (fun z : Space n × Θ => z.1 + T z.2)
      ((GaussianInputs.normal n B).prod ν) (GaussianInputs.normal n (B+r)) := by
    have hh := (GaussianInputs.mix_law 1 hb.le hr).comp
      ((MeasurePreserving.id _).prod hm)
    simpa only [one_pow, one_mul, GaussianInputs.mix, Function.comp_def, Prod.map, id_eq,
      one_smul] using hh
  exact (((MeasurePreserving.id ρ).prod h).comp
    (measurePreserving_prodAssoc ρ (GaussianInputs.normal n B) ν)).map_eq

private theorem contract (hL : Measurable L) (hX : Measurable X)
    (hT : Measurable T) (hr : 0 ≤ r)
    (ht : ν.map T = (stdGaussian (Space n)).map (fun z => √r • z)) (hb : 0 < B) :
    klDiv (experiment (μ.prod ν) (fun z => L z.1) (fun z => X z.1 + T z.2))
      (((μ.prod ν).map (fun z => L z.1)).prod (GaussianInputs.normal n (B+r))) ≤
        klDiv (experiment μ L X) ((μ.map L).prod (GaussianInputs.normal n B)) := by
  have hm : Measurable (fun z : Ω × Space n => (L z.1, X z.1 + z.2)) :=
    (hL.comp measurable_fst).prodMk ((hX.comp measurable_fst).add measurable_snd)
  have : IsProbabilityMeasure (experiment μ L X) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have hu : (μ.prod ν).map (fun z => L z.1) = μ.map L := by
    change (μ.prod ν).map (L ∘ Prod.fst) = _
    rw [← Measure.map_map hL measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  rw [hu, ← boosted_gaussian _ hT hr ht hb, ← boosted_law hL hX hT]
  refine (klDiv_map_le _ _ (measurable_addBoost hT)).trans_eq ?_
  simpa only [Measure.compProd_const] using klDiv_compProd_left (experiment μ L X)
    ((μ.map L).prod (GaussianInputs.normal n B)) (Kernel.const _ ν)

/-- For every label, adding an independent Gaussian of variance r before
the standard noise increases conditional differential entropy by at least
the Gaussian increment at the unconditional output power budget B. -/
theorem entropyGiven_boost (hn : 0 < n) (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun ω => ‖X ω‖^2) μ) (hT : Measurable T) (hr : 0 ≤ r)
    (ht : ν.map T = (stdGaussian (Space n)).map (fun z => √r • z))
    (hb : 1 + (∫ ω, ‖X ω‖^2 ∂μ) / n ≤ B) :
    entropyGiven μ L X + (n:ℝ) / 2 * log (1 + r / B) ≤
      entropyGiven (μ.prod ν) (fun z => L z.1) (fun z => X z.1 + T z.2) := by
  let e := ∫ ω, ‖X ω‖^2 ∂μ
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : 0 ≤ e := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 < B := lt_of_lt_of_le (by change 0 < 1 + e / n; positivity) hb
  have hBr : 0 < B + r := by positivity
  obtain ⟨hj, hm⟩ := boost_energy hX hi hT hr ht
  have h₁ := gaussian_comparison hL hX hi hB
  have h₂ := gaussian_comparison (hL.comp measurable_fst)
    ((hX.comp measurable_fst).add (hT.comp measurable_snd)) hj hBr
  have hd := ENNReal.toReal_mono h₁.1 (contract hL hX hT hr ht hB)
  erw [h₁.2, h₂.2, hm] at hd
  have hu : e + n ≤ B * n := by
    have hu := (div_le_iff₀ hn').mp (show e / n ≤ B - 1 by linarith only [hb])
    linarith
  have hc : (e + n) / (2 * B) ≤ (e + r*n + n) / (2 * (B+r)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu hr]
  have hl : log (1 + r / B) = log (2 * Real.pi * (B+r)) - log (2 * Real.pi * B) := by
    rw [← log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [hl]
  change (e + r*n + n) / (2 * (B+r)) + _ -
    entropyGiven (μ.prod ν) (fun z => L z.1) (fun z => X z.1 + T z.2) ≤
      (e + n) / (2 * B) + _ - entropyGiven μ L X at hd
  linarith only [hc, hd]

end Letters.Smoothed
