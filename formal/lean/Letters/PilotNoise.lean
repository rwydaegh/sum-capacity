import Letters.Pilot
import Letters.EntropyProduct
import Letters.BoostEntropy
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Gaussian perturbations in the pilot profiles

The unsmoothed signal and its labels have an arbitrary joint law. A second,
independent draw supplies an isotropic Gaussian perturbation and a further
label independent of that perturbation. After conditioning, the Gaussian
variance adds to the receiver noise variance. Rescaling then gives the
entropy in the units used by the profiles.
-/

noncomputable section
namespace Letters.Pilot

open MeasureTheory ProbabilityTheory Smoothed Channel GaussianInputs Real
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} {p : ℝ}

section Density


private theorem pdf_rescale {r : ℝ} (hr : 0 < r) (y : (Space n)) :
    GaussianList.pdf r y = GaussianList.pdf 1 ((√r)⁻¹ • y) / (√r) ^ n := by
  have hm : GaussianList.mass (Space n) r = GaussianList.mass (Space n) 1 * (√r) ^ n := by
    simp only [GaussianList.mass, Space, finrank_euclideanSpace_fin, mul_one]
    rw [mul_rpow (by positivity) hr.le, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hr.le]
    congr 2
    ring
  rw [GaussianList.pdf, GaussianList.pdf, hm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inv_pow, sq_sqrt hr.le, div_div]
  congr 2
  ring

variable (ρ : Measure (Space n)) [IsProbabilityMeasure ρ]

private theorem density_rescale (hp : 0 ≤ p) (y : (Space n)) :
    density (ρ.prod (normal n p)) (fun w : (Space n) × (Space n) => (w.1 + w.2 : (Space n))) y =
      density ρ (fun x => (√(1+p))⁻¹ • x) ((√(1+p))⁻¹ • y) / (√(1+p)) ^ n := by
  have hm : Measurable (fun w : (Space n) × (Space n) => w.1 + w.2) := measurable_fst.add measurable_snd
  have hu : Integrable (fun w : (Space n) × (Space n) => GaussianList.pdf 1 (y - (w.1 + w.2)))
      (ρ.prod (normal n p)) :=
    Integrable.of_integral_ne_zero (density_pos (μ := ρ.prod (normal n p)) hm y).ne'
  have hg : density (normal n p) id = GaussianList.pdf (1+p) :=
    GaussianChannel.density_gaussian measurable_id hp (by rw [Measure.map_id]; rfl)
  unfold density
  rw [integral_prod _ hu, ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [← sub_sub, ← smul_sub]
  exact (congrFun hg (y - x)).trans (pdf_rescale (by positivity) _)

private theorem normalized (X : (Space n) → (Space n)) (hX : Measurable X) :
    (∫ y, density ρ X y) = 1 := by
  have hm : Measurable (fun z : (Space n) × (Space n) => X z.1 + z.2) :=
    (hX.comp measurable_fst).add measurable_snd
  have h : (∫ _ : (Space n) × (Space n), (1 : ℝ) ∂ρ.prod (stdGaussian (Space n))) = 1 := by simp
  rw [← integral_map hm.aemeasurable (show Measurable (fun _ : (Space n) => (1 : ℝ))
      from measurable_const).aestronglyMeasurable, observation_law hX,
    integral_withDensity_eq_integral_toReal_smul (measurable_density hX).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (density_pos hX _).le, mul_one] using h

/-- Smoothing with a Gaussian of variance p before adding the receiver's
standard noise is exactly equivalent to one change of units. -/
theorem entropy_noise (hi : Integrable (fun x => ‖x‖ ^ 2) ρ) (hp : 0 ≤ p) :
    entropy (ρ.prod (normal n p)) (fun w : (Space n) × (Space n) => (w.1 + w.2 : (Space n))) =
      (n : ℝ) / 2 * log (1+p) + entropy ρ (fun x : (Space n) => ((√(1+p))⁻¹ • x : (Space n))) := by
  let s := √(1+p)
  let X := fun x : (Space n) => s⁻¹ • x
  let d := density ρ X
  let c := (n : ℝ) / 2 * log (1+p)
  have hs : 0 < s := by unfold s; positivity
  have hX : Measurable X := measurable_id.const_smul s⁻¹
  have hx : Integrable (fun x => ‖X x‖ ^ 2) ρ := by
    simp only [X, norm_smul, mul_pow]
    exact hi.const_mul _
  have hi' : Integrable (fun x => d x * -log (d x)) := integrable_entropy hX hx
  have hn : (∫ y, d y) = 1 := normalized ρ X hX
  have hc : log (s ^ n) = c := by
    rw [log_pow, show log s = log (1+p) / 2 from log_sqrt (by positivity)]
    unfold c
    ring
  let f := fun y => d y * c + d y * -log (d y)
  let D := density (ρ.prod (normal n p)) (fun w : (Space n) × (Space n) => (w.1 + w.2 : (Space n)))
  have he (y : (Space n)) : D y * -log (D y) = f (s⁻¹ • y) / s ^ n := by
    rw [show D y = d (s⁻¹ • y) / s ^ n from density_rescale ρ hp y,
      log_div (density_pos hX _).ne' (pow_pos hs _).ne', hc]
    unfold f
    ring
  change (∫ y, D y * -log (D y)) = c + ∫ y, d y * -log (d y)
  simp_rw [he]
  rw [integral_div, Measure.integral_comp_inv_smul_of_nonneg volume f hs.le, smul_eq_mul,
    finrank_euclideanSpace_fin, mul_div_cancel_left₀ _ (pow_pos hs _).ne']
  unfold f
  rw [integral_add ((integrable_of_integral_eq_one hn).mul_const c) hi', integral_mul_const,
    hn, one_mul]

end Density

section Conditional

variable {Ω Θ W V : Type} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : Ω → W} {X : Ω → Space n} {B : Θ → V} {G : Θ → Space n}

/-- An independent label may be observed alongside the original label.
It can live on the same space as the additional Gaussian noise, provided
that the noise is independent of it. -/
theorem entropyGiven_noise_label (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun z => ‖X z‖ ^ 2) μ) (hB : Measurable B) (hG : Measurable G)
    (hp : 0 ≤ p) (hg : ν.map G = normal n p) (hind : IndepFun B G ν) :
    entropyGiven (μ.prod ν) (Prod.map L B) (fun u => X u.1 + G u.2) =
      (n : ℝ) / 2 * log (1+p) + entropyGiven μ L (fun z => (√(1+p))⁻¹ • X z) := by
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (ν.map B) :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr inferInstance
  let K := condDistrib X L μ
  let f := fun z : Space n × Space n => z.1 + z.2
  let g := fun x : Space n => (√(1+p))⁻¹ • x
  let c := (n : ℝ) / 2 * log (1+p)
  have hf : Measurable f := measurable_fst.add measurable_snd
  have hm : Measurable g := measurable_id.const_smul (√(1+p))⁻¹
  have hK : Integrable (fun z => ‖z‖ ^ 2) (K ∘ₘ μ.map L) := by
    unfold K
    rw [condDistrib_comp_map hL.aemeasurable hX.aemeasurable]
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mpr hi
  have hg' : Integrable (fun z => ‖g z‖ ^ 2) (K ∘ₘ μ.map L) := by
    simp only [g, norm_smul, mul_pow]
    exact hK.const_mul _
  have he := conditional_integrable (ν := μ.map L) (K := K) hm hg'
  have hc : condDistrib G B ν =ᵐ[ν.map B] Kernel.const V (normal n p) := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hB hG
    rw [Measure.compProd_const, ← hg]
    exact hind.map_prod_eq_prod_map_map hB.aemeasurable hG.aemeasurable
  have hd := (measurePreserving_fst (μ := μ.map L) (ν := ν.map B)).quasiMeasurePreserving.ae
    (Measure.ae_integrable_of_integrable_comp hK)
  have hb := (measurePreserving_snd (μ := μ.map L) (ν := ν.map B)).quasiMeasurePreserving.ae hc
  change entropyGiven (μ.prod ν) (Prod.map L B) (f ∘ Prod.map X G) =
    c + entropyGiven μ L (g ∘ X)
  rw [entropyGiven_comp (hL.prodMap hB) (hX.prodMap hG) hf,
    ← Measure.map_prod_map _ _ hL hB, entropyGiven_comp hL hX hm]
  unfold conditional
  calc
    _ = ∫ w, c + entropy (K w.1) g ∂(μ.map L).prod (ν.map B) := by
      apply integral_congr_ae
      filter_upwards [conditional_prod μ ν hL hB hX hG, hd, hb] with w hw hw' hw''
      rw [hw, Kernel.parallelComp_apply, hw'', Kernel.const_apply]
      exact entropy_noise (K w.1) hw' hp
    _ = _ := by
      rw [integral_add (integrable_const c) (he.comp_fst (ν.map B)),
        integral_const, integral_fun_fst (fun w => entropy (K w) g),
        probReal_univ, probReal_univ, one_smul, one_smul]

/-- Without an extra label only the Gaussian marginal law is needed. -/
theorem entropyGiven_noise (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun z => ‖X z‖ ^ 2) μ) (hG : Measurable G)
    (hp : 0 ≤ p) (hg : ν.map G = normal n p) :
    entropyGiven (μ.prod ν) (fun u => L u.1) (fun u => X u.1 + G u.2) =
      (n : ℝ) / 2 * log (1+p) + entropyGiven μ L (fun z => (√(1+p))⁻¹ • X z) := by
  let T := fun _ : Θ => ()
  have ht : Measurable T := measurable_const
  have hm : Measurable (fun u : Ω × Θ => X u.1 + G u.2) :=
    (hX.comp measurable_fst).add (hG.comp measurable_snd)
  have hj : Integrable (fun u => ‖X u.1 + G u.2‖ ^ 2) (μ.prod ν) :=
    (boost_energy (μ := μ) (ν := ν) (X := X) (T := G) hX hi hG hp hg).1
  have h := entropyGiven_noise_label (μ := μ) (ν := ν) hL hX hi ht hG hp hg
    (indepFun_const_left () G)
  refine Eq.trans (le_antisymm ?_ ?_) h
  · have hh := entropyGiven_refinement (μ := μ.prod ν) (D := L ∘ Prod.fst)
      (f := fun z : W => (z, ())) (hL.comp measurable_fst) hm hj
      (measurable_id.prodMk measurable_const)
    exact hh
  · exact entropyGiven_refinement (μ := μ.prod ν) (f := Prod.fst) (hL.prodMap ht) hm hj
      measurable_fst

end Conditional
end Letters.Pilot
