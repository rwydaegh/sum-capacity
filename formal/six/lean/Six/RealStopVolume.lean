import Six.RealStopScale
import Six.RealFlowBasic

/-! Express a Gaussian convolution entropy through the log likelihood
of its physical law. This allows different input models and diagonal
variance profiles at the same endpoint. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory HeatBlocks Letters Real
open scoped ENNReal

variable {κ E Ω : Type} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis κ ℝ E) (S : κ → ℝ)
    (hs : ∀ i, 0 < S i) {g : E → ℝ}

def volumePdf (g : E → ℝ) (z : E) := (jacobian S)⁻¹ * g (inverseRoot e S z)

include hs in
theorem map_volume_density (hg : Measurable g) :
    (volume.withDensity (fun z => ENNReal.ofReal (g z))).map (rootMap e S) =
      volume.withDensity (fun z => ENNReal.ofReal (volumePdf e S g z)) := by
  let δ := Measure.dirac ()
  have hm : Measurable (volumePdf e S g) :=
    measurable_const.mul (hg.comp (inverseRoot e S).continuous.measurable)
  have he := map_density e S hs δ (hg.comp (measurable_snd (α := Unit)))
  change ((δ.prod volume).withDensity (fun z => ENNReal.ofReal (g z.2))).map (scaled e S) =
    (δ.prod volume).withDensity (fun z => ENNReal.ofReal (volumePdf e S g z.2)) at he
  rw [← prod_withDensity_right hg.ennreal_ofReal,
    ← prod_withDensity_right hm.ennreal_ofReal] at he
  change (δ.prod _).map (Prod.map id (rootMap e S)) = _ at he
  rw [← Measure.map_prod_map _ _ measurable_id (rootMap e S).continuous.measurable,
    Measure.map_id] at he
  have hh := congrArg Measure.snd he
  rwa [Measure.snd_prod, Measure.snd_prod] at hh

def physicalEntropy (J : Measure E) := 2 * ∫ z, -llr J volume z ∂J

theorem physical_entropy_eq {J : Measure E} (hg : Measurable g) (hp : ∀ z, 0 < g z)
    (hJ : J = volume.withDensity (fun z => ENNReal.ofReal (g z))) :
    physicalEntropy J = 2 * ∫ z, -log (g z) ∂J := by
  rw [physicalEntropy, hJ]
  congr 1
  apply integral_congr_ae
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [Measure.rnDeriv_withDensity volume hg.ennreal_ofReal] with z hz
  rw [llr, hz, ENNReal.toReal_ofReal (hp z).le]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → E}

include hs in
theorem physical_scale (hg : Measurable g) (hp : ∀ z, 0 < g z)
    (hx : HasLaw X (volume.withDensity (fun z => ENNReal.ofReal (g z))) μ)
    (hi : Integrable (fun w => -log (g (X w))) μ) :
    physicalEntropy (μ.map (rootMap e S ∘ X)) =
      2 * (∫ w, -log (g (X w)) ∂μ) + ∑ i, log (S i) := by
  have hm : Measurable (volumePdf e S g) :=
    measurable_const.mul (hg.comp (inverseRoot e S).continuous.measurable)
  have hp' (z : E) : 0 < volumePdf e S g z := mul_pos
    (inv_pos.mpr (jacobian_pos S hs)) (hp _)
  have hx' : HasLaw (rootMap e S ∘ X)
      (volume.withDensity (fun z => ENNReal.ofReal (volumePdf e S g z))) μ :=
    HasLaw.comp ⟨(rootMap e S).continuous.aemeasurable, map_volume_density e S hs hg⟩ hx
  rw [physical_entropy_eq hm hp' hx'.map_eq, integral_map (f := fun z => -log (volumePdf e S g z)) hx'.aemeasurable
    hm.log.neg.aestronglyMeasurable]
  exact (entropy e S hs (Y := fun w => ((), X w)) (g := g ∘ Prod.snd)
    (ae_of_all _ fun w => hp (X w)) hi).2

def readingLaw (μ : Measure Ω) (X : Ω → E) :=
  (μ.prod (stdGaussian E)).map (fun w => X w.1 + rootMap e S w.2)

include hs in
theorem entropy_reading (hm : Measurable X) (hi : MemLp X 2 μ) :
    physicalEntropy (readingLaw e S μ X) =
      2 * Smoothed.entropy μ (inverseRoot e S ∘ X) + ∑ i, log (S i) := by
  let U := inverseRoot e S ∘ X
  have hu : Measurable U := (inverseRoot e S).continuous.measurable.comp hm
  have hu' : MemLp U 2 μ := hi.continuousLinearMap_comp _
  let Y := fun w : Ω × E => U w.1 + w.2
  have hy : Measurable Y := (hu.comp measurable_fst).add measurable_snd
  have hz : HasLaw Y (volume.withDensity (fun z => ENNReal.ofReal (Smoothed.density μ U z)))
      (μ.prod (stdGaussian E)) := ⟨hy.aemeasurable, Smoothed.observation_law hu⟩
  have hd := Smoothed.measurable_density (μ := μ) hu
  have hp := Smoothed.density_pos (μ := μ) hu
  have hj : Integrable (fun w => -log (Smoothed.density μ U (Y w))) (μ.prod (stdGaussian E)) := by
    refine hz.integrable_comp (f := fun z => -log (Smoothed.density μ U z)) ?_
    rw [integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hp _).le] using
      Smoothed.integrable_entropy hu hu'.norm.integrable_sq
  have he : (fun w : Ω × E => X w.1 + rootMap e S w.2) = rootMap e S ∘ Y := by
    funext w
    simp only [Function.comp_apply, Y, U, map_add, rootMap_inv e S hs]
  rw [readingLaw, he, physical_scale e S hs hd hp hz hj]
  exact congrArg (fun z => 2 * z + ∑ i, log (S i)) (Smoothed.entropy_eq hu).symm

end Six.EntranceReal.Stop
