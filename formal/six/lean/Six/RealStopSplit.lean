import Six.RealStopReference
import Six.RealStopSmooth

/-! The conditional divergence of the kept coordinates can be evaluated
without constructing a conditional density. The reference multiplies
a fixed pilot density by the actual active marginal. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory InformationTheory Letters Real
open scoped ENNReal

variable {F A E : Type} [MeasurableSpace A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {J : Measure F} [IsProbabilityMeasure J] (σ : F ≃ᵐ A × E)
    {ν ρ : Measure A} [IsProbabilityMeasure ρ]
    (hσ : (volume : Measure F).map σ = ν.prod volume)

include hσ in
theorem split_psi (hj : FiniteEntropy J) (hv : FiniteEntropy (J.map σ).snd)
    {p : A → ℝ} (hm : Measurable p) (hp : ∀ a, 0 < p a)
    (hρ : ρ = ν.withDensity (fun a => ENNReal.ofReal (p a)))
    (hi : Integrable (fun z => -log (p (σ z).1)) J) :
    physicalEntropy (J.map σ).snd - 2 * (klDiv (J.map σ) (ρ.prod (J.map σ).snd)).toReal =
      physicalEntropy J - 2 * (∫ z, -log (p (σ z).1) ∂J) := by
  obtain ⟨f,hf,hf',hJ,hi'⟩ := hj
  obtain ⟨g,hg,hg',hV,hgI⟩ := hv
  have : IsProbabilityMeasure (J.map σ) :=
    (Measure.isProbabilityMeasure_map_iff σ.measurable.aemeasurable).mpr inferInstance
  let R := (ρ.prod (J.map σ).snd).map σ.symm
  have : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff σ.symm.measurable.aemeasurable).mpr inferInstance
  let q (z : A × E) := p z.1 * g z.2
  have hq : Measurable q := (hm.comp measurable_fst).mul (hg.comp measurable_snd)
  have hq' (z : A × E) : 0 < q z := mul_pos (hp _) (hg' _)
  have hR : R.map σ = (ν.prod volume).withDensity (fun z => ENNReal.ofReal (q z)) := by
    unfold R
    rw [σ.map_map_symm,hρ,hV,prod_withDensity hm.ennreal_ofReal hg.ennreal_ofReal]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (hp z.1).le).symm
  have hy : HasLaw (Prod.snd ∘ σ) (J.map σ).snd J :=
    ⟨(measurable_snd.comp σ.measurable).aemeasurable,
      (Measure.map_map measurable_snd σ.measurable).symm⟩
  have hgi : Integrable (fun z => -log (g (σ z).2)) J := hy.integrable_comp hgI
  have hge : (∫ z, -log (g (σ z).2) ∂J) = ∫ y, -log (g y) ∂(J.map σ).snd :=
    hy.integral_comp hgI.aestronglyMeasurable
  have hl (z : F) : -log (q (σ z)) = -log (p (σ z).1) + -log (g (σ z).2) := by
    unfold q
    rw [log_mul (hp _).ne' (hg' _).ne', neg_add]
  have hI : Integrable (fun z => -log (q (σ z))) J := by
    simp_rw [hl]
    exact hi.fun_add hgi
  have he := (Smoothed.kl_of_densities hf (hq.comp σ.measurable) hf' (fun z => hq' (σ z))
    hJ (pull_density σ hσ hq hR) hi' hI).2
  simp only [Function.comp_apply,hl] at he
  rw [integral_add hi hgi,hge] at he
  rw [Channel.kl_rearrange _ _ σ.symm, σ.map_symm_map,
    physical_entropy_eq hf hf' hJ, physical_entropy_eq hg hg' hV]
  change _ - 2 * (klDiv J R).toReal = _
  rw [he]
  ring

end Six.EntranceReal.Stop
