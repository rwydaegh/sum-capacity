import Six.RealStop
import Six.RealStopVolume

/-! Restore the kept-block cross entropy to recover the full joint
entropy. The coordinate split can be any volume-preserving measurable
equivalence, so this applies before and after a basis permutation. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory Comparison Real
open scoped ENNReal

variable {F A E Ω κ : Type} [MeasurableSpace A] [MeasurableSpace Ω]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype κ]
    {J : Measure F} (σ : F ≃ᵐ A × E) {ν : Measure A}
    (hσ : (volume : Measure F).map σ = ν.prod volume)

include hσ in
theorem pull_density {g : A × E → ℝ} (hg : Measurable g)
    (hJ : J.map σ = (ν.prod volume).withDensity (fun z => ENNReal.ofReal (g z))) :
    J = volume.withDensity (fun z => ENNReal.ofReal (g (σ z))) := by
  apply σ.map_measurableEquiv_injective
  rw [hJ, ← hσ]
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_map (hg.ennreal_ofReal.indicator hs) σ.measurable,
    Measure.map_apply σ.measurable hs, withDensity_apply _ (hs.preimage σ.measurable),
    ← lintegral_indicator (hs.preimage σ.measurable)]
  rfl

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → E}
    (o : Mixture.Observation μ D A) (e : OrthonormalBasis κ ℝ E)
    (b : Heats) {p : A → ℝ}

include hσ in
theorem restore (hm : Measurable p) (hp : ∀ a, 0 < p a)
    (hν : o.ν = (ν.withDensity (fun a => ENNReal.ofReal (p a))).prod volume)
    (hJ : J.map σ = μ.map (output o b))
    (hi : Integrable (fun w => -log (p (o.side w))) μ) (C : ℝ) :
    physicalEntropy J = 2 * (∫ w, -log (p (o.side w)) ∂μ) + psi o e b C + C := by
  let g := pdf e (fun _ => 2 * b.d) o.g
  let f (z : A × E) := p z.1 * g z
  have hg : Measurable g := measurable_pdf e _ o.gm
  have hf : Measurable f := (hm.comp measurable_fst).mul hg
  have hg' (z : A × E) : 0 < g z := pdf_pos e _ (fun _ => noise_pos b) (positive o) z
  have hf' (z : A × E) : 0 < f z := mul_pos (hp _) (hg' _)
  have hy := output_law o e b hν
  have he : J.map σ = (ν.prod volume).withDensity (fun z => ENNReal.ofReal (f z)) := by
    erw [hJ, hy.map_eq, prod_withDensity_left hm.ennreal_ofReal,
      ← withDensity_mul _ (hm.ennreal_ofReal.comp measurable_fst) hg.ennreal_ofReal]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (hp z.1).le).symm
  have hl : Measurable (fun z => -log (f z)) := hf.log.neg
  have h : (∫ z, -log (f (σ z)) ∂J) = (∫ w, -log (f (output o b w)) ∂μ) := by
    rw [← integral_map σ.measurable.aemeasurable hl.aestronglyMeasurable, hJ,
      integral_map hy.aemeasurable hl.aestronglyMeasurable]
  have hloss (w : Ω) : -log (f (output o b w)) =
      -log (p (o.side w)) + -log (g (output o b w)) := by
    unfold f
    rw [log_mul (hp _).ne' (hg' _).ne',neg_add]
    rfl
  rw [physical_entropy_eq (hf.comp σ.measurable) (fun _ => hf' _) (pull_density σ hσ hf he)]
  simp only [Function.comp_apply,h,hloss]
  erw [integral_add hi (output_entropy o e b).1,psi]
  ring

end Six.EntranceReal.Stop
