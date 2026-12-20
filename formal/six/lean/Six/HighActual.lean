import Six.HighEnlarged
import Six.HotTable

/-! # The direct residual on the physical experiment

A realization of the measured pilot and label determines the posterior
of the finite symbol. Append independent Gaussian noise to the original
experiment. The joint residual law is the one used in the pilot bound.
-/

noncomputable section
namespace Six.PilotCharge

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel Letters.Entropy
  GaussianInputs Real Label Comparison FineBlock
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Ω → Tag x d} {C : Ω → Fin d.count}

theorem conditional_symbol (hs : Measurable S) (hc : Measurable C)
    (he : μ.map (fun ω => (S ω,C ω)) = hotJoint x k d s h) :
    μ[d.symbol ∘ C | MeasurableSpace.comap S inferInstance] =ᵐ[μ]
      tagMean x k d s ∘ S := by
  have : Nonempty (Fin d.count) := Nonempty.map C (nonempty_of_isProbabilityMeasure μ)
  have hf : μ.map S = hotTags x k d s h := by
    have hh := congrArg Measure.fst he
    rw [Measure.fst_map_prodMk hs hc,hotJoint, Measure.fst_compProd] at hh
    exact hh
  have hd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hs hc
    (κ := postKernel x k d s h) (μ := μ) (by rw [he,hf]; rfl)
  have hi : Integrable (d.symbol ∘ C) μ := Integrable.of_finite.comp_measurable hc
  have hm := condExp_ae_eq_integral_condDistrib hs hc.aemeasurable
    (measurable_of_finite d.symbol).stronglyMeasurable hi
  filter_upwards [hm,ae_of_ae_map hs.aemeasurable hd] with ω hw hk
  erw [hw,hk,postKernel_eq,Law.integral_dist]
  rfl

theorem noisy_law (hs : Measurable S) (hc : Measurable C)
    (he : μ.map (fun ω => (S ω,C ω)) = hotJoint x k d s h)
    {M : Ω → Space d.dimV} (hm : M =ᵐ[μ] tagMean x k d s ∘ S) :
    (μ.prod (normal d.dimV h.r)).map
      (fun z => (S z.1,d.symbol (C z.1)-M z.1+z.2)) =
      (warm x k d s h).map (warmResidual x k d s) := by
  rw [warm,← he,NoisyDisclosure.append_map μ _ (hs.prodMk hc)
    (residual_meas d.symbol (tagMean_meas x k d s h))]
  apply Measure.map_congr
  have hp : MeasurePreserving Prod.fst (μ.prod (normal d.dimV h.r)) μ :=
    ⟨measurable_fst, Measure.fst_prod⟩
  filter_upwards [hp.quasiMeasurePreserving.ae hm] with z hz
  change M z.1 = _ at hz
  rw [hz]
  rfl

end Six.PilotCharge
