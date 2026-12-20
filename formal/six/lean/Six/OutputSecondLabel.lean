import Six.OutputSecondDisclose

/-! Conditional entropy after disclosing the label of one sender.
The other sender is an arbitrary independent sample, and all its
previously disclosed data may be retained. -/

noncomputable section
namespace Six.OutputSecond
open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory HeatShift
open scoped ENNReal

variable {Ω Ξ U V W T : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace T]
    [StandardBorelSpace V] [Nonempty V] {n : ℕ}
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : Ω → U} {Z : Ω → V} {O : Ω → T} {K : Ξ → W} {F : T × Ξ → Space n}
    {X : Ω → Space n}

theorem label_charge (q : ℝ) (hl : Measurable L) (hx : Measurable X)
    (hz : Measurable Z) {price : ℝ≥0∞} (hp : price ≠ ∞)
    (hc : conditionalInfo μ L X Z ≤ price) :
    sideH μ L X q ≤ sideH μ (fun z => (L z,Z z)) X q + 2 * price.toReal := by
  have he : givenD μ (fun z => (L z,Z z)) X (normal n q) =
      givenD μ L X (normal n q) + conditionalInfo μ L X Z :=
    information_chain μ (normal n q) hl hx hz
  rw [sideH,sideH,he]
  by_cases hf : givenD μ L X (normal n q) = ∞
  · rw [hf,top_add]
    exact le_add_of_nonneg_right (by positivity)
  rw [ENNReal.toReal_add hf (ne_top_of_le_ne_top hp hc)]
  linarith only [ENNReal.toReal_mono hp hc]

theorem label_disclosure (q : ℝ) (hl : Measurable L) (hz : Measurable Z)
    (ho : Measurable O) (hk : Measurable K) (hf : Measurable F)
    (hi : conditionalInfo μ L O Z ≠ ∞) :
    let S := fun z : Ω × Ξ => (L z.1,K z.2)
    let Y := fun z : Ω × Ξ => F (O z.1,z.2)
    sideH (μ.prod ν) S Y q ≤
      sideH (μ.prod ν) (fun z => (S z,Z z.1)) Y q + 2 * (conditionalInfo μ L O Z).toReal := by
  intro S Y
  have hs : Measurable S := (hl.comp measurable_fst).prodMk (hk.comp measurable_snd)
  have hy : Measurable Y := hf.comp ((ho.comp measurable_fst).prodMk measurable_snd)
  have he := NoisyDisclosure.second_disclosure μ ν hl hz ho hk hf
  exact label_charge (μ.prod ν) q hs hy (hz.comp measurable_fst) hi he

omit [StandardBorelSpace V] [Nonempty V] in
theorem sideH_reorder (q : ℝ) (hl : Measurable L) (hx : Measurable X)
    (e : U ≃ᵐ V) :
    sideH μ L X q = sideH μ (e ∘ L) X q := by
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map (fun z => (L z,X z))) :=
    (Measure.isProbabilityMeasure_map_iff (hl.prodMk hx).aemeasurable).mpr inferInstance
  have he := kl_rearrange (μ.map (fun z => (L z,X z))) ((μ.map L).prod (normal n q))
    (e.prodCongr (MeasurableEquiv.refl (Space n)))
  have hm := Measure.map_prod_map (μ.map L) (normal n q) e.measurable measurable_id
  rw [Measure.map_id,Measure.map_map e.measurable hl] at hm
  rw [Measure.map_map (e.prodCongr (MeasurableEquiv.refl (Space n))).measurable (hl.prodMk hx)] at he
  erw [← hm] at he
  unfold sideH givenD
  rw [he]
  rfl

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem sideH_comp (q : ℝ) (hl : Measurable L) (hx : Measurable X)
    {f : Ξ → Ω} (hf : MeasurePreserving f ν μ) :
    sideH μ L X q = sideH ν (L ∘ f) (X ∘ f) q := by
  have hi := hf.hasLaw.integral_comp (f := fun z => ‖X z‖^2) (by fun_prop)
  have hL := Measure.map_map hl hf.measurable (μ := ν)
  have hX := Measure.map_map (hl.prodMk hx) hf.measurable (μ := ν)
  rw [hf.map_eq] at hL hX
  rw [sideH,sideH,givenD,givenD,hL,hX,← hi]
  rfl

end Six.OutputSecond
