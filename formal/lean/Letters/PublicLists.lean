import Letters.Smoothed

/-! A public list and the remaining randomness are independent. Disintegrate
the joint law of the label and signal as a kernel indexed by the list. This
gives one measurable choice of conditional signal law for all lists. -/

noncomputable section

namespace Letters.PublicLists

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {V Ω W E : Type*} [MeasurableSpace V] [MeasurableSpace Ω]
    [MeasurableSpace W] {ν : Measure V} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- At each public state, sample the same source of private randomness. -/
private def law (μ : Measure Ω) [IsProbabilityMeasure μ] {F : V × Ω → W}
    (hF : Measurable F) : Kernel V W where
  toFun := fun v => μ.map (fun ω => F (v, ω))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hm (v : V) : Measurable (fun ω => F (v, ω)) := hF.comp measurable_prodMk_left
    simp_rw [Measure.map_apply (hm _) hs]
    exact measurable_measure_prodMk_left (hF hs)

private instance {F : V × Ω → W} (hF : Measurable F) : IsMarkovKernel (law μ hF) := by
  constructor
  intro v
  exact (Measure.isProbabilityMeasure_map_iff
    (hF.comp (measurable_prodMk_left (x := v))).aemeasurable).mpr inferInstance

private theorem joint {F : V × Ω → W} (hF : Measurable F) :
    (ν.prod μ).map (fun p => (p.1, F p)) = ν ⊗ₘ law μ hF := by
  ext s hs
  rw [Measure.map_apply (measurable_fst.prodMk hF) hs,
    Measure.prod_apply ((measurable_fst.prodMk hF) hs), Measure.compProd_apply hs]
  apply lintegral_congr
  intro v
  change _ = μ.map (fun ω => F (v, ω)) (Prod.mk v ⁻¹' s)
  exact (Measure.map_apply (μ := μ) (hF.comp (measurable_prodMk_left (x := v)))
    (measurable_prodMk_left (x := v) hs)).symm

variable [StandardBorelSpace W]

section Kernel

variable [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {L : V × Ω → W} {X : V × Ω → E}

/-- Fixing the list in the conditional kernel gives a version of the
conditional law for that particular list, for every list. -/
private theorem at_list (hL : Measurable L) (hX : Measurable X) (v : V) :
    condDistrib (fun ω => X (v, ω)) (fun ω => L (v, ω)) μ
      =ᵐ[μ.map (fun ω => L (v, ω))] fun w => (law μ (hL.prodMk hX)).condKernel (v, w) := by
  let κ := law μ (hL.prodMk hX)
  have he : κ.fst v = μ.map (fun ω => L (v, ω)) := by
    rw [Kernel.fst_apply]
    exact Measure.fst_map_prodMk (hL.comp measurable_prodMk_left) (hX.comp measurable_prodMk_left)
  have h := Kernel.condKernel_apply_eq_condKernel κ v
  rw [he] at h
  rw [condDistrib]
  exact h.symm

/-- Drawing a public state first and then using the conditional kernel
disintegrates the full joint law with the list retained in the label. -/
private theorem global_law (hL : Measurable L) (hX : Measurable X) :
    condDistrib X (fun p => (p.1, L p)) (ν.prod μ)
      =ᵐ[(ν.prod μ).map (fun p => (p.1, L p))] (law μ (hL.prodMk hX)).condKernel := by
  let κ := law μ (hL.prodMk hX)
  have hj : (ν.prod μ).map (fun p => ((p.1, L p), X p)) =
      (ν ⊗ₘ κ.fst) ⊗ₘ κ.condKernel := by
    rw [← Measure.compProd_assoc, κ.disintegrate κ.condKernel]
    unfold κ
    rw [← joint (hL.prodMk hX), Measure.map_map (by fun_prop)
      (measurable_fst.prodMk (hL.prodMk hX))]
    rfl
  have hm := congrArg Measure.fst hj
  rw [Measure.fst_map_prodMk (measurable_fst.prodMk hL) hX, Measure.fst_compProd] at hm
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (measurable_fst.prodMk hL) hX ?_
  rw [hm]
  exact hj

end Kernel

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {L : V × Ω → W} {X : V × Ω → E}

private theorem at_list_entropy (hL : Measurable L) (hX : Measurable X) (v : V) :
    Smoothed.entropyGiven μ (fun ω => L (v, ω)) (fun ω => X (v, ω)) =
      ∫ ω, Smoothed.entropy ((law μ (hL.prodMk hX)).condKernel (v, L (v, ω))) id ∂μ := by
  let K := (law μ (hL.prodMk hX)).condKernel
  have hm := (Smoothed.measurable_entropy K measurable_id).comp
    (measurable_prodMk_left (x := v))
  refine Eq.trans ?_ (integral_map (μ := μ) (hL.comp (measurable_prodMk_left (x := v))).aemeasurable
    hm.aestronglyMeasurable)
  apply integral_congr_ae
  filter_upwards [at_list (μ := μ) hL hX v] with w hw
  exact congrArg (fun ρ => Smoothed.entropy ρ id) hw

/-- The entropy at a fixed public list is measurable in the list, even
before a power constraint is imposed. -/
theorem measurable_entropyGiven (hL : Measurable L) (hX : Measurable X) :
    Measurable (fun v => Smoothed.entropyGiven μ (fun ω => L (v, ω)) (fun ω => X (v, ω))) := by
  simp_rw [at_list_entropy hL hX]
  have hm := (Smoothed.measurable_entropy (law μ (hL.prodMk hX)).condKernel measurable_id).comp
    (measurable_fst.prodMk hL)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- A single energy bound on the joint source suffices. Averaging the
conditional entropies for fixed lists is the same as conditioning on both
the public list and the common label. -/
theorem entropyGiven (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun p => ‖X p‖ ^ 2) (ν.prod μ)) :
    Integrable (fun v => Smoothed.entropyGiven μ (fun ω => L (v, ω)) (fun ω => X (v, ω))) ν ∧
      (∫ v, Smoothed.entropyGiven μ (fun ω => L (v, ω)) (fun ω => X (v, ω)) ∂ν) =
        Smoothed.entropyGiven (ν.prod μ) (fun p => (p.1, L p)) X := by
  let Z := fun p : V × Ω => (p.1, L p)
  let K := (law μ (hL.prodMk hX)).condKernel
  let F := fun z => Smoothed.entropy (K z) id
  have hZ : Measurable Z := measurable_fst.prodMk hL
  have hF : Measurable F := Smoothed.measurable_entropy K measurable_id
  have : IsProbabilityMeasure ((ν.prod μ).map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have ht : Integrable (fun x : E => ‖id x‖ ^ 2)
      (condDistrib X Z (ν.prod μ) ∘ₘ (ν.prod μ).map Z) := by
    rw [condDistrib_comp_map hZ.aemeasurable hX.aemeasurable]
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mpr hi
  have heq : (fun z => Smoothed.entropy (condDistrib X Z (ν.prod μ) z) id)
      =ᵐ[(ν.prod μ).map Z] F := by
    filter_upwards [global_law (ν := ν) (μ := μ) hL hX] with z hz
    exact congrArg (fun ρ => Smoothed.entropy ρ id) hz
  have hf : Integrable F ((ν.prod μ).map Z) :=
    (Smoothed.conditional_integrable measurable_id ht).congr heq
  have hp := hf.comp_measurable hZ
  simp_rw [at_list_entropy hL hX]
  refine ⟨hp.integral_prod_left, (integral_prod _ hp).symm.trans ?_⟩
  exact (integral_map hZ.aemeasurable hF.aestronglyMeasurable).symm.trans
    (integral_congr_ae heq.symm)

end Letters.PublicLists
