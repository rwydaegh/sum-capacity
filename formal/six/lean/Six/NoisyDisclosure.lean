import Six.NoisyConditional

/-! Conditional data processing for the two disclosures made after
the pilot is retained. The auxiliary input to a receiver is any
independent experiment. -/

noncomputable section

namespace Six.NoisyDisclosure

open MeasureTheory ProbabilityTheory InformationTheory HeatShift
open scoped ENNReal ProbabilityTheory

variable {X Y V U W Ω Ω' : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Drawing the independent variable after the label has the same
law as drawing it first, provided the label kernel only uses the
retained part of the original observation. -/
theorem reference (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    (κ : Kernel X V) (κ' : Kernel Y V) [IsMarkovKernel κ] [IsMarkovKernel κ']
    {f : X × Ω' → Y} (hf : Measurable f) (h : ∀ x t, κ' (f (x,t)) = κ x) :
    ((μ ⊗ₘ κ).prod ν).map (fun z => (f (z.1.1,z.2),z.1.2)) =
      ((μ.prod ν).map f) ⊗ₘ κ' := by
  have hm : Measurable (fun z : (X × V) × Ω' => (f (z.1.1,z.2),z.1.2)) :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hs.preimage hm),
    Measure.lintegral_compProd (measurable_measure_prodMk_left (hs.preimage hm)),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf,
    lintegral_prod _ (by exact ((Kernel.measurable_kernel_prodMk_left hs).comp hf).aemeasurable)]
  refine lintegral_congr fun x => ?_
  have h₀ : Measurable (fun z : V × Ω' => (f (x,z.2),z.1)) :=
    (hf.comp (measurable_const.prodMk measurable_snd)).prodMk measurable_fst
  have h₁ := Measure.prod_apply (μ := κ x) (ν := ν) (hs.preimage h₀)
  have h₂ := Measure.prod_apply_symm (μ := κ x) (ν := ν) (hs.preimage h₀)
  simp_rw [h]
  exact h₁.symm.trans h₂

theorem append_map (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {H : Ω → X} {f : X × Ω' → Y} (hH : Measurable H) (hf : Measurable f) :
    ((μ.map H).prod ν).map f = (μ.prod ν).map (fun p => f (H p.1,p.2)) := by
  have hp : MeasurePreserving H μ (μ.map H) := ⟨hH,rfl⟩
  have hh := hp.prod (MeasurePreserving.id ν)
  rw [← hh.map_eq, Measure.map_map hf hh.measurable]
  rfl

theorem extend_kernel (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → U} {F : Ω → X} (hL : Measurable L) (hF : Measurable F)
    {κ η : Kernel U V} [IsMarkovKernel κ] [IsMarkovKernel η]
    (he : κ =ᵐ[μ.map L] η) :
    (μ.map (fun x => (L x,F x))) ⊗ₘ Kernel.prodMkRight X κ =
    (μ.map (fun x => (L x,F x))) ⊗ₘ Kernel.prodMkRight X η := by
  apply Measure.compProd_congr
  have ha : ∀ᵐ u ∂(μ.map (fun x => (L x,F x))).map Prod.fst, κ u = η u := by
    rw [Measure.map_map measurable_fst (hL.prodMk hF)]
    exact he
  exact ae_of_ae_map measurable_fst.aemeasurable ha

variable [StandardBorelSpace V] [Nonempty V]

theorem append_condition (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : Ω → U} {Z : Ω → V} {K : Ω' → W}
    (hL : Measurable L) (hZ : Measurable Z) (hK : Measurable K) :
    condDistrib (Z ∘ Prod.fst) (fun z => (L z.1,K z.2)) (μ.prod ν) =ᵐ[
      (μ.prod ν).map (fun z => (L z.1,K z.2))]
      Kernel.prodMkRight W (condDistrib Z L μ) := by
  have hB := (hL.comp (measurable_fst (β := Ω'))).prodMk (hK.comp measurable_snd)
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hB
    (hZ.comp measurable_fst) ?_
  let f := fun z : U × Ω' => (z.1,K z.2)
  have hf : Measurable f := measurable_fst.prodMk (hK.comp measurable_snd)
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have h := reference (μ.map L) ν (condDistrib Z L μ) (Kernel.prodMkRight W (condDistrib Z L μ))
    hf (fun _ _ => rfl)
  rw [compProd_map_condDistrib hL.aemeasurable hZ.aemeasurable, append_map μ ν (f := fun z => (f (z.1.1,z.2),z.1.2)) (hL.prodMk hZ)
    ((hf.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd),
    append_map μ ν hL hf] at h
  exact h

/-- The second disclosure inequality. The new receiver observes a
function of O and an independent experiment. Its side information
retains L and can also use any part K of that experiment. -/
theorem second_disclosure (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : Ω → U} {Z : Ω → V} {O : Ω → X} {K : Ω' → W} {F : X × Ω' → Y}
    (hL : Measurable L) (hZ : Measurable Z) (hO : Measurable O)
    (hK : Measurable K) (hF : Measurable F) :
    conditionalInfo (μ.prod ν) (fun z => (L z.1,K z.2))
      (fun z => F (O z.1,z.2)) (Z ∘ Prod.fst) ≤ conditionalInfo μ L O Z := by
  let B := fun z : Ω × Ω' => (L z.1,K z.2)
  let Y' := fun z : Ω × Ω' => F (O z.1,z.2)
  have hB : Measurable B := (hL.comp measurable_fst).prodMk (hK.comp measurable_snd)
  have hY : Measurable Y' := hF.comp ((hO.comp measurable_fst).prodMk measurable_snd)
  have hk := extend_kernel (μ.prod ν) hB hY (append_condition μ ν hL hZ hK)
  let J := fun x => (L x,O x)
  have hj : Measurable J := hL.prodMk hO
  let M := μ.map J
  let : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff hj.aemeasurable).mpr inferInstance
  let P := μ.map (fun x => (J x,Z x))
  let κ := condDistrib Z L μ
  let Q := M ⊗ₘ Kernel.prodMkRight X κ
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hj.prodMk hZ).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure Q := by unfold Q; infer_instance
  let f := fun z : (U × X) × Ω' => ((z.1.1,K z.2),F (z.1.2,z.2))
  have hf : Measurable f := (measurable_fst.fst.prodMk (hK.comp measurable_snd)).prodMk
    (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  let r := fun z : ((U × X) × V) × Ω' => (f (z.1.1,z.2), z.1.2)
  have hr : Measurable r :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd
  have href : (Q.prod ν).map r =
      ((M.prod ν).map f) ⊗ₘ Kernel.prodMkRight Y (Kernel.prodMkRight W κ) :=
    reference M ν (Kernel.prodMkRight X κ) _ hf (fun _ _ => rfl)
  have he : klDiv (P.prod ν) (Q.prod ν) = klDiv P Q := by
    simpa only [Measure.compProd_const] using
      klDiv_compProd_left P Q (Kernel.const ((U × X) × V) ν)
  have hu := (klDiv_map_le (P.prod ν) (Q.prod ν) hr).trans_eq he
  have hactual : (P.prod ν).map r =
      (μ.prod ν).map (fun z => ((B z,Y' z),(Z ∘ Prod.fst) z)) :=
    append_map μ ν (hj.prodMk hZ) hr
  have hside : (M.prod ν).map f = (μ.prod ν).map (fun z => (B z,Y' z)) :=
    append_map μ ν hj hf
  rw [hactual,href,hside] at hu
  change conditionalInfo (μ.prod ν) B Y' (Z ∘ Prod.fst) ≤ _
  unfold conditionalInfo
  rw [hk]
  exact hu

end Six.NoisyDisclosure
