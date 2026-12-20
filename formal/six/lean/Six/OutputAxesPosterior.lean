import Six.NoisyDisclosure

/-! Conditional independence of the posterior letter and the pilot
noise survives a measurable change of retained observations. -/

noncomputable section
namespace Six.OutputSecond
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Ω T I A E U B : Type} [MeasurableSpace Ω] [MeasurableSpace T]
    [MeasurableSpace I] [MeasurableSpace A] [MeasurableSpace E]
    [MeasurableSpace U] [MeasurableSpace B]

theorem coupled_posterior (μ : Measure Ω)
    (τ : Measure T) (η : Measure A) (ρ : Measure E)
    [IsProbabilityMeasure τ] [IsProbabilityMeasure η] [IsProbabilityMeasure ρ]
    (K : Kernel T I) [IsMarkovKernel K]
    {L : Ω → T} {J : Ω → I} {R : Ω → A} {Z : Ω → E}
    {C : T × A → U} {X : T × A → B} (hc : Measurable C) (hx : Measurable X)
    (h : MeasurePreserving (fun z => (((L z,J z),R z),Z z)) μ
      (((τ ⊗ₘ K).prod η).prod ρ)) :
    μ.map (fun z => ((((C (L z,R z),L z),X (L z,R z)),J z),Z z)) =
      ((μ.map (fun z => ((C (L z,R z),L z),X (L z,R z)))) ⊗ₘ
        K.comap (fun z => z.1.2) measurable_fst.snd).prod ρ := by
  let f := fun z : T × A => ((C z,z.1),X z)
  let P : Kernel ((U × T) × B) I := K.comap (fun z : (U × T) × B => z.1.2) measurable_fst.snd
  have hf : Measurable f := (hc.prodMk measurable_fst).prodMk hx
  let ν := (τ.prod η).map f
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr
    inferInstance
  have hv : MeasurePreserving (fun z : (T × I) × A => (f (z.1.1,z.2),z.1.2))
      ((τ ⊗ₘ K).prod η) (ν ⊗ₘ P) :=
    ⟨(hf.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd,
      NoisyDisclosure.reference τ η K P hf (fun _ _ => rfl)⟩
  have hj := (hv.prod (MeasurePreserving.id ρ)).comp h
  have hm : MeasurePreserving Prod.fst (ν ⊗ₘ P) ν :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have hh : μ.map (fun z => ((C (L z,R z),L z),X (L z,R z))) = ν :=
    (hm.comp (measurePreserving_fst.comp hj)).map_eq
  rw [hh]
  exact hj.map_eq

theorem posterior_extend {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Measure T} {η : Measure A} {ρ : Measure E}
    [IsProbabilityMeasure τ] [IsProbabilityMeasure η] [IsProbabilityMeasure ρ]
    {L : Ω → T} {R : Ω → A} {Z : Ω → E}
    (h : MeasurePreserving (fun z => ((L z,R z),Z z)) μ ((τ.prod η).prod ρ))
    (ν : Measure U) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z : Ω × U => ((L z.1,R z.1,z.2),Z z.1))
      (μ.prod ν) ((τ.prod (η.prod ν)).prod ρ) := by
  let P := τ.prod η
  have hs : MeasurePreserving (fun z : ((T × A) × E) × U => ((z.1.1,z.2),z.1.2))
      ((P.prod ρ).prod ν) ((P.prod ν).prod ρ) :=
    ((measurePreserving_prodAssoc P ν ρ).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id P).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc P ρ ν))
  exact ((measurePreserving_prodAssoc τ η ν).prod (MeasurePreserving.id ρ)).comp
    (hs.comp (h.prod (MeasurePreserving.id ν)))

end Six.OutputSecond
