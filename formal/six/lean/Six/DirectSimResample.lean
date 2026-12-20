import Six.DirectSimReadings

/-! A refreshed Gaussian draw can replace the original one in a joint
law when the other coordinates, including the seed, are independent.
The final unit noise is still independent of the refreshed pair. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs

section Swap

variable {A B C Ω : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace Ω] {μ : Measure Ω} {α : Measure A} {β : Measure B} {γ : Measure C}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure γ]
    {M : Ω → A} {Z : Ω → B} {R : Ω → C}

theorem separate_seed
    (hp : MeasurePreserving (fun ω => (M ω,Z ω,R ω)) μ (α.prod (β.prod γ))) :
    MeasurePreserving (fun ω => ((M ω,R ω),Z ω)) μ ((α.prod γ).prod β) :=
  ((measurePreserving_prodAssoc α γ β).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id α).prod Measure.measurePreserving_swap).comp hp)

end Swap

variable {n l m q : ℕ} {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α : Measure A} [IsProbabilityMeasure α]
    {M : Ω → A} {Z : Ω → Space n} {θ : ℝ}
    {F : Space n × Space q → Space n} {G : Space q → Space l}
    {H : A × Space n → Space l × Space m}

theorem refreshed (u : ℕ) (r : ℝ)
    (hp : MeasurePreserving (fun ω => (M ω,Z ω)) μ (α.prod (stdGaussian (Space n))))
    (hf : MeasurePreserving F ((stdGaussian (Space n)).prod (normal q θ)) (normal n θ))
    (hg : MeasurePreserving G (normal q 1) (normal l 1))
    (hh : Measurable H) :
    MeasurePreserving (fun z : ((Ω × Space u) × Space q) × Space q =>
        (H (M z.1.1.1, F (Z z.1.1.1,z.1.2)), G z.2))
      (((μ.prod (normal u r)).prod (normal q θ)).prod (normal q 1))
      ((μ.map (fun ω => H (M ω,Real.sqrt θ • Z ω))).prod (normal l 1)) := by
  have hn : MeasurePreserving (fun z : Space n => Real.sqrt θ • z)
      (stdGaussian (Space n)) (normal n θ) := ⟨measurable_id.const_smul (Real.sqrt θ),rfl⟩
  have hl := ((MeasurePreserving.id α).prod hn).comp hp
  have hH : MeasurePreserving H (α.prod (normal n θ))
      (μ.map (fun ω => H (M ω,Real.sqrt θ • Z ω))) := by
    refine ⟨hh,?_⟩
    rw [← hl.map_eq,Measure.map_map hh hl.measurable]
    rfl
  have h₀ : MeasurePreserving Prod.fst ((normal l 1).prod (normal u r)) (normal l 1) :=
    ⟨measurable_fst, Measure.fst_prod⟩
  exact (hH.prod h₀).comp (readings_joint (normal u r) hp hf hg)

end Six.DirectSim
