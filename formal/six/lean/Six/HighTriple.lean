import Six.DirectSimEndpoint

/-! # The common low reading survives both Gaussian increments -/

noncomputable section
namespace Six.HighShared

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs

section Keep

variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] {α : Measure A} [IsProbabilityMeasure α] (β : Measure B)
    [IsProbabilityMeasure β] {γ : Measure C} [IsProbabilityMeasure γ]
    (δ : Measure D) [IsProbabilityMeasure δ] {ρ : Measure C} {f : A × C → C}

theorem keep_both (hf : MeasurePreserving f (α.prod γ) ρ) :
    MeasurePreserving (fun z : A × (B × C) × D => ((z.2.1.1,f (z.1,z.2.1.2)),z.2.2))
      (α.prod ((β.prod γ).prod δ)) ((β.prod ρ).prod δ) := by
  have hr := ((measurePreserving_prodAssoc α β γ).symm MeasurableEquiv.prodAssoc)
  have he := (measurePreserving_prodAssoc β α γ).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id γ)).comp hr)
  have hs := ((MeasurePreserving.id β).prod hf).comp he
  exact (hs.prod (MeasurePreserving.id δ)).comp
    ((measurePreserving_prodAssoc α (β.prod γ) δ).symm MeasurableEquiv.prodAssoc)

theorem last_two {K : Measure C} [IsProbabilityMeasure K] {g : C × C → C}
    (hg : MeasurePreserving g (γ.prod K) ρ) :
    MeasurePreserving (fun z : ((B × C) × D) × C =>
      ((z.1.1.1,g (z.1.1.2,z.2)),z.1.2))
      (((β.prod γ).prod δ).prod K) ((β.prod ρ).prod δ) := by
  have h := ((MeasurePreserving.id β).prod hg).comp (measurePreserving_prodAssoc β γ K)
  have hs := ((MeasurePreserving.id (β.prod γ)).prod Measure.measurePreserving_swap).comp
    (measurePreserving_prodAssoc (β.prod γ) δ K)
  exact (h.prod (MeasurePreserving.id δ)).comp
    (((measurePreserving_prodAssoc (β.prod γ) K δ).symm MeasurableEquiv.prodAssoc).comp hs)

end Keep

variable {l m p q : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {μ : Measure ((Space l × Space m) × Space p)} [IsProbabilityMeasure μ]
    {ν : Measure (Space q)} [IsProbabilityMeasure ν]
    {L : Measure (Space l)} [IsProbabilityMeasure L]
    {M : Measure (Space m)} [IsProbabilityMeasure M]
    {U : Measure (Space p)} [IsProbabilityMeasure U]
    {Z : Ω → Space l} {W : Ω → Space m} {R : Ω → Space p}
    {N : Ω → Space q} {g : Space q → Space m} {t : ℝ}

theorem heated_triple (ht : 0 ≤ t)
    (hp : MeasurePreserving (fun ω => (((Z ω,W ω),R ω),N ω)) ρ (μ.prod ν))
    (hf : MeasurePreserving (fun z : Space q × Space m => g z.1 + z.2)
      (ν.prod M) (normal m t)) :
    ((ρ.prod ((L.prod M).prod U)).prod (normal m t)).map (fun z =>
      ((Z z.1.1 + z.1.2.1.1,W z.1.1 + g (N z.1.1) + z.1.2.1.2 + z.2),
        R z.1.1 + z.1.2.2)) =
      (μ.prod ((L.prod (normal m (t+t))).prod U)).map (fun z => z.1 + z.2) := by
  let J := (L.prod M).prod U
  let T := normal m t
  have hh := ((MeasurePreserving.id μ).prod (keep_both L U hf)).comp
    ((measurePreserving_prodAssoc μ ν J).comp (hp.prod (MeasurePreserving.id J)))
  have : SFinite (L.prod (normal m t)) := inferInstance
  have : SFinite ((L.prod (normal m t)).prod U) := inferInstance
  have : SFinite (((L.prod (normal m t)).prod U).prod (normal m t)) := inferInstance
  have hb := last_two L U (HotAugment.normal_add m ht ht)
  have he := ((MeasurePreserving.id μ).prod hb).comp
    ((measurePreserving_prodAssoc μ ((L.prod T).prod U) T).comp (hh.prod (MeasurePreserving.id T)))
  erw [← he.map_eq,Measure.map_map (measurable_fst.add measurable_snd) he.measurable]
  congr 1
  funext z
  exact Prod.ext (Prod.ext rfl ((congrArg (· + z.2) (add_assoc _ _ _)).trans
    (add_assoc _ _ _))) rfl

end Six.HighShared
