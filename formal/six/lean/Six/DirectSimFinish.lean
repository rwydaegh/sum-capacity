import Six.WeakTransport
import Six.HotAugment

/-! Restore the missing high noise and apply the final heat step.
No independence between the two initial signals is required. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs WeakTransport

variable {l m p q : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {μ : Measure (Space l × Space m)} [IsProbabilityMeasure μ]
    {ν : Measure (Space q)} [IsProbabilityMeasure ν]
    {J : Measure ((Space l × Space m) × Space p)} [IsProbabilityMeasure J]
    {L : Measure (Space l)} [IsProbabilityMeasure L]
    {Z : Ω → Space l} {W : Ω → Space m} {N : Ω → Space q} {g : Space q → Space m}
    {t s : ℝ}

theorem heated_pair (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hp : MeasurePreserving (fun ω => ((Z ω,W ω),N ω)) ρ (μ.prod ν))
    (hf : MeasurePreserving (fun z : Space q × (Space l × Space m) × Space p =>
      (z.2.1.1,g z.1 + z.2.1.2)) (ν.prod J) (L.prod (normal m t))) :
    observation (ρ.prod J) (fun z => Z z.1 + z.2.1.1)
      (fun z => W z.1 + g (N z.1) + z.2.1.2) s =
      (μ.prod (L.prod (normal m (t+s)))).map (fun z => z.1 + z.2) := by
  let T := normal m t
  let S := normal m s
  have hh := ((MeasurePreserving.id μ).prod hf).comp
    ((measurePreserving_prodAssoc μ ν J).comp (hp.prod (MeasurePreserving.id J)))
  have hb := ((MeasurePreserving.id L).prod (HotAugment.normal_add m ht hs)).comp
    (measurePreserving_prodAssoc L T S)
  have he := ((MeasurePreserving.id μ).prod hb).comp
    ((measurePreserving_prodAssoc μ (L.prod T) S).comp (hh.prod (MeasurePreserving.id S)))
  erw [← he.map_eq,Measure.map_map (measurable_fst.add measurable_snd) he.measurable,
    WeakTransport.observation]
  congr 1
  funext z
  exact Prod.ext rfl ((congrArg (· + z.2) (add_assoc _ _ _)).trans (add_assoc _ _ _))

end Six.DirectSim
