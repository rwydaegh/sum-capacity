import Six.DirectSimResample
import Six.DirectSimTopup

/-! A unit Gaussian on the weak reading, followed by its independent
top-up, has the full diagonal weak heat. The high noise stays independent. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs HeatBlocks

variable {l m : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : Measure (Space l × Space m)} [IsProbabilityMeasure ρ]
    {X : Ω → Space l × Space m} {G : Ω → Space l} (N : Measure (Space m))
    [IsProbabilityMeasure N] (V : Fin l → ℝ)

theorem aggregate (hV : ∀ i, 1 ≤ V i)
    (hp : MeasurePreserving (fun ω => (X ω,G ω)) μ (ρ.prod (normal l 1))) :
    ((μ.map (fun ω => ((X ω).1 + G ω,(X ω).2))).prod
      ((gaussian (basis l) (fun i => V i - 1)).prod N)).map (fun z => z.1 + z.2) =
      (ρ.prod ((gaussian (basis l) V).prod N)).map (fun z => z.1 + z.2) := by
  let L := normal l 1
  let K := gaussian (basis l) (fun i => V i-1)
  have he := FineBlock.gaussian_add (basis l) (fun _ => 1) (fun i => V i - 1)
    (fun _ => zero_le_one) (fun i => sub_nonneg.mpr (hV i))
  simp only [add_sub_cancel, FineBlock.gaussian_const] at he
  have hn := (he.prod (MeasurePreserving.id N)).comp
    ((measurePreserving_prodAssoc L K N).symm MeasurableEquiv.prodAssoc)
  have hh := ((MeasurePreserving.id ρ).prod hn).comp
    ((measurePreserving_prodAssoc ρ L (K.prod N)).comp (hp.prod (MeasurePreserving.id _)))
  have ht := hp.measurable
  have hf : Measurable (fun ω => ((X ω).1 + G ω,(X ω).2)) :=
    (ht.fst.fst.add ht.snd).prodMk ht.fst.snd
  have hm := Measure.map_prod_map μ (K.prod N) hf measurable_id
  rw [Measure.map_id] at hm
  have ha : Measurable (fun z : (Space l × Space m) × Space l × Space m => z.1 + z.2) :=
    measurable_fst.add measurable_snd
  change ((μ.map _).prod (K.prod N)).map _ = _
  rw [hm,Measure.map_map ha (hf.prodMap measurable_id),← hh.map_eq,
    Measure.map_map ha hh.measurable]
  congr 1
  funext z
  exact Prod.ext (add_assoc _ _ _) rfl

end Six.DirectSim
